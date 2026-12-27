import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2598906 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1441187619047604256) (lf 2072701) (lf 141838207991812)) (node (lf 3556974613) (lf 5302181903) (lf 3244331) (lf 3556974613)) (node (lf 24741763391493) (lf 14564368537) (lf 3252619) (lf 24741763391493)) (node (lf 106114751733905) (lf 1612349146718289990) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1543577607) (lf 117111478853765) (lf 17249050849) (lf 1543577607)) (node (lf 1677910035) (lf 62128917192781) (lf 3547567) (lf 1677910035)) (node (lf 10920940892388331929608) (lf 6241869909) (lf 3506559) (lf 10920940892388331929608)) (node (lf 103366442524820) (lf 16175145129) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 22541666230281) (lf 12101532530700077023300) (lf 3318163) (lf 22541666230281)) (node (lf 7969714099905612644488) (lf 132506252353737) (lf 3424597) (lf 7969714099905612644488)) (node (lf 12684992677) (lf 139103322218701) (lf 138548666662936) (lf 12684992677)) (node (lf 1548349) (lf 7584211023) (lf 1548349) (lf 1548349))) (node (node (lf 6198790635083801870468) (lf 14631420108) (lf 3522841) (lf 6198790635083801870468)) (node (lf 4362346513) (lf 1531274456545656852) (lf 3514795) (lf 4362346513)) (node (lf 62125695688745) (lf 1585320401457250336) (lf 109964048269376) (lf 62125695688745)) (node (lf 139101174472891) (lf 9445818463007429755056) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1409359877) (lf 141300197728417) (lf 1711436586065559612) (lf 1409359877)) (node (lf 46732801155093) (lf 100949364644900102929432590) (lf 3391797) (lf 46732801155093)) (node (lf 99517145063557) (lf 1008925627771322520) (lf 3375485) (lf 99517145063557)) (node (lf 3959857203) (lf 1908841) (lf 3959857203) (lf 3959857203))) (node (node (lf 9597689991) (lf 954875284611965060) (lf 17248952545) (lf 9597689991)) (node (lf 10268893319) (lf 62128917192721) (lf 3424585) (lf 10268893319)) (node (lf 101716705222793) (lf 68725987057741) (lf 105562780467216) (lf 101716705222793)) (node (lf 12953526453) (lf 68727060930637) (lf 12953526453) (lf 12953526453))) (node (node (lf 84122371432583) (lf 114912455614601) (lf 3449251) (lf 84122371432583)) (node (lf 7969822190145161560200) (lf 8855378520966094717072) (lf 3359063) (lf 7969822190145161560200)) (node (lf 7449485359) (lf 6510338139) (lf 123156577386536) (lf 7449485359)) (node (lf 68723570860085) (lf 16040706222) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 5167521805) (lf 6241755205) (lf 3227941) (lf 5167521805)) (node (lf 53328528744465) (lf 118761551593620) (lf 3424615) (lf 53328528744465)) (node (lf 35737416572945) (lf 8302034753247350751392) (lf 138551351017536) (lf 35737416572945)) (node (lf 139101174472877) (lf 811091) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 4630683653) (lf 1613893) (lf 140754468831420) (lf 4630683653)) (node (lf 117110136283283) (lf 16040714439) (lf 3522869) (lf 117110136283283)) (node (lf 12148056197) (lf 14832853147) (lf 3473789) (lf 12148056197)) (node (lf 1387141674136125460) (lf 62129453998121) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 13355835527) (lf 4899528711) (lf 1157563658807279808) (lf 13355835527)) (node (lf 1261025489527685140) (lf 132505178595529) (lf 3244363) (lf 1261025489527685140)) (node (lf 8560118009301034107016) (lf 6241820749) (lf 92369177608216) (lf 8560118009301034107016)) (node (lf 106115288604825) (lf 16980517101) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 84122371432581) (lf 7969930299079227113608) (lf 3457297) (lf 84122371432581)) (node (lf 10478164998020239884300) (lf 5704933395) (lf 3490135) (lf 10478164998020239884300)) (node (lf 11879702695) (lf 778331) (lf 123157382692916) (lf 11879702695)) (node (lf 68723839311925) (lf 13577312605488242360368) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 7674638256168252833928) (lf 14832771277) (lf 3309863) (lf 7674638256168252833928)) (node (lf 12953329817) (lf 188021991850006) (lf 3309933) (lf 12953329817)) (node (lf 106114751783081) (lf 15906709701) (lf 123159530176596) (lf 106114751783081)) (node (lf 4362592315) (lf 1908953) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 13221568645) (lf 1459212463857246212) (lf 210014908956734) (lf 13221568645)) (node (lf 810731505810817156) (lf 62127843434569) (lf 3440961) (lf 810731505810817156)) (node (lf 1324083581899038726) (lf 53332555817045) (lf 3383707) (lf 1324083581899038726)) (node (lf 103916265447573) (lf 1908937) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 22541666164743) (lf 113812943986823) (lf 3227907) (lf 22541666164743)) (node (lf 119307280507017) (lf 123709085556937) (lf 3178833) (lf 119307280507017)) (node (lf 12483674284) (lf 139103322218715) (lf 109961363914776) (lf 12483674284)) (node (lf 864792845361676440) (lf 1957999) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 92919001391241) (lf 181425459019852) (lf 3408153) (lf 92919001391241)) (node (lf 1318945) (lf 1531274456545771588) (lf 3408225) (lf 1318945)) (node (lf 16040583343) (lf 1843297) (lf 1736788) (lf 16040583343)) (node (lf 68723570810925) (lf 141303419117745) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1677893651) (lf 5436465223) (lf 3506473) (lf 1677893651)) (node (lf 15101075617) (lf 15101272277) (lf 3457393) (lf 15101075617)) (node (lf 106114751766697) (lf 15839592612) (lf 138553498501216) (lf 106114751766697)) (node (lf 12953575599) (lf 8389615707) (lf 12953575599) (lf 12953575599))))) (node (node (node (node (lf 1106053) (lf 1441187618913386528) (lf 68726792364093) (lf 1106053)) (node (lf 5704458261) (lf 7449862223) (lf 3309867) (lf 5704458261)) (node (lf 29139809902597) (lf 15101272265) (lf 3449251) (lf 29139809902597)) (node (lf 132504104607913) (lf 1612349146718289958) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 4764803079) (lf 13490495621) (lf 17249050817) (lf 4764803079)) (node (lf 1677910023) (lf 62128917192777) (lf 3178821) (lf 1677910023)) (node (lf 10920940892388331913224) (lf 53332555767885) (lf 3539327) (lf 10920940892388331913224)) (node (lf 101167217803412) (lf 132506789159081) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 40133852274697) (lf 12101532526851584983048) (lf 3326211) (lf 40133852274697)) (node (lf 7969822190145161576596) (lf 123709085524113) (lf 3473749) (lf 7969822190145161576596)) (node (lf 15906218149) (lf 1135030266232520908) (lf 1376296) (lf 15906218149)) (node (lf 35738222026805) (lf 7584210991) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 7379454313395251101828) (lf 5436448837) (lf 3277083) (lf 7379454313395251101828)) (node (lf 6509830161) (lf 121510599237829) (lf 3539297) (lf 6509830161)) (node (lf 35737416605737) (lf 1585320401323032608) (lf 116561118134336) (lf 35737416605737)) (node (lf 139100906021045) (lf 1007715) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 2483101701) (lf 9445602264933595545760) (lf 14020088513050138345532) (lf 2483101701)) (node (lf 5704687637) (lf 14027448519) (lf 3424565) (lf 5704687637)) (node (lf 12148088997) (lf 6376104027) (lf 3391869) (lf 12148088997)) (node (lf 3557187603) (lf 7584161865) (lf 3557187603) (lf 3557187603))) (node (node (lf 10134560903) (lf 1630279) (lf 17248952513) (lf 10134560903)) (node (lf 1253401) (lf 101553310987325458780586000) (lf 3457353) (lf 1253401)) (node (lf 8560118009301034123428) (lf 6510321741) (lf 109960827043856) (lf 8560118009301034123428)) (node (lf 101716973658265) (lf 68727060930605) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 92919001325703) (lf 119311039013061) (lf 3514795) (lf 92919001325703)) (node (lf 1270064576834265106) (lf 8855446076609906966672) (lf 3408215) (lf 1270064576834265106)) (node (lf 4228243495) (lf 6510338127) (lf 131952670539816) (lf 4228243495)) (node (lf 8389107771) (lf 1974385) (lf 8389107771) (lf 8389107771))) (node (node (lf 11745239183) (lf 7315497029) (lf 3309861) (lf 11745239183)) (node (lf 53330676293657) (lf 6375923735) (lf 3457383) (lf 53330676293657)) (node (lf 62126769446953) (lf 9445746397716005191840) (lf 116561655005256) (lf 62126769446953)) (node (lf 139100905971885) (lf 811059) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 4630814725) (lf 46734412161093) (lf 140754468700348) (lf 4630814725)) (node (lf 99516071190661) (lf 16040845519) (lf 3211583) (lf 99516071190661)) (node (lf 810742502202318980) (lf 14967070875) (lf 3506557) (lf 810742502202318980)) (node (lf 1387137825643986964) (lf 1974505) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 13355901063) (lf 4899528711) (lf 3162371) (lf 13355901063)) (node (lf 1261021641035644936) (lf 114912858284177) (lf 3293515) (lf 1261021641035644936)) (node (lf 163831125229612) (lf 8389369941) (lf 98966247473176) (lf 163831125229612)) (node (lf 12953526441) (lf 16980484301) (lf 12953526441) (lf 12953526441))) (node (node (lf 92919001325701) (lf 8560262138234951729288) (lf 3211543) (lf 92919001325701)) (node (lf 855771900466610318) (lf 745555) (lf 3539287) (lf 855771900466610318)) (node (lf 12819243183) (lf 778319) (lf 131953475846196) (lf 12819243183)) (node (lf 68723839311917) (lf 13577312604388730732592) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1204243) (lf 15906513101) (lf 3408169) (lf 1204243)) (node (lf 15100813465) (lf 188022797156374) (lf 3285391) (lf 15100813465)) (node (lf 106114751783057) (lf 15906709669) (lf 131955623329876) (lf 106114751783057)) (node (lf 4362592303) (lf 17248887001) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 11074183301) (lf 117111747322053) (lf 210014103650366) (lf 11074183301)) (node (lf 954846693886673028) (lf 62128917192783) (lf 3473729) (lf 954846693886673028)) (node (lf 11678310534) (lf 68725987057755) (lf 3408255) (lf 11678310534)) (node (lf 101716973625493) (lf 1908905) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 40133852209159) (lf 13826056326) (lf 3252619) (lf 40133852209159)) (node (lf 101715631349909) (lf 114912724066449) (lf 3293521) (lf 101715631349909)) (node (lf 3288703013) (lf 139103053766869) (lf 116558433779736) (lf 3288703013)) (node (lf 4228358203) (lf 925807) (lf 4228358203) (lf 4228358203))) (node (node (lf 110511187435657) (lf 1695949) (lf 3424537) (lf 110511187435657)) (node (lf 2214797329) (lf 1531274456545771540) (lf 3440993) (lf 2214797329)) (node (lf 8781505959783715618958) (lf 1585320401457348688) (lf 1835104) (lf 8781505959783715618958)) (node (lf 8389107765) (lf 9445818464107210014928) (lf 8389107765) (lf 8389107765))) (node (node (lf 29138736029715) (lf 6376005711) (lf 3522857) (lf 29138736029715)) (node (lf 123708011454617) (lf 123709622493337) (lf 3482023) (lf 123708011454617)) (node (lf 106114751766673) (lf 129757942939812) (lf 106114751766673) (lf 106114751766673)) (node (lf 1581121) (lf 8389615675) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 1204359) (lf 106115557171361) (lf 1711436586065690716) (lf 1204359)) (node (lf 29138736029701) (lf 6375989263) (lf 3326251) (lf 29138736029701)) (node (lf 1315075283132653572) (lf 15101272217) (lf 3187075) (lf 1315075283132653572)) (node (lf 132503030800529) (lf 1612345847780524070) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 2617434119) (lf 14295867589) (lf 141304224686305) (lf 2617434119)) (node (lf 1252013892092182534) (lf 53331750363153) (lf 3375433) (lf 1252013892092182534)) (node (lf 101716168319113) (lf 68725987057749) (lf 83572547584016) (lf 101716168319113)) (node (lf 106115288703145) (lf 15638012073) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 40134926016521) (lf 12101532530700077023240) (lf 3350935) (lf 40134926016521)) (node (lf 7969822186296669536392) (lf 132505178546321) (lf 3490133) (lf 7969822186296669536392)) (node (lf 15906349229) (lf 1826911) (lf 105564391079976) (lf 15906349229)) (node (lf 68723839311931) (lf 909391) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1155085) (lf 6241787981) (lf 3440925) (lf 1155085)) (node (lf 6510092321) (lf 120960776315076) (lf 3359079) (lf 6510092321)) (node (lf 62125695672361) (lf 123709890961569) (lf 123158187999296) (lf 62125695672361)) (node (lf 106115557138605) (lf 1007699) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 4630585349) (lf 9445602264933327044768) (lf 1711436585126035516) (lf 4630585349)) (node (lf 99516071190675) (lf 14027448463) (lf 3473717) (lf 99516071190675)) (node (lf 11342749829) (lf 6376087635) (lf 3416479) (lf 11342749829)) (node (lf 1482805) (lf 7584161833) (lf 1482805) (lf 1482805))) (node (node (lf 11208302727) (lf 5302198343) (lf 17248821441) (lf 11208302727)) (node (lf 18143619768341) (lf 101553901283135817486237712) (lf 3490121) (lf 18143619768341)) (node (lf 8560118005452542083208) (lf 8389402717) (lf 116557896908816) (lf 8560118005452542083208)) (node (lf 12416622761) (lf 1639371844329504812) (lf 12416622761) (lf 12416622761))) (node (node (lf 110511187370119) (lf 119311039013001) (lf 3547567) (lf 110511187370119)) (node (lf 119859250946194) (lf 696403) (lf 3424599) (lf 119859250946194)) (node (lf 7449468967) (lf 794719) (lf 1474612) (lf 7449468967)) (node (lf 35738221977645) (lf 62129856946257) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 13892706439) (lf 7315628109) (lf 3211559) (lf 13892706439)) (node (lf 53330676293649) (lf 188022797254726) (lf 3506535) (lf 53330676293649)) (node (lf 62125695639569) (lf 9445746397715736690848) (lf 123158724870216) (lf 62125695639569)) (node (lf 1135012671898730668) (lf 679987) (lf 1135012671898730668) (lf 1135012671898730668)))) (node (node (node (lf 10000343173) (lf 46734143692805) (lf 210014909087838) (lf 10000343173)) (node (lf 117108257235077) (lf 1712209) (lf 3375425) (lf 117108257235077)) (node (lf 3154452519) (lf 122060556427418) (lf 3539325) (lf 3154452519)) (node (lf 1387141674136010772) (lf 16175145161) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 13356032135) (lf 647239) (lf 3187075) (lf 13356032135)) (node (lf 1261025489527685128) (lf 132506252353743) (lf 3342667) (lf 1261025489527685128)) (node (lf 1433773) (lf 8389369933) (lf 1245208) (lf 1433773)) (node (lf 12953526425) (lf 16980484269) (lf 12953526425) (lf 12953526425))) (node (node (lf 110511187370117) (lf 8560262142083443769480) (lf 3293463) (lf 110511187370117)) (node (lf 999887088542466190) (lf 679955) (lf 3318163) (lf 999887088542466190)) (node (lf 12819226791) (lf 15101321435) (lf 1572928) (lf 12819226791)) (node (lf 8389140541) (lf 141303419347153) (lf 8389140541) (lf 8389140541))) (node (node (lf 10403094675) (lf 14832738501) (lf 3424553) (lf 10403094675)) (node (lf 12953329809) (lf 1540282755110715414) (lf 3375473) (lf 12953329809)) (node (lf 132504104607919) (lf 15637979301) (lf 138552693194836) (lf 132504104607919)) (node (lf 1432179870104240174) (lf 140753059381432) (lf 1432179870104240174) (lf 1432179870104240174)))) (node (node (node (lf 13221666949) (lf 13758963909) (lf 1720442135247568958) (lf 13221666949)) (node (lf 954862087049461892) (lf 53331750395977) (lf 3506497) (lf 954862087049461892)) (node (lf 1384489) (lf 6510321755) (lf 3441023) (lf 1384489)) (node (lf 846777897163456660) (lf 15638012073) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 22541666164741) (lf 1646665) (lf 3260675) (lf 22541666164741)) (node (lf 119307817394325) (lf 132506252353741) (lf 3375445) (lf 119307817394325)) (node (lf 12685025453) (lf 123709890928845) (lf 123155503644696) (lf 12685025453)) (node (lf 12819341499) (lf 7584211023) (lf 12819341499) (lf 12819341499))) (node (node (lf 110512261177481) (lf 1794253) (lf 3473689) (lf 110512261177481)) (node (lf 4362346521) (lf 1531270608053633044) (lf 3473761) (lf 4362346521)) (node (lf 1450033) (lf 1585320401457348640) (lf 1966192) (lf 1450033)) (node (lf 8389107757) (lf 9445818464107210014896) (lf 8389107757) (lf 8389107757))) (node (node (lf 46730922074131) (lf 7449747535) (lf 3162411) (lf 46730922074131)) (node (lf 1351717) (lf 14564368585) (lf 3506545) (lf 1351717)) (node (lf 132504104607917) (lf 15570862244) (lf 132504104607917) (lf 132504104607917)) (node (lf 1441187619047702576) (lf 1007707) (lf 1441187619047702576) (lf 1441187619047702576))))) (node (node (node (node (lf 9798992004) (lf 141300197728433) (lf 1711436586065690684) (lf 9798992004)) (node (lf 46730922074117) (lf 7449731087) (lf 3375413) (lf 46730922074117)) (node (lf 11611218085) (lf 14564270233) (lf 3219847) (lf 11611218085)) (node (lf 132504104607889) (lf 1612349146718060582) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 4764917767) (lf 14295801989) (lf 141304224555201) (lf 4764917767)) (node (lf 10268893331) (lf 62127843385361) (lf 3408201) (lf 10268893331)) (node (lf 128104447385737) (lf 6510321749) (lf 1179664) (lf 128104447385737)) (node (lf 106115288703129) (lf 1941613) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 40134926082057) (lf 12101532530700077006856) (lf 3416479) (lf 40134926082057)) (node (lf 7969822190145161576584) (lf 132506252353681) (lf 3539285) (lf 7969822190145161576584)) (node (lf 4228259887) (lf 6510338139) (lf 109962437656616) (lf 4228259887)) (node (lf 4094124085) (lf 909359) (lf 4094124085) (lf 4094124085))) (node (node (lf 1140957189) (lf 7315529805) (lf 3522845) (lf 1140957189)) (node (lf 35736342700049) (lf 120960776315028) (lf 3408231) (lf 35736342700049)) (node (lf 62126769446957) (lf 9445746397716005191888) (lf 131954281152576) (lf 62126769446957)) (node (lf 139101174472885) (lf 1007667) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 2483200005) (lf 9445602263833815416992) (lf 140754468831452) (lf 2483200005)) (node (lf 117108257235091) (lf 14966972615) (lf 3506485) (lf 117108257235091)) (node (lf 12148121765) (lf 14967087323) (lf 3441021) (lf 12148121765)) (node (lf 1387141674136125476) (lf 7047028777) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 13355786375) (lf 598087) (lf 141303419248833) (lf 13355786375)) (node (lf 18143619768329) (lf 123709085573321) (lf 3162443) (lf 18143619768329)) (node (lf 8560118009301034123400) (lf 68725718556749) (lf 131951059927056) (lf 8560118009301034123400)) (node (lf 12416622745) (lf 1639378441399271468) (lf 12416622745) (lf 12416622745))) (node (node (lf 110512261111943) (lf 8560262142083443769540) (lf 3383707) (lf 110512261111943)) (node (lf 10478164998020239933460) (lf 6107603027) (lf 3473751) (lf 10478164998020239933460)) (node (lf 7449600047) (lf 6510338127) (lf 109963242962996) (lf 7449600047)) (node (lf 4362575925) (lf 13577312605488510992432) (lf 4362575925) (lf 4362575925))) (node (node (lf 82209907429036952849072136) (lf 14027432133) (lf 3227943) (lf 82209907429036952849072136)) (node (lf 10805780625) (lf 188022797254678) (lf 3178861) (lf 10805780625)) (node (lf 62126769446929) (lf 9445746396616225063072) (lf 131954818023496) (lf 62126769446929)) (node (lf 1564735) (lf 2105529) (lf 1564735) (lf 1564735)))) (node (node (node (lf 11074084997) (lf 1459208065542299652) (lf 210014909087806) (lf 11074084997)) (node (lf 117110136316053) (lf 53331750412361) (lf 3408193) (lf 117110136316053)) (node (lf 2751782919) (lf 1810525) (lf 3359103) (lf 2751782919)) (node (lf 103916265447589) (lf 16175145129) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 1122313) (lf 581639) (lf 3195139) (lf 1122313)) (node (lf 1261025489527668744) (lf 123709085573265) (lf 3359055) (lf 1261025489527668744)) (node (lf 1532079) (lf 123709890978005) (lf 105563317338136) (lf 1532079)) (node (lf 12416524441) (lf 1135039063399170220) (lf 12416524441) (lf 12416524441))) (node (node (lf 110512261111941) (lf 8560262142083443753096) (lf 3375385) (lf 110512261111941)) (node (lf 999903581619536014) (lf 1744981) (lf 3375457) (lf 999903581619536014)) (node (lf 16040452263) (lf 15101321423) (lf 1638472) (lf 16040452263)) (node (lf 4094074925) (lf 141303419347121) (lf 4094074925) (lf 4094074925))) (node (node (lf 1220629) (lf 15906480325) (lf 3457321) (lf 1220629)) (node (lf 15100813457) (lf 123709622493385) (lf 3441009) (lf 15100813457)) (node (lf 132503030849681) (lf 15839592644) (lf 131956428636256) (lf 132503030849681)) (node (lf 12953575611) (lf 1024123) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 13221798021) (lf 14295834821) (lf 17249050865) (lf 13221798021)) (node (lf 1237015) (lf 62127843418185) (lf 3522881) (lf 1237015)) (node (lf 22542605918217) (lf 68725718605909) (lf 3473791) (lf 22542605918217)) (node (lf 103366442524836) (lf 16175145161) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 40133852209157) (lf 40136939708425) (lf 3293443) (lf 40133852209157)) (node (lf 6789122479188201341064) (lf 123709085556881) (lf 3391829) (lf 6789122479188201341064)) (node (lf 15906250925) (lf 139103322218709) (lf 131951596797976) (lf 15906250925)) (node (lf 12819325083) (lf 7584210991) (lf 12819325083) (lf 12819325083))) (node (node (lf 110512261243017) (lf 1794255) (lf 3490073) (lf 110512261243017)) (node (lf 6509830169) (lf 12544200348022960848916) (lf 3490145) (lf 6509830169)) (node (lf 35737416622121) (lf 12986944728738600452128) (lf 2064508) (lf 35737416622121)) (node (lf 106115557187765) (lf 9445818464106941382832) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1677893637) (lf 6375989319) (lf 3195179) (lf 1677893637)) (node (lf 29140078370853) (lf 119311307448473) (lf 3539313) (lf 29140078370853)) (node (lf 132503030833297) (lf 7449665575) (lf 132503030833297) (lf 132503030833297)) (node (lf 1441187619047702560) (lf 1007675) (lf 1441187619047702560) (lf 1441187619047702560))))))
set_option maxRecDepth 65536 in
private def p2598906 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb22bdc22f05d9 0x136a2bec2350696 0xd742bfc45b0a06 0x160e1fb84188b03) (w 0x10622c2c2cd05dd 0x1324179458787ca 0x113e05a8457089e 0x13222c4c0890321)) (q (w 0x1636252858b8a32 0x13642c7c50d0a15 0x164e1dd84168b23 0x115a2cac3b1081d) (w 0x166617785978b16 0xbba2cdc35504c1 0xb3416d459d87da 0x168628c85168b3f))) (q (q (w 0x2040c845a38a12 0x169e1f681cf0b4b 0x15922a2c1b70a89 0x15a22d4c4230842) (w 0x15e62d48579085a 0x4e22d4c0f3018d 0x15aa0fbc1f703f2 0x15b20fcc301060e)) (q (w 0x14f22d5c307060a 0x14e62d585390606 0xfd22d6c09705cd 0x146425e45af874a) (w 0x143424b45b18992 0x15160da85448b67 0x145c2dac51909ad 0x133a2dcc3610b6f)))) (q (q (q (w 0x155a2ddc4eb09f6 0x12fa2dec5430b5e 0x170626c85bf8a1a 0x13222e1c39d06ed) (w 0x16d617684c98b6a 0x12742e2c4e109bd 0x17262d984888b8f 0x151429881b30a6d)) (q (w 0x172e28184c08a8b 0xb7e06882df08ca 0x119617683e50829 0x16ba10dc21b05c9) (w 0x146424a45cd835a 0x114e22980a48b9f 0x4e22e8c39f07e9 0xc1c2a745d382f2))) (q (q (w 0x175e1f384148bab 0x17662b580970a9d 0x115227ac51909e9 0x42c0cf44418882) (w 0x154c04b857288ab 0x120c26a84b28bb7 0x11922eec13304b2 0x104a140c281050e)) (q (w 0x704209428783ce 0x11142424465862e 0x143424444858266 0x1314270848e8bbf) (w 0x173e2e785168bc3 0x13122e4c5c90405 0x60c09845e389c2 0x139628c84e48bcb))))) (q (q (q (q (w 0x4ca2f3c3ed05b9 0x13d428b44838906 0x145e188836a89eb 0xa3c187827504c1) (w 0x164a2f4c36d06de 0x60c09745eb8b9e 0xcb420445ed8746 0x17c610f82e88bdf)) (q (w 0x17ce0ae80d90405 0xdda1afc0e306bd 0x6bc2a6427384e6 0x142a2fbc5350beb) (w 0x17e60ff85b38b66 0x11ce244850d08e5 0x17ee23a85030931 0xdf22fec277076d))) (q (q (w 0xfb40c845ff843e 0x133628184cc8c03 0x12a2301c2ed0a3a 0x91426d86058a06) (w 0x10e2303c36109b7 0x424086098a02 0xdf40a183b68c17 0x50c098460d86ee)) (q (w 0x4e2307c3b7027e 0x140c23a461183d6 0x18460f1861088eb 0x96400086090961) (w 0x111c28584088c13 0x16462c884088c27 0xd34176461586c6 0x12fc28684a68c2f)))) (q (q (q (w 0x43e087819e894f 0x17f2221c4450885 0x4c41be813f07ae 0x11160d6810b06f2) (w 0x85a2fec4e109a1 0x12bc10bc4350946 0x22c16d461984b2 0xfdc204461b864e)) (q (w 0xd742e381fe8c3b 0x16d62da835c8c3f 0x1012310c5c106b9 0xb6c26084490a1e) (w 0x18962c8835c8c47 0x80c2d9c5b3080d 0xeac203462783a2 0x11e427084ac8c53))) (q (q (w 0x1186226846088f3 0x143a256c2a906c1 0x1014170862b8b96 0xde41be83a70422) (w 0x10241f282da8c5b 0x1124225850f098a 0x2225c48b091e 0xb6a21cc43b0872)) (q (w 0x143c1f684490982 0x10ee22584090322 0x185a224c0fd06f5 0x122e16682db0b62) (w 0x10ea260c581016d 0x1012262c08903a2 0x13bc1d6458184d6 0x16c612c84af086a)))))) (q (q (q (q (q (w 0x91223dc44d08f5 0x1242317c2a30722 0x182c099444d889a 0xf9c22581908923) (w 0x13140e880890897 0x12062408132898b 0x962305c0470485 0x77c09c44b18962)) (q (w 0x18ce1f284088c63 0x111c25f850b05b2 0x13e627d84f8897f 0xd8c1e984dd89ba) (w 0x122428684588c6b 0x18de04481928a1b 0x1174255c4fb0955 0xb7231dc0b70c73))) (q (q (w 0xaa4295463d894e 0x18ec317452b8546 0xed41bc462f808e 0x18fe2df84588c77) (w 0x10d621a84330001 0x117423bc4fb08ed 0x410b84328c83 0x10ce2cb82f0842f)) (q (w 0x2c2321c32706b9 0x7d231fc2db0c7e 0x140c22d41f58926 0x2c4249c49908b7) (w 0x191e01f80b68c8b 0x2da113c22706f9 0xf9c2044649810a 0x111c244850b0322)))) (q (q (q (w 0x12262648360888f 0x18e405a450b85e6 0x192e10f82e48c73 0x22c326c3270915) (w 0x194620f83de8c9f 0x7661d581d9080d 0x322329c4c906b5 0x195618381b700be)) (q (w 0x137c270849d0405 0x79431844df86c6 0x195e08881a28c63 0x4d609a813703d9) (w 0x80a09bc6450405 0x10220f6c1d501ba 0xccc2cf86458c56 0x2da32cc1db0116))) (q (q (w 0x11c1c881210c82 0x48602381208c83 0x107232dc39907e9 0xe0220ec38107c6) (w 0x18c232ec2f107d2 0x197e106820b02e6 0x20c330c3330b3d 0x10441b9819e8cc7)) (q (w 0x4fc208437387ea 0xccc32282da827f 0x1052332c3f70c8b 0xccc16d46678776) (w 0x105427a83d08cd3 0xe1c27084ec89eb 0xe642ab44d189a2 0x19ae1f4838489db))))) (q (q (q (q (w 0x13da2c6c58d0485 0x5c0d144f78a06 0xbb2336c0930192 0xe02268c3bb09a2) (w 0xd54066466f87c6 0xd0415c836e8ce3 0x102e315840a8ce7 0x7da27ac3f709e9)) (q (w 0x18ae105820f02fa 0xdb2275c4fb09d5 0x540614675856a 0x13dc2544677818e) (w 0x7dc0a8820c8953 0x7da27bc1e50c62 0x19e6105820f02f6 0x7dc0b9806b02b5))) (q (q (w 0x19e40f2863109ee 0xb041ca83de80d7 0x13de1d8841082b7 0xba233dc3bb0ae5) (w 0x110c000467d812e 0x19fe1c983f48887 0xeec1e884a90489 0x18f412142a7854e)) (q (w 0x1a061dd83ce8953 0x14fa24fc4a1093d 0x1992341c52502da 0x832342c083059a) (w 0x1572343c0f903ee 0x140c27446898726 0x140e19f82e689d3 0x1a2e0f481e10271)))) (q (q (q (w 0xba2334c08b0cd1 0x25406480198032 0x1a3e1fb86588d1b 0x157a348c3030ba1) (w 0x5f4107469383aa 0x79c0d0469583ca 0x1a4621486908d2f 0x19e209fc1eb027d)) (q (w 0xd4c14041eb81ea 0x1ae07a806a8503 0x2153c38b054d 0x10dc000443f887e) (w 0x621e8000886f 0x4ca21ec47d0265 0x12bc12c413388fe 0x11fe259825888fb))) (q (q (w 0xa2212cc4b504b1 0x1142144c519096e 0x138422f445189f6 0x119e250846688bf) (w 0x11f221ec5050879 0x141c21b447d8a0a 0x4ce2838132886f 0x11ba234c50108d1)) (q (w 0x13cc000446f8a02 0x128626a84ba8003 0x11fa21fc4d5087d 0xe6c222447f89aa) (w 0x62c0c48490888b 0x6540c88103095f 0x12d608581a28967 0x12de0478095000d))))))) (q (q (q (q (q (q (w 0x12ee16083a304a9 0xbcc16a82310871 0x17240c744d585de 0xb441678608831f) (w 0x91e1518246859f 0x177c2df85e70321 0x10ee225843a85a3 0x112e08a81170921)) (q (w 0x5ce0bd81730271 0x5ee14d82a104b1 0xeba14dc16b0405 0xd72150c47f09e2) (w 0xd241ae43af8b6e 0x1382278c31909c3 0x8e412844e1863a 0x94603c843e8473))) (q (q (w 0x105a1fdc3fb0811 0x12e20a4c1470292 0xfea156c2ad08fa 0x9c1c243fb838a) (w 0xa5c2584025804a 0x11f60f3819e804f 0x149a25cc2970489 0x105a0c3c55d030e)) (q (w 0x74c24843ff87fe 0x57c0b184828923 0x136e26d836289e7 0x13ee22d849903fd) (w 0x106a249c493016d 0x168420c45018b42 0xd0e12f83428833 0x160a282c5f90c39)))) (q (q (q (w 0xfdc31243af875e 0x14662d981fe8a0f 0xd72280c50109ad 0x56431845b38b8e) (w 0x3d40f5806b0cbe 0x171e192835c80d7 0x5d60be81750271 0x5f605b857f06c1)) (q (w 0x14b22e4c3250abd 0x24417445e780d6 0x17062e082da8bf3 0x17ac100463186ba) (w 0x16dc20a45eb87ee 0xfdc20a45b786ba 0x9f413c83808cbf 0x19e60e8840684fb))) (q (q (w 0x190a2e8c2fd0ba1 0xabc1b6469981ca 0xa3c11d469b86ae 0x15404980c88d3b) (w 0x274002806280ab 0xa9e11782a68d3f 0x13261ae84c905dd 0x160c1fb86130a35)) (q (w 0x322309c32d03b6 0xaa431a46a180a2 0x1a9605480c68d47 0x106a024c04901de) (w 0x13741b1441b8776 0xac06446a787a2 0x19ac2bd402b8186 0xbce11782f28cd7))))) (q (q (q (q (w 0x1aa605080a30885 0x1356258825909aa 0xf0411682810511 0xe02140c5a10b16) (w 0x79408742898b76 0xf0617b864a821f 0x1972153c043054d 0x9122ddc58b09ca)) (q (w 0xb041f044a5894a 0x1976160836c8c97 0xc36185830d05b5 0xb9a355c42d06d5) (w 0x1aaa356c2e5003a 0x3cc1b546ab81f6 0x1a661a686988d5f 0x1aaa358c1ad0969))) (q (q (w 0x17840c846ab860a 0xdb414680d68d67 0x1ad60458190851b 0x30a35bc1430225) (w 0x64235cc1b101e2 0xe6c1fa46bb889a 0x82a35fc1b30d7b 0x3ec06146c181e2)) (q (w 0x682361c1b5060a 0xbe428146c58352 0x6d421683f48a07 0x65c1bc46c7860a) (w 0x1b2e05480be8d93 0x272189c3130a2d 0x27606380c1034e 0xb7228bc3390629)))) (q (q (q (w 0x9bc17246cd8d66 0x18a60e9862884df 0xf421dbc145076d 0x6d41fa46cf82d6) (w 0x1b4e09282528da3 0x95a36ac0e503fd 0x23c2f846d78582 0x1b6604b81a2811f)) (q (w 0x1b6e085808d0345 0x7fa36ec05f018d 0x24c00346df83a2 0x5c42e946e1811a) (w 0xa44017823a8ba7 0x44a371c24f04ae 0x107c2ca46e5803e 0xe140a681188dcf))) (q (q (w 0xc9425f414d8702 0x3360df80cc897f 0x6fe15782b904c1 0x352257c4af0321) (w 0x76c2f740cd819a 0xcf410d45ef87ee 0x30606c80c08437 0x1ba619681d50c49)) (q (w 0x19f227dc4fb0161 0x2da1bac6d906ea 0x79c22a40418082 0x1bae13b82288db3) (w 0x1052376c0770c59 0x167a377c3f7069a 0x77c22a46f1864a 0x36c05b41a5834a)))))) (q (q (q (q (q (w 0x1bd61cd86c68de7 0xfd237bc30507e9 0x10942ca46f98606 0x1b060d886c0884b) (w 0x17ce32585f306dd 0x1bee0d880530191 0xf0200fc01f0451 0xbfc0474229867e)) (q (w 0x9be138826e811f 0x165236dc1ab0db5 0x6a434b46fd8676 0x96e12d83428d2f) (w 0xa0614c83530501 0x652128c07f04a1 0xc5c0e082db0bc2 0xdd21a1c40f0822))) (q (q (w 0x7a1bac301035e 0x1b9c1bb837904ea 0x284178401f8762 0x16122f0c22f05aa) (w 0xe0237fc0b10b2e 0xbdc1b34701845e 0x8bc17847038582 0xcbc2c082d88e0b)) (q (w 0x12422c0c58f0b7e 0xb6c16c84090022 0x1a82248c58f0b7e 0xa942b746a18126) (w 0xd4420a47078552 0xd4c2ee43fd87fa 0x6242c4470986a2 0xd84132835c8b13)))) (q (q (q (w 0x15d420f85728e17 0x8ce11983848aeb 0x466240846f0231 0x18c2237c2a307a1) (w 0x114a18cc3470632 0x73c35a4453886e 0x1c3610986088d6b 0x2ca387c3f70b25)) (q (w 0x118405947118112 0x1c561d585dc8e27 0x90237cc3990df1 0x1b941bb4717845e) (w 0x734242471986f2 0x161c2bd471b8386 0x12542c3c58b0b42 0x1c7e19284c48e3b))) (q (q (w 0x162c272822f0cd5 0x1c861df85dc8cd7 0x652391c3e70ccd 0xfa4380472581fa) (w 0x147426684e90af6 0x80a393c34d0dde 0x124c10145b38b66 0x180e30186668927)) (q (w 0x14741f484e90e01 0x8bc1dd86670c06 0x80c2fd81228e53 0x1c3c2e781fc8bf7) (w 0xd3c1e284148b9f 0x105621e84ee878b 0xffa21ec44b0709 0x6ec2c443ff83e2))))) (q (q (q (q (w 0x13be1fb86668377 0x120a36fc0eb0dbd 0x1602395c1f303e2 0xf8c1c14581859a) (w 0x1cbe1dd86670e5b 0x1cc601c80a30165 0x1cce006823f042d 0x9fc006823f0c31)) (q (w 0x161418682f10166 0xb3416d82dd04d2 0x854116860884ff 0x79c213820e861b) (w 0x240078122884f 0x3fc0e68194801f 0x5940b084808c13 0xcbc18f84b082c3))) (q (q (w 0xb74134821682cb 0x13dc2ae426985b6 0x8c418644b183ce 0x75c0ca430d8426) (w 0xed4089473581fe 0x3c407c853c8e6f 0x20c04585328e73 0x1cf627c83ce8e77)) (q (w 0x35a39fc5d30419 0x1b6054806d019a 0x1032012c0250299 0x8c17840cd83a2) (w 0x70c0e684828047 0x9a600982688387 0x12b2206c2a90a4d 0x20c29a40ed81da)))) (q (q (q (w 0xb041d183de8107 0xb7413481928747 0x9a613481948e83 0x4c23a1c0f90ab5) (w 0x42c0d2839d0ba6 0x1b2e02586ca834b 0x1b04107817903ed 0x7842e9868682f3)) (q (w 0xe5c09745d383d2 0x1b0610a870c825f 0x7f21e1c3c3082d 0x163417641498292) (w 0x4cc0fa458d845e 0x7d615883c88267 0x19a419981db0815 0x49e09380c88563))) (q (q (w 0xf421e4c3030b5d 0xc9c2e043d189ba 0x1376166840b8d32 0x17061fb81d50c89) (w 0x18ea322c3070db9 0x8b42524107820e 0x7040cf44a58502 0xeec337463b8812)) (q (w 0xec41cb83788cdf 0x5443088454872f 0xe7422ac12d0262 0x1a308c10b00be) (w 0x2a42d446dd814e 0x10a41fa470d8096 0xde23a3c3a10e8b 0xb5c1cd837d0dd6)))))))) (q (q (q (q (q (q (q (w 0x1d2608584b50126 0x17c183844507e9 0x1152222c749074a 0x18443a444558216) (w 0x1c4c2694445888a 0xde400e86ea8e27 0x1bae0d1801d86fa 0x1d2616b839b0216)) (q (w 0x168424881f30b05 0x135c05180a1038a 0x171c264862509b2 0xfdc19282cd01d6) (w 0x8741db4491869a 0x67c3a5c37d06f2 0x1d3608583a50d22 0x157a38ac3a90e29))) (q (q (w 0x14d43a6855b0922 0xfdc289863a8923 0x14f419282db0bc6 0x1dc3a6810b0a82) (w 0x3a42e3463b896a 0x16fc293834d09b2 0x15540d282db00ba 0xc9c03b82cd0abe)) (q (w 0x18ec3a684b50ab6 0x1d2422282cd0922 0x124621083c8834b 0xb840348067042d) (w 0x28c23385bf01a2 0x1a6426484e309b2 0x3ac1668527069a 0x1cc0cf81c1064e)))) (q (q (q (w 0x19e03b82d70136 0x12d4033847d0aa9 0x17424885350ab6 0x42c0d2845500ae) (w 0x11143a4823d074a 0x1ce248874c80cf 0x1af204dc15d054d 0x19c2a641a5860a)) (q (w 0x85e289840480cf 0x912033c1ad00cd 0x19c2a644458956 0x1156182874680cf) (w 0xdda23ec3070b5d 0x7da125c3e10496 0xed6208820b076a 0x522248c0f90ba6))) (q (q (w 0xa2c11d414983e6 0x96225ac25304ae 0x88c1bd45138d52 0x642086c39d021a) (w 0xd4c360437b8b3a 0x117c2f1827e873b 0x9fe243848f0b16 0x16762af868f00cd)) (q (w 0x13722e9c0a90db9 0x54408d463b8116 0x1772096c131025a 0xeb2197c32f063e) (w 0x194c2bd43ad882a 0xf3431144158546 0xc9416683f70dde 0x16fc2d084d906b6))))) (q (q (q (q (w 0xc9416682db097a 0x15ec1f18288879b 0xd34144c729045e 0xd341e643e38776) (w 0xc9c06f8620879b 0x1886166834d0c36 0x39c021816f0925 0x1af615e836e8ca7)) (q (w 0x197222ac1b708a9 0xb342e0465d8606 0x6dc23e47498112 0x1c7e38f855a88fb) (w 0x14d23a6c30907e9 0x149a3a7c55708fa 0xf242ab409b8136 0x8bc32747518ab6))) (q (q (w 0x177c2df87408c9f 0x64c0e681048e83 0x8c05947538322 0x8e05184590996) (w 0x90c14f803f0a25 0xb7426184ab0482 0x90605082cd0d82 0xa7e04480dd0dfd)) (q (w 0x1aa4176817b0911 0x28c050800d0e66 0x7840fb873e8913 0x5e6078817903d2) (w 0x177c2df826905a1 0x144e101849704d3 0x1c22399c3b3081d 0x1cfe0f981670662)))) (q (q (q (w 0x1d562ce84210ab5 0xaa40b783d101d9 0x1d5431d806681db 0x1d562ce84230aaa) (w 0x156c29a84550ab9 0x1d5e182836c88ab 0x19a144c3bb0511 0xc5c21247598116)) (q (w 0x2c23adc5bf05b6 0x134c230875d81ba 0x1d4a3afc2cd0e0a 0x11ac238814d07d6) (w 0x12ac121803f087e 0x12f4261844d09ca 0x28c36082dd098e 0x536117875f0142))) (q (q (w 0x1d64033811d059a 0x11ae22a835106a6 0xb74263844d0d69 0xcc406580ce8d6b) (w 0x119c35a818909aa 0x8b418682dd098e 0x423181cf05da 0x116406e80b7007e)) (q (w 0x132c2c280a10046 0xb7a000c2cd0eb6 0x4190823f00ca 0x3dc0c282c700e2) (w 0x2dc01b80430a4e 0x132c17681cf01ba 0x15742ad875b08b2 0x19c2358455059a)))))) (q (q (q (q (q (w 0xe5a000c7590b3a 0x132a011c4bb024a 0x1c941cb40378e82 0x73c16d84c7089a) (w 0xb341a28367062e 0x1942032c3030582 0x84412b86e30252 0xbb426585bf05ba)) (q (w 0xc0c011822b00ca 0x1d442ab83a10582 0x8e166855d0ab6 0x1d643aa80670002) (w 0x6033863b0b3a 0x14d40db81a50ab5 0xb341a98351029a 0x1d643aa8067023a))) (q (q (w 0xf8c00082cd0512 0x2c2032c2cd0002 0x28c11b85bb08ae 0x18fc2c4873e80e3) (w 0xb3413f84fb026e 0x462065c0dd039e 0xe1c0f881f302ce 0x125c27381ff0406)) (q (w 0x32c05082eb04d2 0xb340e780dd00e2 0x19c3a78759023a 0x43aa80650776) (w 0x32e369837c80e3 0xf9c08c81cd0d99 0x106c33381f103e6 0x12f427285a10e5e)))) (q (q (q (w 0xf9c01b40cf85ba 0x32c115860305da 0x28405180cf0422 0x155c18183a5053e) (w 0x1d3c038855b0ea2 0x1d54033811d059a 0xde03280010eb2 0x1c603287550e9d)) (q (w 0x115c3a085a10e45 0x33c24480b708b2 0x18c405080a30646 0x1c407586ff0632) (w 0xb340328037069a 0x43ac8067023a 0x155437a855a8003 0x1d3c033864f0a6a))) (q (q (w 0x7dc10540378eaa 0x1c60d9855480cb 0x19c31084910ab5 0xde2aa8755006e) (w 0xda033c3170825 0xc1c32d403780e2 0x1a1c0b9869e80e3 0xb6a065c1e903c2)) (q (w 0x1a7a067c19108ca 0x155a065c0cb03d6 0x6d427683f5060e 0x53629a864f0233) (w 0x13ac06783eb0701 0x132c267844d0b7e 0x32c06340cf89a6 0x1c1404f86c30cee))))) (q (q (q (q (w 0x1b1c34483bb019e 0xb5c2ad80fb060a 0x8f40da818d059a 0x22c0a68119045e) (w 0x31e2aa80370a6a 0x196a065c6970a65 0x1b14067c54f0baa 0x3643514119836a)) (q (w 0x1ac1da85250d06 0xc5c1d385390a7e 0xa1c208837309ee 0x14c429981a903ce) (w 0x4fe09f81f6829b 0x2f61b980bd0769 0x4640da80710a9e 0x4640f380ce8233))) (q (q (w 0x31c01b814d036a 0x15441f18552819f 0x6d40d0854c8233 0x5ce0f3854c829b) (w 0x82a0d0c0cb029a 0x79c39c8427027e 0x79c1b9830906b2 0x4fe11e85330352)) (q (w 0x13dc08c80fb0769 0x5cc0da82cd017a 0xb5c06781a1027e 0x11ba05ec555018e) (w 0x108c2aa40c789f2 0x3a402040bd817a 0x3a4256857f019f 0x4fe38985848233)))) (q (q (q (w 0x48c31b818902c1 0x9820b0c47b089a 0x6861b5869b0672 0xdf20d2c7430ce6) (w 0x10e42ae816101fa 0x85405180a10eb6 0x4fc26984cb0422 0x22416682ed0b1a)) (q (w 0x4fe2ab8047045e 0x112a0f0c7130e09 0x3fc1c3841d0376 0x58427585210776) (w 0x133c2fe8689089a 0x10e4176813f09a6 0x28c11784a9042a 0x155c02381e10142))) (q (q (w 0x1b0209fc2cd0112 0x12a409f835306a2 0x11c0f080a30142 0x2f209fc557045e) (w 0x7a437241618c42 0xec427b837706f2 0x46403585268377 0x1b1403b84f70aba)) (q (w 0x108c2a681a903ce 0x150c0b080bd069a 0x1d0c34d4119806e 0x5842cd81a482c3) (w 0xb3409f41618ce6 0xc0c0b0413f8112 0x108c2ad813f0e86 0xdc2a180bd0232))))))) (q (q (q (q (q (q (w 0xdcc1b283b4806f 0x156c0d481e7050e 0xdc08c84230a9a 0x2f639a84b2806f) (w 0x145a08cc1a90a99 0x155209fc3550626 0x3e40324037806e 0x156c181855680cb)) (q (w 0x14c4183854682c3 0xe340dd853e834b 0x6a40d981b50a8a 0x1b9211fc4230712) (w 0xddc1bc81e903ce 0x108c29f83b109ee 0xc1c00f856e83cf 0x4741c6838f03ce))) (q (q (w 0x79e1c4842307ea 0xc1c1c5801f0a95 0x6961c48531034a 0x108c1d881830495) (w 0x8340c085248497 0x32a0c0c0d901c6 0x16fc318861b00ee 0x7dc0c0835d09b2)) (q (w 0xb341a68107064e 0x79c0d281790846 0xe2416b823f07ea 0x15da065c423006e) (w 0xe2c00f853f060a 0x8fc1fa8539047a 0xdc1c482d70196 0x6ec2ae40cb8846)))) (q (q (q (w 0x6cc0d48423020f 0x6cc2a18389071a 0xe240c6810682f3 0x1532083c11d0846) (w 0x108c1c681070962 0xfd4125801e820f 0x18840b041818846 0x150c0c0855d0716)) (q (w 0x108c0bc83f505ae 0xdc06581070712 0x150c36c854c8197 0xdc0bc81070196) (w 0x13405f40378aaa 0xddc39b837c8197 0x88c088837c820f 0x13942d0872e82f3))) (q (q (w 0x69619386308303 0xa320ddc50d0329 0x5441ee41e786ae 0x5041bc415182ae) (w 0x107c1d884f70e32 0x62421e41578726 0x28c1ce423f8316 0xc3416682f105da)) (q (w 0x177c2c581910316 0xc8405b845908ae 0xd5c1b3424b81ba 0x9d4224834284ff) (w 0x144a143c7330766 0xb3409b80a30142 0xa3631d8036826f 0x1be214fc1cf006d))))) (q (q (q (q (w 0x37409b42c78372 0xdc2ae816b053e 0x4fe09f826085bb 0x7bc04f855b03ce) (w 0x132c06c81fd0b0a 0xb341348513092e 0x8dc2684269806e 0x30216fc38d022e)) (q (w 0x80c00b801b013e 0x125c1be81070b0a 0x121c2ef82110b16 0x9a40c581910d9a) (w 0xa1c2ae816b05be 0xdc0fd81b9059a 0xa341cc829f07ea 0x156c07981a08183))) (q (q (w 0xa1c0dc80c1068a 0x7ec166839907ea 0x14e42ab828d006e 0x3060ab828d05ba) (w 0xa1c079869b027d 0x15241cc8303058e 0xb3414680c10a8e 0x306045803703f6)) (q (w 0x1b3c1e782670541 0x4fe146855a820f 0x2d2060c0c10842 0x3042a640b58072) (w 0x686075862e8183 0x113427c8609020d 0x41e0b584c70986 0x84602380dd0925)))) (q (q (q (w 0x16fc168824b0b3d 0x11c06e80b708b2 0x902125c53f039e 0x1b02120c3510146) (w 0x1d7c25480a30142 0x8bc01b82cd008e 0xa241a983510a6a 0xb3401b824b0722)) (q (w 0xeec1fe81068497 0x100425e85a10502 0x1aba083c0370722 0x167c18b8289068a) (w 0xc142ae8391020e 0x22c166813f0496 0x18ec2bb41078a86 0x4fe0838421006e))) (q (q (w 0x156c166839107c5 0x4fe083813f0842 0x41c210863b0a91 0x91a083c13f006e) (w 0x26004800f08f2 0x55c06081070a99 0x3061de8720801f 0x1972083c1b70c89)) (q (w 0x6ac308413f8852 0x1b6002806c8357 0x1ca200fc393003d 0xe2c14442478716) (w 0x9a614c84a48497 0xbe4172837107e9 0xa06210833f081e 0x1b2039c1ad00e5)))))) (q (q (q (q (q (w 0x8ac127406d84be 0xa1e16686308457 0x13da144c4dd006d 0x149a14cc3b10d92) (w 0x13fc07b84610082 0xe9c13083cf0d36 0x104c20883390682 0x126c1d3873c853f)) (q (w 0x7040cb820306f2 0xe340b583bb053e 0xe6437c82990aba 0x65e210803701ba) (w 0x65c29a85f700e1 0xa242ad81610842 0xfd20cbc18d0aae 0xa660d78289860e))) (q (q (w 0x3a14fc2d7003d 0xe7c14c4197832e 0x65c2a142a1883e 0xb1e11e829e832f) (w 0x8bc125824103c1 0xb1c2ae839104d2 0x156a0f0c047059a 0x90601b82cd0816)) (q (w 0x984046806d000d 0x174c19c83410186 0xd14079866d06d6 0xc14163855d0496) (w 0x17dc12084210a6a 0x150c0f0818d059a 0x2036c00f032e 0x17a412b41978712)))) (q (q (q (w 0x17416180f704aa 0x73c09b816f0a4e 0x584210802301ba 0x15342ab828d0ab6) (w 0xdc0cb81b70a6a 0xd6421087508047 0x156c146854c80bb 0x8e036802300ba)) (q (w 0x3ac1a682cd0349 0x6b402e855b006e 0x155c0d5853480bb 0x8e036802300ba) (w 0x2da02ec1b70a69 0x157209bc0e70086 0xb5c000838b003e 0x1bda000c23d006e))) (q (q (w 0x40114197836e 0x13b4363400180da 0x40c0c940238aaa 0x64e041800080db) (w 0x27c06c83270991 0x149c02d80c50192 0x15741c683bb01da 0x1dc1a682cd0a86)) (q (w 0xdc15081af060e 0x3161cc825280b7 0x4007805b0ab5 0x171434c405b8326) (w 0xe440b5846f09fa 0xdc2ab855d0776 0x151c125854a806f 0xb341a6829f006e))))) (q (q (q (q (w 0x30a01bc05b0ab6 0xc14079805b8ba6 0x1dc0c981af0cae 0x3e00780370002) (w 0x164a01bc08b0a9d 0x22c00040ed8e5a 0x1dc35841938a9a 0x600781930002)) (q (w 0xb5405085990161 0x64e1e88360801f 0x10920a9c1530271 0x111422e41a5867e) (w 0x59e0b3872a8357 0x80a0a0c1410271 0x6420b3c1ff02ce 0x4ec10141e18312))) (q (q (w 0x113a0e6c1cd032a 0x2d2118c03b0462 0x28c11840b58146 0x9061dd855c8463) (w 0x80c0ff81f109e5 0xd4416982ee84ab 0xd84270802684d3 0x4400440278e16)) (q (w 0x6c436540098722 0x48c23981948363 0x6bc1ba83f4851b 0xa7e19d82e4835f) (w 0x115c2ef858b06f5 0xbb2150c0b108b2 0x73c2aa42c787d2 0x6ae0d580b685a3)))) (q (q (q (w 0xdda0ddc1bb016d 0xb761d886e705c6 0x16ba16fc6390489 0xc040d742e385fa) (w 0xbae19f8594835f 0xabe17b82af06cd 0xbc617b82b906cd 0x9fa17bc3010da1)) (q (w 0xcfc209427f856a 0xe3c1c6856e856b 0xc361f687048613 0xc4e14e832b06c5) (w 0x57e0f9815f0401 0x92a0bbc1770271 0xb92100c24707ca 0x1aa2123c21f05fe))) (q (q (w 0xf4324424b807a 0xc8621a84a28633 0x5ea191c0d90419 0x5ee1b0835d063a) (w 0xff218ec29d04b1 0x1ec221432b8776 0x5442f6407b810a 0xcc6117860a82a3)) (q (w 0xcee12b802f049d 0x11c421b82510c8d 0x191c21f434188da 0xd0e241825184a2) (w 0x28c01c8237089d 0x30c02886dc8073 0x14602484b70192 0x18921b2c60105b5))))))))) (q (q (q (q (q (q (q (q (w 0x37c1b8c32d03b6 0x9f413d82c686e7 0x5d60ef817484fb 0xb1e34a862b0d0e) (w 0xdd604586b30cd1 0x97412f86fd0591 0x42ac83390782 0xce41b580f706ce)) (q (w 0x150c0d985bc84bb 0xb261c5871684bf 0x3ac0b181d30bf5 0xdee08882268673) (w 0xb3a1c0c31b04b1 0xb8416d8021001a 0x1562006c0b1016e 0xd3410040218002))) (q (q (w 0xe2620c8494859f 0x1c121c8c16b0b9d 0x115c2ef858b0b4e 0xe5e040875d08b2) (w 0xdda1cec3a10bc9 0xece1c9837d0d6e 0x6d4215839f0511 0x10b40d983c88513)) (q (w 0xef6138836a876b 0x80a1e4c33706d5 0x1021e8c16f01ce 0x21c21f404181ce) (w 0x11c388407d80fa 0xf8e1cc860c810f 0xb22205c2fd05c9 0xb2616682d9094e)))) (q (q (q (w 0xba2139c2730c19 0x76c1ba440f812a 0xcd619a85dc86eb 0x10461a582970a15) (w 0x652209c33d0d79 0x86220cc08103b6 0x384101421984c6 0x10a433f441b83aa)) (q (w 0x886110840e883b 0x43412b82b90c1d 0xfb4158410d8446 0xa042af422387ce) (w 0xae61a685068563 0xade15f82b704c1 0x86e10d821f07c5 0x26209cc1590271))) (q (q (w 0x51409c40038006 0x2660de83e107be 0xa1a09cc39305ed 0x16441ad4145864a) (w 0x10ac33f4159864a 0xfc01d8438850f 0xafe2be85dc8077 0x1862154c2a906bd)) (q (w 0x25400c40118022 0xe00280028033 0x1612282190485 0x11fa04ac3f706e1) (w 0x10241a9872b04da 0xff432f8417080e 0x121c22685a10a2a 0x9e413e421987ee))))) (q (q (q (q (w 0x6f409e81528487 0x54e07286e8827b 0x1a113c227000d 0x842088c2270222) (w 0x429d421182d6 0x9160b4841a844f 0x6c2136c0810de5 0xcf417841b181e2)) (q (w 0x9f621082b484f3 0xcc215ac1b30739 0x4f404c42f1871e 0x4f621782c68133) (w 0x104210dc2fd0435 0x15c08642c7845a 0xb6400882da80af 0x43611183748023))) (q (q (w 0x1022008c5810021 0xbba111c3f90616 0x16dc28e80ad099a 0xb661a683bb0cce) (w 0x1692177c0930df5 0x53c1c3430b83b6 0xd541e4414f8296 0x1c142cb80868663)) (q (w 0x18f41784087859a 0xc84002435f859a 0xc861c68680800b 0x13021b8c3370781) (w 0x92c05b4387808e 0x4541c1424b8162 0x8b425c4383877e 0xf6c1dc83fe873b)))) (q (q (q (w 0x146424a83a70b42 0x7c40e283f703fe 0x5de0bf81768793 0x137a080c1010671) (w 0x5fe07281d5065a 0x8b614b822d0c0d 0xce61a382d30b69 0x10121b0c29706c1)) (q (w 0xd6e194835b04ce 0x46a1efc3fb0bb9 0x5d4106411b805a 0x16c20bac42b0416) (w 0x105c14185dd0786 0x19bc33342838b06 0x3c40ba80368787 0x172c04c82db036a))) (q (q (w 0x10240ac850f052a 0xfdc078862b0382 0xb340da83f1069a 0xc94183856f0856) (w 0x7e42d580010abe 0x6d4143856e806f 0x1343524037806e 0xdc144855c83f3)) (q (w 0xa1e0fc86dc806f 0x10ac34a81f702e9 0xa262a6855d0352 0x5021f1c32505b5) (w 0x9342f682b502aa 0x83410781bd0132 0x10ac0d981830b5e 0xe9c0864099873e)))))) (q (q (q (q (q (w 0x149c0c382c507c2 0x131c2308543019e 0x10ac04482cd0de2 0x157a086c099073e) (w 0x156408681418042 0x17fc00d83b2821b 0xbf41cf821f0be2 0x2640c6810d02ab)) (q (w 0x9b204cc2890aba 0x155a086c30b0a1a 0x26601b85350132 0x8aa0c3c69b04c1) (w 0x162c13082ed04ea 0xb3416d84bd0d36 0x156439d836f062e 0x61c1b7818d067a))) (q (q (w 0x4fc1b78345061e 0x10ac2ad81610582 0x157404c8037073e 0x55a04cc5570512) (w 0x3d42934157831a 0x1bc42638461019e 0x150c3a185590112 0x55c0c681550abe)) (q (w 0xae20aac0990aae 0x3640ed8743065a 0x5161a6814482af 0x5861f081f507b9) (w 0xf840b0824d02a1 0x55c2af83b10306 0x6cc2d7839f0132 0x14d4215855702aa)))) (q (q (q (w 0x7043624151806e 0xc940a282b900ee 0x15642af80d90e86 0x840d4842b0ba2) (w 0x15340d4842b0ba2 0x15740a880990aae 0x51617e80208133 0x5460af81c304a9)) (q (w 0x12120aac34d06e5 0x38c04a415783a6 0xc5c1d385f282c3 0x125c28a861d0cf2) (w 0xfdc16085df089a 0x10c0be418783a2 0x6a636e80c282fb 0x6f618283bd0ead))) (q (q (w 0x3bc02486a10351 0x6a6383852e81df 0x1a0e1c50106b9 0x1d6356831500ea) (w 0x15320fac0990ac1 0xf042ac41ad835a 0x163c20483170666 0xb441fb86670a36)) (q (w 0xed4039854d0aba 0x83e2af8557068a 0x302039c0730a99 0x3061e783d304ca) (w 0x8a600082290ab1 0x189a107c20f0aae 0x8742cd422b87ee 0xc0c1d0804f0dae))))) (q (q (q (q (w 0x9dc2cd404f841e 0x12ec12781290c96 0x1a44160804f0d3a 0xc0c10783a10852) (w 0x12ec094815a809f 0x1a44027828f0526 0x155c10784290606 0x155c200821a809f)) (q (w 0x9820adc3cb0253 0xcfc12e8279055e 0x56c107c55f0842 0x56e2ab8303009e) (w 0x65e2108197044d 0x15c07985d3020d 0x6dc1e58303074a 0x56c0cb85350aae))) (q (q (w 0x4b202bc557074a 0x41c38682870036 0x6dc02f80f30caa 0x17e2ab8303074a) (w 0x17c29f805d0e8d 0x15e2ab830300ae 0x3dc1b483170989 0x1ba02ec3030586)) (q (w 0x9ec14281050016 0x654111825908d2 0x114424284810cbe 0x7cc2d085df0b1e) (w 0x126c1d583a903e2 0x8ac2e78495092e 0x149c073816f07a2 0x22408e83bb00ba)))) (q (q (q (w 0x155c027855d03a2 0x3f4316400b80ae 0x61c1b38195062e 0x74400584290582) (w 0xe94027855f07ee 0x15c04485570606 0xed42aa400b8042 0x155c03985570016)) (q (w 0x176094800b8ab2 0xe8c38483b90bad 0x344293815d00d2 0x20407b81ed0276) (w 0x127c23385a10832 0x7cc18585150a12 0x14141e481870812 0x36416083f703aa))) (q (q (w 0x173418b85550a9a 0x174214813f0e06 0x2c1818057076a 0x83c0278557074a) (w 0x155c181804f0016 0xb3416c83cc8017 0x157a027c3f7064a 0x153202bc0010cc2)) (q (w 0x16fc008405d835e 0xc6c19c4011859a 0x1a61a5836080bf 0xfb40c48147057d) (w 0x73418d86df0406 0x111c2c5849d0322 0x116422b845f0bbe 0x10ea037c0eb03a2))))))) (q (q (q (q (q (q (w 0xca4223407383a2 0x17ba037c45900de 0x3f627780d18b46 0x732082c1a70a99) (w 0x1532083c0dd0102 0x68c2a64129833e 0x4ee0ef854c825b 0x153209fc1e50a99)) (q (w 0x6742a64097812e 0x236046854c82b7 0x1532048c0910a99 0x6642a640938126) (w 0x5be0cd854c82bb 0x1532084c1090a99 0x42c2a6418783c6 0x65e0c681b88217))) (q (q (w 0x1532089c18d0225 0x1a542a641998b5a 0x67633e854c8337 0x15320cfc5e70a99) (w 0x1542a6406b80d6 0x68e370854c80ab 0x15320d3c6db0a99 0xa642a641af8dd6)) (q (w 0x5e60bc854c8373 0x15320efc37b0a99 0x17e42a6413d827a 0x446088854c83c7) (w 0x1532001c18d0005 0x5d42a6418d85de 0x3be077854c82eb 0x9b2087c10f0a99)))) (q (q (q (w 0x21403640438086 0x95c017811080db 0x602017c1e3049e 0x7140ab4111869a) (w 0x6060ea840882af 0x54a007c079001d 0x2642b3407987ca 0xa1c0d180c283ab)) (q (w 0x414078805503f2 0x6000855e8347 0x7962ef85bf06c9 0xba400d81430225) (w 0x4b200dc37d06ee 0x5b40c941138bea 0x5c1cc80628287 0xfd4064802b0226))) (q (q (w 0x4e62158138802f 0x157a09ec0f90279 0xe0c257419383b6 0x64407f810307d6) (w 0x8e4130420f832a 0x87c1b8833d037e 0x23c003804d048e 0x35210ec2ff0442)) (q (w 0xc3c18880490176 0xcc01882cb04c2 0x1c10e85f10516 0x9c417f8221011e) (w 0x1c02680c5048e 0x87c17f8221011e 0xc41cc82568063 0x87c0478007009a))))) (q (q (q (q (w 0x1a018c2ff0442 0x1a019c257009a 0x31617f8221011e 0x11f40db83d9025d) (w 0x884019819d0036 0x1341298035011e 0x87c018839505fe 0x4941714031818a)) (q (w 0xe542e185ff07aa 0x17c400a8061043e 0x87c129824f058a 0x6a00ac3950062) (w 0xe5410f823d0016 0xec420f83da8017 0x924148800b04b6 0x87c00a84b50476))) (q (q (w 0xc2f8400b872a 0x87c17280310016 0x5bc1ea85d08017 0x17c419d85ff06ee) (w 0x2c0f18179000e 0x2e17e8395043e 0x1ea00ac1150179 0x76200dc24b016a)) (q (w 0xfdc22682190a2a 0xd61a282008067 0x2026c3330301 0x98c00640618d1e) (w 0x44000400d85c2 0xc6421f81508023 0x13942d080ec811f 0x112c11940b58776)))) (q (q (q (w 0x6240c58103041e 0xe3c0c8819507d6 0x3162e48558817b 0x216042803d0375) (w 0x117206ac10b0a85 0x190405b837f018e 0x5ac1c680470342 0x4c42a140c781d6)) (q (w 0x42e29581a881db 0x1a065c0a90195 0x156065830700aa 0xc14216806b002d) (w 0x44a00bc0fb020a 0x4143638305024e 0xaa200bc01701f6 0xcb41fb834d0b22))) (q (q (w 0x70402e80cb8a5a 0x15c2089c1730abe 0x156a089c11300ba 0x10340ac4115802e) (w 0x44c08a83f7069a 0x5c0b9855f0382 0x44e082806b029a 0x4560fb81750ab9)) (q (w 0x44c0a6813f020a 0x64031411381e2 0x68c077802b0192 0x53410481050602) (w 0x32c2b940198226 0x29c02a810b02b2 0x15aa015c0ef0186 0x155a02ac67b0e4e)))))) (q (q (q (q (q (w 0x15408a81590546 0x70401583070612 0xd341fb8209027e 0x157c2a181130856) (w 0x53400c810502e6 0x1ae40c686dc8033 0x6c40a681130412 0x1c08481308057)) (q (w 0x1a02ac0a70172 0x15405f8053034e 0x640d8802b07e6 0x44c1048207020a) (w 0x5e00b855b029a 0x35c069813b0ce1 0xa408781f700ca 0x3ec04b80a9013a))) (q (q (w 0x5c049808d000e 0x661828105085a 0x41418380f103f1 0x5c049808d000e) (w 0x5c04b801f0053 0x5d40f783ae8057 0x3140cf80f101c6 0x176c215802b0abe)) (q (w 0x176408282cf069a 0x25c00c85710052 0x53c141402b802e 0xea438484e50b42) (w 0x7740e584bd06a2 0x8bc100838b0c46 0x15b4199866500ae 0x416683f7079a)))) (q (q (q (w 0xa400c801700ee 0xcb424540298056 0x5d40cd81f680a7 0x414326857701e2) (w 0x64015801700ee 0x1560148037045e 0x15421580530aed 0x1dc0148037045e)) (q (w 0xac0008019002e 0x660258542802f 0xa6000868f002d 0xae2ae82cf0ab5) (w 0xac41c980378aae 0x157c21182f7036a 0x12e01485590062 0x1bba014c0290ab1))) (q (q (w 0xeec00b805381a2 0x10b42ad40558096 0xa418080550d7e 0x9842e981e680ab) (w 0x1aac0de868d066e 0xd1439c855b085a 0x2ac38784ef03de 0xa4180804b036a)) (q (w 0xc5c0c9840880af 0x5c02584010d56 0x12c1fb83450ab6 0x64c03b80bc80c7) (w 0xfa417a809f0d86 0x156c011822f0e02 0xeec20081fb00c6 0x1334291844d071a))))) (q (q (q (q (w 0x1542a1851d09d2 0x15c28d858f03b2 0x8e00b804b07ee 0x8a018c0310aad) (w 0x12c00b83bb00a6 0xa609c80288047 0x1572025c68d00b5 0x150a011c0230052)) (q (w 0x58c24240298736 0x1c6c0ff820303e2 0x37c30a405382be 0x37429e4055865a) (w 0x198c000405781ca 0x18e32c800080b7 0x86a032c6850001 0xd2c11640778016))) (q (q (w 0x24e1fb8148811b 0xfd404ec1b70a85 0x29e1d08542813f 0x150a054c1710a85) (w 0xe942a140b98306 0x2fe0d98542817b 0x150a065c1850a85 0x6b42a1405980b2)) (q (w 0x34e095854281a3 0x1ba06bc11d032d 0xc143a2406f83a2 0x92071c09d014e) (w 0xc9406640258682 0x45c0098004819b 0x11d42f081210246 0xbc4023822f099a)))) (q (q (q (w 0x9405840058c0a 0x162c272845b0bc2 0x4e11784950932 0xba012c2f30aad) (w 0x2c610f839904e6 0xca077c029013d 0x7240f040338776 0x8dc219873081e3)) (q (w 0x40c14640fb8146 0xffc225403d807a 0x7f424a85a1016a 0xeec1c6816b0e56) (w 0x48c057808e816b 0x177c23b845f092e 0x3fc304848d091e 0xe3401e843f016a))) (q (q (w 0x1b426a403d82d6 0x1b62bd83ed05a6 0x23e198835704c1 0x2be18f84030181) (w 0x16fc2c7863307c5 0x5c29a40b5864a 0x9ac1d640178aaa 0xc9406684bf07f6)) (q (w 0x1b2060c1d10b1e 0x732036c047073a 0x7fa066c49f089a 0x3a40be41058712) (w 0x2fc1fa40e9854a 0x1b9a084c42b014e 0x16e41e2410b862e 0xd3c2d84113852e)))))))) (q (q (q (q (q (q (q (w 0x171c1b184f104c6 0x163c27182e1080a 0xfdc22c84610b7e 0x34c08d80ec822b) (w 0x8d41a986028237 0x96403d82a0823b 0x1b2090c231058e 0x162c25584e306b6)) (q (w 0x117423085df0b1e 0x1b61c7845908ae 0x40c07f84e5047d 0x4340dd845707d6) (w 0xe3c02380db0086 0xe12021c1db0102 0xfac273844d002a 0x16c1ba81e5098e))) (q (q (w 0xb3404481db0666 0x169c2bd40158002 0x116422b85df0b16 0x334395858680b7) (w 0xec01384e309ae 0xd3402d80b704a2 0x284051808101d6 0x1bc3244027872e)) (q (w 0x484354807b007e 0x44c118832904b2 0x3ac1fb834d0572 0x169c176403b83a2) (w 0x116422b85df0b16 0x24c0838334807f 0x7441a883530c3a 0x127422b85a10b1e)))) (q (q (q (w 0x177c04080f108be 0xc340c8405b88b2 0x116422b85df0b16 0x2a4345406f8166) (w 0x181a03dc20b041a 0x19aa049c22f071e 0x1c7436a40a9871e 0xa9404940b3869a)) (q (w 0x13cc0c74045808a 0x29422984410206 0x29608b83ed05aa 0xc4c270806904b1) (w 0x39424a84d700a6 0xcb403c85b480a7 0x58c060406981ca 0x187c2d984d9028e))) (q (q (w 0x40e883250c86 0x12425b80c880f3 0x30616785568093 0x7da064c2cf0ab9) (w 0x2fc03d81eb03d2 0x274180804880f7 0x40c042404980b2 0x2dc08f819480b3)) (q (w 0x135c230844d0222 0x164354817b09c6 0x1661c680810542 0x135c099814b0221) (w 0x75c033835d0386 0xe3402c81c1038e 0xeec2aa842304be 0x138c1f386ba80b3))))) (q (q (q (q (w 0x102a033c35d0b6e 0x73c0338317043e 0x15640a283bb00b2 0x411e80810abe) (w 0x19e018853480b3 0x164000823d0ab2 0x1662ae8037069a 0x15a2024c0490a51)) (q (w 0x1552042c5410046 0x3c629a80db8046 0x16602c80df01ca 0x3fe19681db0571) (w 0x3f60ea834d01f9 0x8e29d80230ac5 0x3f207fc0ff00b1 0xdc11e80ff01ca))) (q (q (w 0xfd202cc55b00b2 0x2fc2aa40fd8052 0x157c00085590502 0xd41b540ff80b2) (w 0x35c2ab827d040a 0xcfc2bc80ab01fe 0x42ac82f90502 0x157402c83590abe)) (q (w 0x10b405f80fc806b 0x1942ac40bf85f2 0x76c2aa80bf01fb 0xdbc19e808e817f) (w 0xcc415b836d01ff 0x149c00a855905f2 0x1bc02187430146 0x1554023822f085a)))) (q (q (q (w 0x2041ac83090aae 0x16401a80bf03b6 0xd4c38a403581e2 0xdbc137808e8087) (w 0xbe419f806f86d6 0x194c293802101ee 0x155c2108081039e 0x2fe02c80350abe)) (q (w 0xfac128801302cd 0x80401e830b00b6 0x37404081cf0066 0xe5c05180a10716) (w 0x157401a80bf0aae 0xa0404e85348027 0x89c18280ee8067 0x1ba019c4210066))) (q (q (w 0xa0428180d70176 0x10840fd82f9067e 0xce2af80330042 0x16a40618019096d) (w 0x274079868d0ba6 0x156200cc2f90a6a 0x6401ec3f700c6 0x168438483c28033)) (q (w 0x12541d583a909ca 0xfdc0b5829b0c4e 0x16e1c881f303e2 0xcc415b80ff0ead) (w 0x142031c0f305f2 0x384293806307de 0x73c29a80f300b6 0xc2401e822f05f2)))))) (q (q (q (q (q (w 0xd402c80330032 0x4e2ae85570026 0x4c02c82290abd 0xce20080768033) (w 0x3c401981db01f9 0xce00c80590026 0x1004009807700b1 0xccc03940138032)) (q (w 0x6400985590116 0xacc13040138066 0xca414e84da8033 0x17c00d831c8067) (w 0x126200dc0470126 0x10c1904035800a 0x168427c84ef0656 0x44a01ec5090a22))) (q (q (w 0x35c20e4043869e 0x3d403d40518026 0x164074852680b3 0x157c2ad8555069a) (w 0x10ac2b440598102 0x4c02c805b883e 0x1584005856280b3 0x4c1e580590132)) (q (w 0x157c175855880b3 0x166009805b00b2 0x156a031c1ef0645 0x16602c83f702aa) (w 0x4c08482f90ab1 0x16603080590aaa 0x155a037c55b004e 0x4c03780738016)))) (q (q (q (w 0xbac009406f8ab2 0x149c01f813680f7 0xdbc1b380f7068a 0x3341a1403f8102) (w 0x14540f981f108b2 0x74430e8505088e 0xd5403a408b8102 0xfc00182bd04c2)) (q (w 0x22c18b82e704fe 0x8bc1cb80a10146 0x1dc2ab40038156 0x16403d855f0006) (w 0x156406e801305f2 0x201fc05900de 0x2037c0590e3e 0xfe01f80590e92))) (q (q (w 0x1cc117805f0075 0x157c03785590ab6 0x4c01f841f0852 0xee02c80dd00b2) (w 0xec009810b070d 0xfe1a6855f0102 0x8bc021806d0035 0xd3401d803f07ee)) (q (w 0x2642aa401b81be 0x6e00983cb0036 0x4c2ad81a50041 0xbe43a1836c807f) (w 0xb7c2ac8345052a 0xe3c0238087089e 0x98202cc55b045e 0x104c198808f0cea))))) (q (q (q (q (w 0x90c0b2406d85f2 0x16fc2c584e50b3e 0x85422c84570872 0x2241af80b70356) (w 0x28c3a1806d0ab2 0xe3c02380590142 0x10ac01d855b045e 0x36403640598026)) (q (w 0x22407d801480df 0x1640378559059a 0x8bc2aa855b0856 0x4c01f855f071e) (w 0x159200ac01b0076 0x2642b080d70d22 0x4c1e5801b002a 0x156200ac03b0156))) (q (q (w 0x156c000855f0502 0x10a417c80028037 0x9c00d80130ab6 0xec00a81fb01ae) (w 0x1d242ac40038156 0x35c013801b0006 0x54055803b03f6 0x1562001c01501ba)) (q (w 0xd3403c85570016 0xc00983cb01d6 0x155a00dc03b002a 0xc00d855b0d22) (w 0x4c00a81fb01ae 0xfd2001c03b0156 0x18c309401585ba 0x2e400a8085012a)))) (q (q (q (w 0x29c1fa83010a6e 0xc1a685450026 0x58406c80488037 0x10ac02d8537012a) (w 0x6c001834d0026 0x27a00dc0030046 0x4c05385350602 0x107c2af40238006)) (q (w 0xd3403440278026 0x9c01fc22f0077 0x6e2ac801b0046 0x8e06d80030a69) (w 0x2a401280a50c2d 0x2cc02981f10b16 0x7ec11e82d101ca 0x6c001834d045e))) (q (q (w 0x156400180670046 0x4c07185348037 0x14da011c0030ab6 0xc03680f301f2) (w 0x1b2001c0130852 0xc0fd805101e6 0x8c17c80130852 0x1842ac801b0ab6)) (q (w 0x4e15d80188007 0x17200cc3290701 0xc200dc003083e 0x66200dc01b0192) (w 0x6c2ad82fb067e 0x5200dc55f0006 0xc01480d1083e 0xe4c2fb80148047))))))) (q (q (q (q (q (q (w 0x19a012c003083e 0x57413e4027859e 0xc600185030502 0x6c01280270a7d) (w 0x962af80310ab6 0xc01480d50bfd 0xc40118037004f 0x61c27b40238abe)) (q (w 0x5dc1f040378006 0x1140498527052a 0xdc2ad834d008e 0x4642aa80570aae) (w 0x2c20f8393002a 0x5600180310762 0x4c06f81430a4d 0xbc1c6829f052a))) (q (q (w 0x9042ae82fd043e 0x13b41a680030aae 0x5401580310ab6 0xc4012801b0046) (w 0xc09e40138abe 0x96403f8442802b 0xc048812c8037 0x77c01680068047)) (q (w 0x7b2003c0ed01a6 0x2e4003402582d6 0xc06a8023014e 0x5a401a8244800f) (w 0x6c1c34023871e 0x17c0198039001e 0x37c196834d0086 0xfdc117838f008e)))) (q (q (q (w 0xedc1eb811a801f 0xdf41bc8225026a 0x344014812907ea 0xc009840101aa) (w 0x155c01f855a8037 0x4c013801b05f2 0xdc40df401b83f6 0xc10f8399005e)) (q (w 0x107401d855a804f 0x19c11785f70026 0xae00185350602 0x19c00982a302fd) (w 0x6c015855d02d6 0x156c079804a8057 0x17dc04b83010056 0x1caa015c0030a6a))) (q (q (w 0x1aa40ab81050202 0x113c1e3847f04b2 0x1c9c021805f0066 0x8bc02380eb069a) (w 0x149a016c3f7071e 0x10a403680f70046 0x155c16b802d0ab6 0xac00d80130016)) (q (w 0xbc14a817e8047 0x4c2ab84ed043e 0x6c011855d02d6 0x1aa400c402f8006) (w 0x23426d800905be 0x11c11780c70546 0x26075838d02d6 0x242ab82fd005d))))) (q (q (q (q (w 0x1574015801b0026 0x126401240098046 0xbe40138557000a 0x5ac1c680090ab6) (w 0x6c01580230aba 0x2c2002c01305ae 0xc009840105fa 0x1c00781f48013)) (q (w 0x46400983cb0016 0xc00280170aaa 0x157400480c0800f 0x26c3434007800e) (w 0x15742ab810f00d6 0xbe420e8027085a 0x155408c80070ab6 0x160018005002e))) (q (q (w 0x1e00186ed02b5 0xab42f18267042d 0x2d2004c0cf001a 0xc9c22c811503ba) (w 0x15d40dc400b81be 0xe6400080030a76 0x7c2b9400d800a 0x4006855f000a)) (q (w 0xfdc1a68152801b 0x36001800d002e 0x502007c029035d 0x740ad4013800a) (w 0xae40e080068033 0xe4c06a80d107ee 0x142ac8401018a 0xd24004401b8006)))) (q (q (q (w 0x54c0058055069e 0x2ac1fb80830d26 0x3ac00d8401018a 0x4c2aa80050ab2) (w 0x26006823d0132 0xc08c842b0e99 0x46c06585268017 0x70430a8135054a)) (q (w 0x35406883f7000e 0x156420080c50aae 0x141ac83930016 0x1554075802d0006) (w 0x4c004800b0aae 0x2ac1ac80050726 0x3440074007801a 0x1c2ae400981aa))) (q (q (w 0xc0028018800f 0x3621880708017 0x2600180050011 0x35406880290015) (w 0x84006400b8006 0x1c1e58359000a 0x5c0fd85350bee 0xeac1ef400d8006)) (q (w 0x1a9c31a858f077e 0x241b1816b09b2 0x10541a3834b0716 0xb241098017059a) (w 0xa8c0008021018a 0x155c0028559000e 0x5c0728003001a 0x13c00040098006)))))) (q (q (q (q (w 0x1c00480050ab2 0x260018128800f 0x6ba006c0030231 0xc2fa400f8006) (w 0x5e001806a8027 0x35200cc00301a1 0x4c20e40038006 0x3400a4013860a)) (q (w 0x263a58008802b 0xc0028029001e 0x20c2e0400f813a 0x542aa401b859a) (w 0x842af80130036 0x156c2ae80050ab2 0x640044013800e 0x842001c0bd0006))) (q (q (w 0x192004c0830d26 0xc00585350382 0x8400983cb001e 0xf2001c0050ab2) (w 0x1341c881f303e2 0x3c40b583f70d26 0x156400080210026 0x102005c003000a)) (q (w 0xe4291807d08c2 0xea438a87090656 0x18a4395832f080a 0x17ac0f981f1007a) (w 0xfdc08e816b01ce 0x2b4134400f859a 0x13e4057801105b6 0x74c0e285bf099a)))) (q (q (w 0xe4428d851d0a3e 0x5ac1c685eb0b26 0x4616683f7023a 0xea438482ab09e9) (w 0x1cac19784a1080a 0x7cc0f8803d0c52 0xfdc08e800f0022 0xe3400082cd0776)) (q (w 0x1c00285590016 0x24001801302d6 0x2ac00180210026 0x600285590016) (w 0x149c2ab816d054d 0x10b400680170df2 0xc00580010aaa 0x380130ab6))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2598906 : (runProg 5 (evenMask 217) (s2598906,get4 s2598906 0) p2598906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h78 h79 h114 h123 h124 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3945 u27 27) u78 78) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u43 := (R (R (R Z4055 u27 27) u91 91) u107 107)
  have u51 := (R (R (R Z4058 u27 27) u91 91) u115 115)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u63 := (R (R (R Z4064 u27 27) u91 91) u127 127)
  have good : Claims4 f s2598906 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1631 u28 28) u64 64),Z3158,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 Z471 14),(R u37 Z1971 37),Z3521,(R u14 Z471 14)⟩,⟨Z895,(R u124 Z2265 124),Z3854,Z895⟩,⟨Z1225,(R (R u51 Z2615 51) u59 59),Z1225,Z1225⟩⟩,⟨⟨(R u1 Z90 1),Z1753,(R u124 Z3302 124),(R u1 Z90 1)⟩,⟨(R u43 Z516 43),Z2025,Z3620,(R u43 Z516 43)⟩,⟨(R Z1014 u28 28),(R u14 Z2336 14),Z3885,(R Z1014 u28 28)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u124 Z2691 124),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z158,(R Z1839 u44 44),Z3326,Z158⟩,⟨Z613,Z2054,Z3710,Z613⟩,⟨(R u85 Z1107 85),Z2369,Z3938,(R u85 Z1107 85)⟩,⟨Z1500,(R u63 Z2814 63),Z1500,Z1500⟩⟩,⟨⟨Z188,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3439,Z188⟩,⟨(R u14 Z791 14),(R (R Z2143 u44 44) u58 58),Z3763,(R u14 Z791 14)⟩,⟨Z1189,(R (R Z2460 u44 44) u64 64),Z4067,Z1189⟩,⟨Z1530,Z2911,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1648,(R (R Z3181 u58 58) u64 64),(R u1 Z37 1)⟩,⟨Z475,Z1983,Z3564,Z475⟩,⟨Z923,(R Z2271 u107 107),Z3873,Z923⟩,⟨(R u57 Z1242 57),Z2647,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1760 u97 97),(R u124 Z3307 124),(R u65 Z115 65)⟩,⟨(R u79 Z543 79),Z2031,Z3654,(R u79 Z543 79)⟩,⟨Z1032,Z2343,Z3903,Z1032⟩,⟨(R u124 Z1433 124),Z2767,(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨Z172,Z1851,Z3333,Z172⟩,⟨Z617,Z2060,Z3716,Z617⟩,⟨(R u21 Z1133 21),(R u63 Z2385 63),Z4025,(R u21 Z1133 21)⟩,⟨Z1507,(R (R (R Z2858 u115 115) u117 117) u127 127),Z1507,Z1507⟩⟩,⟨⟨(R u14 Z262 14),(R u37 Z1910 37),Z3491,(R u14 Z262 14)⟩,⟨Z795,(R (R Z2167 u105 105) u122 122),Z3787,Z795⟩,⟨Z1199,Z2483,Z4077,Z1199⟩,⟨Z1541,(R u57 Z2926 57),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1712,(R (R Z3206 u122 122) u125 125),(R u1 Z44 1)⟩,⟨Z495,(R u101 Z1996 101),Z3570,Z495⟩,⟨(R u114 Z929 114),(R u101 Z2311 101),Z3877,(R u114 Z929 114)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2666,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z127 65),(R u43 Z1774 43),(R Z3314 u127 127),(R u65 Z127 65)⟩,⟨(R (R Z588 u28 28) u44 44),Z2043,Z3665,(R (R Z588 u28 28) u44 44)⟩,⟨Z1041,(R u14 Z2347 14),Z3922,Z1041⟩,⟨Z1437,(R u114 Z2790 114),Z1437,Z1437⟩⟩,⟨⟨Z178,Z1866,Z3395,Z178⟩,⟨(R u14 Z697 14),(R u57 Z2074 57),Z3722,(R u14 Z697 14)⟩,⟨(R u85 Z1156 85),(R u63 (R u43 Z2394 43) 63),Z4041,(R u85 Z1156 85)⟩,⟨Z1513,(R Z2884 u64 64),Z1513,Z1513⟩⟩,⟨⟨Z405,(R u101 Z1933 101),Z3505,Z405⟩,⟨(R u79 Z809 79),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3816,(R u79 Z809 79)⟩,⟨Z1213,(R u114 Z2579 114),Z4115,Z1213⟩,⟨(R u63 Z1557 63),(R u124 (R u123 Z3086 123) 124),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1737 u33 33) u50 50),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u65 Z65 65)⟩,⟨(R Z506 u78 78),Z2017,Z3616,(R Z506 u78 78)⟩,⟨(R (R Z957 u17 17) u27 27),Z2330,Z3881,(R (R Z957 u17 17) u27 27)⟩,⟨Z1326,(R u124 (R u114 Z2687 114) 124),Z1326,Z1326⟩⟩,⟨⟨Z149,Z1798,Z3321,Z149⟩,⟨Z600,Z2048,Z3689,Z600⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2358,Z3928,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1441 u91 91),Z2806,(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨Z184,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3433,Z184⟩,⟨Z777,(R (R Z2138 u44 44) u58 58),Z3759,Z777⟩,⟨(R u85 Z1170 85),Z2435,(R (R Z4054 u27 27) u91 91),(R u85 Z1170 85)⟩,⟨Z1518,Z2905,Z1518,Z1518⟩⟩,⟨⟨(R u14 Z460 14),(R u37 Z1959 37),Z3514,(R u14 Z460 14)⟩,⟨(R u79 Z813 79),(R u124 Z2261 124),Z3829,(R u79 Z813 79)⟩,⟨Z1219,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z4139,Z1219⟩,⟨(R u79 Z1587 79),(R u57 Z3111 57),(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1632 u28 28) u64 64),Z3178,(R u65 Z19 65)⟩,⟨(R u14 Z472 14),(R u37 Z1972 37),Z3524,(R u14 Z472 14)⟩,⟨Z897,(R u124 Z2266 124),Z3861,Z897⟩,⟨Z1226,(R (R u51 Z2616 51) u59 59),Z1226,Z1226⟩⟩,⟨⟨(R u1 Z92 1),(R u114 Z1754 114),(R u124 Z3303 124),(R u1 Z92 1)⟩,⟨(R u43 Z521 43),Z2028,Z3632,(R u43 Z521 43)⟩,⟨(R Z1015 u28 28),Z2340,Z3886,(R Z1015 u28 28)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2692,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z159,(R Z1842 u44 44),Z3327,Z159⟩,⟨Z614,Z2055,Z3712,Z614⟩,⟨(R u85 Z1109 85),(R Z2379 u78 78),(R (R Z4018 u27 27) u91 91),(R u85 Z1109 85)⟩,⟨Z1501,(R u63 Z2815 63),Z1501,Z1501⟩⟩,⟨⟨Z190,(R u37 Z1906 37),Z3446,Z190⟩,⟨(R u14 Z792 14),Z2154,Z3764,(R u14 Z792 14)⟩,⟨Z1193,(R (R Z2461 u44 44) u64 64),Z4068,Z1193⟩,⟨Z1533,(R u57 Z2923 57),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1655,(R Z3183 u58 58),(R u1 Z38 1)⟩,⟨(R u14 Z478 14),(R u101 Z1985 101),Z3566,(R u14 Z478 14)⟩,⟨(R u114 Z924 114),(R u37 Z2278 37),Z3874,(R u114 Z924 114)⟩,⟨(R u57 Z1245 57),(R u51 Z2653 51),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z116 65),Z1765,(R u124 Z3308 124),(R u65 Z116 65)⟩,⟨Z565,Z2033,Z3656,Z565⟩,⟨Z1037,(R u14 Z2344 14),Z3906,Z1037⟩,⟨Z1434,Z2768,Z1434,Z1434⟩⟩,⟨⟨Z175,Z1855,Z3337,Z175⟩,⟨(R (R Z644 u5 5) u15 15),Z2061,Z3718,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1140 21),(R u43 Z2387 43),Z4030,(R u21 Z1140 21)⟩,⟨(R u14 Z1510 14),Z2859,(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1911 37),Z3495,(R u79 Z334 79)⟩,⟨Z796,(R u43 Z2188 43),Z3789,Z796⟩,⟨Z1200,Z2484,Z4103,Z1200⟩,⟨Z1544,(R u57 Z2927 57),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1723,(R (R Z3207 u122 122) u125 125),(R u1 Z45 1)⟩,⟨Z499,(R u101 Z1998 101),Z3608,Z499⟩,⟨(R Z930 u81 81),(R u101 Z2317 101),Z3878,(R Z930 u81 81)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u124 (R u114 Z2684 114) 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),(R u51 Z1775 51),Z3317,(R u65 Z129 65)⟩,⟨(R (R Z589 u28 28) u44 44),Z2044,Z3668,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u14 Z2348 14),Z3923,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u124 Z1438 124),(R u114 Z2796 114),(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨Z181,Z1868,Z3424,Z181⟩,⟨(R u79 Z771 79),(R u57 (R u43 Z2076 43) 57),Z3724,(R u79 Z771 79)⟩,⟨(R u85 Z1157 85),(R u63 (R u43 Z2399 43) 63),Z4046,(R u85 Z1157 85)⟩,⟨Z1515,(R Z2885 u64 64),Z1515,Z1515⟩⟩,⟨⟨Z406,(R u101 Z1934 101),Z3509,Z406⟩,⟨(R u79 Z810 79),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3823,(R u79 Z810 79)⟩,⟨Z1216,(R u114 Z2580 114),Z4120,Z1216⟩,⟨(R u63 Z1562 63),(R u124 Z3095 124),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1749,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u65 Z69 65)⟩,⟨(R Z507 u78 78),Z2019,Z3617,(R Z507 u78 78)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),Z2332,Z3882,(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨Z1328,(R u124 (R u114 Z2688 114) 124),Z1328,Z1328⟩⟩,⟨⟨Z150,(R (R (R Z1817 u97 97) u107 107) u115 115),Z3322,Z150⟩,⟨Z603,Z2050,Z3694,Z603⟩,⟨(R u21 Z1077 21),Z2361,Z3929,(R u21 Z1077 21)⟩,⟨(R u21 Z1449 21),(R u63 (R u51 Z2811 51) 63),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z185,(R u101 Z1889 101),Z3434,Z185⟩,⟨(R u14 Z788 14),(R (R Z2140 u44 44) u58 58),Z3760,(R u14 Z788 14)⟩,⟨Z1180,(R (R Z2456 u44 44) u64 64),(R (R Z4056 u27 27) u91 91),Z1180⟩,⟨(R u14 Z1519 14),Z2906,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨Z462,(R u37 Z1960 37),Z3515,Z462⟩,⟨Z822,Z2262,Z3830,Z822⟩,⟨Z1222,(R u114 (R Z2590 u113 113) 114),Z1222,Z1222⟩,⟨Z1606,(R u57 Z3112 57),Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1644,(R (R Z3179 u58 58) u64 64),(R u65 Z25 65)⟩,⟨Z473,(R u37 Z1973 37),Z3525,Z473⟩,⟨(R (R Z906 u17 17) u50 50),(R u124 Z2268 124),Z3866,(R (R Z906 u17 17) u50 50)⟩,⟨Z1227,(R (R u51 Z2618 51) u59 59),Z1227,Z1227⟩⟩,⟨⟨(R u1 Z102 1),(R u114 Z1755 114),Z3304,(R u1 Z102 1)⟩,⟨(R (R Z533 u15 15) u27 27),Z2029,Z3652,(R (R Z533 u15 15) u27 27)⟩,⟨Z1029,Z2341,Z3895,Z1029⟩,⟨Z1431,(R u124 Z2693 124),Z1431,Z1431⟩⟩,⟨⟨Z160,(R Z1843 u44 44),Z3328,Z160⟩,⟨Z615,Z2056,Z3713,Z615⟩,⟨(R u85 Z1111 85),Z2382,Z4019,(R u85 Z1111 85)⟩,⟨Z1504,(R u63 (R u51 Z2823 51) 63),Z1504,Z1504⟩⟩,⟨⟨Z247,(R u37 Z1907 37),Z3454,Z247⟩,⟨(R u14 Z793 14),(R (R Z2164 u105 105) u122 122),Z3784,(R u14 Z793 14)⟩,⟨Z1195,Z2474,Z4070,Z1195⟩,⟨Z1537,(R u57 Z2924 57),Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1657,(R (R Z3184 u58 58) u64 64),(R u1 Z39 1)⟩,⟨Z488,(R u101 Z1988 101),Z3568,Z488⟩,⟨(R u114 Z925 114),(R u37 Z2287 37),Z3875,(R u114 Z925 114)⟩,⟨Z1288,(R u51 Z2654 51),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z117 65),(R u43 Z1770 43),(R u124 Z3309 124),(R u65 Z117 65)⟩,⟨Z566,Z2034,Z3658,Z566⟩,⟨Z1039,(R u14 Z2345 14),Z3907,Z1039⟩,⟨(R u124 Z1435 124),(R (R Z2776 u50 50) u53 53),(R u124 Z1435 124),(R u124 Z1435 124)⟩⟩,⟨⟨Z176,Z1862,Z3339,Z176⟩,⟨(R (R Z669 u69 69) u78 78),(R u57 (R u43 Z2067 43) 57),Z3719,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1142 21),(R u63 (R u43 Z2388 43) 63),(R (R Z4034 u27 27) u91 91),(R u21 Z1142 21)⟩,⟨Z1511,Z2862,Z1511,Z1511⟩⟩,⟨⟨(R u79 Z344 79),(R u37 Z1913 37),Z3500,(R u79 Z344 79)⟩,⟨Z797,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3791,Z797⟩,⟨Z1201,Z2486,Z4105,Z1201⟩,⟨(R Z1550 u78 78),(R u57 Z2928 57),(R Z1550 u78 78),(R Z1550 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1727,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u65 Z63 65)⟩,⟨Z500,Z2011,Z3614,Z500⟩,⟨(R u51 Z943 51),(R (R Z2325 u105 105) u125 125),Z3879,(R u51 Z943 51)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u114 Z2685 114),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),(R u51 (R u43 Z1782 43) 51),Z3318,(R u65 Z130 65)⟩,⟨(R (R Z590 u28 28) u44 44),Z2045,Z3670,(R (R Z590 u28 28) u44 44)⟩,⟨(R u85 Z1060 85),(R u14 Z2349 14),(R (R Z3924 u27 27) u91 91),(R u85 Z1060 85)⟩,⟨(R u124 Z1439 124),(R u114 Z2797 114),(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨Z182,Z1869,Z3428,Z182⟩,⟨(R u79 Z772 79),(R u57 (R u43 Z2080 43) 57),Z3756,(R u79 Z772 79)⟩,⟨(R u85 Z1166 85),(R u79 Z2412 79),(R (R Z4050 u27 27) u91 91),(R u85 Z1166 85)⟩,⟨(R u14 Z1516 14),Z2899,(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1936 101),Z3510,(R u65 Z437 65)⟩,⟨(R u79 Z811 79),(R (R u43 Z2196 43) u59 59),Z3826,(R u79 Z811 79)⟩,⟨Z1217,(R u114 Z2583 114),Z4122,Z1217⟩,⟨(R (R Z1574 u15 15) u27 27),(R u124 (R Z3104 u122 122) 124),(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u114 Z1750 114),(R u63 (R Z3237 u59 59) 63),(R u65 Z70 65)⟩,⟨(R Z510 u78 78),Z2022,Z3618,(R Z510 u78 78)⟩,⟨Z989,(R u14 Z2333 14),Z3883,Z989⟩,⟨(R Z1335 u89 89),(R u114 Z2689 114),(R Z1335 u89 89),(R Z1335 u89 89)⟩⟩,⟨⟨Z155,Z1818,Z3323,Z155⟩,⟨Z604,Z2051,Z3707,Z604⟩,⟨(R u85 Z1104 85),Z2366,Z3931,(R u85 Z1104 85)⟩,⟨(R u85 Z1475 85),(R u51 Z2812 51),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z186,(R u101 Z1891 101),Z3436,Z186⟩,⟨(R u14 Z789 14),(R (R Z2141 u44 44) u58 58),Z3761,(R u14 Z789 14)⟩,⟨Z1182,(R (R Z2458 u44 44) u64 64),(R (R Z4061 u27 27) u91 91),Z1182⟩,⟨(R u14 Z1520 14),Z2907,(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩,⟨⟨Z463,(R u37 Z1961 37),Z3517,Z463⟩,⟨Z883,(R u124 Z2263 124),Z3831,Z883⟩,⟨Z1223,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z1223,Z1223⟩,⟨(R (R Z1628 u28 28) u64 64),(R u63 (R u57 Z3117 57) 63),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1647,(R (R Z3180 u58 58) u64 64),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z474,(R u37 Z1974 37),Z3563,Z474⟩,⟨(R u114 Z922 114),(R u124 Z2269 124),Z3868,(R u114 Z922 114)⟩,⟨Z1228,(R (R u51 Z2619 51) u59 59),Z1228,Z1228⟩⟩,⟨⟨(R u1 Z103 1),(R u114 Z1758 114),Z3306,(R u1 Z103 1)⟩,⟨(R u79 Z539 79),Z2030,Z3653,(R u79 Z539 79)⟩,⟨Z1031,(R u14 Z2342 14),(R (R Z3902 u27 27) u91 91),Z1031⟩,⟨Z1432,Z2753,Z1432,Z1432⟩⟩,⟨⟨Z161,(R Z1844 u44 44),Z3331,Z161⟩,⟨Z616,Z2057,Z3715,Z616⟩,⟨(R u21 Z1131 21),(R u43 Z2383 43),Z4022,(R u21 Z1131 21)⟩,⟨(R u14 Z1506 14),(R u63 (R u51 Z2824 51) 63),(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩,⟨⟨(R u14 Z258 14),(R u37 Z1908 37),Z3458,(R u14 Z258 14)⟩,⟨Z794,(R (R Z2166 u105 105) u122 122),Z3786,Z794⟩,⟨Z1197,Z2482,Z4075,Z1197⟩,⟨Z1539,(R u57 Z2925 57),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1658,(R (R Z3205 u122 122) u125 125),(R u1 Z43 1)⟩,⟨Z489,(R u101 Z1995 101),Z3569,Z489⟩,⟨(R u114 Z927 114),(R u101 Z2304 101),Z3876,(R u114 Z927 114)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u51 Z2657 51),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z118 65),(R u51 (R u43 Z1773 43) 51),Z3310,(R u65 Z118 65)⟩,⟨Z570,Z2042,Z3661,Z570⟩,⟨Z1040,Z2346,Z3914,Z1040⟩,⟨(R u124 Z1436 124),(R (R Z2778 u50 50) u53 53),(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨Z177,Z1865,Z3341,Z177⟩,⟨(R u14 Z694 14),(R u57 Z2070 57),Z3721,(R u14 Z694 14)⟩,⟨(R u21 Z1144 21),(R u63 Z2390 63),Z4038,(R u21 Z1144 21)⟩,⟨(R u14 Z1512 14),(R Z2881 u64 64),(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩,⟨⟨Z378,(R u101 Z1932 101),Z3501,Z378⟩,⟨(R u79 Z808 79),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3810,(R u79 Z808 79)⟩,⟨Z1202,Z2487,Z4110,Z1202⟩,⟨Z1553,(R u124 (R u123 Z3085 123) 124),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1735 u33 33) u50 50),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u65 Z64 65)⟩,⟨Z501,Z2016,Z3615,Z501⟩,⟨(R u51 Z946 51),Z2329,Z3880,(R u51 Z946 51)⟩,⟨Z1325,(R u114 Z2686 114),Z1325,Z1325⟩⟩,⟨⟨Z141,(R u51 (R u43 Z1785 43) 51),Z3319,Z141⟩,⟨(R (R Z591 u28 28) u44 44),Z2046,Z3680,(R (R Z591 u28 28) u44 44)⟩,⟨(R u85 Z1066 85),Z2356,Z3925,(R u85 Z1066 85)⟩,⟨(R u124 Z1440 124),(R Z2803 u117 117),(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨Z183,Z1870,Z3432,Z183⟩,⟨(R u79 Z775 79),Z2117,Z3758,(R u79 Z775 79)⟩,⟨(R u85 Z1168 85),(R u79 Z2417 79),(R (R Z4053 u27 27) u91 91),(R u85 Z1168 85)⟩,⟨(R u14 Z1517 14),Z2900,(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩,⟨⟨Z459,(R u101 Z1937 101),Z3512,Z459⟩,⟨(R u79 Z812 79),Z2260,Z3828,(R u79 Z812 79)⟩,⟨Z1218,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z4137,Z1218⟩,⟨(R u79 Z1582 79),(R u63 (R u57 Z3106 57) 63),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u114 Z1752 114),(R u124 Z3301 124),(R u65 Z71 65)⟩,⟨Z512,Z2023,Z3619,Z512⟩,⟨Z992,Z2335,Z3884,Z992⟩,⟨(R (R Z1336 u89 89) u122 122),(R u124 Z2690 124),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z156,Z1822,Z3325,Z156⟩,⟨Z612,Z2052,Z3708,Z612⟩,⟨(R u85 Z1106 85),Z2367,Z3936,(R u85 Z1106 85)⟩,⟨(R u85 Z1487 85),(R u51 Z2813 51),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z187,(R u101 Z1895 101),Z3437,Z187⟩,⟨(R u14 Z790 14),(R Z2142 u58 58),Z3762,(R u14 Z790 14)⟩,⟨Z1187,(R Z2459 u64 64),(R (R Z4063 u27 27) u91 91),Z1187⟩,⟨Z1527,Z2910,Z1527,Z1527⟩⟩,⟨⟨(R u14 Z470 14),(R u37 Z1969 37),Z3519,(R u14 Z470 14)⟩,⟨Z894,Z2264,Z3832,Z894⟩,⟨Z1224,(R u51 Z2613 51),Z1224,Z1224⟩,⟨(R (R Z1629 u28 28) u64 64),(R u63 (R u57 Z3118 57) 63),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2598906 ok2598906)
