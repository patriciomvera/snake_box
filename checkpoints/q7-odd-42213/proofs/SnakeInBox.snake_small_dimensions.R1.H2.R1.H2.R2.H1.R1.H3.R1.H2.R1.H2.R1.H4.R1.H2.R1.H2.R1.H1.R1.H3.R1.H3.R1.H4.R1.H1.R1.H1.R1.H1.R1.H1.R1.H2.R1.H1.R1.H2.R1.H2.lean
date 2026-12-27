import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2711946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (lf 106113677861009) (lf 141300197728433) (lf 132506789388489)) (node (node (lf 92918464454791) (lf 105562780467216) (lf 92918464454791) (lf 92918464454791)) (lf 483373) (lf 12175328519692063703106) (lf 13577312605488510795824)) (node (node (lf 15944596496403) (lf 131954281152576) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 132505178595473) (lf 141304359002305)) (node (lf 14698111123) (lf 68723570860085) (lf 16980353181) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (lf 55528357404677) (lf 1613893) (lf 1941739)) (node (node (lf 7379454313395251101828) (lf 15436283928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686285) (lf 14027432133) (lf 1007699)) (node (node (lf 99516071190661) (lf 138551887888456) (lf 99516071190661) (lf 99516071190661)) (lf 1482805) (lf 14832672917) (lf 141303419248833)) (node (lf 121506572230805) (lf 103916399665309) (lf 15101321423) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 47834058006599) (lf 139104396091597)) (node (node (lf 1216014781417381894) (lf 139648446742556) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 91277957943850287122137102) (lf 7449862223) (lf 8389615675)) (node (node (lf 10268893331) (lf 1884267) (lf 10268893331) (lf 10268893331)) (lf 4228177943) (lf 6376104027) (lf 3416479)) (node (lf 999903581619568782) (lf 4362592315) (lf 141302345474209) (lf 3277117))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1333091880732508168) (lf 1477220814650114056) (lf 140203907735759)) (node (node (lf 97316511015053) (lf 125355600674856) (lf 97316511015053) (lf 97316511015053)) (lf 26941055115281) (lf 62127843434569) (lf 139104060407996)) (node (node (lf 101715094446217) (lf 17047683198) (lf 101715094446217) (lf 101715094446217)) (lf 1116998273120764072) (lf 12839366271999406604316) (lf 3424537)) (node (lf 10805813401) (lf 1581121) (lf 130307497435301) (lf 3375433)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (lf 303139) (lf 7121298999747529801888) (lf 128108474212521)) (node (node (lf 110512261111943) (lf 9664552976) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 1695939) (lf 132507192107217)) (node (node (lf 29139004497941) (lf 13423370312) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 132506252353741) (lf 141304358904033)) (node (lf 18143888236565) (lf 68723839311925) (lf 53332690034775) (lf 3457321))) (node (node (node (lf 4630814725) (lf 3228003) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 11953832472922519257092) (lf 62129722662989)) (node (node (lf 24740957921293) (lf 138548666662936) (lf 24740957921293) (lf 24740957921293)) (lf 15906218149) (lf 14832738501) (lf 679987)) (node (node (lf 10537312389) (lf 131955757547606) (lf 10537312389) (lf 10537312389)) (lf 1387141674136125460) (lf 14765555860) (lf 9482770506746634698944)) (node (lf 121506572181645) (lf 106115557138589) (lf 9371954918371161194702) (lf 3424565))) (node (node (node (lf 4764803079) (lf 3408241) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 127007486189767) (lf 9298240007368016167084)) (node (node (lf 113809185431687) (lf 13423108168) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 14966989007) (lf 68726792364093)) (node (node (lf 1253401) (lf 16913318012) (lf 1253401) (lf 1253401)) (lf 170428463366166) (lf 14967087323) (lf 3383707)) (node (lf 18143888220177) (lf 69823350956079) (lf 9445746397716005126304) (lf 3408193))) (node (node (node (lf 22541666164743) (lf 3473789) (lf 22541666164743) (lf 22541666164743)) (lf 128104984289445) (lf 114912455614601) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 139649252048936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 44535388905489) (lf 69827243663423)) (node (lf 828746454143238280) (lf 1531963) (lf 123709890977949) (lf 3195163)) (node (lf 10805780625) (lf 1441187619047702560) (lf 129757741613220) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 9445602264933327044768) (lf 136904835670185)) (node (node (lf 92919001325701) (lf 85772107743256) (lf 92919001325701) (lf 92919001325701)) (lf 4094042157) (lf 1679437) (lf 141303419117745)) (node (node (lf 10182836931262867980292) (lf 2031683) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132503030800529) (lf 123709085524113) (lf 141304224751841)) (node (lf 51129505521685) (lf 33538661785629) (lf 69825498701903) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (lf 125906229469349) (lf 15369576645) (lf 62129722466349)) (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 14832738445) (lf 2040023)) (node (node (lf 1237015) (lf 15436873824) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 47834326425623) (lf 3195139)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 12986944728738600452128) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (lf 783718705347707014) (lf 127007486173319) (lf 1957999)) (node (node (lf 13892706439) (lf 16107462768) (lf 13892706439) (lf 13892706439)) (lf 8781505959783715618958) (lf 16040714439) (lf 14020088513050138345532)) (node (node (lf 1261025489527685140) (lf 2031723) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101716973658265) (lf 1810525) (lf 3490065)) (node (lf 53328528777233) (lf 12953575611) (lf 1876069) (lf 3522881))) (node (node (node (lf 22541666164741) (lf 3383707) (lf 22541666164741) (lf 22541666164741)) (lf 128105521225897) (lf 128107132035209) (lf 9372026984762365821102)) (node (node (lf 1543675923) (lf 13087801408) (lf 1543675923) (lf 1543675923)) (lf 91880723694654925561987088) (lf 53331750363153) (lf 1720444884831944766)) (node (lf 50029725442067) (lf 12819341499) (lf 15101305037) (lf 3211553)) (node (lf 15100813457) (lf 106115691421881) (lf 128108608659657) (lf 3244363)))) (node (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902597) (lf 680003) (lf 893035)) (node (node (lf 110511187435657) (lf 13087473688) (lf 110511187435657) (lf 110511187435657)) (lf 7315234853) (lf 6241755205) (lf 9445818464107209818288)) (node (node (lf 10537312403) (lf 15436677192) (lf 10537312403) (lf 10537312403)) (lf 3959857203) (lf 8855378520966094717072) (lf 141304224555201)) (node (lf 51131384569877) (lf 95509714830349899919622172) (lf 123710025195735) (lf 3326251))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 13758931077) (lf 110016824881924623630434348)) (node (node (lf 774704907479523460) (lf 15436316700) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449485359) (lf 5436465223) (lf 17249018041)) (node (node (lf 47830433718279) (lf 131956697071716) (lf 47830433718279) (lf 47830433718279)) (lf 103366442524820) (lf 1540278906820018198) (lf 3293443)) (node (lf 14966513807) (lf 139100905906333) (lf 1585320401323032608) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (lf 26940786647049) (lf 44535120453701) (lf 13503584176538449985582)) (node (node (lf 18143082831881) (lf 105564391079976) (lf 18143082831881) (lf 18143082831881)) (lf 62125695688745) (lf 16040714383) (lf 139104127525053)) (node (node (lf 101715094462613) (lf 16644964464) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184553) (lf 68725987057741) (lf 3178773)) (node (lf 53330676293657) (lf 17114341567) (lf 1603340847750348836) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (lf 8560118005452542083208) (lf 1044945627757707400) (lf 62129856716849)) (node (node (lf 10403094675) (lf 125357211287616) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 132505178595529) (lf 1153061708313116862)) (node (lf 12550643867) (lf 35738222026805) (lf 123709890863261) (lf 3227941)) (node (lf 123705863938201) (lf 106115557171377) (lf 132506789404841) (lf 3391821))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (lf 123705863905425) (lf 141300197728417) (lf 132506789388457)) (node (node (lf 110510650499207) (lf 109960827043856) (lf 110510650499207) (lf 110510650499207)) (lf 10994736881380318609442) (lf 1695949) (lf 1657386792661942320)) (node (node (lf 29138736029715) (lf 16644571200) (lf 29138736029715) (lf 29138736029715)) (lf 97318390276241) (lf 123709085556937) (lf 141304358969585)) (node (lf 14698373275) (lf 68723570860061) (lf 139103053652125) (lf 3375401))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (lf 55528894275589) (lf 55530505183301) (lf 1958123)) (node (node (lf 7379454317793297612932) (lf 10201423896) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906250925) (lf 14832771277) (lf 1007667)) (node (node (lf 10268876933) (lf 139651399532616) (lf 10268876933) (lf 10268876933)) (lf 33538661834789) (lf 1802436) (lf 9482770506747171700960)) (node (lf 103914386186381) (lf 139100906021045) (lf 17114603743) (lf 3326257))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (lf 3154452519) (lf 47833655336967) (lf 139104396091565)) (node (node (lf 1216014783430647814) (lf 12080930868) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879702695) (lf 7449731087) (lf 8523833435)) (node (node (lf 10268893319) (lf 1925350) (lf 10268893319) (lf 10268893319)) (lf 170428463464486) (lf 6241869907) (lf 3449251)) (node (lf 999903581619536014) (lf 69823350956091) (lf 1153045214564942032) (lf 3277119))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (lf 1333091880732491784) (lf 1477224663142154248) (lf 140203907735727)) (node (node (lf 114908697059465) (lf 15436415016) (lf 114908697059465) (lf 114908697059465)) (lf 62125695672361) (lf 62128917192783) (lf 1153060608667254972)) (node (node (lf 6789122479188201341064) (lf 139654889193596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116998273120764056) (lf 12839492372788972978204) (lf 3473689)) (node (lf 10805813393) (lf 35738356260897) (lf 129757943210180) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (lf 319523) (lf 9445602264933595545776) (lf 136905372803273)) (node (node (lf 84122371432581) (lf 131951059927056) (lf 84122371432581) (lf 84122371432581)) (lf 1053944579064430754) (lf 1794255) (lf 132507057856689)) (node (node (lf 29138736029701) (lf 1884227) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833297) (lf 123709085556881) (lf 141304358904001)) (node (lf 33537319477275) (lf 35738221912093) (lf 69825498701915) (lf 3506473))) (node (node (node (lf 78582687194285503361908741) (lf 3309923) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 95119098552453) (lf 11953940561512599404548) (lf 62129722662957)) (node (node (lf 42333143965709) (lf 139648178307096) (lf 42333143965709) (lf 42333143965709)) (lf 12684992653) (lf 15906480325) (lf 1666398938913718322)) (node (node (lf 12147990677) (lf 16644751446) (lf 12147990677) (lf 12147990677)) (lf 1387137825643986964) (lf 14765555860) (lf 9482770504547611443392)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 1843297) (lf 3473717))) (node (node (node (lf 1543626759) (lf 3441009) (lf 1543626759) (lf 1543626759)) (lf 127005338443943) (lf 113812943986823) (lf 8855504637150434525356)) (node (node (lf 11745239183) (lf 1884195) (lf 11745239183) (lf 11745239183)) (lf 12819226767) (lf 16040730831) (lf 1711436586065690716)) (node (node (lf 18143619768341) (lf 17047535742) (lf 18143619768341) (lf 18143619768341)) (lf 106115288703145) (lf 14832853147) (lf 3211535)) (node (lf 35736342732825) (lf 8523341883) (lf 1153045214564843680) (lf 3440961))) (node (node (node (lf 40133852209159) (lf 3506557) (lf 40133852209159) (lf 40133852209159)) (lf 101716168319113) (lf 128106595147913) (lf 9372026984762366017742)) (node (node (lf 7674638256168252850312) (lf 15436513332) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 62128917192781) (lf 69826438225983)) (node (lf 828750302635278472) (lf 4228358203) (lf 16980353243) (lf 3293467)) (node (lf 12953329817) (lf 11806208975238779502624) (lf 1062977070777794724) (lf 3539273)))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 1597575) (lf 1597575)) (lf 1351717) (lf 9445602263833815416992) (lf 8855486620552901755048)) (node (node (lf 110511187370117) (lf 10939990040) (lf 110511187370117) (lf 110511187370117)) (lf 3288702989) (lf 5436448837) (lf 9445818464107210014928)) (node (node (lf 86321931657363) (lf 2031811) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 132505178546321) (lf 141304224751809)) (node (lf 51131384602653) (lf 68723570810925) (lf 69825364451415) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 13490495621) (lf 68726792429645)) (node (node (lf 95118293049477) (lf 109961632350236) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 15906480269) (lf 2089191)) (node (node (lf 1677910035) (lf 15033262176) (lf 1677910035) (lf 1677910035)) (lf 103916265447573) (lf 52232641372183) (lf 3227907)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 1585320401457348640) (lf 3408183))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (lf 1035923583015338118) (lf 7896134315035445444742) (lf 69826572574799)) (node (node (lf 13892968591) (lf 2031651) (lf 13892968591) (lf 13892968591)) (lf 1450033) (lf 13893165199) (lf 1711436585126035516)) (node (node (lf 1261021641035644936) (lf 2031851) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280873) (lf 68725987057755) (lf 3522833)) (node (lf 53330676293661) (lf 140200686117051) (lf 1603340847750594628) (lf 3547567))) (node (node (node (lf 40133852209157) (lf 3408255) (lf 40133852209157) (lf 40133852209157)) (lf 6789194545579406164104) (lf 1044949476249747652) (lf 9372022478413690945710)) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 62127843385361) (lf 1720444884026638398)) (node (lf 1270064574820999186) (lf 12819325083) (lf 16980386013) (lf 3277089)) (node (lf 15101075617) (lf 141300197744829) (lf 128108608659625) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (lf 55528894308389) (lf 811075) (lf 909419)) (node (node (lf 110512261177481) (lf 109961363914776) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 7315497029) (lf 9445818464106941382832)) (node (node (lf 12147925139) (lf 13422649416) (lf 12147925139) (lf 12147925139)) (lf 3557187603) (lf 8855446076609906966672) (lf 141303956250849)) (node (lf 51131384569869) (lf 106115557187765) (lf 140202833862875) (lf 3391789))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (lf 6641602578041397330052) (lf 15369543813) (lf 139104396091621)) (node (node (lf 918828891648401540) (lf 131951865233436) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 7449747535) (lf 140754200363192)) (node (node (lf 5838675991) (lf 16644866148) (lf 5838675991) (lf 5838675991)) (lf 101167217803412) (lf 1540282755446259734) (lf 3326211)) (node (lf 855771900466610318) (lf 7084401006900703232156) (lf 141302345490653) (lf 3522871))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (lf 10920688686960707141640) (lf 44535120453641) (lf 140203907735783)) (node (node (lf 44533509398537) (lf 109962437656616) (lf 44533509398537) (lf 44533509398537)) (lf 35737416622097) (lf 8781650092566125265038) (lf 140754468831452)) (node (node (lf 88520954929289) (lf 138554572243056) (lf 88520954929289) (lf 88520954929289)) (lf 136902151184537) (lf 53332555702301) (lf 3277077)) (node (lf 53330676293649) (lf 17114325179) (lf 130307766132933) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123400) (lf 1044949476249747592) (lf 62129722499121)) (node (node (lf 10403111059) (lf 15436611648) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 114912858284177) (lf 141304359002361)) (node (lf 14698127515) (lf 35738222026781) (lf 139103322218653) (lf 3309861)) (node (lf 106113677893777) (lf 106115557171361) (lf 136904835915945) (lf 3490125))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (lf 123708011454617) (lf 141300197695665) (lf 136904835899593)) (node (node (lf 92919001325703) (lf 125353990062096) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 1679555) (lf 1657386792527724592)) (node (node (lf 29139004465171) (lf 138551351017536) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 132505178579145) (lf 141304358969569)) (node (lf 981886983818403986) (lf 35738221977645) (lf 9298167940976811278492) (lf 3408169))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 88253503491431971867082756) (lf 42336097181701) (lf 1941613)) (node (node (lf 1155085) (lf 131951596797976) (lf 1155085) (lf 1155085)) (lf 12684992677) (lf 15906513101) (lf 811091)) (node (node (lf 12147957909) (lf 125358687682646) (lf 12147957909) (lf 12147957909)) (lf 33538661720085) (lf 1802388) (lf 9482770506747171700928)) (node (lf 121506572230797) (lf 139100906021021) (lf 17114587355) (lf 3375413))) (node (node (node (lf 1543577607) (lf 3342703) (lf 1543577607) (lf 1543577607)) (lf 2751782919) (lf 12027628456416746422278) (lf 139104127590605)) (node (node (lf 9731956871) (lf 12886237248) (lf 9731956871) (lf 9731956871)) (lf 12819243183) (lf 100949364644900102929432590) (lf 8523833403)) (node (node (lf 14429659287) (lf 16108011632) (lf 14429659287) (lf 14429659287)) (lf 170428463464470) (lf 6376087579) (lf 3514795)) (node (lf 999903581216882830) (lf 4362592303) (lf 1013431976714698912) (lf 3350935))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 13745036271623) (lf 13745036271623)) (lf 92919941079177) (lf 1477224663142137864) (lf 132507191861423)) (node (node (lf 6493974569610265067656) (lf 16644374568) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605713) (lf 53331750395977) (lf 2089087)) (node (lf 720660063086346376) (lf 1116994424494424216) (lf 15101305051) (lf 3490073)) (node (lf 12953329821) (lf 11806208975238779502624) (lf 129757943210148) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (lf 811043) (lf 9445602264933595545760) (lf 136905372803241)) (node (node (lf 92918464454789) (lf 16644177936) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 1794243) (lf 141303419347153)) (node (node (lf 29139004465157) (lf 1884355) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 132505178579089) (lf 141304358772929)) (node (lf 18143888187405) (lf 68723839311917) (lf 53332690001999) (lf 3522857))) (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (lf 125905692598437) (lf 13758963909) (lf 68727060930637)) (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 15906349229) (lf 13758931085) (lf 2089209)) (node (node (lf 12147925125) (lf 138552827412566) (lf 12147925125) (lf 12147925125)) (lf 11363464594523139899412) (lf 1761367) (lf 3162371)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 53332690051105) (lf 3506485))) (node (node (node (lf 2617434119) (lf 3457393) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 118210990497927) (lf 9298240007368015970476)) (node (node (lf 13892722831) (lf 1884323) (lf 13892722831) (lf 13892722831)) (lf 16040583343) (lf 14027448463) (lf 1711436586065690684)) (node (node (lf 10330320810210796666888) (lf 16107044971) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115288703129) (lf 14967070875) (lf 3244303)) (node (lf 53328528777241) (lf 8523341871) (lf 1153045214430625952) (lf 3473729))) (node (node (node (lf 40134925950983) (lf 3539325) (lf 40134925950983) (lf 40134925950983)) (lf 128104447385737) (lf 114912455598217) (lf 9372026984762366017710)) (node (node (lf 7674638256168252833928) (lf 12080472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 53331750395921) (lf 1720444884832075870)) (node (lf 828750302635262088) (lf 4094124083) (lf 14832853149) (lf 3326235)) (node (lf 15100813465) (lf 1441187619047604256) (lf 1071984270166769830) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 565315) (lf 9150634525732254580904)) (node (node (lf 110512261111941) (lf 92369177608216) (lf 110512261111941) (lf 110512261111941)) (lf 7315267629) (lf 6241787981) (lf 9445818464107210014896)) (node (node (lf 99516071190675) (lf 117661166649416) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497320592) (lf 132506252353681) (lf 141304224686305)) (node (lf 33537050976269) (lf 68723570810909) (lf 69825364418639) (lf 3260715))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (lf 99517413499013) (lf 125907571875973) (lf 68726792429613)) (node (node (lf 112710479093893) (lf 117658213859356) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 8707854109071898083468) (lf 2089175)) (node (node (lf 47830433718291) (lf 16644833376) (lf 47830433718291) (lf 47830433718291)) (lf 101716973625493) (lf 1540282755446358086) (lf 3252619)) (node (lf 12819062935) (lf 139100905971885) (lf 12986944728738600452128) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 8486466157489704943750) (lf 69826572574767)) (node (node (lf 927837190414786694) (lf 2031779) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622121) (lf 16040845519) (lf 141304224653501)) (node (node (lf 1261025489527685128) (lf 16912449643) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614280857) (lf 53332555816989) (lf 3358995)) (node (lf 35736342700049) (lf 12953575599) (lf 1603340847750594596) (lf 3178821))) (node (node (node (lf 40134925950981) (lf 3441023) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123428) (lf 936859236700815496) (lf 1974385)) (node (node (lf 82814444134824463330082835) (lf 117660629778496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 62128917192721) (lf 14093884496544365527102)) (node (lf 1270064576834273307) (lf 104466222637210) (lf 15101304989) (lf 3293473)) (node (lf 88521223381137) (lf 106115691389105) (lf 136905372803303) (lf 3293515)))) (node (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (lf 55528088969221) (lf 1614019) (lf 876643)) (node (node (lf 110512261243017) (lf 123155503644696) (lf 110512261243017) (lf 110512261243017)) (lf 90673421238059478307602444) (lf 7315628109) (lf 9445818463007429755056)) (node (node (lf 86321931657349) (lf 131954818023496) (lf 86321931657349) (lf 86321931657349)) (lf 483379) (lf 6107619411) (lf 141303956250817)) (node (lf 85837127663781805736230924) (lf 106115557187741) (lf 15101321435) (lf 3457327))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (lf 8412490009117514285188) (lf 8412634141899923931268) (lf 132507057823949)) (node (node (lf 918828892453732493) (lf 16644276252) (lf 918828892453732493) (lf 918828892453732493)) (lf 7449468967) (lf 7449731143) (lf 8523849851)) (node (node (lf 5838659603) (lf 138553766936676) (lf 5838659603) (lf 5838659603)) (lf 103366241058964) (lf 122060220711062) (lf 3350935)) (node (lf 999887088542466190) (lf 9298023808194401632412) (lf 141302345490641) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (lf 1333091880732508196) (lf 1477224663142154308) (lf 132507192058063)) (node (node (lf 82209907429028706310520840) (lf 117659019165736) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62126769446959) (lf 1712209) (lf 140754468831420)) (node (node (lf 101715094462601) (lf 139654083887216) (lf 101715094462601) (lf 101715094462601)) (lf 136901614182553) (lf 68725987057693) (lf 3375385)) (node (lf 10625612834976674545680) (lf 17114325167) (lf 130307766132901) (lf 3293511))) (node (node (node (lf 40134926082057) (lf 83572547584016) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 1044949476249731208) (lf 1657386792662171728)) (node (node (lf 84672462880915) (lf 12885778496) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607919) (lf 132506252353743) (lf 141304359002353)) (node (lf 120409073885339) (lf 68723839311931) (lf 16980353229) (lf 3211559)) (node (lf 123705863938193) (lf 141300197728441) (lf 128108608430249) (lf 3359055))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454609) (lf 141300197695649) (lf 136904835899561)) (node (node (lf 110511187370119) (lf 15436218384) (lf 110511187370119) (lf 110511187370119)) (lf 1532077) (lf 1794253) (lf 141303419363565)) (node (node (lf 15944596496389) (lf 139650862661696) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 114912724066449) (lf 141304358969537)) (node (lf 1286173) (lf 35738221977629) (lf 1826911) (lf 3424553))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (lf 88255274378863047984037892) (lf 55530236715013) (lf 68727060930661)) (node (node (lf 15944059559941) (lf 16644243480) (lf 15944059559941) (lf 15944059559941)) (lf 11611185293) (lf 14027432077) (lf 811059)) (node (node (lf 99516339626117) (lf 15436791894) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136125476) (lf 1605780) (lf 9482770506747171569856)) (node (lf 103914654638229) (lf 106115557138605) (lf 17114587343) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (lf 10846892702916925472774) (lf 118211393167559) (lf 139104127590573)) (node (node (lf 96216999387271) (lf 1597603) (lf 96216999387271) (lf 96216999387271)) (lf 16040468655) (lf 14027448519) (lf 2072701)) (node (node (lf 118207768879239) (lf 2031846) (lf 118207768879239) (lf 118207768879239)) (lf 170427658059798) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 1318945) (lf 8523358271) (lf 1153045214564941984) (lf 3375425))) (node (node (node (lf 40133315338247) (lf 3441021) (lf 40133315338247) (lf 40133315338247)) (lf 97318121808009) (lf 110514274869385) (lf 140203773452495)) (node (node (lf 7674566190327676371080) (lf 138549740404776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446957) (lf 62127843418185) (lf 69827243663455)) (node (lf 828750302635278484) (lf 1116998273120665752) (lf 139103322218715) (lf 3522841)) (node (lf 15100813469) (lf 1441187619047702576) (lf 127558718357668) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (lf 1351843) (lf 9445602264933595480224) (lf 132506789159081)) (node (node (lf 110510650499205) (lf 139647641436176) (lf 110510650499205) (lf 110510650499205)) (lf 3288703013) (lf 1053962173398220994) (lf 141303419347121)) (node (node (lf 10182728842672787832836) (lf 16107724912) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132504104607913) (lf 132506252353737) (lf 141304224751857)) (node (lf 33537319477269) (lf 68723839311901) (lf 69825498701911) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 125907840344261) (lf 68727060930605)) (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 15906611405) (lf 2040039)) (node (node (lf 6641530511650192507012) (lf 139652339056726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136010772) (lf 52232641470487) (lf 3187075)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 1585320401457348688) (lf 3522869))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (lf 127005338427527) (lf 127007083520135) (lf 9298226494919463764140)) (node (node (lf 11745222791) (lf 1925283) (lf 11745222791) (lf 11745222791)) (lf 16040452239) (lf 14966972615) (lf 1711436586065559612)) (node (node (lf 10330320810210796666888) (lf 16108052592) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136902151184565) (lf 122060556427418) (lf 3457297)) (node (lf 35736342732817) (lf 11732696719620923932718) (lf 13060772240729089523746) (lf 3506497))) (node (node (node (lf 40133315338245) (lf 3359103) (lf 40133315338245) (lf 40133315338245)) (lf 101716705222793) (lf 128106595131529) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 16644472884) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 62128917192777) (lf 1720444884832075838)) (node (lf 1269787) (lf 94905178124558541550665754) (lf 139103053766813) (lf 3490077)) (node (lf 12953329809) (lf 1441187618913386528) (lf 132506789404901) (lf 3195211)))) (node (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 581699) (lf 9150666052578913616040)) (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 4094009381) (lf 7315529805) (lf 8892402629997261095088)) (node (node (lf 10268876947) (lf 125357748158536) (lf 10268876947) (lf 10268876947)) (lf 434227) (lf 8855446076609906966728) (lf 141304224686273)) (node (lf 51129237020685) (lf 68723570745373) (lf 12913288357932669026382) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 15369609413) (lf 110016382146554406048989228)) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 1695823) (lf 1892567)) (node (node (lf 1677910023) (lf 15436906596) (lf 1677910023) (lf 1677910023)) (lf 103366442524836) (lf 1540282755446358038) (lf 3260675)) (node (lf 14966546575) (lf 139100905971869) (lf 1585320401457250336) (lf 3473719))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (lf 26940786663461) (lf 1646665) (lf 13503521126143666798638)) (node (node (lf 1187857) (lf 98967321215016) (lf 1187857) (lf 1187857)) (lf 26941189333009) (lf 14966972559) (lf 141304224522429)) (node (node (lf 1261025489527668744) (lf 17046683755) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115288604825) (lf 68725718605853) (lf 3490067)) (node (lf 53328528744465) (lf 140200686117039) (lf 1603336999258325028) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 62129856946225)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 123709085573321) (lf 17249067199)) (node (lf 10537361555) (lf 1548349) (lf 139103322218701) (lf 3178789)) (node (lf 106113677893785) (lf 141300197744825) (lf 132506789404873) (lf 3342667)))) (node (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 1630403) (lf 1007723)) (node (node (lf 6198790635083801870468) (lf 125354526933016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 100344827939109294114897932) (lf 1007715)) (node (node (lf 10537345173) (lf 16644636744) (lf 10537345173) (lf 10537345173)) (lf 417811) (lf 5839151123) (lf 141303956119745)) (node (lf 88521223397525) (lf 139101174472891) (lf 140202833862863) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (lf 8412526040113556504708) (lf 1630279) (lf 132507057823917)) (node (node (lf 918828892453707908) (lf 138548935098396) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 5302181903) (lf 8389615707)) (node (node (lf 5838659591) (lf 139653278580836) (lf 5838659591) (lf 5838659591)) (lf 846777897163456660) (lf 1794139) (lf 3391749)) (node (lf 999903581619568790) (lf 1564735) (lf 141302345474257) (lf 3440955))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (lf 1333088032240467976) (lf 12101424440460528091144) (lf 132507192058031)) (node (node (lf 82209907429036952849055752) (lf 123156577386536) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605737) (lf 53331750412361) (lf 140754468700348)) (node (node (lf 101715631349909) (lf 16913465468) (lf 101715631349909) (lf 101715631349909)) (lf 864792845361676440) (lf 68725718491165) (lf 3408153)) (node (lf 10625756967207516209168) (lf 1144019871287689390) (lf 128108474179749) (lf 3342663))) (node (node (node (lf 84122371432583) (lf 85771570872336) (lf 84122371432583) (lf 84122371432583)) (lf 385069) (lf 647245) (lf 1657386792662171696)) (node (node (lf 1220629) (lf 15772155968) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 123709085573265) (lf 141304359002337)) (node (lf 12550627475) (lf 33539064504349) (lf 14832738461) (lf 3227943)) (node (lf 123708011454621) (lf 106115557105825) (lf 136905372803301) (lf 3457359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x207a4b2c5811179 0x25a63b0896790b6 0x1af4378496b8b66 0xf4c1eb828a92db) (w 0xf5e35086f087a7 0x14ea417c865105d 0x5543ae87491002 0x25c625680ba92df)) (q (w 0x1f844b9c8711001 0x21c43d849758a76 0xd144bcc75d12ef 0x218a4bdc31702a2) (w 0x25fe40e897d90ca 0x260e2d989818d96 0xd0a4c2c6330ab2 0x89c14183cd0486))) (q (q (w 0x1cbc39a87770f26 0x261e003872d0e66 0x149431d803d0879 0x1d724c4c6db0a46) (w 0x5544c5c53712e6 0x1a8c1a2498d80f2 0x21d43dc898f8de2 0x201440487430e8a)) (q (w 0x223417488e48e87 0x14da4c8c07f010a 0xc5c1a249938d52 0x265e438886e932b) (w 0x10cc293499990c2 0x25f4424499b825a 0x267e33e86cb133b 0x23624d0c1090651)))) (q (q (q (w 0x1b6a4d1c90306ba 0x7b40b549a58df6 0xf441ea828a934f 0x26ae0f5816a9353) (w 0x1c0436f49ad86ae 0x26c60928524935f 0x26ce49a81f31205 0x268a4dac8650f91)) (q (w 0x1bec48249b786b6 0x1c4c48349b98e0e 0x1fba4dcc9b912c6 0x12043a589bb90be) (w 0xe00180010186 0x268c4db835711c9 0x1d2e1d589ae8187 0x21bc4d1c8711035))) (q (q (w 0x1aaa4dec5b7136f 0x239242ac74910aa 0x1ea24dfc35106aa 0x26b447b47a990b6) (w 0x26b60b581ed11be 0x257c4b087011205 0x25dc3d249b99372 0x270e30886ba9383)) (q (w 0x178a4e2c6a50bad 0x268c40049c78c12 0x208e41288229347 0x272e2db89c98f9e) (w 0x26d43d343eb87d6 0x225c1ac88a6939b 0x1bb24e7c0c3112a 0x274e29a89d18d42))))) (q (q (q (q (w 0x23ba4eac42d0a45 0x235e4df88d706ba 0x270a4dfc3c70de1 0x21c43e349d786a6) (w 0x1da642f876893b3 0x6ea4edc9770f8d 0x1ea419749dd83c2 0x1aea4efc3e50f96)) (q (w 0xd7445649e18c16 0x49445749e3917a 0x279e180828a93cb 0x6f24f4c42d0a55) (w 0x143c2e649eb83c2 0x27be438884693db 0x1dba4f8c12511dd 0x206c2db47458e8a))) (q (q (w 0x1e5c40c87f48edf 0x24524f9c2830902 0x46c19c49f58d62 0x27e608d801893ef) (w 0x12fe25f84c313a5 0x1042261c3ab0dbd 0x1b7a4e9c1eb07b2 0x1cf43cc49fb86ee)) (q (w 0x1a9c2eb47998506 0x27fe1db86de93fb 0x14924f2c11f13c9 0x27241f64a018b02) (w 0x21943d34a038b6e 0x23544898018940b 0x281e41287ac9227 0x21ba504c1190a55)))) (q (q (q (w 0xc3c13e49d993b2 0x83c10882789417 0x283e31286e2941b 0x1bc2508c1f902c9) (w 0x1e5c1414a138d86 0x7b42d185ca8f2f 0x27be4f7886e942b 0x28663798a178d06)) (q (w 0x1bba50dc54b0b8d 0x12ac3494a1d93de 0x1524254848e943f 0x28862e585cd099e) (w 0x21bc511c3d70a6d 0x6723a4c7491002 0x276c1f4419d8aba 0x21be3d488669003))) (q (q (w 0x15741ca86cf0652 0x21bc3674a258212 0x27e609689f8944f 0x27a2514c55d0d9d) (w 0x2640b24a2b8afe 0x28be0e885b4945b 0x2182518c9990d99 0x1b3c1a18a3392ee)) (q (w 0xd0a51ac6bd078e 0x20041a14a37878e 0x26d44314801878e 0x1e1251cc3e9136b) (w 0x5b251dc7a710ca 0x216c3e54a3d823a 0x15342d44a3f8f0e 0x70c0dd84cf1483)))))) (q (q (q (q (q (w 0x291621885e69487 0x1b3c523c74710d9 0x157451383269493 0x26ec41e4a4b872a) (w 0xf2441ec6570902 0x201642d88049377 0x207c526c85b0fc9 0x29462db8463149f)) (q (w 0x291e3dd8a470d99 0x21d43dac85b0f69 0x2956378834314a7 0x1cca43ec07b10f9) (w 0x295e003879310b2 0x178c2f382a90c99 0xa8c154827c94b3 0xed41454a5b8c9a))) (q (q (w 0x297e42d878694bb 0xe8c52e4a619096 0x26064c085ae8747 0x1b3a52ec62d0ab2) (w 0x1b3a531c74110c6 0x299e2dc8a6592fe 0x1752534c317064d 0x163c29a4a6b8d3e)) (q (w 0x29be32285e294db 0xd0a538c3c707d9 0xee41454a73862e 0x26dc37843a5874a) (w 0x6f41b983de8773 0x1cf439d4a758386 0x1cf621085e28e77 0x1ee4404c8251011)))) (q (q (q (w 0x29e610d825c94ef 0x1b3a53dc3c714e5 0x25fc2dc4a7d8d7a 0x2a064e483e894ff) (w 0xddc2074a838b66 0x28e651c86ce950b 0xca4543c9cd07d1 0x2a2e27785b89513)) (q (w 0x1a4a546ca650b65 0x16ca547c69b0546 0x2a3c3274a919346 0x26d43664a8f8d26) (w 0x29de53b83469527 0x2a5609d83170a76 0x1fa254bc62f0d99 0x2a663c587e9904a))) (q (q (w 0xbac277826108c6 0x1d9e3a387669537 0x104c20883ad1351 0x13d42db4a9d83ca) (w 0x1cd43998006953f 0x1a6c252864e8e67 0x5e40df47358d2a 0x2a8e03b81549543)) (q (w 0x1e1a552c7991089 0x1d1c3c6478792ce 0x1eee3a387ba8f1b 0x1f44b3c4ef08c5) (w 0x2aa60bc81b0954f 0xa0a3a3c7470f5d 0x1e4c14147af94ae 0x295e34f85d28f27))))) (q (q (q (q (w 0xa2a3f8c7f10901 0xe841454aab8736 0x26d43694aad8766 0x2136427884c955f) (w 0x2ace3428ab19042 0x1c0c4ad4ab58b72 0x1c3c4ae495b8df6 0x153a4adc95b12c6)) (q (w 0x1d7a55bc5a502f6 0xce255cc7a710ca 0x213c3f34abb854a 0x55c55ec7630fcf) (w 0x2b0635189be957f 0xfb2561c0ad0365 0x2afc4b34ac58f96 0x25a42dc4abf80fa))) (q (q (w 0x2b2632385e4958f 0x552565c6a30de1 0x1cb4003497992f2 0x213c3c4472d8e5e) (w 0x16ca3c4c7630e5f 0x29dc29c4acd839a 0x2b4609b8154959f 0x1f2c3b0c85b0ec1)) (q (w 0x2b561f6815115a7 0xafc32b83c31549 0xcaa552c6ed0de2 0x1cc0ab4ad79572) (w 0x149256dc10b15b3 0x2b7e07f8add8aa2 0x16ca33cc6790b6d 0x10ec2f34ae19036)))) (q (q (q (w 0x2b960c281c095c7 0x552573c6a90a71 0x2bae1f78ae995a6 0x1f42576c07d02a9) (w 0xf1c51c4a499492 0x42c0ab4aef8d7a 0x2bce10d825e95e3 0x3a257ac177035d)) (q (w 0x1a8c3674af7815e 0x218c57dc32915f3 0xca23a0c7410f4e 0x6ca3d3c765140e) (w 0x268c2db40b38166 0x2af40aa48638a76 0x2bf621d852a940f 0x2bfe46e858f11d1))) (q (q (w 0x2bea07ec17701f9 0x39a57dc86b0f5a 0x129c28b4b018116 0x1e0a581c0eb01ca) (w 0x6ba3d8c7b110e2 0x3e40de4b0582f6 0x2a1e543832681f3 0x1b32583c6270d95)) (q (w 0x16ba584c62f0726 0x2b45804b0b89ca 0x2c3604e816c9603 0xba41f74b0f86ba) (w 0x2aae1d38aaa9623 0xb6437689ef0cfd 0x27041944b138caa 0xfb44ed8348962b))))))) (q (q (q (q (q (q (w 0x2c5e210852a93b7 0x2c6634f85510ba6 0xfba58dc5751181 0x175258ec38f0396) (w 0x2c861958b1f8d4e 0x19fa591c07d04c1 0xbec5554a1d943a 0x148a592c411081a)) (q (w 0x177419b4b278ae6 0x118a2eec6bb0dba 0x32c0754b2989e6 0x285e50b86ec9657) (w 0x220a596c0af0365 0xa2a597c07d00ee 0x17a2598c39d075a 0x2af40a74b338842))) (q (q (w 0x1c7c35d4b3588c6 0x27e620f89f8966f 0x1a0a59cc85b1095 0xc419d4b3b908e) (w 0xcea59ec12102da 0x140c2e64b3f824a 0x20c25a1c5771683 0x161c2e5483190b6)) (q (w 0x285e35e8a1690b7 0x103420983091351 0x2d1e27e85ca968b 0x1b3251ec0931479) (w 0x213c4194b498c4e 0x2d2e01985269067 0x14aa5a6c12302da 0x17d435d4b4f8066)))) (q (q (q (w 0x2d4e092833896a3 0x11943428b390fc9 0x10423f2c07b09e6 0xe9c55589a90586) (w 0x104c18389a89673 0x32c1684b55881a 0x2aac59c89a905f6 0x1b7a59ccb55074e)) (q (w 0x2d6638c8b578ae6 0x6ba5adc17906e9 0x18ec36e4b5d82f2 0x2d86092852696bf) (w 0x2d8e365899d0d09 0x2caa5b2c8730ddd 0x13cc2324b678802 0x2dae25980be96d3))) (q (q (w 0x2d8a39dc73b000d 0x1ec2324b638d7a 0x2dbe176888c96db 0xef25b8c0c501d5) (w 0x276437943bd8512 0x2aee55d833a96e7 0x1a123e8c7d30fa1 0x14540764b7589e6)) (q (w 0x2de601b81b296ef 0xcec29384310479 0x2514176888696f7 0x7cc4d4841096fb) (w 0x2e061078b3e96ff 0xa2a5c1c5730a49 0x25b25c2c3af073e 0x1af43774a319462))))) (q (q (q (q (w 0x25241c788b8970f 0x2e2e2b989b09713 0x2e361d383090825 0x25c25c7c3ab0671) (w 0x188c33949718072 0x19ae311866a8ce7 0x19ba22ac41f08a9 0x188c336466f8c46)) (q (w 0x114e20f84528cdb 0x94221ec41d0879 0x84412942518422 0x94e31186708423) (w 0x1932311c6210c95 0x1884324464b8c42 0x1936310864e8c93 0x8ea11ec20f0479))) (q (q (w 0x83c11f423b841e 0x193e38d89e0847f 0x18da31cc6190c71 0x82c12346378c32) (w 0x91e20a842a8417 0x892215c4170889 0x105421442258412 0x10a630d8658882b)) (q (w 0x173a222c61b0cad 0x82411345cf8c3a 0x195e0fa8b00844f 0x296a32cc41d1441) (w 0x7bc5aa46218c42 0x262624689888ce3 0x1f9225fc595097d 0x7bc59c47e585da)))) (q (q (q (w 0x82610489869443 0x1a39cc739000d 0x1cdc00347318e62 0xae39f802a800f) (w 0x3d239bc75501e9 0x1e3c14140f58eae 0x1d563c882828e7f 0xa72141c7950505)) (q (w 0x1e74160429d8f36 0x1d5e3de836e8583 0x12021b7c7bf06dd 0x1fbc240478f8fda) (w 0x1e563f984808f23 0x12023cdc7f50901 0x1fe424f44818fee 0x127e3fd849e8f3b))) (q (q (w 0x13123dec7fd0989 0x20342a344c58ffe 0x151e40785468f7f 0x173a3f6c8290b9d) (w 0x215c35545cf9056 0x1cde43887368d57 0x1efa3dec8710f79 0x219401547bf90e2)) (q (w 0xa76432829c8057 0x1e723abc8650ead 0x2194355479d90ca 0x1d3e427874e8d57) (w 0x1312160c84f0581 0x20943a844c5909e 0x1d9641287648ea3 0x127a07ac82501e9)))))) (q (q (q (q (q (w 0x1f4c3a9449f904a 0x1cfe42e873e8ea7 0x1cc23c7c85d0f1d 0x217c3aa473190be) (w 0x1e4642f87908eab 0x1dfa3bcc8590ef1 0x21643eb477f90b2 0x1f5e42c87da8fa7)) (q (w 0x1a3edc8590fd9 0x210414140079082 0x1e5642087948507 0x1dd23b5c8190ed5) (w 0x20643ee47759032 0x1ce640c87388fbb 0x1db23cdc8190f35 0x1f143d1476d8f8a))) (q (q (w 0x122624480188f47 0x6220ec41d0031 0x121400c441f883e 0x12362468018890b) (w 0x623e2c9090031 0x243c00c47ed91e2 0x1fce48680188fdf 0x123a00cc8990031)) (q (w 0x231c2474017802e 0x3e007848e8feb 0x1fd2009c013091d 0x8342e7448f919e) (w 0x83610687da8b9f 0x1fb23e2c8c90f89 0x23443f747db918a 0x1fbe46687f28fdb)))) (q (q (q (w 0x262200cc8930031 0x86c59047f3890e 0x1fde10d85d88feb 0x1fe610d89fd064d) (w 0x86418d83190f5d 0x11f23d7c32f0652 0x1fee28786010862 0x1fe6502882f0ff1)) (q (w 0x3c00980171225 0x20bc2ea47fd92a6 0x203658f83268fff 0x21b443387471062) (w 0x203e10d86270d9a 0x206643d87bb0689 0x1b7a412c2310675 0x2dd2414c623055a))) (q (q (w 0x11ea415c2ef0c4e 0x27ca420c50f0c1e 0x175c30c82950936 0x110c399484f8baa) (w 0x215e29b853b0a3e 0x108c05584e90f39 0xcea055c6330abe 0xe3c45744e9845e)) (q (w 0x20a436d479d8712 0x167c27e85c29053 0x148c255882890b3 0x217e2b9885d8db6) (w 0x25f43698b191691 0x20ac3138849105e 0x21c6530868490cb 0x1a7c3d588330ba9))))) (q (q (q (q (w 0x189c10d880f064e 0x226628380ec9127 0x224a457c5810dbd 0xcda407c80f0d46) (w 0x1a7c36548938076 0x2316417897d0baa 0x188a463c4ef08c9 0x1b7c19b84af0552)) (q (w 0xbec14548cf8dba 0x4cc39948d1860e 0x24262c58a1291e3 0x138e27184eb0901) (w 0x55a079c0f302e5 0xd04130490d820e 0xbac1f7490f82aa 0x254c468888c930f))) (q (q (w 0x1d9c487498991aa 0x26dc2d9490f8f1a 0x296e18f83449427 0x162c2d94a618266) (w 0x2c6635483449603 0x2c02003c0070eb5 0x12b405f475b8aaa 0x22040f188b09603)) (q (w 0x2c860958524963f 0x112c23a4b398b02 0x2dd635b894696ab 0x1ff25c8c4af0dbd) (w 0x1b7436f84af0ad6 0x2e562be89d49727 0x1ce25bacb751255 0x5c3ed4b978202)))) (q (q (q (w 0xd1a5ccc00f0026 0x23c0764b9b848a 0x20c5b84b9d815a 0x2e7e1ec840e96e3) (w 0x2e8606280af01c9 0x263a478c13711e1 0x209c40d87bb132e 0x187c3668954931f)) (q (w 0x1af45a44ba38c32 0xf3c14187c2974b 0xe421e43cf86d6 0x4ac0d98529095a) (w 0xe0c36086ce895b 0x2e745b889128f87 0xadc15c86ee974f 0x2eae38086dc9753))) (q (q (w 0x18e25d6c1e5173d 0xa5424b878f106e 0x1c2c5cf46398c32 0x2ebe30e85d4973f) (w 0xd0a3d1c7a30901 0x1c08842b7856e 0x4463538344800f 0x1b725d8c4df0fe1)) (q (w 0x12742ec4bb38756 0x190c4d44bb58932 0x187c30d86ec976f 0xf0c36286f09773) (w 0x196e32d86f89777 0x1bb25dec07d08c5 0x2efe2c885b70976 0x1b325d7c619175d)))))))) (q (q (q (q (q (q (q (w 0x137c2314bc194ae 0x2f1607880069787 0x2b425e3c6430479 0x1c41314ad180d2) (w 0x1e241314bc9843a 0x2c5a5e6c1571797 0x23fc5cc4bcf81fe 0x20fe41f844491ff)) (q (w 0x1b725ccc6c50ddd 0xed61da8bd18c86 0x2f4e066850101d1 0x11125eac6fd0dbd) (w 0x2edc34e4bd7908a 0xb7c3cb4bb7881e 0x1bf41da4bd985aa 0x293e5278464876b))) (q (q (w 0x265c3784bdb8b6e 0x78c5d34bdd8f8e 0x2f7e35a892a974f 0x266c08d8abb16f5) (w 0x2f863e883e896f7 0xdec5eecbdd07d1 0x2eee5dd89f297c7 0x1bca569cad302ad)) (q (w 0x2dcc1f64be5932e 0x265c560834496e7 0x1f9c2324ac192ee 0x15f43fe4be78ec6) (w 0x25e64bc834897d3 0x2fae18981ef081d 0xc4c28981ef176d 0x19443764bb78e2e)))) (q (q (q (w 0x14143fe4bed8d36 0x12a421e4bef89f2 0x46c5f8c5250a4e 0x284c4b64bf38016) (w 0x2fd63588b749427 0x28e25fbc6bd1519 0xfa251cc55d071e 0x162c3cd4a939526)) (q (w 0x162c3f84bf98b22 0x28fc1f2458b8b22 0x2f965f2881a947f 0x5524e4c9c90b65) (w 0x189c34247898f12 0x1f4448783ec97f7 0x243e17585b7104e 0x2aaa5fec3330dbd))) (q (q (w 0x19c45108b25059a 0x15742d94a2183de 0xc2417e828a97ff 0x30064b485b68613) (w 0x293c2d74c0382ae 0x5c00987ec949f 0x25dc1a247ed929e 0xfa43518c058f8e)) (q (w 0x18bc55783ee980f 0xf1c5604c09871a 0x2b163b08ac49583 0x302e23d803308e5) (w 0xf1c56087c707d9 0x303e08d8526981b 0x1bb2449c8930671 0x1bb2608c5b3136e))))) (q (q (q (q (w 0x2c40d94c138d7a 0x19042be86da982b 0x306606580e8982f 0x2ab419c4c1b85fe) (w 0x1abc4934c1d8256 0x2fd4610cb75183f 0x308e095833897eb 0x1b744498bc7066d)) (q (w 0x30962658252978f 0x10f2613c06b02a9 0x10fc22e4c298956 0x3ac01680e89857) (w 0x30be25087fc985b 0x260a618c3890d99 0x1aea619c1cd0aba 0x16da61ac60b0e3a))) (q (q (w 0x30e60eb8c3789e2 0x3a4075802d017d 0x24c091816c805b 0x30f627b85ca9877) (w 0xb2c06a4c3f8b42 0x59a06ac1bf037a 0x6a405f4c41822e 0x3ac15080350962)) (q (w 0x133c22a403581ce 0x189c35e8a1c8353 0x24c090816c943b 0x31162b9852a9887) (w 0x14da623c63b0db5 0x268c29b4c498d42 0x18942e949a38b66 0x1af453188729897)))) (q (q (q (w 0x15741ca896d14c7 0x313e045816c989b 0x5aa628c0cb0375 0x1fc0f48c538286) (w 0x1a0c55885b898ab 0x2f1e5e388ce98af 0x316601f85df0479 0x316e0b3805302d9)) (q (w 0x2a3462ec6a11345 0x318638589d298bf 0x1b8253fca7f0da5 0x8dc2f24c638c8e) (w 0x22c0b14c658c7e 0x1b5c2924c67823a 0xe744688a9c98d3 0xec42c089ae873b))) (q (q (w 0xee61dc85b2935f 0x1cea635c6530dd9 0x120442b81350272 0x12fc3de4c6d8fe2) (w 0x265c4b986530882 0x1ef64f7867c897f 0x31621cec39d0ce1 0x234420449ef9576)) (q (w 0x10c42914c5983de 0x31c603c8b6898df 0x1a72639c7e108c5 0x14744d14c758a1e) (w 0x31e62a9858918ef 0x18b4545897f0da5 0x143c2e54c7b8ab2 0x31fe09d853898fb)))))) (q (q (q (q (q (w 0x171a640c389101d 0xf42924c838e3e 0x4240a8403d8a46 0x321e0ec8150990b) (w 0x32262c783c70e85 0x70a331c6630df1 0x29b2645c6f9059e 0x143c2e14c8d92e6)) (q (w 0x4a4219852a991f 0x19842cf86f89923 0x32563848a149927 0x8ea64bc38f14f9) (w 0x7ac0b34c998552 0x32760f5816c9937 0x149a64fc09d02d1 0x169c37c4ca18862))) (q (q (w 0x160437046618cc2 0x191c1d786dc9947 0xec438986de994b 0x1d1c41a4ca78b02) (w 0x32ae0f5840c9953 0xca2516c1e91459 0xd3c19c4cad8f4a 0x14942548526995f)) (q (w 0x32c632f86968953 0xfb2659cc0507d1 0x15d42e34cb585d2 0x32e635e89be996f) (w 0x242a59bc35b166d 0x15c42954cbb8d5e 0x32fe2ba8524997b 0x170a660c1e70b8d)))) (q (q (q (w 0x1e40aa4cc38b42 0x331e2c78cb8998b 0x9ea664c3170651 0x2a7a665c08506ae) (w 0x47c5004ccd83ae 0x33464d48408999f 0x11e2669c54b0a49 0x8142e34cd5889e)) (q (w 0x72c1f44cd78e32 0x286a66dc38f19b3 0x15d42e44a1b8a9a 0x7fc1d481ae99bb) (w 0x3386218852a99bf 0x1712671c2af0c95 0x1c642614ce58b42 0x33a62cd854e99cf))) (q (q (w 0x33ae26484cb0df1 0x14426680e301a9 0x173206ac1bd02ca 0x128429140e38942) (w 0x33be10285ca99db 0x6c2678c1ed0b99 0xe3454b41b18162 0x2a5e65d8910871b)) (q (w 0xc5c65dc3c70689 0x192a67ac13b19e7 0x128c6764cf7855a 0x33e61ad86ba99db) (w 0x1bca340c84d0d01 0x47c29249bd937a 0x33f605880ec99f7 0x132c34a4cff8a1a))))) (q (q (q (q (w 0x10c42394d018d3a 0x3416224847a9a07 0x11d2683c1d307d1 0x51c29e80870992) (w 0x179c64c85e29a13 0x342e287847c9933 0x1a12686c1171941 0x59a687c6e10c4a)) (q (w 0x2740b54d1183da 0x34560bf83749a27 0x11d268bc38907d1 0x4ec4e74d19811e) (w 0x34764c983469a37 0x347e2bc80b10359 0x200451a85ad14a9 0x94a51ac3c70d7a))) (q (q (w 0x8c419b4d21858e 0x279e17a89e69a47 0x11f4268805708a9 0x15042404d2588e6) (w 0xf344f94d27893a 0xfc11d4d298796 0x1794695c5e3054a 0x34be3878c469a5b)) (q (w 0x3e2698c3a50dc1 0xdcc0c240f981ee 0x13dc281801286e7 0x4ec4c983449a67) (w 0xa2a69ac97312ee 0x1b6c156837186e2 0x3c3f64d378dbe 0x1cec69347ed929e)))) (q (q (q (w 0x1b3c19486cd004a 0xdcc0de494f864e 0x34e608b85269a4f 0x28a635e83951451) (w 0x275269dc3930d9d 0x2e6c11349d58ae2 0x1e4c39c8779027e 0xa643694d3d8f2e)) (q (w 0xb3c26c866e9a7f 0xe4c69f83268cdf 0x288a69fc97d140a 0x232a6a0c3c70b1e) (w 0xe3c54648cb8d5e 0x4b42744d438aba 0x145410180ea89d3 0x27464e885369a8b))) (q (q (w 0x2e3a6a3c07702ad 0x8dc5644b8f824a 0x232e46588d29a93 0x1bba469c1d1153d) (w 0x1e126a5c3c714a6 0x163c37647ff8ffe 0x1eec1a34d4d8d7a 0x35461a78c349a9f)) (q (w 0x348a668c1eb19a1 0x55a6a9c34b0736 0x194433e4d558392 0x356625285e29aaf) (w 0x188a507c377141d 0x32aa6adc4b3055e 0x2740b24cab86ae 0x357e26485cc9abb))))))) (q (q (q (q (q (q (w 0x2efc25c86a114d9 0xd5c048816c8973 0x173e20d85ce9ac3 0x338a106c41b0419) (w 0x1c046524ce38966 0x21663848858994b 0x2cfa68fc1fd1a3d 0x15ac3f94d6386aa)) (q (w 0x2dee00a8b7a8fe7 0x217a31cc67b0c71 0x74c51c485f8dfe 0x30261738c089473) (w 0x12fe2708595097d 0x2232487c1d9121d 0x2e5a6b2c8e50136 0x27fa5cbc8cb020e))) (q (q (w 0x21f444d49ff8b02 0x356c0d9487d965e 0x88c1954b2f8dc6 0x2d844f78b3e9acf) (w 0x23ea4f7c355024a 0x25cc68e4d698d5e 0x14442e64d1d92ee 0x35b61aa86ba9ad7)) (q (w 0xd0e1b5836d0685 0xfe01f85df0879 0x30926b7c13b02a5 0x4d429b4c25858e) (w 0x15d40ff85cc9ae3 0x165a6b9c7210a1e 0x174a2cbc791102e 0x1e4635284230c52)))) (q (q (q (w 0x205e09e831f068d 0x5b2627c121189d 0x24464e4d75840a 0x1ff26bbc34d024a) (w 0x14a26bcc5a70b4a 0x1214246841d0b0a 0x32726bdc20f024a 0x332c6bd426d84da)) (q (w 0x332e1d483ab1aee 0xffe1ff826702d9 0x9ec665809d17e5 0x4941a683ff0462) (w 0x2cfe1a68b3e87ff 0xd3409282651939 0xd345a94ccb967e 0x35dc13683fe9aef))) (q (q (w 0xd340928b3f1996 0xc5c1c48a3484db 0x28d66af85c687ff 0x15e628485790b91) (w 0x1fd259fc6a118d5 0x30141f34c6b905e 0x332e1e38317180b 0x6bc16582ab06e1)) (q (w 0xb2e0df89eb035a 0xdc608d882517e5 0x175424d862b13e5 0x346224dc8cb0bae) (w 0x164c37648258866 0x1f7c2154d198d86 0x164c2ca89f28fbf 0x1f441f34d5f9196))))) (q (q (q (q (w 0x12542d94d7b90da 0x232c5524d7d8b6e 0x1ebe46587ae954b 0x1cb2427c8cb109d) (w 0x232c398472d9196 0x1cee465873a8e63 0x1ce2399c8cb0e65 0x232c3cb47399196)) (q (w 0x1e6646587988f2f 0x1cfa3c9c8cb0f25 0x232c3aa473f9196 0xa0e46582828eab) (w 0x2eea42bc8cb10ad 0x232c4f94bbb9196 0x2f664658bd893e7 0x2f12003c8cb000d))) (q (q (w 0x232c1e74bc59196 0x23c646588f0879f 0x34a2636c8cb18d9 0x232c4a74d299196) (w 0x232e4658d3c929f 0x22e269ec6b111b9 0x108c2e94d7f999e 0x194c4a24d8193e6)) (q (w 0x44c08e89129b07 0x1ce43c0820a9b0b 0x204e3ca88128f03 0x21ea6c3c7390f2d) (w 0xa7c34b4be197c2 0x1ce43bd429f8552 0x1654379477b844e 0x28662778a189b13)))) (q (q (q (w 0x252a6c5c4ef0d05 0x363e3568d8d8d5e 0x2f626c8c73b0901 0x2f661f483ef0782) (w 0xcaa5ffc1d317fd 0xab40d94d938436 0x20442b04d95855e 0x943bd48118f1e)) (q (w 0x103a3bdc3270652 0x310a6cbc2ad0546 0xa241dd4d99869a 0x16243f843bb850a) (w 0x48c2954d9b8b1a 0x4ec1a24d9d8866 0x86c1314d9f862e 0x254e35789529b43))) (q (q (w 0x368e3f887d70855 0x36960b580f702d9 0x369e09e813f1b21 0x27ca599c2131665) (w 0x27bc35d4da98c5e 0x36ae0918d7493df 0x17326d6ca3b04c5 0x28ec1934daf840e)) (q (w 0x36c610d831704c6 0x14ea6d9c13b1a39 0x1cec3ef4db58276 0x36de313867e8fbf) (w 0x31fa6dcc2130bc9 0x1aaa6ddc3470d52 0x10ec0204dbd841a 0x10ec2f44dbf815a)))))) (q (q (q (q (q (w 0x370e09e85369b83 0x30326e2c5750b89 0x30362c781d90276 0x175258ccb1918fd) (w 0x27ca14bc2970536 0x27341f34c7f857e 0x8943bc87929b8f 0x1de64a98942844b)) (q (w 0x21124a1c07d04c5 0xc941f749538f32 0x264c40c86f29b93 0x163c09d83c71912) (w 0x1dbe277876e9b97 0x16ba6e6c43d0a45 0x37462778dcf8b1e 0xfba6e9c11f02cd))) (q (q (w 0x18a44f949c99392 0x2b4c1f74dd58c56 0x1d0c4c9881895a7 0xf1c09d8cb91033) (w 0x27064e083269baf 0x2d226ecc21b064d 0x84c2f44d7b9af6 0x37761bb83289bb7)) (q (w 0x6ca6dac58f1b69 0x42c20a4ddf87fa 0x20de39f8836882b 0x378610b82df04c5) (w 0x17126f1c07d08c9 0x9143994de58a22 0xbac1f34de78f26 0x4d409c873a9bd3)))) (q (q (q (w 0x1b041c086cc9bd7 0x37be32a87929bdb 0x2b326f8c1d91a2d 0x110c3994acd8aba) (w 0x37d616e87969be7 0x4ec02480471b75 0x37de3aa877c9b77 0xf0c3cb4df98416)) (q (w 0x4a457e4dfb8792 0x37fe28a86989bfb 0x43a700c13f0e65 0xc9a087c72d0eb2) (w 0x1d1c1f38a7304ae 0x1a123acc7d10f76 0x13bc2d74e038536 0x381e0fb8dd29c0b))) (q (q (w 0x6f265ac1db1969 0x85c3cb4e0980b6 0x4e40a94e0b8f36 0x13c1304e0d80d2) (w 0x1cea130c42b0092 0x1dc1314e0f827e 0x384e027825e9c23 0x253270ac6c10d99)) (q (w 0x5e40dd4e178cfa 0xe6414187c09c33 0xe6618e87968507 0x98a3e0c37d1c29) (w 0x18270ac01f004a 0x120270dc0c500fe 0x1bcc37884bd0d86 0x387e32a86f29c3b))))) (q (q (q (q (w 0x86c18b82150411 0x388606280608413 0x388e362836b0de1 0x3896220879b0b9d) (w 0x27b22e7c5cf10a9 0xb643c9485583f2 0x1b642f44e2785c6 0x38ae35186ca9c53)) (q (w 0x384a42ac57b10a9 0x11412f40498092 0x1260248539009a 0x38b610a8391065d) (w 0x118207ac13d01e9 0x173a717c44300da 0xa6413145cf8dce 0x38ce26886929c63))) (q (q (w 0x296a71ac5ef0bc5 0x191c11d4a5b827a 0xf4e3bc83d29c6f 0x1962145c7790515) (w 0x1de44d446598ef2 0x2a763bc8a9c9353 0xe9239ac7790e69 0x1de455643a58ef2)) (q (w 0x29663bc8a58955b 0x2cc2555c7791555 0x1de45474b318ef2 0x2d163bc8b44951f) (w 0x2dfa338c7790ce1 0x1de45c24b7f8ef2 0xe8e3bc83a2970b 0x3a592c7791649)))) (q (q (q (w 0x1de4468400f8ef2 0x4e3bc801291a3 0x2eda00bc779002d 0x1de460e4bb78ef2) (w 0x28863bc8a20983b 0x3162184c7790611 0x1de41ce4c598ef2 0x34de3bc8d36873b)) (q (w 0x34ca4f3c77913cd 0x1de46984d338ef2 0xb2e3bc82ca9a63 0x34a23bcc77919a1) (w 0x7cc44e429b8536 0xbac3424cd183d6 0x38ee1e287969c73 0x1f6a2cbcd290b2d))) (q (q (w 0x36543114e3d822a 0x36560d986e10966 0x3c00b80130fdd 0x7bc0f2887e9c7f) (w 0x7cc45b4b1f963e 0x19c2314e4183ca 0x390e098816680cf 0x180c116863f0bd5)) (q (w 0x11602284628c7f 0x198a722c9e70821 0x391e1d1866387ba 0x70a724c3dd0515) (w 0x349e0a180d11a4e 0xc9a725c3890da5 0xa3c1f34e4d8d46 0x1e5a147c3270ef6))))))))) (q (q (q (q (q (q (q (q (w 0x1b3a727c379070a 0x75443f4e519c9a 0x394e221853890ff 0xf6c37c866f0385) (w 0x322a72ac28b0d66 0x394a1eece5507ba 0x7b445b4c8b827e 0x183c63a4e5383c2)) (q (w 0x1bf47238bd49cab 0x391e31385d897ab 0x55272bc0cb01c9 0x5e4145406580ca) (w 0x6cc0d780af1cb3 0x5dc1654e5b874a 0x397625284768597 0x397e287860f0d35))) (q (q (w 0x296c730c2bb0415 0x1640df4817902e 0x183c6928e5e9cc7 0x279c13e4d25861e) (w 0x354e1188d530c12 0x26a2165c1410595 0x32ae65584130602 0x9cc13d8603047d)) (q (w 0x399e32a86ee9ccb 0xc9a00ac0150595 0x13f42e442998532 0x39a632a867e8597) (w 0x1a0a735c309081d 0x9c4634ab19562 0x19be33781c09cdb 0x23aa737c6fb0dbd)))) (q (q (q (w 0x8b45644e718d5e 0x39d60a189129ce7 0x142c3fe4e778282 0x4ec0a84e7989fe) (w 0x39f62d087fc9cf7 0x223273fc6650d31 0x1544894e8181d6 0x2e860408ba09d07)) (q (w 0x31ce25f844118e5 0x70a742c715188d 0xe8c69142c5858a 0x348e13c827d0586) (w 0x269a743c1fb0811 0x1aea744c0850286 0x3a363068e8b8e36 0x33c252bca57160d))) (q (q (w 0x33c641486db094a 0x348a747c7d110a5 0x9d2506c231141a 0x39a2691c24b05ee) (w 0x1c3c35d4e699752 0x2e861818ba09d23 0x1c1e47d87071295 0x179c2f2842f19ed)) (q (w 0x8c4308864f066e 0x36a63168da89d27 0x357a74ac7111385 0x1747044e978c6a) (w 0x3a6615e86ee9c13 0x55274dc5ed128d 0x1e41778e9d958a 0x2f9e5f381549d3f))))) (q (q (q (q (w 0x30aa74fc1d51d3d 0x167c3fe4c2b89ba 0x191c4d44ea18b36 0x54a751c6dd081a) (w 0x131c22a4ea580d6 0x17b2753c47908fa 0x7544464ea98ca2 0x3ab62218d909d57)) (q (w 0xa3e3e88747051d 0x3abe2fd86111231 0x842758cab902a1 0x6d40d74eb38586) (w 0x3ad632989f2836b 0xf3a75bcce30365 0xf3e6cf83470576 0x353241bc8370c6d))) (q (q (w 0x13d42dc4eb98ca2 0xf6c5504ebb83ae 0x3af627e87fc9543 0x3afe53e8999198d) (w 0x1732337c6b30cdd 0x286c3374ec18a12 0x172c2518ceb0ffa 0x168c37c81f30b8e)) (q (w 0x166c3fe466f87b2 0x3b161ae8e8c9d87 0x6b2660c5a31981 0xd744e14ec782f6) (w 0x18342fd89449d93 0x3aa621f8ea89d97 0x3b360ed82ef07d9 0x89a767c0cd01d5)))) (q (q (q (w 0x3b46194832b070a 0x13d40ed89cb1d99 0x1c642c789349d9b 0x3b4e36389031372) (w 0x3b562b385770ff9 0x247a76bc4cb0ff9 0x38ea76cc9351686 0x26a47224e3b8782)) (q (w 0x7ac65583af073e 0x391632286da9957 0x2a7a542c3bf1509 0x50c3ed4a9f83b6) (w 0x3b2448c47db8282 0x1d740a84edb9142 0x3b7e1d286de9dbb 0x14da104c2190411))) (q (q (w 0x1e1c1314a7794ee 0x9142218ace8f0f 0xde01b81aa959f 0x29d2770c05b08a5) (w 0x3b8e33484d509b2 0x24da772c4f116d9 0x259a773c5f50bfe 0x21c71e4ee980f6)) (q (w 0x310c3ed816b02ce 0x2a8e0eb8aa28fb7 0x37da6a3c1d71a8d 0x54a6fbc20b043e) (w 0xeac5e34bcb9796 0x1fd25e3c713069e 0x17b2507c32f141e 0x8241954e3d8cba)))))) (q (q (q (q (q (w 0x3bb655c81529dd7 0x1a6a777c2a50475 0x33c1454ef18cba 0x2ace5598dd09de7) (w 0x27ca39ec6250e79 0x38dc2f34ef58caa 0x21c4894e378bc6 0x10d411c85e69def)) (q (w 0x3c00987c4886b 0x112471e47c5802e 0x29be2178a6e9c7b 0x247a778c4f91de1) (w 0x2caa2fac5f50bee 0x10fc6464b2b85fe 0x5ec05b87fc991b 0x3bda05bc1af0366))) (q (q (w 0x2b2c1954ef78126 0x3bee33286929df3 0xfa4565c9d91595 0x2d7a77ec3c71002) (w 0x17fc387863b1a5a 0x3bfe0e588b69a5b 0x3aa22b7c56f0dc1 0xf6c7244f018482)) (q (w 0x3c0e2f785e49c93 0x393a782c4f71985 0x200c0244f078e72 0x195475a40498f0a) (w 0x19142c186da9d6b 0x3c2e35788a09e13 0x96c06080d907d9 0x25dc39782c10f8e)))) (q (q (q (w 0x19541218a7b0f6e 0x1ce43998e4f0e9a 0xc94060c3c705d6 0x96e034815481b3) (w 0x20a2160c1d9157d 0x5d23a6c6db094a 0x194c59d41758a8a 0x393a2a2c4e1097e)) (q (w 0x2a644634abf85ba 0x3b7a54cc01f1c2a 0x2c425a4b3b8af6 0x191421785830a0e) (w 0x3b0e76185c68b07 0xc9a786c9cb07dd 0x4745614f0f842a 0x2b2e5658a889587))) (q (q (w 0xc5c1e38dc70651 0x3c4e03f89129e23 0x2c02567c13f159d 0x17dc71e4b018072) (w 0x215638a88549c7b 0x344a78ac2031bc9 0x1c6c63e4d1386ba 0x1f7e20b87de9e2f)) (q (w 0x354a07ac31f01e9 0x3a547494d538696 0x32ae1ab8caa9d27 0x38926d1c4171b45) (w 0x44693441b8836 0x199e3338ee29a4f 0x37526d4c6191b51 0x1c343374dd58c32))))) (q (q (q (q (w 0x1600288168cdf 0x3872386c4e118e5 0x2ee45524817882e 0x126e5d7849a954b) (w 0x188a5d7c3b71845 0x10f436f82ad13c2 0x12ac35d85db007a 0x1c442b986db0a46)) (q (w 0x3d628f80f4855b 0x2e822edc3531d25 0x187420d4ba183c6 0x18762458d268837) (w 0x205a00ac1130029 0x1f46b748179772 0x16742b385c298e7 0x30fe0f68c3e9a4f))) (q (q (w 0x11ea6b7c59d1cf9 0x194c3ef4e1d810e 0x38962d18bd48fbf 0xdd25c8cb910db9) (w 0x72c0a84e7d8306 0x10a64a984289d27 0x3be24a9c17b037d 0x1e143c18997140a)) (q (w 0x3b0e51a8ec29d2b 0x3b0c76a859f1879 0x24d437f891f1db2 0x2b2e56583e8987b) (w 0x3b0e0e981d91121 0x3b6603b81d51d39 0x1722771c08b02c9 0xb1453a4ef989fe)))) (q (q (q (w 0x3b546b78b46858b 0x14246b745778aee 0x7b42bb85cd0b8e 0x79c6b785c88aef) (w 0x1ede42687b69e33 0x25cc3b08dbb02a9 0x36ee3e387cb12ee 0x3c6e17382dd0f31)) (q (w 0x339278ec9710365 0x34ac7814ce589ee 0x3c7e227841e9a57 0x1b7a790c2bd0f01) (w 0xde43bd4f238746 0x27448e42818502 0x2efc4dd4f25914a 0x35f45dc83d70dda))) (q (q (w 0x1064350882710f6 0x28144178a0e9377 0x262c0a84a0f8436 0x27ca4c5c51f026a) (w 0x150c29a4bbf9a32 0x31ae5028c6a9e4f 0x14dc4e8851f0fbd 0x15cc3a685cc9e53)) (q (w 0x3cb65ca8d6e9e57 0x291471b803b1889 0x1712622c5f10862 0x1abc4774f2f89fe) (w 0x2ac655885b69e63 0x542799c1191401 0x197c34d4f3592d2 0x38dc01d8b789e6f))))))) (q (q (q (q (q (q (w 0x16042f88431148a 0x2d0c6b785c69c6f 0x240c49a87191366 0x283e507893a9687) (w 0x13cc34286250db5 0xbf42074f3985da 0x12e625c85b69e77 0x224279ec499048d)) (q (w 0x12f463f4f3f915e 0x3d060f38de498ff 0x37ec1f48abf07d9 0x2b409481b2957f) (w 0x3d1606681c29e87 0x17c45224f478b42 0x3d2e26480ea9e93 0x2fa27a6c0cd0386))) (q (q (w 0x72c45e4be98ad6 0x3d46273867c9e9f 0x36527a9c4530bd9 0x3d562b981e70252) (w 0x2b8a7abc2e71bf5 0x145479b4f598466 0x3cde38a8edf0622 0x3d6e1bd838b0f2d)) (q (w 0x3d5e1f48f5707dd 0x18a421184e7093d 0x147436185469ebb 0x18a47a845478b26) (w 0x1e5a7a8cd190902 0x27f27afc37f0722 0x27f61118d67084e 0x215c28e87910fe1)))) (q (q (q (w 0x163c25f87918a6e 0x399c7834f6192e6 0xcac1f186a30636 0xefc5ad43e3865e) (w 0xb9c14583a507ce 0x3b441138d230646 0x1cb41f187770426 0x89e73985d104aa)) (q (w 0x2afc7ab827f1c9d 0xf8e2ce854e8647 0x1e023bbc3190651 0x3c044e84abf8a3e) (w 0x393e6da8d1d1a47 0x34c40bc81b10c45 0x6c618182f70516 0x244c57ac11915e9))) (q (q (w 0x3d540d88273049a 0xca419583770426 0x23541b1888d117a 0x15cc2fd85f90be6) (w 0x244c07782269a63 0x9e413e824d0362 0xcac1bb82131e86 0x25644a881c70652)) (q (w 0x1abc46a85731e6e 0x6c608c891281df 0xd8c44680ef1179 0x1f1c43d8d310d5e) (w 0x1ecc4bb87bb140a 0xc5c54b8cf31d26 0x5440e3815300c6 0x1abc48140ef8276))))) (q (q (q (q (w 0x1cc03c80ef044f 0x3be09d815300d6 0x1d744bb8cf3044d 0x24d2077c13b01de) (w 0xd8e09d8c870d5e 0x347429b83cd157d 0x4ec54b89731a6a 0x39ce1b18226957f)) (q (w 0x163c6da8ea913a1 0x90448188f70bf6 0x25cc4cb834719e6 0x3bc739875d12ee) (w 0x2582077c3170276 0x39ce35785fb8d66 0x3be35780ef0bf5 0x171423e842d1add))) (q (q (w 0x247c4468d310a22 0x28141b186af0ae6 0x3bc18b8cf30f66 0x71c0a980631d26) (w 0x39cc09d815103aa 0xd8e67985fa81df 0x3bc698c75d12ee 0x393a077c6af0276)) (q (w 0x163c09d8973132e 0x3be07782269c9f 0x89e3dd887b0de1 0x1e040e0816f01e9) (w 0xd1c2c389a90196 0x1e943d68977157e 0xebc5c28ddd0566 0x2a5c46a888d16b2)))) (q (q (q (w 0x5440e3831704aa 0x1ac03980790276 0x3b46357813b02a6 0x1d7c5028ddd0dbd) (w 0x1c642b983171da2 0x37745a1891e9bbb 0xf842d586af0ae6 0xb4472c81c09bbb)) (q (w 0x355a72cc4cb0992 0x189472785ed108e 0x145c2b785fd089e 0x1c5c4ac8e590026) (w 0x3ac36f80b109ba 0x2e8406289a901ca 0x2bd41868913049a 0x22341d885811e86))) (q (q (w 0x71c0e681d7117a 0x4ec0a9815100c6 0x15be6ee893511aa 0x13c49d8d67157d) (w 0x393c68e8db50be6 0x1d7c3ae8a0512e6 0x4ec49a858f0ade 0x17ec6ee831704aa)) (q (w 0x3be79880ef0d5e 0x247c6228d931275 0x1ee4502876518e6 0x15be47283170f66) (w 0x321a1b1c13b06c6 0x240c1b189351a62 0xd8e07786af0276 0x21346228f39123d)))))) (q (q (q (q (q (w 0x54c3af8763141e 0x2624184807712b2 0x26cc36f8411073e 0x4ec2b78d9f077e) (w 0x1c642d588e507c2 0x3baa2b7c8d50ae6 0x163c1e585370a3e 0xc5c1a38245152e)) (q (w 0x25cc6cf85fb141f 0x1d7c3ae8a0512ee 0x36d25d0c9510276 0x1e944b989971e52) (w 0x24ec4ac821b0656 0x38dc4b087171da6 0x22f41d889af073a 0x71c0e6891f111a))) (q (q (w 0x31cc7068aa300e2 0x24d45d0815302a2 0x235447283650ade 0xf8418b80ef0276) (w 0x22ba077c6af06c6 0x3bc79843638762 0x15be027853a81df 0x3cfa077c0ef114d)) (q (w 0x3ba5d0c377070e 0x160476f40ef8d5e 0x321e0f388b0988b 0x2032698c0ff1705) (w 0x5c20e480d8436 0x10ec21b848f0026 0x3fc50088bc9aaf 0x3ab2077c0ef0212)))) (q (q (q (w 0x377623284630846 0x105e20b84190a69 0x274442b84bd107d 0x110c4b744198a76) (w 0x1f54123483f80d6 0x2c5e58b8bda9c1b 0x20fa12dc13904b5 0xafc1eb483f8272)) (q (w 0x106620c89d10a6e 0x3502077c0ef11dd 0x8544654e378276 0x13c6da48cb8436) (w 0x4ec4b98d1d157e 0x15bc55f4e598b1e 0x15be4b9813b1a3a 0x2b82077c6af01dd))) (q (q (w 0x37241314abf8b1e 0x1d9439787cf15c3 0x372617581550ec6 0x33cc6448a531445) (w 0x2cba756c58f078e 0x265c20c4ed183ca 0x754662441992e6 0x10643ae81549da7)) (q (w 0x2a5c18b88ca9dd7 0x372603e8dc89197 0x2b863e8878d15c1 0x209c55385330b6d) (w 0xbac6e48ae10fd6 0x2a9e03e84ef03b2 0x39a570cc0102a9 0xce21e80390066))))) (q (q (q (q (w 0x14da033c4f300cd 0x3c1e2c98dc98a3a 0x37ba087ca97021d 0x139c34286830c62) (w 0x370a318c7f11c4e 0x78c72d4dc38a3e 0x16dc3ad8bb09cb7 0x87c3c94bb19afa)) (q (w 0x3cc607788a69e53 0x1b429d804d1535 0x9c54c4a9b8886 0x9047548a6c9533) (w 0x265c51b83d70de6 0xf1c2c7897712e6 0x3640e983ea946f 0x151409f80f1021e))) (q (q (w 0xbac1e38ead1532 0x366277858f152e 0x29ca754c6af1e61 0x3c32798c3cd0486) (w 0x1b7a786c4ef05d6 0x3140734f37970a 0x39e40b783e29e73 0x31407586c506de)) (q (w 0xb9c3be888d0eaa 0xad410582d305de 0x25dc3e48a7b07ce 0x33243d28a050f52) (w 0x25644a882550ae6 0x25841e383170086 0x57c48989e3070e 0x45c091811f02c2)))) (q (q (q (w 0xd8412a8ea901fe 0x269a105cb8307c2 0xbac78842b5810a 0x22f41c382b511ca) (w 0x47c4b089591226 0x344407f81170246 0x392105cea90416 0x33b46b742b5818e)) (q (w 0x81438c8cd70b9a 0x82c75485731206 0x48c73a420b91de 0x3aa45c1836f822e) (w 0x1284265801287c7 0x82e1f1820a8efb 0x18c21f1c13f1735 0x14bc2e747a98a8e))) (q (q (w 0x1b145cc83450de2 0x265c10487390796 0x24d2297c31707c6 0x1074593420b8416) (w 0x4c0078017091e 0x173451a87f30a12 0x123e38a857313da 0x3aa410585cf83da)) (q (w 0x1fe45e7832e8417 0x278e3cc8bd68ff3 0x2e6e082810d0e71 0x24d25e7c63b1e05) (w 0x28ec197420b8416 0x59c03180ff04c6 0x1abc1054a3b82d6 0x2e6e5cd8f5e8417)))))))) (q (q (q (q (q (q (q (w 0x37625ebcdc71bb1 0x93c2f64cd7862e 0xe1c4b286de9a23 0x4346b3496586ee) (w 0x39d62b585229b8f 0x169c6bc8be91c89 0x54455c8cc89c8b 0x1e9e3d381509e7f)) (q (w 0xc5c09d81cd0212 0x1a6426481c29eab 0x2fa436c866501a6 0x6ec2a681849eaf) (w 0x45c20e80cf0386 0x3d8e291803d0a4a 0x28144b989930651 0x3d960a8875f0eba))) (q (q (w 0x32ac7b3cf55114d 0x13245724f6991aa 0x3d5c06986990282 0x2b962b58be90db2) (w 0x23546ce8e771ec5 0x18ec2f78d2a9eaf 0x11042aa8ddc9a57 0x3b9423185b1084e)) (q (w 0x3d8a6eec07b09e2 0xb4412083470262 0x22340e88ddc9dcb 0x208c6e18ee50196) (w 0x1eb44bb89730fce 0x24ec6ec87a50f56 0x2b947ab891f1a56 0x23947b381eb062e)))) (q (q (q (w 0xc2432f89a91ed2 0xebc1cf8b85117a 0x244419083770762 0x25842c788d512a2) (w 0x103c5e889a895cb 0x29040e14bd183d6 0x29060658f4d0376 0x1982695c13b1545)) (q (w 0x1e448f43db87b6 0x2fa42614ee5911a 0x2fa41ed828a9eaf 0xed46bc8bd50cc6) (w 0x2e3a1dac8d5182e 0x154426143db869a 0x5543b388270b62 0x137427c850110fa))) (q (q (w 0x147c6ee45b18276 0x1d9c4c687e7104e 0x2fac0aa888d0ec6 0x17d449d89a900fa) (w 0x1a6434d863b0c86 0x73446a89511222 0xf46148522971f 0x2334184403d8db6)) (q (w 0x104446689a897ab 0x2f561d7839f17aa 0x2f5436e868b0825 0xd6c35786bb03d6) (w 0x37763548a6c97ab 0x1d745028d671cb1 0x73409d81510ebe 0x22b447088950212))))) (q (q (q (q (w 0x364a44ac31711d2 0x238608481cd1d62 0x34d2758c9371172 0x28144bb8973141e) (w 0x3ac2507c75f0eba 0x2254785813b0d5e 0x34b45ea8363062e 0x2f5668e8edc912b)) (q (w 0x31ca503ca0708c5 0x283e09d858f141e 0x2f1a4f7c35513dd 0x35a41d5834f0bba) (w 0x2f1e102848e8bbb 0x2e6a696c4210fed 0xc2473f4edd87c6 0x136a73fc39f170a))) (q (q (w 0x95c4274f6381a6 0x164c1f286a7063a 0x1f3c1a283490b2a 0x1d9441789771a6a) (w 0x72c749875f0eba 0x175a12bc3c70276 0x19821f2c21d084e 0x4ec79f45d787b2)) (q (w 0x213e0e48cc48cc3 0x33c26c3c31d1b0d 0x1fc15a4cf18ae6 0x13dc2e142b5891a) (w 0x3de07b812e9ecf 0x367a7b4c5030b85 0x2b5c6394b15962a 0x3dae694834495af)))) (q (q (q (w 0x3d927b6c3591385 0x13f46614f6f8b0e 0x2ff62b98bfc9987 0x2c9a7b8c573188d) (w 0x3fc0a94f739aae 0x25cc21f8b189eeb 0x9043ae85ed12ee 0x2c6609d897902aa)) (q (w 0x22e27bbc2fd1709 0xddc1c386df0b02 0xb27bcc8e31bb2 0x22827bdc28505fe) (w 0x3d6a7bec8b9039a 0x1e6c7918bd90566 0x35f426f85510aaa 0x3dfe0e985b70b66))) (q (q (w 0x16e27c0cf5b17b1 0x3e162728f838ab6 0xf147c3c2d507d9 0x18e41314f819f02) (w 0x87403a85d908ca 0x1e6c2118e2f0e72 0x18e6066802c8bb3 0x3e1a778c5f71de1)) (q (w 0xaac0164f878792 0xbfc1454f8981d2 0x39ee0e68e7a9f17 0x43a6cbcd970c45) (w 0x4942944f8d9b86 0x19dc18c8bbe9f1f 0xb644068dd90c52 0x7dc6ca480d85c6)))))) (q (q (q (q (q (w 0x2efe1d88581023e 0x2ebc09584071b29 0xfa41738e3a880f 0x13ac7c142e787de) (w 0x158e40985629f07 0x204e0c98191065d 0x58a7c8c3e30e65 0x109c4634f9380fe)) (q (w 0x16046ca4f9580ea 0x3e660388dea9f2f 0x383e20b8dc31c1d 0x156c2aa84811ec2) (w 0x105c6e884bf1f2a 0x3e6e4cb8bb912e6 0x12e2486c0711219 0x101a25cc99712e6))) (q (q (w 0x255a203c3b10b02 0x32c7bd4f9d9772 0xbfe17f8cb09ef7 0x32c61c582df07dd) (w 0x3e7e37682bf0889 0x376a7d0c11f0a55 0x1a1413184210c4a 0x2db6176807b16da)) (q (w 0x16dc2d9855509c5 0x27f608689fc9f47 0x11f23c8c4410f21 0x3e96218809d0c12) (w 0x385a700c13d1c01 0xb9a70bc6190c36 0x8c1234fa79eb6 0x22e2011c46308ba)))) (q (q (q (w 0x23ec46681d3188a 0x321609d8c849f53 0x3eae08581030e75 0x28327d6c4fb1d9d) (w 0x3aa44504a0d8c12 0x10c478f84789f5f 0x3c7e7ac809d1a1a 0x128625284a10bc5)) (q (w 0x83e7a4820f1e3d 0x3c7e450826d11f5 0x4a1ebc3d714d9 0x11e42638455172a) (w 0x10c404e8fa51cea 0x23660f988d89e93 0x3d6a7acc1f10b91 0x15c2394fb1972e))) (q (q (w 0x7cc4f64fb388fa 0x6609680189f6b 0x3ede27c8505001d 0x3e9a6b8c51f1ae1) (w 0x3e9e0e58e93172e 0xa027dcc5731d09 0xbb470842818632 0x1e463c8853a9c23)) (q (w 0x1ce27ddc57319cd 0x2cd256ccb9715b2 0x3c40874b3589e6 0x370611c8dc09f7b) (w 0x3efe38787171205 0x23ea7e0ccf911f5 0x251c7e08fc38e26 0x3f0e7e189469f83))))) (q (q (q (q (w 0x2e6e6c98b9b1bb1 0x74c1e383871505 0x237c57f88e9115a 0xe1c0e98a8691d3) (w 0x24dc45c821b1f8b 0x23a44a583c71262 0x1544475852d062e 0x251c356803d199e)) (q (w 0x1d406048e99f82 0x4f42a28f1104c6 0x3641758e95027e 0x163c10d83c71d5a) (w 0x250449b894b128a 0x238c4758a971262 0x251c37d870f1232 0x3067e0814911d2))) (q (q (w 0x1c3c356889511f5 0x24c406086130c2a 0x1ab430a40d991d6 0x29ac4df48e98182) (w 0x1e943d589971066 0xc5c3128f791d2b 0x3ea45414f798436 0x15442c083770776)) (q (w 0x3de41f086db0dba 0x24dc4a583c70b1e 0x1c3c47588e31262 0x36406086150c26) (w 0x4ec75840c191d2 0x24c447d88a1135e 0xec476840d9862e 0x225407f8eb10b02)))) (q (q (q (w 0x252c4508a0f0276 0x251c498894111f6 0x238c48c831701b2 0x3664758fc30182) (w 0x3ab230ac6ad128d 0x252c45088958276 0x30406c86151262 0x2a9c16040c191d6)) (q (w 0xb0639f879e81b3 0x22f431285810db5 0x1e7e388803c8c2b 0x3060608573128e) (w 0x4941aa8c690671 0x32244cb8d4091d3 0x1ab40aa894b0eba 0x22844ff8f7d0276))) (q (q (w 0x2eea4d7c94713de 0x26bc2ee4aa789be 0x27bc450807d1262 0x177606088e3128e) (w 0x23a41758c0d1141 0x1bec387894b128a 0x24c447185dd1f86 0x177648c80c1128e)) (q (w 0x251c1568bfd1705 0x251a060c5dd0182 0x3062ee80c10e22 0x177603d87870b6d) (w 0xc4c44684f103a2 0xd8c45e8bd105a6 0x1acc4b08ae50b1e 0x23bc10d8ea911aa))))))) (q (q (q (q (q (q (w 0x74c30a478791ca 0x25941938a871d2a 0x163c49d8317078e 0x1e1c48186b312c2) (w 0x23bc10d80c1123e 0x2f3230ac8e51276 0x2e3c10e810705a6 0x73409d85b11dd6)) (q (w 0x163c1ed88a700fa 0x1acc7ab89610cba 0x239449d89110756 0x16c64ff88bd0cea) (w 0x209c3e889fb07d1 0x116c6f04787878e 0x265c52f8a6d1776 0x1f444dd84df12e6))) (q (q (w 0x16dc6be87c70f96 0xacc3c38f7f0eb6 0x163c0e986751e46 0x3e0448485d888b7) (w 0x20bc4cb8a4d027a 0x207c4c787d10f1a 0x12dc413881d1036 0x116c2a88be90b66)) (q (w 0x254448886c7078e 0x27fc45e81d311aa 0x240c1da89610b1e 0x1854472893b0b62) (w 0x1efa22dc91f0182 0x375428f81710aaa 0x3e5471c87330dd2 0x21343c983ed1536)))) (q (q (q (w 0xdec3e88973149a 0x207c41086550716 0x2ac478688271036 0x163c27781d30b6e) (w 0x16da0b8c2eb0a8a 0x16042c784ef0f0e 0x254449d8171117a 0xc5c51b45b19222)) (q (w 0x1f1c1e383e68bb3 0x71c59783770bb2 0x27fc08f88ef0b62 0x24440b888bd0b02) (w 0x2564175893b12a2 0x22f44ff8ea88b63 0x1acc4b081710b62 0x256449d89511222))) (q (q (w 0x27fc5df8ea882e3 0x374440985b68b63 0xf5a2ecc58f09de 0x176440d8973132e) (w 0x29e412085ed087e 0x194410d878d0e8e 0x126a1ebc58f1432 0x1bc4484869f0d8a)) (q (w 0x19541eb883510f6 0x86c2a2858f1432 0x17647cd87a487af 0x163c3f58827106a) (w 0xd047b046158436 0x1d440e881b105e 0x1d1c53c82630bb2 0x86c1eb86150f1a))))) (q (q (q (q (w 0xf5e4a8891111de 0x7342db8e4f1035 0x256427783db114e 0x5c448185b1117a) (w 0x389a30ac58f11ca 0x3d84406837f1c02 0x20bc4cb84bf13fa 0x209c40e881b0e8e)) (q (w 0x3e6a374c9511222 0x1e943d587e71066 0xf5c10d86e90bb2 0x24ec2c7861511de) (w 0x240c2d888bd12b2 0x185c2fd88e502e2 0x247c49a80c108b6 0x20bc09d8f6082e3))) (q (q (w 0x16dc213881d1036 0x229c03e81cd17b6 0x1cac20388bd07b6 0x24442fd86e50b1e) (w 0x13bc472893b12a2 0x3e6a1ebc93512b2 0x1eb43f388331046 0xf6e2c787a50f56)) (q (w 0x209c3dd8f311db9 0xf6c2ec8dd91b26 0x1cac5df88bd062e 0x254448889350dca) (w 0x23bc10d8ea912b2 0x3041eb85fb1276 0xf5e0b8891f11ca 0x76c17484f10bb9)))) (q (q (q (w 0x2a943618bba87b7 0x6b4058843c880f 0x1fc48981770a52 0x160408f81630116) (w 0x4c40f48fc5117a 0xd841e383171d5a 0x86c75483db111a 0x239449d80c10642)) (q (w 0x2c5a1edc58f123e 0x78c44684f100f6 0x4ac1db84ad038e 0x163c48f88e50b02) (w 0x265c7c3840688b7 0x108c22084078fa2 0x2f6c52888271036 0x206a2d8c58f0b6e))) (q (q (w 0xfa2203c827080e 0x10622eccf871eb6 0x17643e389731c1e 0x1d6c3cd84811bf6) (w 0x16c426f84e5080e 0x74c2c7821d042e 0x24444a8893b11ca 0x1d6c16a8aa68bbb)) (q (w 0x98c6f08f850b6e 0x1f3c4cb8a5f1046 0x18560e987c70f96 0x1d6c3cd8dfb0bb1) (w 0x16c426f84e5080e 0x185465881d30b1e 0x24ec4a889110bba 0x101e0e9858f11ca)))))) (q (q (q (q (q (w 0x32222d8c3c712c1 0xdec3c98dc31c02 0x32c42ec83e90e72 0x17660e9858f1f0e) (w 0x10644118e011761 0x16c42ec87c70f9e 0x2444203807500da 0x25842c788e512a2)) (q (w 0x247c22d88bd03a6 0x25841ed88ef12c2 0x19d438b86fd1f7e 0x1b649a817107ae) (w 0x5c61e3813b1d39 0x1b21ebc73b1f45 0x302036c0c10d5e 0x4ec0aa43db8d5e))) (q (q (w 0xfbc3e58761080f 0x240c1bb82eb0396 0x1f445e8ce70dbe 0x30475488a713fe) (w 0x239448f806d0ae6 0x1b467883db12b2 0x2444698825688b7 0x3c8c15988e51276)) (q (w 0x229c481857311aa 0xed44b089ff117a 0x3044fd85771d52 0x116c036857307b6) (w 0x116c2bb8ea90986 0xf6c03685730182 0x5c45d78f4e84af 0x1f4453890306ce)))) (q (q (q (w 0x240c175891f114e 0x1c544ac8ea911ca 0x95c38c86ff12c2 0x2e2c060806d07b6) (w 0x95c37f820b00da 0x1b6060806d0b56 0x434053806f0055 0x1bc2015c223084e)) (q (w 0x1722037c6c50796 0x13bc70b40a783fa 0x30c447e40c1929a 0x7fc641417191da) (w 0x15741ca8a8c84af 0xc746d486cc876b 0x116e1218de687b7 0x1ccc3f88557021d))) (q (q (w 0x19dc6184577952e 0x1d1c4cb886d0dde 0xc5c1948f110f4a 0x15942e245d98d7a) (w 0x168479745dd8b3a 0x1ba60ed85b68c2b 0x42c22d88f1068d 0xc223c3c3170206)) (q (w 0x2d145bf880d8736 0x1fcc28c4813971a 0x1d32476c4870916 0x159c476850f18de) (w 0x159c2e381f10b86 0xf7e16683de8acf 0x170e32183af0dc5 0x2ada2ccc5990acd))))) (q (q (q (q (w 0xe547aa46438ada 0x55400f81508dc7 0x88611085d4803f 0x1d84530801f0e75) (w 0x23b63e387cb12ee 0x3aa47ece3b1809 0xebc4d44965840e 0x26ee1cf8d14935f)) (q (w 0x27f66ab85710a45 0xdca50cc3931e1d 0x286e2e38a1b0aea 0x35ea51bc23915c5) (w 0x2db2528c3c70d7a 0x28fc1314a6d89e6 0x36a251fc2e900f6 0x15743e186cf0d7e))) (q (q (w 0x2a9618b8b149537 0x3262505c60d1415 0x943c04aa78bfe 0x2b9635788cc956f) (w 0x235258ac38907cd 0x12744084ae595ca 0x2db6254843c962f 0x2e3e0b38d5d06c1)) (q (w 0x19f25dfc1d1186d 0x15c45a04bcd9b52 0x2f461ad8c349683 0x230e461834d1701) (w 0x203a5c0c4410a75 0xb041784bfd872a 0x2e661e58b988583 0x3db2602c6af0fdd)))) (q (q (q (w 0x15d42954c378e3e 0x320e4ce8db698d3 0x2c8264cc5650b8d 0xc947234ce78aea) (w 0xc5c1c48cb2864b 0xd140358d8699e3 0x1ed40aa801f14c2 0x32c59847b58ec2)) (q (w 0x34563028a5894c3 0x244a698c5750a45 0x87c7264c05980a 0x27ca6a0cb090726) (w 0x7b430e4d5d9cd2 0x1a8429c4d7b8b42 0x35666ac8a589b0f 0x129411d803108ed))) (q (q (w 0xc652c85e30552 0x1e5a23bc6531825 0x36ba6f0cdfb1c3e 0x1b326d7c7210a2a) (w 0x379e1cb82e11c62 0x1cc2707c1230a4d 0x1c146604e178206 0x387e0418f388e0b)) (q (w 0x38c636989b5130d 0xfe254803f0a4d 0x28144be8af91bb1 0x2be60ed8b108953) (w 0x2c46502897d1ca1 0x2d82474c8e913ad 0x36344b04b6d96da 0x39363c482629c8f)))))))))) (q (q (q (q (q (q (q (w 0x2962570c07d15c1 0x328449f4e518862 0x3a7631388c49d2b 0x39256bc31715ad) (w 0x7ec266c0ed099a 0x3b46588881c9d63 0x4ec5348ab902a9 0x3bae1c48a869dbb)) (q (w 0x38ea58ac2eb1629 0x137c4314f0f85ca 0x1340aa4f2f8b1a 0x1e245794f3980d6) (w 0x15c4760478980fa 0x4241ca832e9d83 0x3d5e1c0845a9e9f 0x33827adc5650a51))) (q (q (w 0x78400a4f618aea 0x3de62498246802b 0x3dfe1c781cf07dd 0x3e5638d85ff0d75) (w 0x2302707c4331c1d 0x15b42924f9b823e 0x31a608f8c689f53 0x290c52082c31c41)) (q (w 0x46c29242c3818a 0x3f0e1d58cf69f83 0xc5c0e581091511 0x32e426086ee9f8f) (w 0x41402689970aee 0x32cc2af87c7004a 0x2bbc1f48eeb1512 0x3f1c35e83171002)))) (q (q (q (w 0x25222bbc38f078e 0x3f261568eeb8d5e 0x2fc58084b30bd5 0x120c24585849603) (w 0x340e3028d029f97 0x30425fbc58f17ed 0x27942924c5d98ba 0x32f27e6c5510aba)) (q (w 0x298c65c4cbd886e 0x10c468a4fcf8f3a 0x2abc7bf4d1593aa 0x301e6038a92955f) (w 0x4ba7e8c70f13c1 0x7bc2084fd38012 0x3f5e53285ae9fab 0x75c55184f51801))) (q (q (w 0x3f6618e845a9803 0x87610e87ff1791 0x1bc23ffce7111dd 0x2d42477c25f0682) (w 0xddc5fb4b518e3a 0xeb432f87349ce3 0x20644b647359662 0x3f6e0bd81c09033)) (q (w 0x3f765a282fd1661 0x1a127efca9d03ca 0x4ec40c4fe185c6 0x2e145af4fe38b1e) (w 0x5e40d54b5f85fa 0x27960c389e49fcb 0x38d66ab863d1c69 0x1cca79acf350b71))))) (q (q (q (q (w 0x7027f3c07300d6 0x1bba530c40914c2 0x1ab43944fe9878e 0x28be27a8a2e9fd7) (w 0x3e225afc71716bd 0x3e2617d81ef0196 0x305a378cf9f0de1 0xaac05f46fd8dfa)) (q (w 0x305e38b8f368557 0x37fa504c4311411 0x2d2a6ffc3130e42 0x48c5a74b4b8246) (w 0x80418980ec969f 0x284608f8a108403 0x55a79bc2bd0f2d 0x1c847604f9f8eca))) (q (q (w 0x3f4e0088fd29fdb 0x3312763c56d1d8d 0x10e42944cc583ae 0x3fbe06280e88873) (w 0xbec4688b311551 0x196e385865a85f7 0x32d2554c1fd0b89 0x1af41da4ff1878e)) (q (w 0x20bc4be8bc0876b 0x239c1ae88a89783 0x37ec24e879a91cf 0x1bbc36686cf0b2a) (w 0x265c4368d191826 0x346635e87a50e8e 0x12e270bc10b1c2d 0x141c70f44b98b1e)))) (q (q (q (w 0x23441e88e189c3f 0x74c6a14e1983c6 0x7f42ba8d6a9a87 0x3fce08d833c9ad7) (w 0x10762f38ae30839 0x107620e82391809 0x178a574cae9130d 0x15b47e94ff59aae)) (q (w 0x627fbc5270a46 0xba47bf40198236 0x45c09189129ff3 0x10b4282847c9ff7) (w 0x35560848d549ffb 0x3ffe24184870b51 0x2434800c25b0e65 0x3e4e0a18f92a007))) (q (q (w 0x29a645c6a91915 0x39841a340a78a2a 0x109c22e4e61868a 0x1e6c25f84bb0c6e) (w 0x11439950058c36 0x147c4f990050976 0x304c29d85350a3a 0x1e643c98d5f1076)) (q (w 0x1164cb89730f2e 0xafe4b682bf1825 0x20ee2b285710ff9 0xe3c1f389b514f9) (w 0x5e40e05005878e 0x175e38585d6a00f 0x2b0a00cc1250031 0x7c47a34ac383ea)))))) (q (q (q (q (q (w 0x3da62b88f689e8f 0x83a804c71116ad 0xd64505420f8c12 0x26ee1e889ba9417) (w 0x36fa805c71706c5 0x186c4f14dbf8252 0xf7657283dc93c7 0x39fa35cc6b90079)) (q (w 0x83c7a44e7f8e2e 0x3d2638b8c46841f 0x2db2409c7211025 0x11047974b6d824a) (w 0xbee0fd82fa9e5f 0x3b6242bc41710ad 0x4ec5ea4ed985d2 0x2abe1c78aae97ab))) (q (q (w 0x11ea20bc4170f21 0x81463e4791813a 0x18640b84c7d8e42 0x16ac72985c482e3) (w 0x287e50f8a8e9ca7 0x5dc806c00f1809 0xa141de500f82f6 0x2d340a18c04877b)) (q (w 0x23ec0f5816b1b4a 0x2743578cc72023 0x40461e39010a027 0x22e408f81f7161d) (w 0x1c4c47589491452 0x22842d588fb1e3e 0x25245319012961f 0x26c447483770aa2)))) (q (q (q (w 0x1ac4493835d16a6 0x22e4667894891d3 0x277a531c3870712 0x9e407f82d30426) (w 0x4c41208c9f04f6 0xc5c5318cb31dfa 0x40442c788e911d6 0x1ac4493809d06ba)) (q (w 0x23a40f6893091d3 0x50c3f748e9838e 0x23a46898da5169a 0x2c3a474c35d013a) (w 0x252449890131332 0x23a447d8713186e 0x3b6c1ae86b1124e 0x23a648c8eaf1142))) (q (q (w 0x972475c6bd160d 0xe544d042b7856e 0xdb41b583449343 0x277e0588e1e86db) (w 0x2462531c9971fd1 0x2f847f44b0f8d5e 0x14925f0c1cb078e 0x3de42304c9f8232)) (q (w 0x7844a94d1388c6 0x32622d2c5a512a7 0xa143394c998b3a 0x2a3c72a84d50c9a) (w 0x1abc4208d0304de 0x395630689d50a1e 0x3abe2e384a30b95 0x1e46388abd02a5))))) (q (q (q (q (w 0x32fe08f8cbe957b 0x70c07dc0fb0381 0x2c8c3d883489db7 0x2c8e2ba8c908f63) (w 0x15a60bd85690a9d 0x12e278fc56518dd 0x3de63ae8767104e 0x93c2f6805b05a1)) (q (w 0x39742f150118bde 0x366c7d1442f885e 0x1e00387330e76 0x257a72ec5651361) (w 0x1f4465a50139dd6 0x3e4e0f48f92996b 0x3e660a88f9902ad 0x5b280ac50f1929))) (q (q (w 0x12cc3265017823e 0x163c15f5019855e 0x196e1ec865aa037 0x30127bfc2ef1efd) (w 0x5ac51e8da500ba 0x407e35283e4a03b 0x375a5e1c4411785 0xc7465950218b1e)) (q (w 0x4ec6dd437d86fa 0x25cc57383449b77 0xc2c7c54ae792ee 0x3e2e2688a8e8617) (w 0x3fc643d87d11fe1 0x12e265accb5104d 0x12e63e387cf1046 0x331a811c1e102d9)))) (q (q (q (w 0xf1c6834ff19fe2 0x2f1654c8bc4a04b 0x1027dac7211f69 0x137c2db40418866) (w 0x3b8e08e8ee2a04f 0x15642d784970d95 0x39ae38b8e6a892f 0x2dc6189851316e1)) (q (w 0x36a27f0c62f1fc1 0xabc5b55029878a 0x40ae02a821096d7 0x2aa2752c1371d49) (w 0x79c6e24aa98aea 0xa54160502d8b46 0x70a14ac67d0d06 0x2aaa160c0c507ee))) (q (q (w 0x5e462c4b6796ce 0x132430e502f8356 0x3ac07284a70a2e 0x1042253c0c500fe) (w 0x203638e840d101a 0x90c3dd878d056d 0x39fe73f86dc856f 0x1ffa165c59f0595)) (q (w 0x3eec3ff4aab9556 0x34962878d249f77 0x85c17080a90539 0x2a64178635052e) (w 0x2d8a14ec3ab0ffd 0x17bc63243ab8ab2 0x15c40718522a063 0xe9c183840e81c7))))))) (q (q (q (q (q (w 0xc741e58756a067 0x322c1f150358d8a 0x59c04b83609917 0xbec72b503782ca) (w 0x264c65950399662 0x32260ec8c890b1e 0x2cc2582c56d1609 0x31460f181a318a2)) (q (w 0x401a81dc3d51661 0x401e46883071352 0x2b1674981cb1589 0x10e281ec1171809) (w 0x56c59e44398ae2 0xc7e18f8fd882b7 0x2a7259ec8d11fa9 0x27bc3ff4fd59fba))) (q (q (w 0x2d465a8891893df 0x25127ecc91d06b6 0x3f645e88fdd8d5e 0x314e0438c5297a3) (w 0x314c7ecc1411809 0x2e344d4880ca07f 0x2322406c34f0e3a 0x3f741a7880d186a)) (q (w 0x464602480d8ffe 0x15fc52c4b8d8252 0x410630284310a46 0x28c2821c71d1ed9) (w 0x144c5f64a318d7a 0x22162c788850626 0x3284553802f08f1 0x287a5f6c60b0862)))) (q (q (q (w 0x149c28989491d72 0x3fc44388b91402 0x2fb44428d9311c2 0x36d429b843f0d42) (w 0x1d94404887b1546 0x1ecc3dc87bb140a 0x1c74357860b0642 0x221609d83170b1e)) (q (w 0x1a7459890191835 0x2fb6189851317d6 0x31e44b78f791b45 0x75c03b8d2b130a) (w 0x252435e8bed110e 0x174447088b906c6 0x233409d83170b1e 0xec5534bed9282))) (q (q (w 0x182c2188ca1148a 0x3ae635789369b47 0x2fb2822c3211b46 0x22141f18d9f077e) (w 0x1ab44a59045062e 0x182c821871d0d5e 0x1abc471880d1fba 0x1abc4938fdd2086)) (q (w 0x1cd2406c9190d62 0x1abc406473587f2 0x268455c8d54901b 0x1a7426587c4910b) (w 0x18ec2b5857d0d2a 0x1b42ff8f4916be 0x1f164fa88c90e3a 0x232650c886f1a75))))) (q (q (w 0x20365e8880d1e15 0x19640d480571a15 0x1ab44a546598a1e 0x287c26a8e3e97db) (w 0x15cc32c84731a06 0x17342a4860b0d5e 0x15c438e8f170a1e 0x1ac438e850f0b9a)) (q (w 0x34ee35789308cb3 0x2c3c7ee880d0cb2 0x15416482108cb3 0xddc50582750816) (w 0xc5c19583290426 0xc3c1ac871d0d5e 0x406c1090c1a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32039854985043496312889349),(2,1396277518532935699),(3,32154296157679423409373186054131757113508085415940),(7,119860593524869),(9,119860593524871),(10,999920074092650643),(11,119860593524883),(12,99515802632216),(15,1261025489527685125),(17,99143871148963304418385990),(21,126034243265919892595023877),(22,515044718053547161499015979150),(24,41875550220003123045443992934264668325),(25,564563529583925776382690467982),(26,66800826099900788803485832),(27,56825601668094157741260933),(30,1153060608130384072),(31,128106527760532),(32,7416329789343385321605),(34,309073252423276170384538187657179788771233073170071596),(36,15348082927576656674823),(50,10330320810210796642311),(51,12101573059248230899719),(54,1139536063473451095),(55,210015244501051),(83,77380144799411771899355281),(84,1032479775422553786822154231825),(85,126035128835749417312296977),(89,66497856833787026402869381),(91,614084758006532751171349880980),(96,1657456611449118793),(97,101715093749800),(106,67103094448295342832271508),(108,2292152471877090238220027570757657),(113,140752589529248),(119,9335092931777203462169),(121,1270064574820999191),(122,1932092070642745363),(123,6641530511650326749316),(124,999887088206897294),(125,8191210140627306176654),(126,86321730322579),(135,1033125766064871882756),(136,170430946590742),(173,6789217054780443140229),(184,14020390286112150470763),(186,1270067325613342747),(206,703187724824897537175839735820),(212,1035950524204638342),(216,1116979029250982020),(218,66497967581805463070761108),(256,72845455346594921403482248),(260,51510160965148391581751650419803832326),(261,9372085527155850346583),(262,26643038307),(263,76473118411317472434397337),(264,126455515504774),(270,32644723813277031559536645),(272,13134568224772871004165),(274,262460819671553603842240454660),(275,1400689311288639550),(285,810742502202318980),(286,1026915284316102788),(287,1026919682631049348),(291,1459221259950268420),(296,95668787273862),(297,1144046262788145326),(299,9187491980684071280797),(301,10330568516987066195975),(304,98538375122404271911731241),(310,1008912431551160473),(320,6247229765882245932743214602797062),(321,307041168638452088749129302044),(325,102266259734690),(327,589385676195812714953657517110199597547526),(330,61146779990770190921103793021832724496),(331,1603336999258267693),(332,11363685274753373192237),(333,2576135922632181341784726577864765),(334,139101174472756),(335,8892402627796626940069),(341,918838238302544004),(342,139104932864184),(346,36391186522030295863961056291794813060),(347,1950086129596571684),(351,1720444885033271343),(352,636368282696950539571294249095),(353,42207532655818064186526375102639046791),(354,76774980764686125607600270),(357,77380661380305079072579744),(371,122113314206249757130063904),(381,66498041319243261519470732),(383,72846488539946319787450513),(388,1085473625552068770),(389,1085469776657268881),(399,32038969419713175794016260),(401,1000352270494138392211066626080),(402,881451091072472774498098520085),(417,170428396429350),(433,140754468479133),(438,170428396429334),(439,136349710737557),(440,900821092691943571),(441,981889732597473426),(446,4611978786491987132438),(454,14020088513050473668653),(460,1819512526996881452),(462,9445602261633315610769),(465,1139514621721690274),(466,1139514621251829917),(469,314474553079800149735885086768),(474,38388006895683748143300637),(476,38387896215219308503482400),(477,864795044384989340),(478,1135012671898640540),(487,421971072473048146018559324612163436486678),(489,1148524020670759074),(491,479136350120297425260026517543042636890116),(493,63140865403075485482535979445863735342),(494,77380661375799826956157078),(495,1144045709878091962),(497,1396163716596441095),(498,13134536697924534214661),(501,240188780329896536974230421536),(511,4686035998006323879974),(515,1261055726567235592),(522,97925795618181276881854485),(523,59157582676319694354885823030704128004),(524,8376949636931509700628817631166468),(525,30226798351064124178899015),(526,8560320674032574939270),(527,896305396087570564),(532,38085258972469627871150124),(533,1468216364308684806),(535,8560320687229332144264),(538,1044961021121699973),(540,123708816654469),(542,1026932878649892996),(546,1648379043718479918),(553,963883583378350214),(554,1035945575865442438),(557,262463237744544753136515039236),(571,14093884498193834295375),(576,15053020595190753755202),(578,923326993851793540),(580,932334193106534532),(582,986377388634980484),(583,139104395993248),(587,114860939934234693262360653),(589,59152937974807478921969944492704645156),(591,129661279064764051601522700),(592,127558718464205),(595,4868332962466785707417612168863879),(596,126035128835757662777286697),(598,68916889186249586876088477),(604,11843381705806361255968),(607,15237582624165011775561),(609,1153060607593291957),(610,128452427041132916653998094),(614,7637744768020833730696),(625,123314603042287727034376258),(628,101167217844357),(663,4605525854735200258539651396089581750911647748),(674,4685981949314176983088),(675,15495837029652341907482),(689,307041169708493860410606764060),(691,1153060607929073883),(692,123709958086813),(695,124826276771591380927717380),(699,38388006936200201871032349),(700,77380144799411770892746909),(705,9335083938325132976273),(709,119688342092277903713206338),(715,2150173131189928839054456693186604),(716,1153060607929049303),(722,9408825870374407446678),(728,139654620258367),(737,9445872508950931841197),(743,139104395993241),(747,140203907473601),(748,314474553079606475709112295444),(749,9187509996730573037737),(750,123709756670112),(762,132506789404744),(765,16644890750),(778,1013430876330262673),(782,8191286701821307068551),(784,623994324093810174514053849224),(785,1080994217999302828),(792,539068416266718458408634578121970246172713),(795,13429734148748914294828),(796,515045625780947561594479673489),(799,1085493417432424617),(801,17114554525),(804,1135039063399366828),(805,1135039063399170220),(806,1135037413527748780),(807,1121528813467541688),(811,7674552683927042113669),(812,1121502420825669704),(813,1148550411634589889),(816,3210003713942310035476),(817,1153061708514443439),(819,8818584112559427944598),(821,1144046262788341966),(822,1144046262788341934),(823,1148554260529291457),(824,9445602263833815302289),(825,1144045712428351662),(828,106389641590200916993515552),(832,15680241429891399680048),(853,1878068121400131634),(860,9335174022963339526329),(881,4612122915423555657753),(884,12986944728737795022865),(888,115465919361883271978532942),(894,140204713058509),(898,1148554809278431389),(899,1157562008867946560),(902,4685981949314176983048),(918,1751936540138848260),(919,3481897),(920,1769950938648330244),(921,1787965337157812228),(922,348491019297543399918651723892460975571101),(923,124824616366432827151122451),(924,1823994134176776196),(925,1842008532686258180),(926,127558717644869),(927,1751958533056086060),(928,15385147558008749203476),(929,1544804497485185046),(930,3514653),(931,3547445),(932,15237582613719651172374),(933,1148557007965921461),(934,9445872508401713119441),(935,3481873),(936,3514641),(937,3547409),(938,1769972931565568044),(939,126035017979635242799349786),(940,130868618329269356206637097),(941,12987079838376621506589),(944,3449113),(946,3514649),(947,3547417),(948,3219739),(949,3318043),(950,3350811),(951,15200626076827186176032),(954,3318049),(955,1387141674538803220),(956,58337607600936672474448025),(957,51177306242105847302383458256748167174),(958,1076480171736342663),(959,3252519),(960,19948973304261589440970756),(963,65969227100266819955268136196873854997),(964,250085952787394322802864758806),(966,3547433),(967,14352044320389790793794),(968,8560226109437932544153),(969,1783483730447679532),(970,14794766178158820032578),(971,1819512527466643500),(972,1842030525603495980),(973,14942340130748496445506),(974,810733703222796349),(975,9335174022963675234504),(977,11252991316006586122306),(979,18135842874288826065534996),(980,314317488360671302127272026096118809958098534073180186),(983,51177427936563469212387987541813526534),(984,22065183820427447075282966),(986,69952773394358380187920401386791182358),(987,3023159),(989,3547447),(990,1724940787072729168),(991,124826092304153396034289690),(992,1711436585125814331),(993,1711436584052023325),(994,76473745654651476969324616),(1000,3547457),(1001,3252549),(1003,3252551),(1005,60755606814121268473962560),(1006,3318087),(1007,314470926228392185669124931588),(1010,4169450589554852831249),(1011,3481929),(1012,3514697),(1014,1080983771162443888),(1015,126453636186244),(1016,14610298737421724516418),(1017,1153060609002791112),(1018,107605761626495690282967060),(1019,13134568224770857803817),(1020,1032535088169139764695795048484),(1021,1085493419378811016),(1022,136354073264332),(1023,1474612),(1024,4685765761686709780512),(1026,3449175),(1028,3514711),(1030,762646328724265191172361920537),(1031,4612194980714644938793),(1032,262472305979671133941301526556),(1033,72846082535910472374567072),(1035,123324527485173324740878398),(1036,4686035996358532907030),(1041,3514721),(1042,936859236700397701),(1044,9445872508401713119436),(1045,111225787599526599590420497),(1047,3416421),(1048,3449189),(1049,3481957),(1051,277331515939669825596911108140),(1053,136354543149262),(1054,277332120402534598015944507438),(1055,3468379739159299039239),(1056,8892344063958369771656),(1062,3481969),(1063,10330505459994743455761),(1066,9335137992515777699993),(1067,119998505593084561550655492),(1068,1148550411231920335),(1069,1153045213624926303),(1070,1153060608935755996),(1071,1148557009308385505),(1073,29319919505397767626555414),(1074,366468034729754582889110405137),(1079,3121461),(1080,1337631218984419376),(1086,900803498021822473),(1087,5756032705080064180249),(1090,37780887443024900887027720),(1097,103366442524805),(1098,4685909891719199367193),(1100,61964864639088881522802824),(1111,140754468438173),(1121,106113812078644),(1122,15385147566807594008612),(1123,12101573072442572177416),(1124,37783433282871452972195881),(1125,51509734987502575367690101888523583492),(1127,77380587588826831726772405),(1128,869296994543485073),(1129,12987016787982039621649),(1131,101715093651496),(1132,1013402285940146216),(1136,250093206342352544623625445398),(1139,9298280511169976664088),(1140,9187514469538907881496),(1141,14020097521898996146268),(1142,1012731970867714597359175516166),(1143,7748613367486091248749959077617672),(1144,1787965337627713540),(1150,1000287590675154022842518306838),(1151,981897982156210240),(1156,1720444883154198590),(1158,10330361346456203501573),(1159,279803768797969806449153613832),(1161,136349240836228),(1185,10920801280799883427865),(1191,34714098371530974360876913147404806476809793323014),(1193,8191340761509577040022),(1197,1157562001888608368),(1202,68009752068149049088393352),(1203,12101573072442572193800),(1204,2892057),(1205,1265564827914043424),(1206,1720444885033271358),(1207,28412966809682178847457288),(1208,108313439240333),(1209,3383639),(1210,1481735960290443286),(1211,3383607),(1212,2287567419519688425480),(1213,2287634973514098982932),(1214,3416445),(1215,3121505),(1216,37783433354953239219109968),(1217,37783433354953239219109920),(1218,37783433323428041827393568),(1219,11806425149670160670752),(1220,1116998822943662096),(1221,3468379716618840866835),(1222,232759024547822918320613670929),(1223,1589840493758890006),(1224,9150274186628532019249),(1225,1540282755446104086),(1226,170428463489046),(1227,3383679),(1228,3137917),(1229,13490364549),(1230,3121521),(1231,37783433377478385121067088),(1232,11363757328498918924313),(1233,29319919527919614859411478),(1234,1148557009912430812),(1235,1013411081497002120),(1236,106115691282594),(1237,869295893421146248),(1238,55616233081574214498517032),(1239,1139516821416157346),(1240,14765432985),(1241,136350247157824),(1242,3121473),(1243,3137889),(1244,141295700901952),(1245,139101174456467),(1246,38387453493361538668937248),(1247,1720444884831944769),(1248,1400652473018236964),(1249,1153058407294894249),(1250,1603336998251692068),(1251,1062975419631304873),(1252,29319919527907518755242016),(1253,1445708813008764960),(1254,2629941),(1255,101709120864280),(1256,115465033918161135642271766),(1257,9445881489759491457177),(1258,15101173961),(1259,1153058407294869673),(1260,3137857),(1261,2398355979149968146454),(1262,7010469897823791005838),(1263,7564070381717485133959),(1264,1153058409979388088),(1265,4132570614954423861292),(1266,86321931657268),(1267,869296994543542434),(1268,120960038019220),(1269,8191061518541202309262),(1270,9445818456959310438560),(1271,1153058405080047668),(1272,136349710721076),(1273,262470492037476332793191841836),(1274,136902620135496),(1275,103366442524819),(1276,896315842521899142),(1277,140754468700221),(1278,1031448024357388493),(1279,140754468380829),(1280,16979828884),(1281,29319919473864323361013792),(1282,3416373),(1283,24181209932196912868540424),(1284,1031445274437066899),(1286,76473007604735746594119816),(1287,2576128492271751832375075084115988),(1288,1013396238090027144),(1289,38388006895683750760792096),(1290,1153061707440586905),(1291,38388006967750141026107440),(1292,11363757328498919055401),(1293,77379554490073567854813330),(1294,38388006967750141495722032),(1295,633901471333153050184327495877),(1296,9445602261634590720145),(1297,115465033918152339079282710),(1298,37783433305389451108917273),(1299,1391681012522254396),(1300,14020097521897922011165),(1301,112713432014996),(1302,905307647808536721),(1303,106389641527148872808505361),(1304,4686036004055584063548),(1305,3121463),(1306,1153045214430617760),(1307,127558718234757),(1308,4612235510912603635741),(1309,3732359554131425573421058676301860),(1310,7416419867934143488133),(1311,180758893067900761519392292881),(1312,42207532655818064223487422742362464392),(1313,628941247698974383220416757902),(1314,127558718398628),(1315,1400688211777126460),(1316,1445724208050700348),(1317,37783433305389451108974621),(1318,3449161),(1319,29319919527915765965029384),(1320,38388006967745191277461552),(1321,3137847),(1322,4686022485557972975654),(1323,940942028867029695485570678852),(1324,9298240004618901356740),(1325,170430141284371),(1326,37783433377471237355864141),(1327,3449129),(1328,36889991858557752255602830202845216913),(1329,1860056473280561217),(1330,1589839396126556220),(1331,37783433305410893599178784),(1332,169328817643556),(1333,1603349094557589540),(1334,911223011752752159996109987857),(1335,1139538264443166921),(1336,1441221704109391904),(1337,170428463489062),(1338,76774980764684476340158606),(1339,3468379744108309430294),(1340,10920927384338698674214),(1341,1396185707835727910),(1342,1711437685778513980),(1343,37782916796576829731733536),(1344,1589806406750928928),(1345,29319919527907518889558048),(1346,9445602257235134111805),(1347,19647332235247982129479712),(1348,19647332235247982129446932),(1349,12987016787981905764384),(1350,37783433305411993916112928),(1351,633901471333153050184327495884),(1352,1544788004811014176),(1353,37783433354935644885319712),(1354,3468379737511440990233),(1355,67),(1356,34155733401252737667211269),(1357,63140865380791356107833936900438474781),(1358,9445602261634255175837),(1359,12987016787982039916561),(1360,9408839379524223475862),(1361,10330613552982870114321),(1362,3210012724991264759828),(1363,75264524633086273017675908),(1364,1013431975908974737),(1365,869298643609600052),(1366,851279847053607069),(1367,37782916774043986040168465),(1368,34156213124710336557350944),(1369,2576145826757216852107715328679984),(1370,34156139337732942207516704),(1371,163421989308510951146799644678),(1372,2531609),(1373,101167217877140),(1374,34154847935006555813085201),(1375,15200689127221835259936),(1376,1860056471401144342),(1377,8117414155484079988869),(1378,19647332181191590783664148),(1379,1265564827779727392),(1380,1139538264442904740),(1381,314465182133603519358027694100),(1382,12987070831177568067609),(1383,3210102804130436554759),(1384,1261030437799796743),(1385,19647258394216945212882952),(1386,19647332181193240051105812),(1387,26296830039966268799524884),(1388,8215069157966257656968425051930630),(1389,10330505473189352775685),(1390,1212509),(1391,761877),(1392,240188780329932554224498057238),(1393,127558718095493),(1394,163),(1395,1860034479557951510),(1396,279794096136858633875023380488),(1397,19647258394216945212899336),(1398,10330505466592283009046),(1399,4686035995257544867872),(1400,10330415389651463372805),(1401,10920927384338228887560),(1402,990895282853224595),(1403,62870636653085369849487502),(1404,11806353092076122742801),(1405,15790975927630359339028),(1406,125908846542981),(1407,9371909852130196578344),(1408,70126146921143557438939268),(1409,4868332964281059952614886513688712),(1410,986391683225854100),(1411,14020088513050473963612),(1412,14020088513050473570349),(1413,12986944728738600427593),(1414,7416419872882147139732),(1415,16711745608),(1416,15385147558008749203492),(1417,38387896287284599256899625),(1418,96718677764131257546350633),(1419,269902968640626434001976442908),(1420,589329584920166268652518318088),(1421,1144038015242321948),(1422,11806479192864883712025),(1423,88514981232656),(1424,14765432989),(1425,123708548292741),(1426,633883637795502616463772221585),(1427,16980385988),(1428,12101573059248230899720),(1429,8892267488468502978696),(1430,66497856833787026402869393),(1431,5192923328738667914020240177209492),(1432,869298643609600157),(1433,129757740572709),(1434,2292093045615756970904989290602504),(1435,1121523865665151129),(1436,16980025501),(1437,9445872500151751557277),(1438,77378373754334915199254673),(1439,14093884491595489370191),(1440,1153045213423935648),(1441,9335169514964389724224),(1442,77380144655277889709949088),(1443,9445818456959444705440),(1444,14020088513050473963580),(1445,10268778629),(1446,101165808427141),(1447,120956547833989),(1448,9187564026181669290056),(1449,103366442524825),(1450,7674777890300112208007),(1451,140754468741308),(1452,139103321989308),(1453,104466222637213),(1454,8117414171977224265876),(1455,9335137994714264248482),(1456,13154820249),(1457,38388006967749041380261936),(1458,1873567272162672702),(1459,5213094309532466498055125240782984),(1460,12101573059248096681992),(1461,130302598029444),(1462,1026930678351208580),(1463,1116971880008785961),(1464,8892235973166716035207),(1465,38387453479834795660148768),(1466,2031702),(1467,72846082459336082153635976),(1468,66497856797758229383905413),(1469,905324692319305875),(1470,1080990364070191145),(1471,77379554359465331444252834),(1472,12617996332616364138518),(1473,16980385940),(1474,1139516821281816738),(1475,1720444885033402430),(1476,1135033560404074557),(1477,139103321890969),(1478,10537312390),(1479,614079015092344711674588217492),(1480,140754468577468),(1481,1153060609472446652),(1482,16980222153),(1483,14942159953224739758086),(1484,210015244632123),(1485,51177428023221085351112044226535464966),(1486,62871559003799854209179781),(1487,9408924951217557602464),(1488,77380587192420445796605976),(1489,208924121587772),(1490,14020097521898996146236),(1491,74961075566961964667256977),(1492,1720444884831576111),(1493,1148557009039663292),(1494,9445881489759759892637),(1495,139100570427549),(1496,65803925514002631188525785215066701853),(1497,1153060608667033781),(1498,1603336998922854436),(1499,626470506219228780348556198033),(1500,210015244607582),(1501,519972560299795235629690440237428496515116),(1502,12101424440460527869977),(1503,12986944728737324965905),(1504,15385147566807593812028),(1505,12101501009351378804744),(1506,153823748218492402459968619448435975823366),(1507,1139543211976958105),(1508,10920927381589449711621),(1509,14508622630532926236950536),(1510,61147023387114284271687726732105170990),(1511,1139543212379906212),(1512,1121502420355907656),(1513,8892262985418631422092),(1514,3468379719917845553172),(1515,250083535267882063511752671273),(1516,122113314174702019414401056),(1517,29319919473868721810046984),(1518,38387896201692564689485856),(1519,17114792022),(1520,38387896273750158592942105),(1521,314473645684265489936201023517),(1522,1589840494832894014),(1523,24181209923189713613799432),(1524,139104865722574),(1525,9445818439365111021713),(1526,16711991422),(1527,1117025213370474697),(1528,125357748551812),(1529,125357748822163),(1530,86),(1531,38388006895682650913603616),(1532,122408425186410819356295234),(1533,13577366650332836921392),(1534,4612194980714175078429),(1535,12987070831177568362525),(1536,34155733495824480477560849),(1537,29319919473846178935898120),(1538,9798992004),(1539,37782916652445147639054358),(1540,4612194975767178092576),(1541,1044949476249747589),(1542,4685909891719199326233),(1543,13154820243),(1544,38387896273767753061204000),(1545,1720444885033402462),(1546,66498484090639526938181777),(1547,9335137989766461898914),(1548,7674638264415596716172),(1549,8892267488468502978700),(1550,828761848916754589),(1551,16711860310),(1552,1753174),(1553,103366442524829),(1554,1144046262788169905),(1555,10330505461644010897415),(1556,1067478469435760772),(1557,1477295590097887300),(1558,7674638256168252850309),(1559,1117012568382750917),(1560,14020088513050138124341),(1561,37783433354953239218593817),(1562,1121528811856863416),(1563,1121520015763841193),(1564,12986944728737324933137),(1565,905324690909896837),(1566,9408979024647776108616),(1567,1153045213558153369),(1568,828750302635278483),(1569,7416419879479216906373),(1570,1153060604506030237),(1571,1153060609002873052),(1572,1540298698834763798),(1573,1603411766250586180),(1574,38388006895683748747452445),(1575,6789217058628868120709),(1576,477902286114187410320435323021),(1577,905324690909896839),(1578,101165338599559),(1579,34156213124709237045723168),(1580,58337681405932864185581713),(1581,828750302635262087),(1582,314470019017617731374681423894),(1583,309514329740872988338164072470),(1584,9408924951217289167001),(1585,1139536614571606189),(1586,1085495068914524333),(1587,55616491367525793297211525),(1588,123708212748441),(1589,15385071001762416369684),(1590,465523892125557326400555437718122614956036),(1591,15369732297),(1592,12101573059248096747537),(1593,10330568534579856220180),(1594,77380144848956865694474416),(1595,29319919527921814218211350),(1596,4612122917624860639254),(1597,37783101264009320020279328),(1598,8892344075503443386521),(1599,2251609936497299083896645445173292),(1600,4612194980714980483113),(1601,14056981996249889415216),(1602,10330568523584135995417),(1603,1013415480079679516),(1604,314466089639638481471992438806),(1605,12618969110135473250311),(1606,15237906891035434999890),(1607,9445818456959444811977),(1608,120959769223301),(1609,9445881516150522241214),(1610,1148550411231821977),(1611,14020097521897586565149),(1612,140752589643936),(1613,869295893421146260),(1614,869295893421129864),(1615,14765236371),(1616,15369576596),(1617,139104060145821),(1618,1148557008569901229),(1619,139104932602013),(1620,2924853),(1621,9445872482559229968537),(1622,1855516035382657044),(1623,1121502422705283220),(1624,11806208965891655467037),(1625,2398355985747843219478),(1626,13023838200941087367185),(1627,1153045214564450461),(1628,1720444885033271361),(1629,1396185707835703318),(1630,125909182554260),(1631,15100780697),(1632,1153061707440685213),(1633,1153054010859290831),(1634,10330613570575056158737),(1635,14093884498192760496193),(1636,169328817643540),(1637,4685765761686911189014),(1638,12987016787982039588881),(1639,16979828889),(1640,106113677393944),(1641,14698111124),(1642,8560329692229227577479),(1643,1387164214594281513),(1644,11806208975238779346969),(1645,11806479192865823236121),(1646,9445746397715199426717),(1647,68010194790009567702106260),(1648,125908846977172),(1649,138554573168781),(1650,1013430876330598560),(1651,15100977309),(1652,1148541614803345562),(1653,1153061706366836926),(1654,1712333),(1655,9445746397715199697049),(1656,4611978786491584479254),(1657,1396185707835727894),(1658,11437553330685716373529),(1659,1135039063399170237),(1660,1153058409375342745),(1661,14765236377),(1662,62871706577752443885592712),(1663,72845344589573134576918664),(1664,9445818463007429746864),(1665,1121522215256924358),(1666,8560329696078257004680),(1667,11806353092076257116189),(1668,64987400661665223802036359),(1669,8892375602350102446216),(1670,125907571515539),(1671,111230510447942460804562992),(1672,8781695141206178521223),(1673,99143871148959455724503044),(1674,9298280541413594374345),(1675,11806479192865823432736),(1676,51344007512730298545539453113579569196),(1677,833213764114645015),(1678,1860038328989302806),(1679,8301958157414907936913),(1680,1144046262788145329),(1681,63477573957288180182837350397078986774),(1682,5192893615155299808378178881724585),(1683,1153060607929049296),(1684,314468809833471633322033012780),(1685,10330613578272711319569),(1686,13134969048988199067689),(1687,1139547611097506012),(1688,15101100189),(1689,1013429776953188487),(1690,1860038328989499417),(1691,9445872497404113436834),(1692,13154590867),(1693,16711942240),(1694,136900472651816),(1695,15385147558008279416877),(1696,114859316620751259287593005),(1697,4612235510914549817373),(1698,72846082459332233862955144),(1699,10330613552982870097937),(1700,1139538264442970285),(1701,1400689311288770625),(1702,14093884498193632993367),(1703,238047623168022),(1704,1121528811856863413),(1705,69218419633349396719222920),(1706,10330415388002196004872),(1707,125908712800453),(1708,9298240004618901397700),(1709,131957302001805),(1710,34897455101275552221723189660698893114725278105644),(1711,2576128491667288936085707345477676),(1712,7121204408760111628421),(1713,136901345706137),(1714,1117003217700716560),(1715,11363649242107861958661),(1716,16711680064),(1717,1153045213155139729),(1718,1153058409375244441),(1719,136354543165644),(1720,1540282755445891091),(1721,1085491218744877213),(1722,8301904129062719357064),(1723,106115490029721),(1724,140204377366732),(1725,1013423726082072711),(1726,1585320401457225760),(1727,139103657205788),(1728,3969679664935280474793129573946818688950059052),(1729,1080990362929848399),(1730,1116979029519540358),(1731,1540298698364862486),(1732,14093884489945752133694),(1733,13577312605487772540976),(1734,17047691390),(1735,2039934),(1736,262470492037476332790507159556),(1737,11363649242107862130708),(1738,626470203840285489743847989396),(1739,633897844408075202315341512864),(1740,7416460411875863240837),(1741,119687567288493311217205314),(1742,120959769190533),(1743,1396163717401845785),(1744,10920927384338698674184),(1745,9187564042125124731048),(1746,828750302635253896),(1747,262470492369526738817313333252),(1748,309519165997544756919495245870),(1749,8301904129062719258757),(1750,1391638675888308232),(1751,1085491220019945617),(1752,3726512548007251353608),(1753,1860038328989302809),(1754,12618144956902162350105),(1755,13577366650333441073200),(1756,129757943210021),(1757,1445703311289425927),(1758,15386372553602752987186),(1759,8449347462419258081413),(1760,129757741490309),(1761,188022797295635),(1762,1013431975908999325),(1763,11363649242107862032389),(1764,1540282755714834454),(1765,4685968444013389815833),(1766,1026941675011375236),(1767,12987079838376689066064),(1768,106390158108042179981795401),(1769,828750302903738518),(1770,279807395833728110513388732462),(1771,4686035996358532931609),(1772,11363649245956354228265),(1773,129757741613093),(1774,12618144956902162350131),(1775,636367678234040732257176682636),(1776,8195039304452853096163089016373292),(1777,12101424440460393652249),(1778,8302034753246343725201),(1779,7708048547674324777418367776727048),(1780,11806425149670295044137),(1781,15089828501747556081668),(1782,1711436585125765173),(1783,119688342123810798424244268),(1784,96718677692073663508422681),(1785,119989097659022580941733892),(1786,122105677222655503525879852),(1787,2150185499406392658225450214268934),(1788,32038674249289998237229062),(1789,14905541226988472623148),(1790,125908846616709),(1791,8892402629996791210129),(1792,1787976885251268612),(1793,13577312588992682000429),(1794,12987016787982040137801),(1795,869295893689606294),(1796,999908529421893767),(1797,17614319690372888063741565640026431525),(1798,1747451636101980164),(1799,13490135173),(1800,10920981420936351916049),(1801,10920792269752002215943),(1802,1333091880732368901),(1803,14499438108649850052614),(1804,58337201673477412225163406),(1805,7305658334849832984711),(1806,8560226109437932413063),(1807,7564070381716679786631),(1808,7305658333200229924999),(1809,1720444882952626235),(1810,77078356138425126940483746),(1811,14610330271413866733609),(1812,9335083947120890716324),(1813,1711436585126035507),(1814,11363433064927097757716),(1815,12101455965657785245703),(1816,309519165960660268824102510624),(1817,77380144848956864553672903),(1818,8892371100950639263949),(1819,115465033918153988346748953),(1820,13577312604387119996969),(1821,1819512527936544812),(1822,1085494517682479270),(1823,126458468614348),(1824,106113677393948),(1825,828750302635261975),(1826,9445881522749135691999),(1827,2080894),(1828,140200551743650),(1829,14020088505352482988085),(1830,14508622630536774728990728),(1831,124830151204862002941583385),(1832,9298240004618901356745),(1833,8302034753246813429788),(1834,348491351827690944771328031123709822967977),(1835,6494042131851214160008),(1836,124826276785102179809828868),(1837,76472675441733133644497041),(1838,123709756448921),(1839,77380144857960215047700649),(1840,11438305411480844156934),(1841,8191210140627507470471),(1842,4888516330822665503396764843049092),(1843,14093884496544566591535),(1844,115465993148859566883962927),(1845,626470504780333200254396809376),(1846,99136086609449548123275269),(1847,1148557009912299708),(1848,57126431012789236640964640),(1849,1892478),(1850,16980336836),(1851,136349710737540),(1852,1117016417277452433),(1853,10330613578271906013204),(1854,120409275465915),(1855,633901773564598933446817489058),(1856,74961075454363176883257360),(1857,1116984526607818884),(1858,1139543212245655772),(1859,58337681405931764137042065),(1860,1013411082570768519),(1861,1121528813937500344),(1862,1121528813467402409),(1863,3023169),(1864,1139547611097530552),(1865,10330469431197724491796),(1866,1144024816203841636),(1867,172884213794315999365151217887529065201710),(1868,14093884496541143916583),(1869,1117023565042466982),(1870,15385147569556373078052),(1871,34154847921516098097430545),(1872,1148554259522642124),(1873,633901773121683409897151283360),(1874,1261048029516038151),(1875,70126184003803232857030790),(1876,1139537711398584407),(1877,1116971876787429401),(1878,4685909891719199367190),(1879,1153045214564819104),(1880,62569032400989367489888392),(1881,126455716831366),(1882,2576145827664243249198766473297964),(1883,623994324093756122520821670036),(1884,16711975012),(1885,12987016787981905371153),(1886,9150670551779823460556),(1887,38388006895682650913644604),(1888,1153054010859167904),(1889,702645111263600673),(1890,1121528813467279513),(1891,986376289861664908),(1892,1153058407294771353),(1893,136904835407984),(1894,4169401061503622692881),(1895,7674777876553801015432),(1896,13023964316573926596644),(1897,10330505479785952755729),(1898,1139547060267884750),(1899,1117024113858846924),(1900,2398355975300804952081),(1901,999903581619511438),(1902,26296350424617603303677960),(1903,9445872497402972487837),(1904,963883583378350223),(1905,5903665252851260727429),(1906,1117002668414541833),(1907,136905372803172),(1908,99136086609449551411879953),(1909,16913473660),(1910,1391626030229389320),(1911,851279296895164548),(1912,9445818460256972906672),(1913,837764099563708551),(1914,21103786620225480697445307646606786604),(1915,1117003218775326857),(1916,77379554490089513927573649),(1917,77380144848956864553672879),(1918,4685896368825353682976),(1919,8264843959344669401113),(1920,1044962114592628775),(1921,1085497268072390820),(1922,1153045214430617801),(1923,1540300897656692758),(1924,1153060608197370013),(1925,16711352344),(1926,279803768797938281253037219872),(1927,14905446628856175140881),(1928,4685765761686911189012),(1929,9150274191577006022788),(1930,8302034753246343667857),(1931,9187564039927510933664),(1932,77380403053827703516528797),(1933,15089945617330784911409),(1934,544753163818933820264635596944),(1935,125909182669001),(1936,33550126644689116038479876),(1937,9445872497403442348194),(1938,8855198339041673674776),(1939,12617996335915704442950),(1940,119687567306487366479626277),(1941,9445872508401713160352),(1942,1139547060267901129),(1943,3579060206902842753046),(1944,1396185707030372393),(1945,16979828883),(1946,29319845686869884097708052),(1947,14905469169393964777511),(1948,10330505465492771381255),(1949,77380144655278989490118816),(1950,1459221261091119108),(1951,2213847997219260776468),(1952,8302034753246343700625),(1953,8117414157133615865989),(1954,8191286718314249896081),(1955,1013423728363749521),(1957,67405252188283597323616392),(1958,62568921720526574835605640),(1959,11363757328497979400217),(1960,4549872033103966266778950729439387015143039042),(1961,589329584920738304981307015302),(1962,3579060196456140087321),(1963,20771337532983820851159295846537904132),(1964,9445746397716005126289),(1965,123709756571796),(1966,129661463572743782413180940),(1967,14905446626656480772125),(1968,1031448023216136340),(1969,8781650092566125265071),(1970,232759023736076107084845989908),(1971,9445746397716005118153),(1972,1153045214564819145),(1973,51510160965155645874642697679431630870),(1974,1153058407294967977),(1975,552147553871704218008820039700),(1976,1153060609002873057),(1977,1139536614907396302),(1978,1261089810957910024),(1979,9335137974922786513058),(1980,10367642179909597126688),(1981,72845455396146612939227281),(1982,1035913686403522593),(1983,11806479219254303629329),(1984,122113314174702018139258909),(1985,12987016787980898795549),(1986,12986944719391476154397),(1987,11806488200064071442464),(1988,62871669760841434258440337),(1989,5192920853160968408155732638793927),(1990,846779399837820634627183788036),(1991,120959433875609),(1992,983018086153642805922355101700),(1993,828746454008995975),(1994,1121528813736173752),(1995,76473413554704755757129876),(1996,1012719580152844817852717539348),(1997,1143998427991883804),(1998,210023767433310),(1999,1932061834005872648),(2000,120959433679001),(2001,8276094662233603991441753449431069),(2002,1031438677367398553),(2003,435607954930828453739312696836582212288518),(2004,14698127508),(2005,15089733919008555704326),(2006,7637857366808617689224),(2007,1139509671972495384),(2008,2150098845719558013830939430526982),(2009,1044949476249731207),(2010,1085491220020011201),(2011,1085487370991116421),(2012,139104396026081),(2013,139103321989172),(2014,1033125767164584837124),(2015,141304224686144),(2016,14765432979),(2017,8855504620655411175605),(2018,29318849481636657039179805),(2019,2398355985748044521497),(2020,136904298659964),(2021,1135030266232430748),(2022,689119468974743604),(2023,54407417838835188703658049),(2024,1139547611097276600),(2025,810733705035423879),(2026,77380144655275689210282141),(2027,37783433305411993916276796),(2028,84122774061188),(2029,8191340761509778399374),(2030,16712073328),(2031,9445818439364708155549),(2032,13577366650331427348521),(2033,4686035998007800348697),(2034,6936818032816577216652),(2035,14647043593583743614985),(2036,1720444884832075841),(2037,9482761497898112516288),(2038,1085491219013312672),(2039,7674638256168252833927),(2040,38388006895679900657983505),(2041,103366241058963),(2042,1062977070777974990),(2043,986396082614501511),(2044,11806479192864413949969),(2045,136349710721158),(2046,1085495067304075400),(2047,1144037465621446861),(2048,8052809885368284702762095066890244),(2049,8052809885368284702762095335383058),(2050,4686035995257544769565),(2051,549703714644382321117173522574),(2052,139104932864188),(2053,139104395731101),(2054,981897982155833478),(2055,927853683961716870),(2056,596759038545247553771170816135),(2057,2064508),(2058,1148550411231764633),(2059,828750302903738504),(2060,138554371768461),(2061,14093884498192760496175),(2062,60755865068526755334267016),(2063,13134536689678197006341),(2064,4686035998007800373273),(2065,828748653367820424),(2066,11806488217657465602077),(2067,12986944728737727979552),(2068,2535581007851886648684505524068410),(2069,126455515504777),(2070,140202833739933),(2071,32071479521656860587655893754984931468),(2072,1085494519158710445),(2073,77378373754332165681971345),(2074,1878070867628875802),(2075,614076294566438645148876439697),(2076,4462608014786254092587878518456456),(2077,869299744127860893),(2078,84122639843460),(2079,7416419867933875036292),(2080,9298280541413594177693),(2082,9187564026729746694197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711946,get4 s2711946 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711946 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb43b28c8513e9 0x22ca406c1c7101a 0x2212406c80d03ca 0x7bc459888310fa) (w 0x203446d831703ca 0x1f1243ecbd10cb2 0x21f44908659101a 0x22e409d88e08f8b)) (q (w 0x1ac418b8d3b124e 0x1c741b186af208a 0x22b44b58c84901b 0x203446f8d3d15fe) (w 0x1b7c1b185510ae6 0x71c4f086ad07f6 0x368a406c6b10e3a 0x22e243ec7c50642))) (q (q (w 0x2216357888383ca 0x22b635783951105 0x220c51481f31a75 0xc5c6ec874710da) (w 0x1abc356894b126e 0x39ec69d4883915a 0x26843d6876511b2 0x237418b88850212)) (q (w 0x1abc35889491106 0x19641f0880d10fa 0x1c743e28f6d0f8a 0xee232ccbd11e16) (w 0xee62c789a30d42 0x2d423e2cd510ffd 0x19643ff87c5069e 0x16742b446599fba)))) (q (q (q (w 0x1f160ff8cb68ad3 0x3e32406c65912b1 0x34b4295487d804a 0x27a2441c5510d92) (w 0x22b609288858ae2 0x6ea459c44b08e5 0x11d246cc1bf09ae 0x193246dc05f00aa)) (q (w 0x2d7c34e48dd895e 0x237e38b85ef0c76 0xbf41848b3116b9 0x35f42b142fd83ca) (w 0x20146ee832691c3 0x353443d88750e8e 0xca4081877a92d7 0x268e76885b28ef7))) (q (q (w 0x14ea4f4c6a31861 0x2bd460249f59522 0x21c47084a0b9e86 0x3fc441487185da) (w 0x86c41788c518d6 0x2a4658989f29107 0x2bfe6488c9f1809 0x400a5a8c8491b6d)) (q (w 0x1ef46a64b5d9ae2 0x27a64f48328996f 0x1fe610d8a050ff1 0x12a63fc85510951) (w 0xed23fcc53315d1 0x16246e44d2d83a2 0x19ee33d8de29a7b 0x189c417897d14ad))))) (q (q (q (q (w 0x353671d8cb294af 0x2ba26a8c13b1d25 0x2ba60e5838f00fa 0x33225c0cb8118d9) (w 0xf041be4da38712 0x37267ec816686fb 0x377609f84430a75 0x3a4e2a986bf1fad)) (q (w 0xc9c194813f10f9 0x1eec3a3880519e6 0x331c626887b10ea 0x31361e385d890fb) (w 0x10a61e383c50851 0x2a5c1a2831f0691 0x3dfc747882a863f 0x1d6618b87589057))) (q (q (w 0x9fc16a8bd70c6d 0x13043cd883d1072 0x32e43778541093a 0xa5c6c0427f8d9a) (w 0x29f45d1827e852f 0x1af43ac886d10f6 0x9fe1c48317152e 0x1d1c15b83e31735)) (q (w 0x86c18b8a970f76 0x2a5c1c98f56856f 0x9fa41cc3270c6f 0x313c6e4427f878e) (w 0x1ffa5cdc1e918aa 0x29ac6184125824a 0x9fe363827e94d7 0x1a142ea84eb1c15)))) (q (q (q (w 0x26fc0378dd50d3e 0x265c417884d1212 0x1f3430d86550ca6 0xfb45b987c70f92) (w 0x2dce1e382eb152e 0x265c39c806f1bc1 0x87c08287c7009a 0xfa44008cb30446)) (q (w 0x74c1c38fc51596 0x19e64c786789003 0x25f41a28e6707b5 0x1f1c3e48977132e) (w 0xf1c35e8a9707ce 0xee61e383b887b7 0xf6a55fce4f157d 0xa8405f43db85d6))) (q (q (w 0x403205fc0eb01ce 0x2b043ae42a18026 0x4ec0ec83b89597 0x5e00b82a08773) (w 0x403c0d680ad0a31 0x194c4de42a18012 0x1d7c6138fa69747 0x2f5e0e58a970f92)) (q (w 0x163422089751785 0x4ae09587fe92eb 0x309e2c4855518ed 0x16ca63bc6531b51) (w 0x2ae46b34be597ca 0x54a55cc07315e2 0x2ae2578c7b90eca 0x52c1a34ab98216)))))) (q (q (q (q (q (w 0x1e0c50289771b26 0x1f418b8af30f0a 0x2bce7768d928297 0x4cc085821b0f01) (w 0xf1c6598a89150e 0x5a099c317152e 0x1b4a543c56b0afa 0x1e7431389a110de)) (q (w 0x24a447a8925116a 0x33ca492c321125a 0x2e926a5c6bd1a96 0x140c00b4d6792fa) (w 0x42c0388af28a07 0x1fdc249868480e3 0x1d1c41c83468927 0x23ca41cc3170f76))) (q (q (w 0x194c6944d818cb2 0x382e31685571bc3 0x3a3e0f2871d1fa9 0x1d1c419886d14d5) (w 0x29ae1c483270f56 0x3132579c07d15e5 0x27646f84c4d8712 0x276635e83c71fd2)) (q (w 0x32cc15e81370265 0xe244ec83ff078e 0x3322099c31703b2 0x399a09bc6cd10de) (w 0xffe1e686550f7a 0x215c28f81750e6d 0x1dac56b82191196 0x2a5c3c987970f0e)))) (q (q (q (w 0x25dc1a3824312e6 0x38320bac3170276 0x3bb44d047378f1e 0x19dc523476b8212) (w 0xe246658cf51a96 0x4da33bc6bd0276 0x1e223c7c109072a 0x150436886370296)) (q (w 0x14e439984410fe2 0x108c34f86a5159e 0x21b420b87f70baa 0x40c41c880b106a) (w 0x189c57980710436 0x1c609d8317152e 0x52e32884b71ea5 0xa661c982990d99))) (q (q (w 0xc5c4d08a1902e9 0x33243c3879282eb 0x14e618b8a971432 0x31ba3c3c3530ffd) (w 0x26645d247898aa2 0x22e47e388e88f7b 0x1ffc35783c70f3a 0x20e661b86af11f6)) (q (w 0x2e9449b49999dd6 0x26fc439897d1712 0x1af44cc85db11f6 0x2c3c61b85870d5e) (w 0x176e3568e471dd6 0x15dc53e81910651 0x22924ccc38f062e 0x275c2dd8cd91362))))) (q (q (q (q (w 0x1d1c4be89990ffe 0xe3c43d88730fa2 0x257445d83c71972 0x30dc2ed894d1202) (w 0x3bac2c386ad161e 0x144404d8cfc8bb7 0x16842ce888b0fda 0xfa416981c703aa)) (q (w 0x16f43c847ed87ce 0xd7476481f9203a 0x247430888a51e4a 0x1ffc1a98c228b7b) (w 0x1f443f683770712 0x161c1e38cb910f6 0x2474480895d0b7a 0x176c77586ad0cb2))) (q (q (w 0x1e4661b8d688b7b 0x1ffc4eb85bb1641 0x252c3de8cb88fdb 0x24fa3dec3890d5e) (w 0x1e443f687bd1a2a 0x1ab42c38eeb0b7a 0x3fc7b048bb8bb6 0x22ec1e385d9126e)) (q (w 0x1e443f683890f7a 0x3bac2c386ad0d5e 0x1ffa2dec5bd0bb6 0x16f458745db99ce) (w 0x31bc5ca88288b7b 0x2c3c3dec5730f23 0x19ca2dec5bd0e22 0x21041378e5f0b42)))) (q (q (q (w 0x69c7e983bb0352 0x15cc29286df13da 0x193c76286af0d62 0x31d21ddc71b13ae) (w 0x193616382850c9a 0x1a6c50f826f1a15 0x1934339426f8a1e 0x275404487fb04de)) (q (w 0x1ac472a81a9099e 0x1ab4357864f0776 0x19d432c871b0c1a 0x3ee435c426f8b7a) (w 0x21ec65c8eeb0ae6 0x4ec3ff8cf30f76 0x1ac4746891506a6 0x226c35689230b0e))) (q (q (w 0x196413788f31d8a 0x23a2137c5bd0cea 0xeee3568e470d5e 0x159a2dec5650a45) (w 0x46c19d45678e22 0x15d464f464d86a6 0x1e3c31388f88ce7 0x22ee1e38cf08fdb)) (q (w 0x363a474c62d1a51 0x20e62ba8b0f1072 0x2fc108831504f5 0x193423383bd054a) (w 0x27e424485270672 0x1abc41c835309d2 0x2b943638c370c22 0x2c3c22584f70aea))))))) (q (q (q (q (q (q (w 0x15c42b2801709a6 0x24043f688b08423 0xc541c48aee862b 0x17044eb87ff1a2a) (w 0x1b1c1dd8211038e 0x2c3c61b8d8f0d7a 0x2492108c5750aa2 0x21b43dd831719ea)) (q (w 0x1b1c18a838914fa 0x72c43f43158d7a 0xddc47d8aef08cf 0xc543ff835313ee) (w 0x302c04d80890912 0x1844357847b1a06 0x13dc108855115ca 0x15d42b88565002e))) (q (q (w 0x1ac46c783bb186e 0xf1c5444211961e 0x2d2449b4315862e 0xfa43e4897d128a) (w 0x119a1a9c3c70d7a 0xd4a233c1c71bca 0x1b1c35784671712 0x30dc3578c6f11f6)) (q (w 0x25f44a78dd686a7 0x1ecc0818d83140a 0x4ec67a8aa51a96 0xe2435e894d1252) (w 0x249a233c317078e 0x1ffc6b484670cee 0x327c60280431642 0x1abc10883531646)))) (q (q (q (w 0x2a5c6c783bb186e 0x8461378b0f0d62 0xd4e0e3879d15dd 0x18c3128e331081) (w 0x1d94436814d0da2 0x4244d087ad0e8e 0x346c47f8317072a 0x1ffc1a988f51162)) (q (w 0x71c2a885750aca 0x143c64789d71ed2 0x84438d8f171d1a 0xeec61b82550d7a) (w 0x2c3c30886b11b1e 0x3d9c00b414d84de 0x1c442b985671ed2 0x2c3c137814d1dd6))) (q (q (w 0x8462c08c90829b 0x1ffa137c30b1859 0xd3c3ff43538752 0x119e35788e2869f) (w 0x1152274c0a11b49 0x121c41445679c12 0x8dc1d383368b83 0xea41e88b5a8c9b)) (q (w 0xf465a987fe8753 0x170233bc97d11d5 0x73462e45c18ad6 0x32723cec58f0276) (w 0x326a3f6c52108de 0x47c5154145828a 0x7ec1898cfc9073 0x21fe44987fe9083))))) (q (q (q (q (w 0x23922d3c5a71e89 0x42c0a9446788ce 0x3ddc206489380e6 0x34a44b648e38822) (w 0x3b1c1d680ba91eb 0x23e624381e5160a 0x1cca47fc4471a11 0x4e409a8d9b003a)) (q (w 0x5440ab8acd033a 0x2bec3af881d0e8a 0x762ae81090e82 0x4d60e2819f0385) (w 0x4e6275862d14fd 0x67635f85531519 0x67e31984ed14fd 0x28e40e986a31511))) (q (q (w 0x48c21c44ed870e 0x170e38b85c28873 0x1ffa1a6c34d0ffd 0xecc3ff46339aee) (w 0x8d611a87fe8767 0x1ffa114c2290ffd 0xcdc3ff435586aa 0xcee19d87fe866f)) (q (w 0x1ffa19cc3390ffd 0xe9c3ff439b8736 0xcf619e87fe874f 0x4ba19fc33f0ffd) (w 0x49c3ff412f8642 0x45608a87fe824f 0x1ffa08dc11b0ffd 0xccc3ff41218242)))) (q (q (q (w 0x4b609687fe8667 0x1ffa19ac3350ffd 0xd443ff434b8696 0x8be11787fe86a3) (w 0x1ffa1d0c3a10ffd 0x8dc3ff42318462 0x8e611c87fe846f 0xd7a1b2c32106c9)) (q (w 0xc841b0435f8642 0x8ee190823a86c3 0x1ffa11fc321047d 0xedc3ff43318662) (w 0x1d164d887fe876f 0x1ffa48ecaad0ffd 0x2aec3ff492596c2 0xe8e1d187fe924f))) (q (q (w 0x1ffa4a7cb250ffd 0x233c3ff49b19672 0x12b625687fe919f 0x1ffa4ebcbf30ffd) (w 0x266c3ff49d996f6 0x1d2e3a587fe9337 0x1ffa4fccc1d0ffd 0x310c3ff4a1f9442)) (q (w 0x28e659087fe9443 0x1ffa523ccaf0ffd 0x130c3ff4a7f99be 0x2a365c587fe8987) (w 0x1ffa556cd630ffd 0x313c3ff426d84da 0x27fe4ff87fe9577 0x1ffa1b8c3710ffd)))))) (q (q (q (q (q (w 0x354c3ff4acd9b32 0x2b5e1908e64959f 0x1ffa3edc7db0ffd 0x38943ff4af3975e) (w 0x2c966a487fe9643 0x1ffa59ccd6d0ffd 0xc840774435886a 0x2d4e79187fe81df)) (q (w 0x1ffa105c3210415 0xc847d74a0d941a 0x2dee6e087fe96c3 0x1ffa51bca370ffd) (w 0xc8455348139026 0x2e2e1908ea8954f 0x2e3a07bc32101ed 0x2db43ff4b8f8642))) (q (q (w 0x2ebe7e087fe96db 0xc25f9c3211f9d 0x3e3c3ff40318642 0x30767e187fe9817) (w 0x1ffa611c3211ddd 0x27dc3ff4c0f981e 0x5c6190817093ef 0x1ffa20ec41d0ffd)) (q (w 0xc847fb4c3798ca 0x6600c87fe9887 0x1ffa627c3211fa5 0x2d9c3ff4c5d9cba) (w 0x319681987fe96cf 0x1ffa190c321206d 0x56c3ff4c759fe6 0x2ece5d987fe82b7)))) (q (q (q (w 0x1ffa456c8ad0ffd 0x2e6c3ff4c9ba062 0x193632687fe9737 0x3b21d4c3a90ffd) (w 0x1e46aa47ff8a1a 0x15b42bf8016993b 0x32be1e58208993f 0x2892578caf1068d)) (q (w 0x71c18a4a258d7a 0x20c412891299bf 0x33c63e48f7e99cf 0x33ce4c387410f91) (w 0xcf227bc4f70a05 0x113c20e43a18742 0x140e60785f108e6 0x11cc23e80570839))) (q (q (w 0x3e245554cfd981e 0x137427a8e809a07 0x342e2ac81389a13 0x6c2512c3171449) (w 0x81456641b19922 0x32463598946959b 0x48c57e4d4992c2 0x25cc3b08b5c9aa7)) (q (w 0x37ea5aec7c70f96 0x1fc45ae8d071962 0x15542c781d30f36 0x2e5c4c54d558ab6) (w 0x37ec3c9825b0e66 0x32c47c3890d0786 0x355425c8f791a0e 0x2eea683c58f03a6))))) (q (q (q (q (w 0x265c413875b1afa 0x32c43ae87671ef2 0x4044c54bbb9f0e 0x400c5dd8d489317) (w 0x262c488895116ba 0x28144be89e896bb 0x1adc358894693d3 0x2eee40689008d6f)) (q (w 0x14ea6aac1e70af1 0x265c4b98d1d1a46 0x1bac08882969a47 0x59a088c36d0b26) (w 0x7ac510903f024a 0xa41124297869a 0x25f44628a570f86 0x189478142258c4e))) (q (q (w 0xedc0958f968f87 0xa3c1c28df8918b 0x32ca140c7470502 0x2f82147c317070e) (w 0x28861e38cb30d46 0x8ea6b1c11f1941 0x178c293803b0552 0x8c42f54d6d8bce)) (q (w 0x3edc23e4d778c12 0x10ec2934d838c02 0x238c4d78b448877 0xd5419d48e38e2e) (w 0x204a01fc03f135f 0x74c679481383e6 0x369625185849b33 0x36662ae83951b31)))) (q (q (q (w 0x2be657c8b110f91 0x37061ca855d0e81 0x15c46998b55002d 0x21c63784311e3e) (w 0x2d567078d0d180a 0x34ce23a805b0069 0x369266ac5f119a9 0x14f423a8a870a92)) (q (w 0x21c0a3844d11fe 0x23fe0af81bc828f 0x83c7d284a314b1 0x30145aa81470c12) (w 0x358c6378e0f1a1a 0x23fc62a41478862 0x146c00b85490a96 0x3284263805d00b6))) (q (q (w 0x383c6868c0516aa 0x251a107cc6f0946 0x335410784790c0a 0x383c6868c05010e) (w 0x7442dc420f8862 0x3704446881d09ea 0x154407f81eb1a66 0x257c6cc8903010e)) (q (w 0x256445e88e5150e 0x11d4302844b126a 0x2d540a3820f08fa 0x24946868c05010e) (w 0x3fc7078d630862 0x107a0a3cc6f1942 0x83e23e8473010e 0x244c23c809d154d)))))))) (q (q (q (q (q (q (q (w 0x24946868ae5083e 0x51c3008e0f0862 0xd743488ad68a37 0x159a31fc63f1d92) (w 0x18fc6b6456782be 0x3434707820f124a 0x21c23c805f15ca 0x17e21881470c02)) (q (w 0x71448183bf09d9 0x24d407f85671356 0x16c02f895f117a 0x152c2b5844d00ba) (w 0x4c66a84790a92 0x358c492851b010e 0x143c63784a31942 0x383c300820f09f2))) (q (q (w 0x51c57284311a1a 0x161431d8ff480bb 0x7341ca8edc80bf 0x257c49a88bd1256) (w 0x84c13589c3114e 0x1744e38a450d1a 0x10c428780630c02 0xbc04f80f70a7a)) (q (w 0x17c2a4856b1942 0x128c287851309f2 0x174218847908e6 0x1c8469240f78c02) (w 0x3284017809e828f 0x6a40a385cb040e 0x1fec287805d0862 0xbc65041478e42)))) (q (q (q (w 0x716133823a8353 0x1a5c43686251c95 0x8ec7a782670e8e 0x13440a3829f1206) (w 0x115423481a91f96 0x154430084311d4e 0x17445386b701ee 0x51e4af8213117a)) (q (w 0x24d40e68bf71ce5 0xe540a384491076 0x229c07b855112be 0x1adc49588bd00ba) (w 0xa7c0e28696828f 0x2fbc01d84d11d4e 0x328431d8be901de 0x180421881471cea))) (q (q (w 0x24ac02e88a701ee 0x180421885e70d6e 0x115c0a68d6c8077 0x1a4a0a3c6010862) (w 0x51c7e5863b0e1e 0x3a9c22a846909a2 0x3dc35b803b0d5e 0x328201dc6010862)) (q (w 0x148c02e803b189e 0x13e4459403b8862 0x278448940f78026 0x144c346809f04d6) (w 0x11e42398a450bc6 0x2b946508119083e 0x15fc2b680f700ba 0x10c4300803b18de))))) (q (q (q (q (w 0x27c0d48d82813f 0x10c401d8c6f0ada 0x27e0958ca08077 0x143c02f41478076) (w 0x121424484730a46 0x303c3008ae5083e 0x17e0a384310076 0x17c07b85051f65)) (q (w 0x180401d84350862 0x3de2c78c0280bf 0x7344538ac71a8d 0x229c49a888d11ca) (w 0xcd434689e1117a 0x144c52285e30462 0x3fc2a88fb309ba 0x3c7c2468ca10a46))) (q (q (w 0x303c0a3843500be 0x1742188ae50076 0x90474d403b8c02 0x51e09588bc80bf) (w 0x53636b8efb0745 0x1c920d4c6650d2d 0x185481680170b06 0x3c7c2ba84f71ad6)) (q (w 0x75449a88bd111a 0xec48181d90396 0x7160e3805d114e 0x83e49a84311a61) (w 0x71c04780351941 0x20ec0668f1f09ee 0x724446893518de 0x174453820f117a)))) (q (q (q (w 0x301407c8ca0806b 0x33401a80bf0106 0x31bc2b8883b1ade 0x83c45e81c9111a) (w 0x229c49a8f1f09ee 0x328201ac1c700ba 0x339c23a40f98232 0x3345d39007099e)) (q (w 0x327c291420f89f6 0x10c457280f9041e 0x75c44681c5038e 0x229c01a81cd117a) (w 0x265c4e8403580ba 0x3e460241c592e6 0x148a107c08f0106 0x10c426481bd0342))) (q (q (w 0xb341ec866c8343 0x300a09ac4db026a 0x161c2d0893509ea 0x10c423985f1026a) (w 0x174453803b12b2 0x112c06880ff006a 0x68408c81291226 0x4a448980d100a6)) (q (w 0x83c44680630232 0x6863048a58826b 0x338209ac1351941 0x2912107c135193e) (w 0xec2188a6f0062 0x99e2f889468063 0x244c04480570062 0x4d464f8a090252)))))) (q (q (q (q (q (w 0x5a018c20f0256 0x17421880311886 0x83c09489130256 0xc609a8c9f1412) (w 0x22343128ddb15f1 0x11ac4728ce71c62 0x29641c484710c12 0x15fc2c0893512be)) (q (w 0x256421885510aea 0x3e448180350076 0x27e04f84310a46 0xc604f81e50061) (w 0x257c04fc0ef128d 0x18c0ab875f1b82 0x22f401a88a70212 0x3aea077c05d0062))) (q (q (w 0x303a094c0df032e 0x4a209ac0ef0862 0x23c44684f505da 0x1d8c3a78135180a) (w 0x3e0c003804304b6 0x18c01a89511222 0x404077803b12b2 0x229c01888bd020e)) (q (w 0x1d9c203412980ba 0x18c01a8129104e 0x17ea094c05d114e 0x1d744a385f11c9e) (w 0x229c031812902ae 0x179a094c03500ba 0x4a423386090462 0x3be5fa843101de)))) (q (q (q (w 0x13dc2188503128d 0x24d4094cae51e3e 0xbc09780ef026b 0xbe650803100ba) (w 0x18c01a8f9f15f5 0x154402e88a70212 0x2c9c4af83950a46 0xbc6078031117a)) (q (w 0xbe07789350862 0x24347c18101000d 0x1e3ae881b1cf6 0x46c67084af1839) (w 0x1a018c03b13ee 0x2bcc4b088bd1c9e 0x113c2178a590d66 0x178c01889130086))) (q (q (w 0x244421885f1086a 0x17401a8951114e 0xbc5728acf11ca 0x2fd44a3803b12b2) (w 0x30346a44007826a 0x2564003890305d6 0x229c09489350076 0x1882003cbf500ba)) (q (w 0x18246bb8a0d095e 0x10c4637800711ca 0x3282003c02f0076 0x1e0038a45066a) (w 0x1a018c1470679 0x99c23e400784ce 0x10c449a8f1f09ee 0x4e400e40ef805e))))) (q (q (q (q (w 0x244401d895917be 0xd44a8805d114e 0x15444af80ef000e 0xec21881a0803b) (w 0x366c3b090008253 0x272408581030f96 0x4e41758cf3130e 0x1b3c1308d86825f)) (q (w 0x1d8c4be89730e5e 0x37ac12d875f0eba 0x1f5c08581030e66 0x2bec3b28f98826b) (w 0xbb47d6888c828f 0x7940a3813505a6 0x115c2c48d9b0902 0x4bc4818139096e))) (q (q (w 0x317a097c91112a2 0x67410c84811bd6 0x4a4472812f1346 0x12dc35a892b0272) (w 0x7445e8c9f0afe 0x254402e88a71222 0xec4ac802f006a 0x1544003895f01de)) (q (w 0x3e6412d8faa803b 0x3348038d08825f 0x16e42c3888d03ca 0x223209ac5b31d76) (w 0x70409880cd1546 0x7941ec8d79037e 0x16243df816f0273 0x4bc240851d0d7e)))) (q (q (q (w 0x51e25b89511222 0x10c40a381a111c9 0x206c4138767000e 0x257c35a892b026a) (w 0x229c01a802f01de 0x2b9401d895900ba 0xbb4758888c828f 0x4e40d28ab505a6)) (q (w 0x13ac316812911ca 0x4d44138767028e 0x240c45e8c9f0afe 0x2b9400e8389072a) (w 0xbc01a805d114e 0x257c077803b12b2 0x394200ec551000e 0xd6133857f0076))) (q (q (w 0x258401a8a251179 0x1c02e88a7003a 0x76637895f01de 0x11e201ac7991f45) (w 0x31bc5f4844704ce 0xbe00e802f0862 0x265c4b9858f13a1 0x209c3b38c8481df)) (q (w 0xbc04f892a8253 0x1744538007003a 0x27e3848c92805f 0x1ba209ac2370679) (w 0x1bc3cb413989e2 0x15fc60a41478e72 0xec40fd8f42832f 0x13bc4de41a18b02))))))) (q (q (q (q (q (q (w 0x34644368b088383 0x3d620fdc6bd0e8e 0x344030420f8a2a 0x1a7c62586e084b7) (w 0x1c642b98f0484c3 0x9ae78f8f7284cf 0x170427b81f30b99 0x9ac7da85730e32)) (q (w 0x28d2133c57304ce 0x9ae38c857303e6 0x119a14fc5a11df1 0xd6415642cd86ae) (w 0x15cc742806c86af 0x251a203c2671842 0x30845c5840706ae 0x190436d4357978e))) (q (q (w 0x1c6476a85990ffa 0xd5c358835704d6 0x101e7b98f2a86af 0x101c4d983fb0559) (w 0x9ac38c83e10b56 0x101e5ac848706ae 0x308420fcb8b128d 0xab41fd8c98885f)) (q (w 0x101c00b86df085e 0xfee2b9826b0e32 0x16647b981f31e55 0xd5c135871907f6) (w 0x2e0c08b82b487f7 0x1464155801711a2 0x3cac2e68d5319da 0x2d641cf83b1170a)))) (q (q (q (w 0x2b941fd82050ae6 0x99c38c826b06ae 0x1e1c15642679f76 0x2ea40358fb084d7) (w 0x35440aa8cd914e2 0x1eec3b287c710f6 0x4ec54b87b912ee 0xf4215ac1cb078e)) (q (w 0x3ce47d3435186a2 0x2a5c3dd87670692 0x1b9c15a44078396 0x164c6ea8f510222) (w 0x101c4058a230b2a 0x2f5c4258875105e 0xdec16e87b50f32 0x2a5c66c8a710716))) (q (q (w 0x4460e583c70276 0x296c7a8801f1e41 0x12fc3b0884d0692 0x36ec4768977132e) (w 0x2a5c3e387cb0f9a 0x44415ac3c70276 0x7c446288bd0396 0x4ec1e38e9f111a)) (q (w 0x240c49d896112b2 0xd4449588a712a2 0x2d5c38a87110dfe 0x3362088c25504ce) (w 0x22f41e381cb056a 0x240c49d896112b2 0x258215ac8a712a2 0x15cc13588d51642))))) (q (q (q (q (w 0x229a16eccd9078e 0x9ac4ac435184d6 0x23542b98b20880f 0x28842ca8444886b) (w 0xacc21a89611582 0xddc13588d50746 0x210c0e584070276 0x36ec3b08d51172e)) (q (w 0x72c16e87c70f96 0xb762038377152e 0xad2203c26b1179 0x954133826b1922) (w 0x101c1a882dd0cea 0x44608883b706ee 0x99c088826b1205 0x444135892a8223))) (q (q (w 0x115c3cf4111951a 0x82c4a3426b8ae6 0xad62d5885f0417 0x15cc37e88590ff9) (w 0x16ac38a87f30416 0x9ae13582b508ae 0x9ac15ac79f1255 0x44608884570ae6)) (q (w 0x115c2b9806d0569 0x2dac37041118222 0x3ac072850b0556 0xaae0f484a684d7) (w 0xad604b809900d9 0x25dc4cb8e9914e5 0x1c7467c42dd879a 0x3b2c47d88a1128a)))) (q (q (q (w 0x20448943518d5e 0x394203c467011a 0x1462072c2d305d6 0x158221ac48b090e) (w 0x1b3a222c799102a 0x7a47a2444795be 0x4941a68144889b 0x9f423341459842)) (q (w 0x11561a9833e84fb 0xcea118c23108cd 0x2146024115822a 0x11ae12189da88d3) (w 0x70a238c5010ff9 0x340c1378fff1cee 0xe6c1a981450a5a 0x253c3918aab0196))) (q (q (w 0xa740f588d5069a 0x7442ae8e7088e7 0x257c1a98145117a 0x3f5a242c961053a) (w 0x1214446847309ba 0x22f44d486bd0aba 0xa741a983a712be 0x163c2d588d506ee)) (q (w 0x30120a2c961028a 0x2c3462d8acd13b2 0x2e6a239c34d040a 0x316c0504485869a) (w 0x8141a68d751696 0x11a2242c473090a 0xd346ba83711696 0x274a1b8c48508e6)))))) (q (q (q (q (q (w 0xe6c1848469869a 0x2a6a239c8c30c66 0x247c62b8ee9097a 0x1b4c313893b00ba) (w 0x207440f897d149a 0x157427a81d1145e 0x24d445e888d12b2 0xd4c1bb8a9713de)) (q (w 0xacc1b8829d2026 0x2344239846705a6 0x1be42c3839b13ce 0xf4c5558469058e) (w 0xb1e31983a71186 0x51613689ef0289 0x51413689ef1269 0x51631982c706e2))) (q (q (w 0x282136c37104d9 0x2e6c62d816d1696 0x18cc201834d052e 0x314a0a2c26d028a) (w 0x214233426d83d6 0x5160928144810b 0x148a14bc86b0da5 0x1ec5ed84211c52)) (q (w 0x26a459e888703a2 0x2d341d7839f1846 0x163c27781eb1d46 0x252c49889191172) (w 0x119c03685ff1fba 0x308435788cd028a 0x1ab41ad8fc90d62 0x3bac3898cf9199e)))) (q (q (q (w 0x1abc4668caa80db 0x1b60368eeb0e26 0x383c69c826d1809 0x33e43f6835b00da) (w 0x1b461a805d10ba 0x1b6775871306b6 0xcb2163c6b11841 0x3722196c6cf15be)) (q (w 0x5246688d6118b6 0x111c664434d86b6 0x119a1b8ca0512fa 0xe541ddc3bb101e) (w 0x115c03681450292 0xf4e357805d126e 0x7dc7038a3d207d 0x1abc1ad83d31172))) (q (q (w 0x208c6e882c687a7 0x514514855d10d6 0x1abc1e9891900da 0x5045a687ee888f) (w 0xd6c08f8c5b1c0e 0x1abc22388b903ee 0xd34744903c888f 0xd36102835b169a)) (q (w 0x3012234c9fd002d 0x172c30e84ff09d2 0x11a451a85a10aea 0x2d3464c834d0c26) (w 0x24c41028b370e3e 0x1abc33a83d3088e 0x35ec3f7434d86b6 0x31a42de8d391c7e))))) (q (q (q (q (w 0x8147608b4d087a 0x17fc1ad8bd108ae 0xd344a2871d19f2 0x3a3c45c43d38d5e) (w 0x86c1e989311496 0x119c67c8ee7062e 0xf844a283510e3a 0x1abc466835b028a)) (q (w 0xd3403686bd0292 0x1b635686af1296 0x4a13cc27908cd 0x1eca009c57d0ad6) (w 0x128c007434d86e2 0x6ac75880ed0a96 0x2b41fe84050366 0x25840e08958801f))) (q (q (w 0xd460128fbc8383 0x2272113c2271329 0x229a1adcec31dfe 0x20421e9c8bd0396) (w 0x1af43c74447892a 0x1216307846688e7 0x5c2244c6af0e0d 0x7d477141718c3e)) (q (w 0x128e0fa8c66891b 0x277a253c1ef16e1 0x1c2416544af83c6 0x56e0ae815a8597) (w 0x38d20aecae511bd 0x7c430a44cf8906 0x13a6286884089a3 0xa7a275c5751e81)))) (q (q (q (w 0xec68a429f83e2 0x140e32f901089db 0x20da006c00d04dd 0x5143ed426f8c32) (w 0x143635785b08a0b 0x20f220ecae50839 0xf1c644451b8c36 0x15260f18a0a8a7b)) (q (w 0x31422a5c1e5200d 0x186c2144561a076 0x159e32a8c768853 0x340a2b5c38913d1) (w 0xe242ec456d86a6 0x100e2018b668ae3 0x39fa2c1c1ef2071 0x1b640a645858e2e))) (q (q (w 0x166610c88ca829b 0x40ba2d8c1ef14c1 0xff439a45b983c6 0x124e31484928b7b) (w 0x12a22ecc31711f9 0xd7423344a99106 0x119a300c6bb06bb 0xc0423346098c1a)) (q (w 0xc0e18184668603 0x119a182c30508cd 0x8a4233422b8456 0xbd617a84668453) (w 0x119a186c30d08cd 0x181c233430f861e 0x183630884668c0f 0x119a301c60308cd))))))))) (q (q (q (q (q (q (q (q (w 0x17e423345f38be6 0x17f62fe84668bf3 0x119a1acc35908cd 0xc44233434b8696) (w 0xbe617c84668623 0x119a17bc2f708cd 0x9a4233427184e2 0x25e04b846684d3)) (q (w 0x119a04dc09b08cd 0x244233409d813a 0x23604684668123 0x119a040c08108cd) (w 0x8bc23340898112 0x9261248466845f 0x119a125c24b08cd 0x8b4233424d849a))) (q (q (w 0x8ce1198466845b 0x119a04ac09508cd 0x1e1c233426584ca 0x9d613a84668c1f) (w 0x119a139c27308cd 0x9dc233427b84f6 0x94612a825084ef 0x8ea11ec2550479)) (q (w 0x9541b3423b84aa 0x119e12a861686cf 0x282308c2550c25 0x95405140a184aa) (w 0xd9612a83648147 0xd821afc25506bd 0x7645ae425584aa 0x184e5dc88f486c3)))) (q (q (q (w 0x8ea30ac2310bcd 0xaa62f185e70552 0x3a2a2f1c6030bcd 0x3afa30bc35d0c12) (w 0x406434c4619871e 0x1ccc81a87a88c37 0x41c0c781890202 0x7f45bb461d952e)) (q (w 0x224c3c0461f8622 0x84195404f809e 0x1ffa010c10b02a6 0xd2c20546218622) (w 0x228403688fa8c53 0x65406f46338d5e 0x3a744af419583a2 0x1cca31fc5510b02))) (q (q (w 0x162c12280f10006 0x388c1a1836d1212 0x18ac329828306d6 0x1a146c584931e62) (w 0x2fec4af8b2f1372 0x18fc0d980a501ba 0x364c07f8195117a 0x25dc4cb875110a6)) (q (w 0x1e341bb8a05105e 0x36c43c287830f16 0x254433a82ed1b42 0x13c403d83171222) (w 0x240a001c21b0ba2 0x7440ed88bd0762 0x18f421b85ea814b 0x22347728b2881bb))))) (q (q (q (q (w 0xbdc60c40f1923e 0xd0e0c8861c832b 0xcb21b6c12b08a9 0x24ec31285f31b72) (w 0xcb635e8ba50d9a 0x12a222ac0911b55 0xc6c19544a98c4e 0x50c7ec458b8206)) (q (w 0x1e6c70085d88287 0x1b4c35f862d0fe2 0x14aa2f5c3890d9e 0x17b22bfc57f086e) (w 0x2b8a30ec44f049a 0x33f2119c5f30466 0x18f621886051ab2 0x18fe04282cd1359))) (q (q (w 0x11365a5844d0141 0xd54092803f0d75 0x1c3c3048600807f 0x484117833e8c83) (w 0x9f475982788243 0xc16182827c8ccb 0x5dc0bc8ef31809 0x24d2336c1bf0386)) (q (w 0x25c0b1468d9a76 0x36dc15e8a788d23 0xe043bb42bd85b2 0x1ac6776832e8d33) (w 0x1a2432f8b850db9 0x4e00986da8d13 0x154145822904f9 0x2e425a46b58492)))) (q (q (q (w 0x12d60ff85788173 0x5a2bcc6b504e9 0x3b0400b46b589fa 0x13f42b280168d7f) (w 0x8146778ec10b8e 0x32642d080168db3 0xc7a374cec10dcf 0x159427b4217842e)) (q (w 0x5a2b2c5cb0b8e 0x2d042b2859f0b36 0x3fb437385ca8b37 0x191c11685e48b3f) (w 0x2140488c04845b 0x306060891a8df3 0x1202348c0ff0d21 0xa4470147079e36))) (q (q (w 0x2c406480168e33 0x5a064cfef01d6 0x32439ac50b09fe 0x1d4606680168e9f) (w 0x5cc360831d0ead 0xbcc3d087690eaa 0x16942d3801682e7 0x8a418245a583d2)) (q (w 0x1fc431686d2860b 0x1d5e1868e868d83 0x145a3b4c377110e 0x3b426682b1094a) (w 0x50437c42b1815e 0x93413b414182da 0xbe4125827a894b 0x110c03345178bf2)))))) (q (q (q (q (q (w 0x1dfc002873280cf 0x1e1e2558cf68eef 0xe822f8c5f114dd 0xb24145825d0426) (w 0x23c007425d8482 0x49c5bc833c801f 0x4d61d98134824f 0x60008e150f5d)) (q (w 0x6aa1d9c3171431 0xe243ac41b7836e 0x2040468c048eb3 0x8c430182768103) (w 0x188605886208f17 0x33fa3cfc1231809 0x2747fe47a983ea 0x1d4407547af890a))) (q (q (w 0xc443a8c1e319fe 0x238a3dfc0970f6b 0xb3657282cd03d6 0x33fc3a88501002d) (w 0x376413747cd8622 0xb646c547d79432 0x16445d147db8caa 0x1fb64de8ef50b23)) (q (w 0x2b40578e490cd9 0x78c3e647ef95ca 0x13c43df888c8f9b 0x1ed444647bf89ba) (w 0x278a3dacbef1aca 0xe1c18a47fb8572 0x3f9c3838ad2862b 0xc663f8831b0632)))) (q (q (q (w 0x21ca3ffc5f30bc9 0x47c450481586e2 0x3e6c45548379172 0x1d3c0568c04907b) (w 0x1d3e04081fd099a 0x1d3c07680b1002d 0x3b604081fd1cf2 0xb2c3848d55002d)) (q (w 0x25c31042cb83ce 0x1d3e1ac86ba8c43 0x395a420c71d0c12 0xe4c4f9484b85ee) (w 0xa5603c829490b3 0x91a42ecfbf188d 0x37844b6485f8052 0x25f44cb8b091826))) (q (q (w 0x220e35e881d1036 0xd94666839d1119 0x229c48889511106 0x2cc4d4439d95ca) (w 0x7947ef85bd081e 0xe4c69440b395ca 0x3daa449cf3f12f6 0x28144be89770532)) (q (w 0x3f9c0aa875f0eba 0x2ae447888930206 0x224e3f883170d7a 0x3d0c056808d0b05) (w 0x6b2046cae503ca 0x4640bb8af50ac2 0x3d2a2b0cae503ca 0x13a477244d789ae))))) (q (q (q (q (w 0x203c49d44e980c6 0x21c626e88708b07 0x2fa244ec54d0ff9 0x2174301863b1a02) (w 0x21761f08fbf061e 0x1e4a459ca271991 0xbea461c3810726 0x386407080cd193e)) (q (w 0x2b9414542fb95ca 0x231657289a88517 0xe92465cae51539 0x2b9448e43a595ca) (w 0x23565728aaa919b 0x2d1246fcae51661 0x2b9433848e595ca 0x23b65728b7e8ce3))) (q (q (w 0xe8a478cae51709 0x2b9446843a395ca 0x23d65728bb691a3 0xc2247ecae513f1) (w 0x2b9462c430995ca 0x24365728d3691ff 0x2cea3bccae50ef1 0x2b9476f491b95ca)) (q (w 0x24965728b52923b 0x31124a7cae5182d 0x2b9472d499595ca 0x16c657285b09347) (w 0x39aa4d4cae516bd 0x2b9418549ad95ca 0x270e5728fde8617 0x16e2201cae50805)))) (q (q (q (w 0x2b9417e45b995ca 0x152e572854a85fb 0x16f22c2cae50b09 0x2b9481d45bd95ca) (w 0x27465728e8e938f 0x204a4eccae5143d 0x2b94471481395ca 0x277e5728cfc91c7)) (q (w 0x15b20a6cae50299 0x2b9459e456d95ca 0x19b6572866c93cf 0x18f2344cae50d11) (w 0x2b942bc463d95ca 0x976572825c8af3 0x1f6a4f4c569002d 0x170a3dbcf310f6e))) (q (q (w 0x231420647db97d2 0x59c08986f893df 0x128c489411382d6 0x3f9414549f99f26) (w 0xac24fec84b074a 0x27f41d283030456 0x29b2115c0ad1096 0xac63c68a4d109a)) (q (w 0x232c0f2830113dd 0xe96133835e8607 0xe243ac886d14f9 0xe1c81249ef878e) (w 0x2524099893693fb 0x9f2099c8a11296 0x2522504c2752056 0x1e941964a0b84fe))))))) (q (q (q (q (q (q (w 0xb4432881c510c2 0xddc46f824b0196 0x794446830d081e 0x206444183bf199a) (w 0x254448883170276 0x1adc49589470b1e 0x15642ae88bd12b2 0x2e2c4af87230aa6)) (q (w 0x24ac4b085ab128e 0x34a2196c8a70d6e 0x2a943d2862f097e 0x155c2af89a10f1e) (w 0xe5418b86bd0212 0x2184085856e8c5f 0x103c1bb8ba5026e 0x4ec35e8819077e))) (q (q (w 0xc945e04a0d8c4e 0x2da455e87e3105e 0x4ec48f888d1dca 0xc9631386b71256) (w 0x1f8414c80671bf1 0x29dc1e588610f4a 0x164c2a188190ade 0x126421383ff1022)) (q (w 0x1af4446832509e6 0x247c317813b062e 0x24444a886b71256 0x24ac772870d0c4e) (w 0x16c2192c6b7123e 0x131c2f641a38346 0x128421a85190efa 0x1d747ba43ff9ab2)))) (q (q (q (w 0x161c6b78d230afe 0x4ec77283ff0b8a 0xffe6fe8673180a 0xffc186856901d9) (w 0x19cc2f98c05049a 0x22f42a88dfd128e 0x24d4133895f0c5e 0x24ac4ac8961123e)) (q (w 0xffe48889510d6e 0x1ff408c81771a3d 0x121c6e640ed81da 0xc3404684d101da) (w 0x18bc45e8551064a 0x256449a826712be 0x24444a886b71256 0x26cc1ff891f1276))) (q (q (w 0x2584481832d114e 0x26844378ba4811b 0x7240a740ed872a 0x10ba08cc88d1dca) (w 0xe7445e414f8d6e 0x154c2ac855d0e46 0x53c4af85ab0b1e 0x1adc4ac892b12c2)) (q (w 0x25f46f68174864b 0x1fac3f187e10e8e 0x127424c84951bc6 0x14e410688c2865b) (w 0xf2c3dd87470d56 0x20644058803079a 0x20442c985431e0e 0xc5c09d862f065a))))) (q (q (q (q (w 0x83603e870d0d7a 0x217c39987e71c5d 0x1ac418d87630432 0x42403e876b02a6) (w 0x83218dc7d3072a 0x24ac4ac89610ba2 0xc9448889510d6e 0x234481814f12be)) (q (w 0x2a42106c8a7123e 0x1af42c785530ab2 0x834038893a864b 0x247c046814f12be) (w 0x24ac4ac88a712a2 0x107c4af408d8d6e 0x28320a7c6b71256 0x33340f2888d061a))) (q (q (w 0x22f4017893b1106 0x154c2ac855d0e46 0x254448885ab0b1e 0x258436386b71256) (w 0x1b1c00e420d92b2 0x24ec3138472865b 0x37142b484f6873b 0x6c21ffc1ff0b0e)) (q (w 0x23e40bd8fdb1cc6 0x33946b787fd09d6 0x24ac09d8227077e 0x2c8c0ff86bd0d6e) (w 0x12441ffc3ff083f 0x15444a889111022 0x10be45e893512c2 0x367c239ca53170d)))) (q (q (q (w 0x25f46a08444892b 0x21cc1e683cb0e8e 0x1654609822710f6 0x4ec217847f0ca6) (w 0x2544196893b073a 0x258435e86b71256 0x2340a78903041a 0x6c2217c8a712b2)) (q (w 0x107c21688851f66 0x155c2c984f7117a 0x251c2fe842f0a7e 0x1adc495820d126a) (w 0x53c4818551114e 0x384a0d8c961011a 0x107a034c42b00d2 0x2544488879b0922))) (q (q (w 0x22f4481855112c2 0x1f642c380691e4e 0x22343aa879709d6 0x200c4248e11057a) (w 0x86c22b84a90f0a 0xc9449a8bfd117a 0x189c40783810726 0x254435b892b12c2)) (q (w 0x10543fb40699222 0x21cc3ea882f18d6 0x16545898c130e7e 0xe4c034847f0ca6) (w 0x24ec313880f0702 0x53c35e81b1065a 0x229c4a8808d08ae 0x1adc495896112b2)))))) (q (q (q (q (q (w 0x42418c89a080d3 0xc8a046c3890396 0x20440e5808d139a 0x1eec67a408d8f36) (w 0x127461881b190da 0x24442a0858f011a 0x258435e895912a2 0x23635b891f1256)) (q (w 0x24ac0468dd712c1 0x1a40a788a70d6e 0x24ec0d88ba4811b 0x25841c486c7003a) (w 0x229c04686b71256 0x2364ac8069029e 0x12c3548bbd0ef5 0x1384262853b0a6a))) (q (q (w 0x24ac488891f0882 0x2d2449d801d0d6e 0x25f44028a4d071a 0x304c439887510ee) (w 0x234329859503f6 0x53c36383890d7a 0x229c4a8891100d2 0x1adc495896112b2)) (q (w 0x1a63758d9e8097 0x23635b892b12c2 0x31c433e85f30e79 0x21b43c684f314da) (w 0x21a44268867149a 0xc6c10c8dea83f7 0x4be09781df1e9e 0x847f3804f1a25)))) (q (q (q (w 0x4ec1e68347000a 0x2e1c0fd812f062e 0x25844958911011a 0x1adc48f894712b2) (w 0x21b43a387670f76 0x219c5268861132e 0x1649d87d30efe 0x13e636810b1991)) (q (w 0x25cc4368747000a 0x1e543b987f10902 0x218425f89511222 0x24ac4ac8961123e) (w 0x14cc0a940058d6e 0x1e403380f11f56 0x247c495891101ae 0x293443687670d6e))) (q (q (w 0x1e3c0ef406790ce 0x1d1c02780671126 0x208c6e8897310da 0x1e543b9848110d6) (w 0x218425f89511222 0x258435e804b0d9e 0x247c35b892b114e 0x140a789590c4e)) (q (w 0x21ac4118dd1114e 0x25840a786bd0d9e 0x24ac48f89590096 0x1a433e40058d6e) (w 0x247c4ac84e70c5a 0x13e35b892b12c2 0x24ac2f9813b1a45 0x10940a3406792c2))))) (q (q (q (q (w 0x2ef47f08de30886 0x39a40278d7100ce 0x21b43dd89511222 0x2934430899712e6) (w 0x1b3c434884d10ce 0x1adc49589610d7a 0x247c4ac84e70c5a 0x385c459404f9276)) (q (w 0xa4c03582f10f42 0x2d8c3fb8c7108ca 0x13c2118f5d1cd2 0x2444002862d09ce) (w 0x21844cb88a7128e 0x21344338831149a 0x1af4367886b10d2 0x25640258961029e))) (q (q (w 0x11cc7304005923e 0x10c18b813b079a 0x1adc4958233180a 0x25644b08655128e) (w 0xf3412187b0809f 0x13c034c2d90276 0x26cc3bf857515ea 0x163c6af87f1126a)) (q (w 0x24ac4a889110b2a 0x1adc48f895912c2 0xa54386404f9276 0x34a41e6856709c2) (w 0x211c09d82270d96 0x2544488806710c2 0x258435e89591256 0x4ba033c6b7123e)))) (q (q (q (w 0x1d9c3a384f309de 0xb643b9887b142e 0x1e542408655057e 0x1f438689f30fe2) (w 0x2544488804f00ce 0x251c4ac89611256 0x13e49d86b7123e 0x357c69486550929)) (q (w 0x19e1c983810b2a 0xe4c1c08377009d 0x12c4538395117a 0x3572027c005029e) (w 0x21a44cb84bf109a 0x13c3138b0710c2 0x12c49589511222 0x247c4b086bd12b2))) (q (q (w 0x141c983810d6e 0x10c5c6404f829e 0xb741a385251bf2 0x24ac4a883170276) (w 0xe044b086bd0d6e 0xe5445e85750726 0x21841c0895102ea 0x24d443687470f76)) (q (w 0x1b2c43588231ba2 0x25644b086bd0c5a 0x229c35b892b123e 0x14027814f0096) (w 0x15d46af841e800b 0x24d41e5821f110a 0x393c6cf8a6901fe 0x254448888b305ba)))))))) (q (q (q (q (q (q (q (w 0x24ec35e86b71256 0xe7445e86c7003a 0x1d1c3dd8861114e 0x7449d8b0710da) (w 0x17f44b086bd0d8e 0x1b1c00e893b101e 0x19c23b8612809f 0x21844cb804f0726)) (q (w 0x244400e893b160e 0x1adc49588a712a2 0x12c4b086bd0d8e 0x13e4a3814f12b2) (w 0x393c49a857507fd 0x1adc495839d117a 0x744ac8961114e 0x19e2fe814f0d8e))) (q (q (w 0x18b436588610922 0x12c4b086bd12b2 0x24ec4ac880f029e 0x1ae0a786c7003a) (w 0x42c35280490e65 0x1fd42ea858b1c4e 0xe04033821b0926 0x244400e893b00d6)) (q (w 0x1adc49588a712a2 0x25f424889470d8e 0x20c4430886d0e8e 0x1b2c434884d10ce) (w 0x240c002804f0c5a 0x53c4b086bd12b2 0x4ec78340058096 0x1adc495886112e6)))) (q (q (q (w 0x200c6de88c28093 0x4ec1138f07079a 0x14742c986bd062e 0x12447586cf009f) (w 0x256402588a712a2 0x144b0814f0d7a 0x24ea002c6b71256 0x6c453e401d803a)) (q (w 0x12c0a780050712 0x229c35b892b12c2 0x4ec18b83ce800b 0x20240108b808093) (w 0x1ecc3dc8a050eca 0xc5c2ac80490097 0x24d2033c3930276 0x3244002406b8cde))) (q (q (w 0x209c3dd8048800b 0x3eac7b240498726 0x1e641f8f2f0902 0x3322046c7351551) (w 0x1d745028ae7150a 0x3c6206bc1530ebe 0x29a078c48309fa 0x4be77284e91ade)) (q (w 0x6c666289691871 0xd1c53b851d0095 0x125c75282991bf2 0x21843ae87a51036) (w 0xc5c50785f91a46 0xf2c1e6858f0d7a 0x17e40a541df9fc6 0xf8c3788c130482))))) (q (q (q (q (w 0x110c3dd8879152a 0x211440588090086 0x1e4c3cc88570e66 0x106443087a50532) (w 0xf2c0ef810b0206 0x1af42c78fe3079a 0x24442fd83170cea 0x229c48f800512a2)) (q (w 0x1adc4958b8b12be 0x145434e414b928e 0x1dac3c78ee50c4a 0x77e4538317000a) (w 0xb7434c82991bf1 0x1d7c3ae8a0512fa 0x35c57881530886 0x77c45e8575025e))) (q (q (w 0x1c8448f892b12a2 0x1af445383170d6e 0x257c2fc8005061e 0x1adc002892b1716) (w 0x1dac4e188bc81af 0x247c002807d06ca 0x2ca097c8a7062e 0x2ce2fc830f0466)) (q (w 0x12d405388f90ff9 0x3c6390857501e2 0x16f434e90190365 0x35bc2ce84cf0a12) (w 0x270c2ba80b301e2 0x229c07f8109117a 0x1c8435b892b1716 0x2ce00285f9061e)))) (q (q (q (w 0x2cc35980d712c1 0x24ac5c5895f025e 0x26cc00287210d6e 0x240c4a3814b126a) (w 0x79446f84088167 0x229c09d80b281af 0x2162059c6b71256 0x75c3308c79130a)) (q (w 0x244424584b70f6a 0x229c09d800512a2 0x27ca078c6b71256 0x31e44c283931ef2) (w 0x1af409d866102a2 0x3f8c1e583cd0b1e 0x1c84287859e825f 0x25841df8fe28297))) (q (q (w 0x270c2de8b9f081e 0x2e9a0efc1e512be 0x327c4468af50a26 0x4bc078837703ae) (w 0x22f44a889111992 0x1401d893b0dc6 0xf2c1e6858f0d7a 0x229c35b892b1fc6)) (q (w 0x1960eb806481e3 0x144c5828b2b11bd 0x19444687b51aca 0x3c407f81030e72) (w 0x1e9401082990f2e 0xf2c72788610eba 0x258435e8fe3079a 0x244418781df0e16)))))) (q (q (q (q (q (w 0x17d409d831712a2 0x794002803b08ae 0x2e2c4af86e3117a 0x8635b892b114e) (w 0x22341bb83130811 0x1d743d28aa31bb2 0x25847f18e4f077e 0x841b289c30e16)) (q (w 0x22f401d81e51276 0x229c09d83170dc6 0x257c00284570bea 0x8635b892b1716) (w 0x8449a89b30295 0x2cc4818005128e 0x197c05b828a8043 0x5e480c86970cba))) (q (q (w 0x2c140d781b317de 0x19601d84570bea 0x1a5434e8ced1dad 0x101c3e640b38fe6) (w 0x257c81088a681e3 0x8435b892b1716 0x52e49a89470bf6 0x24ac45e81090cc1)) (q (w 0xe2445386b707a6 0xb2a0efc021029e 0x22ec4b085750c86 0x1adc002892b0276) (w 0x840a7814b114e 0x8360ef858703f7 0x25f4081829902e5 0x1ecc55282b9140a)))) (q (q (q (w 0x33d41e38ccb1a96 0x1af41c483170276 0x24ac4a8859302e7 0x61c0a786b70cea) (w 0x229c10681d503be 0x3372149c0050042 0xa5628a81e70e12 0x223414a829312c1)) (q (w 0x14453820d03aa 0x77c2c3814b0042 0x29f458b86cc841b 0x19d413f42938d7a) (w 0x84106814f000a 0xa5475581fa841b 0x8344b081df03f7 0x52c0108005114e))) (q (q (w 0x375c495420d8b0e 0x840a788a70d6e 0x168c0fd414f841a 0x14453814f12c2) (w 0x160ef814b0042 0x3cb42b98715191d 0x52e4b98f068043 0x34720a7c44b04b5)) (q (w 0xca4193851f156e 0x7144c985370caa 0x209c40d874712e6 0x163c43185b70886) (w 0x1adc495891112c2 0x10320efc91f09de 0x7ac1ec82f511e2 0x77c0fdc70113a6))))) (q (q (q (q (w 0x257c48180050186 0xc9c28f8cae83bf 0x265c4c985371446 0x206c3dd874712e6) (w 0x218c2db8443104e 0x254448889610b1e 0x247c27786b71256 0x30120efc1df1922)) (q (w 0x92c126828b1376 0x17cc11985ed1592 0x24ec1118416841b 0x24ac4a88213041a) (w 0x58a12dc9590d6e 0x8342f68e7704ca 0x8360f585f30466 0x2562132c49b1275))) (q (q (w 0x7ec4b041df83be 0x348c656427f8b1e 0x126a14ac3170be6 0x194432a86a504b6) (w 0x20cc783853700de 0x1eac4b98997038a 0xa5449d83290f4a 0x25644b089471222)) (q (w 0x24ac220843f062e 0x3c7214ac91f0d6e 0x223429488bd014a 0x374404b85510322) (w 0x39dc116881b02c6 0x142f982331a46 0x24ac4a381c712be 0x29a2052c0ff0d6e)))) (q (q (q (w 0x37e411182211952 0x19546ea86a50f02 0x3c1c29b8dc300de 0x25cc4cb81c51a3a) (w 0xf2c6fc8a76838b 0x43c3a1851f079a 0x9410f8191082e 0x206c41683271ba2)) (q (w 0x29449d81c50f4a 0x24442208443052a 0x257c13f814912a2 0x1adc4958961000a) (w 0x9618b891f12b2 0x118c19380471bed 0xd1c19480a51276 0x1d1c3f383cd0796))) (q (q (w 0x202c40387430f76 0x254418b80250a76 0x144af827f09de 0x256435b892b12c2) (w 0x9346024025923e 0x17cc10685ed022e 0x7ec01240478466 0x3b82012c00512be)) (q (w 0x92052ca4309a6 0x1448181df0186 0x370c037845a804b 0x32b44b989971a3a) (w 0x163c18b82150432 0xb8c24c8d28821f 0x215c03a8263118e 0x3c1c0378dd10c62))))))) (q (w 0x1f9c4268823068a 0x25dc4b989970e5e 0xcbc3d287ab0f5a 0x163c18b8441021e) (w 0x38b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,419277059632539073082280557641188797390853),(1,41209313334673954161724210203140104209),(2,16644243509),(3,136354811420724),(6,72845455315073572302602373),(7,5213076978371768834200345217474693),(9,1153060608667140231),(10,999920074092650643),(11,14631420108),(12,81922609283096),(14,138555109744740),(15,1261025489527685125),(16,1139547061341659337),(17,99143871148963304418385990),(18,41210936142850764454436543337775562774),(21,126034243265919892595023877),(22,515044718053547161499015979150),(23,16644874441),(24,1116996072687173660),(25,564563529583925776382690467982),(26,479136350120297425260026634645980542402589),(27,56825601668094157741260933),(29,16175112393),(30,1153060608130384072),(31,1153058407227531316),(32,7416329789343385321605),(34,309073252423276170384538187657179788771233073170071596),(35,42041865993608952710272397486922604584),(36,7160002588761782540031798465175577),(37,3467910173715340959178941938939006758993207318),(39,2576175536713807467387839675015193),(46,15369576601),(47,1117023565042466855),(50,343045836812808012839680556864115559342228),(51,94295812791104397439008370262570317359316512591487001),(52,38387564128778437565685785),(53,1148554260529029216),(54,16711688345),(55,210015244501051),(56,2535581006945598152879399384719385),(60,9683530061420486110305043533878771789551070552086),(64,80274080735272),(66,84121834545192),(68,110510113611816),(70,1013431976580063377),(72,84121834528808),(74,110510113595432),(75,84122371432488),(77,110510650499112),(78,110511187370024),(79,1148550411231813822),(80,7379346223155702169641),(81,7379382251952721133609),(82,628941247698978891769859801238),(83,77380144799411771899355281),(84,1032479775422553786822154231825),(85,126035128835749417312296977),(89,633901773822875883871728631984),(91,614084758006532751171349880980),(92,4787193422950786455203540353810564),(95,515044717463179285298995593348),(96,1657456617690325089),(97,101715093749800),(100,539804727765020336780639010951),(106,67103094448295342832271508),(107,7121298997547969659037),(108,2292152471877090238220027570757657),(110,1085495068914720932),(113,140752589529248),(114,5030433766649328198130347169816625),(118,314474553079768600347224023065),(119,15237582622516415488022),(120,74962293128621577064292392),(121,1270064574820999191),(122,1932092070642745363),(123,314466089639706018971379728392),(124,125907571548307),(125,8191210140627306176654),(126,86321730322579),(135,172881056634390042645247834953152039403540),(136,1139536065151549513),(137,6789122481387425939496),(138,828752501658509364),(140,693321382779975224727099850772),(141,10000425012),(144,6936804518167793008680),(146,10268876852),(147,8117414157133615767604),(148,13023793158345730531353),(149,10537312308),(150,10000310324),(151,172884213733456389944582290704890952097812),(153,628949710770138079477589614645),(154,1031419432960950324),(155,4612235516959581970452),(156,12986944728737325260817),(160,6789122479188268449832),(161,10268893316),(162,12953264180),(163,63473212927221097213739597996503384068),(165,1860056471199997974),(166,626470506219318860588716105780),(167,7637857361310388387975),(173,689133765310586932),(174,9335137995816192049345),(184,1711473419906539573),(185,1416267479901497137981562701595634113293000720),(186,68627642574071256218776735125933989913),(202,7674633752568625463336),(203,7564011834922329342097),(206,4612122919274396745760),(207,309515538777373061912037949457),(208,1139516819134095493),(209,4503172834296785120616247853195405),(212,72846488539933675336630447),(216,3579091728798478155793),(218,66497967581805463070761108),(219,67404551139949553256620172),(224,5152346130126617733773764176887840),(226,11601929382713601122126441965497224338680771166228),(239,41210936142850764454436543337775497238),(253,9408978994412817424424),(256,72845455346594921403482248),(260,51510160965148391581751650419803832326),(261,9372085536496061964341),(263,9445818456959444811921),(264,139101711081605),(267,767554864617677106719284707332),(270,32644723813277031559536645),(272,13134568224772871004165),(274,567611759503734255397161606097245829398557),(275,4686022485557973000214),(276,95118829191208),(277,344405636707618248097636272843682137284648),(278,1139538264442904616),(279,90718635196456),(280,125905154768936),(281,127008962027560),(282,95118829854772),(283,125905692565556),(284,125905155432500),(285,774709854475821097),(286,1026915284114505769),(287,1026915284114505781),(291,1459221259950268420),(292,96218475716648),(293,127005338427432),(294,127004801294376),(296,95668719894569),(297,1144046262788145326),(298,1116998273119723561),(299,9187491980684071280797),(301,2182529588088489184137016958758732281177494986381169303574),(302,6004066187765873623849580196397097),(304,107603732989098573951705156),(306,484603301187954898067368157412548329979940),(307,16980385985),(308,128104984256552),(309,42041399453605602031719395905256882308),(310,905329640322834567),(311,33853944789819433645621292),(312,128105521225768),(313,6789194543930004275240),(314,8560118009300832780328),(315,8560081975006121230376),(316,8560118003803140194344),(317,8560118009300832550952),(318,8560118009300698333224),(319,5132063706320818053204063013232680),(320,39553070135886996564764477942096115162995142836230),(321,307041168638452088749129302044),(325,12483674284),(327,2398355981898344538134),(329,63140905975320217622819762066220875804),(331,1927609367239819324),(333,2576135922632181341784726577864765),(334,139101174472756),(335,1153045214430617745),(336,39881302521181483182778978484463239301),(340,8560320682276898119721),(341,594278926082371299975776837767),(342,139104932864184),(344,1072184537922663268917870665745),(346,9335079406134445023319),(347,130870131137938629264220189),(351,1720444885033271343),(352,636368282696950539571294249095),(353,42207532655818064186526375102639046791),(354,76774980764686125607600270),(355,2039894),(358,1139543209829146664),(366,1860056473280094255),(371,122113314206249757130063904),(378,106114751782952),(379,97318524297256),(380,132503030849576),(381,869292045398884497),(382,8892321541560777023636),(383,72846488539946319787450513),(384,106114751766568),(385,9445602263833815261224),(386,72846340749789057327202344),(388,132504104681649),(389,132503634845841),(390,106114751537192),(391,132504104607784),(392,132503030603816),(394,4685765757837211050004),(399,93695662009124756369096708),(400,614076293828537355353701097525),(401,1000352270494138392211066626080),(402,11602063196714526653570982657240880483337656172585),(408,103916265316404),(409,103916265185332),(410,101715899752500),(411,103366442385460),(412,103366442254388),(413,101166076821556),(414,103365100077108),(415,846777896022474804),(417,2574904578716223888894788862364394205348266793294178197510),(421,106115287646248),(422,1400688211776733237),(423,136902151184436),(424,1365185175439756402694),(425,106115556941876),(426,136901614051380),(427,1139543211976958005),(428,136902151184424),(429,1008892088639037473),(430,136901614051368),(431,864792843481686057),(432,8052730660229118212312928069328921),(433,140754468479133),(435,1116998273120534569),(438,869295894159401012),(439,136349710737557),(440,1878069772278005813),(441,981889732597473426),(446,562985691508899862),(460,1819512526996881452),(461,106115557187636),(464,842263300809064500),(465,139100905914420),(466,9335065912928218030121),(467,106115557072948),(468,106115422724148),(469,314474553079800149735885086768),(473,1387177408263987241),(474,38388006895683748143300637),(475,139100905775156),(476,4685909894469454929945),(477,616531922665401397868642082840),(478,1135012671898640540),(488,103366442295348),(489,1116978479695929377),(491,479136350120297425260026517543042636890116),(493,2576175538829058658273076688789526),(494,77380661375799826956157078),(495,1144045709878091962),(497,1396163716596441095),(498,13134536697924534214661),(501,240188780329896536974230421536),(509,1139534413736116277),(513,77681158625073229311574068),(515,1116972981668618280),(523,59157582676319694354885823030704128004),(524,8376949636931509700628817631166468),(525,30226798351064124178899015),(526,1044961017430327348),(532,4095528500872811593772),(533,1468216364308684806),(538,1080984321119551632),(540,123708816695429),(541,15369142405),(542,1026932878649892996),(547,262472305979671135590703185948),(550,4503207499640236414162781942628393),(553,963883583378350214),(554,8301904129062719234088),(557,262463237744544753136515039236),(563,9150666052578913615913),(564,125909182660814),(565,19647332181201487462137878),(568,9150670547930928742545),(576,15053020595190753755202),(578,132506789158952),(580,141303955308608),(582,707149264204210309),(583,139104395993248),(585,911231467481404650877782196265),(587,114860939934234693262360653),(589,59152937974807478921969944492704645156),(591,129661279064764051601522700),(593,6789108968389319204997),(594,70126220726134249444401192),(595,1085478024068079751),(596,15385147569556372758569),(598,68916889186249585466777652),(599,923348435066822791),(604,11843381705806361255968),(607,15237582624165011775561),(609,1153060607593291828),(614,7637744768020833730696),(615,1085494519159013581),(619,8228180198765087563912),(625,123314603042287727034376258),(630,1135044010664796361),(635,123709689569481),(641,72846304058972241673969799),(642,7416419867933874323508),(646,139653479407679),(651,8892371076208741384232),(653,33854018531760832929873966),(663,4605525854735200258539651396089581750911647748),(670,38386973832963681685807126),(674,4685981949314176983088),(675,15495837029652341907482),(676,990895282651799686),(677,8191223660772439761038),(688,8117436673482015531153),(689,307041169708493860410606764060),(690,1153045214564786336),(691,314474553079813667132507963450),(692,15101288605),(693,15385147566805177770004),(694,7674764375102713897012),(696,38388006967725399866777620),(699,38388006936200201871032349),(700,574460400068223070638363279400),(703,125907839983764),(705,74961813094416700242567209),(706,9335137998563561824449),(712,38387564173818284277743648),(715,2150173131189928839054456693186604),(716,6287809446716622969688733140688914),(717,1153061707440529568),(722,77076548127784934516637841),(723,9408771827179080302737),(732,477902286077393001364684152972),(734,5111763977345377460464585245401245),(736,1153060608935755995),(737,1139543211641413805),(743,139104395993241),(747,140203907473601),(748,1000287590675154024491785748502),(749,15100780596),(750,123709756670112),(753,1085493417432350760),(757,34712057837009096456689305059443140879224660131844),(760,1139537714687353033),(761,128108608659496),(762,132506789404744),(764,132506789404712),(765,16644890750),(766,128108608430120),(768,1153058409375014952),(769,132506789388328),(771,136904835899432),(772,136905372803112),(774,136904835670056),(775,136901613223976),(776,8855486620552901754921),(778,1044961020785098792),(779,1121528813467148328),(780,38388006895682650913644573),(781,633901471333153047983961800845),(782,8781695141206379520040),(783,72846082373759442560811048),(784,72845344517513891003113512),(785,1080994217999302828),(788,77378373754336014173110312),(791,172884213875445635361611049392987154128921),(792,539068416266718458408634578121970246172713),(793,16710631448),(795,309517048606306346713332465668),(796,515045625780947561594479673489),(798,9298280541413594177588),(799,58336316175706580385792040),(800,1139547611096883240),(801,17114554525),(804,1135039063399366828),(805,1135039063399170220),(806,1031430429889372212),(807,1121528813467541688),(811,7674552683927042113669),(812,136902150586440),(813,1148550411634589889),(816,3210003713942310035476),(817,1153061708514443439),(818,70126183868674899044253736),(819,8818584112559427944598),(821,1144046262788341966),(822,67102393526067036201074820),(823,1148554260529291457),(824,1153027620096901265),(825,15100780691),(827,15385156583353502965852),(828,2576145827663911225812140488392726),(829,812122821947332581836175253529),(832,15680241429891399680048),(836,77380587593336481553981633),(838,1835104),(840,55616491349509745183883285),(853,1878068121400131634),(858,1085491219885859020),(859,215),(860,9335174022963339526329),(863,9445818456959176261792),(864,65804493416521889230372855713733558332),(876,9445818456959444590745),(881,4612122915423555657753),(883,1153045214631919776),(884,1153054010859315360),(888,115465919361883271978532942),(892,84122438541352),(894,140204713058509),(898,1148554809278431389),(899,2292174755704676234238833057022001),(902,4685981949314176983048),(908,1657386790648520749),(918,1751936540138848260),(919,3481897),(920,1769950938648330244),(922,123709689569425),(923,262473514794756239832709087236),(924,1823994134176776196),(925,1842008532686258180),(928,15385147558008749203476),(929,1544804497485185046),(930,14765203508),(931,3547445),(932,15237582613719651172374),(933,1148557007965921332),(934,9445872508401713119441),(935,1153058409375342632),(936,72845824349043035194138760),(937,3547409),(939,58337681405931762861875240),(940,15975443353524182097961),(941,12987079838376621506589),(944,3449113),(946,3514649),(947,3547417),(948,569510755752662828968099250192),(949,37780887443024900887068680),(950,3350811),(951,15200626076827186176032),(954,3318049),(955,119997324969927099660943364),(956,7121289990348714901657),(963,1135039063399112893),(964,15369576541),(965,72846230033291969760231464),(966,3547433),(968,1153060608935690441),(969,1783483730447679532),(971,1819512527466643500),(972,1842030525603495980),(973,14942340130748496445506),(974,38387453493360439626801177),(975,84122639941766),(977,11252991316006586122306),(979,18135842874288826065534996),(980,72845344589571485041041544),(983,1085480223628271656),(984,22065183820427447075282966),(987,38387564173814434242093097),(989,3547447),(990,1153060608935731401),(991,5030634334696799954171929255551016),(992,1711436585125814331),(993,1085494519158571117),(994,1153045214564720797),(998,8892312514568165326888),(1000,3547457),(1001,3252549),(1003,419248647505930095806747381927993737068585),(1005,9335169526509598154925),(1006,3318087),(1007,314470926228392185669124931588),(1010,4169450589554852831249),(1011,3481929),(1012,3514697),(1014,11601929382713601264145401872846676276594642092064),(1015,77077212075463599038013581),(1016,14610298737421724516418),(1020,18777272484797311280757845317650685960),(1021,4132570614954423885868),(1022,136354073264332),(1023,1062976521021718568),(1024,1416251145350862541381887503711695245849018397),(1026,3449175),(1028,3514711),(1030,131954348261448),(1031,4612194980714644938793),(1033,1085491218207932468),(1034,1724947384947408949),(1035,123324527485173324740878398),(1036,4686035996358532907030),(1041,3514721),(1042,936859236700397701),(1044,9445872508401713119436),(1045,37783101282021518969380881),(1047,3416421),(1048,3449189),(1051,126453836644376),(1052,112713432015001),(1053,136354543149262),(1054,1143996227424321560),(1055,3468379739159299039239),(1056,136905372475432),(1061,6457081081462711713832),(1062,3481969),(1063,10330505459994743455761),(1066,9335137992515777699993),(1067,119998505593084561550655492),(1069,1153045213624926303),(1070,9335169526511141658664),(1074,366468034729754582889110405137),(1080,63170543525436334897569809),(1086,172884213550897369328041037779152136454168),(1087,103366442131508),(1089,58654761489548242540906641309271867445),(1090,123708817088660),(1098,4685909891719199367193),(1100,61964864639088881522802824),(1102,1117015316960477339),(1110,1013422629590343732),(1111,140754468438173),(1113,4612235508163488948244),(1117,4686035980413332357142),(1122,12953575596),(1123,12101573072442572177416),(1124,37783433282871452972195881),(1125,1153027619828400285),(1126,103915527053364),(1127,77380587588826831726772276),(1128,106115355779217),(1129,12987016787982039621649),(1130,106115557081140),(1131,101715093651496),(1132,932349587209011350),(1133,936859236566360199),(1134,1135037413527888044),(1135,106115557081245),(1136,479138177808791629520348145693450481958940),(1137,1139543209829400736),(1138,9445818439364976771232),(1139,9298280511169976664088),(1140,21104030014093391959346481738845511724),(1141,14020097521898996146268),(1142,9445746381770670342316),(1143,7748613367486091248749959077617672),(1144,139101174472878),(1146,76473450466214450726142097),(1150,101166747983924),(1151,7121298999747664085137),(1156,1720444883154198590),(1158,1153060607593275566),(1159,279803768797969806449153613832),(1161,136349240836228),(1165,1153060607928680605),(1166,1153060607593136285),(1170,1153060607593136180),(1171,101166680801332),(1185,10920801280799883427865),(1191,1139543211641413806),(1193,8191340761509577040022),(1197,1157562001888608368),(1202,68009752068149049088393352),(1203,12101573072442572193800),(1205,2576175537922622588514282166984740),(1206,1720444885033271358),(1207,28412966809682178847457288),(1208,108313439240333),(1209,3383639),(1210,3579060206902842671112),(1211,3383607),(1212,2287567419519688425480),(1213,2287634973514098982932),(1214,3416445),(1215,3121505),(1216,37783433354953239219109968),(1217,37783433354953239219109920),(1218,37783433323428041827393568),(1219,11806425149670160670752),(1220,1116998822943662096),(1221,3468379716619109343251),(1222,232759024547822918320613670929),(1223,1589840493758890006),(1224,9150274186628532019249),(1226,140754468323485),(1227,3383679),(1228,940927521831035338323912990749),(1229,13489971252),(1230,3121521),(1231,37783433377478385121067088),(1232,11363757328498918924313),(1233,9335043388883103547537),(1234,1148557009912430812),(1235,1013411081497002120),(1236,1139543212245393585),(1237,869295893421146248),(1238,76473450290568017609179296),(1239,1121486477437599796),(1240,16979828788),(1241,136350247157824),(1242,3121473),(1243,3137889),(1244,141295700901952),(1245,139101174456467),(1246,38387453493361538668937248),(1247,1720444884831944769),(1248,1400652473018236964),(1250,1603336998251692068),(1251,106115691421853),(1252,29319919527907518755242016),(1253,1445708813008764960),(1255,101709120864280),(1256,1121528811319918749),(1257,9445881489759491457177),(1258,15101173961),(1259,125357748543540),(1260,1153027619828146228),(1261,2398355979149968146454),(1262,7010469897823791005838),(1263,8560320688878599569460),(1264,1153058409979388088),(1265,4132570614954423861292),(1266,86321931657268),(1267,9445602264933461328017),(1268,123708884222109),(1269,8191061518541202309262),(1270,9445818456959310438560),(1271,4686035995257544810537),(1272,136349710721076),(1273,262470492037476332793191841836),(1274,29319919527919614054105110),(1275,103366442246196),(1276,614073875866217661653094383761),(1277,140754468700221),(1278,11806488217657465544733),(1279,140754468184116),(1280,16979828884),(1281,29319919473864323361013792),(1282,3416373),(1283,24181209932196912868540424),(1284,70126183868681498664402984),(1285,76170812710014274089951273),(1287,2576128492271751832375075084115988),(1288,1013396238090027144),(1289,38388006895683750760792096),(1290,1153061707440586905),(1291,38388006967750141026107440),(1293,77379554490073567854813330),(1294,38388006967750141495722032),(1297,115465033918152339079282710),(1300,14020097521897922011165),(1301,112713432014996),(1302,905307647808536721),(1303,106389641527148872808505361),(1304,4686036004055584063548),(1305,3121463),(1306,1153045214430617760),(1307,127558717841460),(1308,14765236276),(1309,3732359554131425573421058676301860),(1310,7416419867934143488133),(1311,180758893067900761519392292881),(1312,42207532655818064223487422742362464392),(1314,127558718398628),(1315,1121502422705012788),(1316,1445724208050700348),(1318,3449161),(1319,29319919527915765965029384),(1320,38388006967745191277461552),(1321,3137847),(1322,4686022485557972975654),(1323,15385147569556373078084),(1324,9298240004618901356740),(1325,170430141284371),(1326,37783433377471237355864141),(1327,3449129),(1329,1860056473280561217),(1330,1589839396126556220),(1331,37783433305410893599178784),(1332,169328817643556),(1333,37782916814576383022219300),(1334,911223011752752159996109987857),(1336,1441221704109391904),(1337,170428463489062),(1338,76774980764684476340158606),(1340,10920927384338698674214),(1341,1396185707835727910),(1342,1711437685778513980),(1343,68010194789996373361197108),(1344,1589806406750928928),(1345,29319919527907518889558048),(1346,9445602257235134111805),(1347,16980353230),(1348,19647332235247982129446932),(1349,12987016787981905764384),(1351,633901471333153050184327495884),(1353,37783433354935644885319712),(1355,67),(1356,34155733401252737667211269),(1359,12987016787982039916561),(1360,9408839379524223475862),(1362,3210012724991264759828),(1366,136900204765236),(1367,37782916774043986040168465),(1368,34156213124710336557350944),(1369,2576145826757216852107715328679984),(1373,6789122479187865673780),(1375,574473998380409086857487581209),(1376,1860056471401144342),(1377,8117414155484079988869),(1378,19647332181191590783664148),(1381,1265581320588238870),(1384,1261030437799796743),(1386,19647332181193240051105812),(1388,8215069157966257656968425051930630),(1389,10330505473189352775685),(1390,1212509),(1392,240188780329932554224498057238),(1395,1860034479557951510),(1396,309519164669266573278274854934),(1397,19647258394216945212899336),(1398,10330505466592283009046),(1399,4686035995257544867872),(1401,139100570230836),(1402,990895282853224595),(1403,62870636653085369849487502),(1406,125908846542981),(1407,120959769223302),(1408,70126146921143557438939268),(1409,4868332964281059952614886513688712),(1410,986391683225854100),(1412,14020088513050473570349),(1413,12986944728738600427593),(1415,16711745608),(1416,15385147558008749203492),(1418,96718677764131257546350633),(1420,589329584920166268652518318088),(1421,1144038015242321948),(1422,11806479192864883712025),(1423,88514981232656),(1425,123708548292741),(1426,1139538264442904628),(1429,8892267488468502978696),(1430,66497856833787026402869393),(1433,129757740572709),(1434,2292093045615756970904989290602504),(1436,1153058409375014964),(1439,14093884491595489370191),(1440,1153045213423935648),(1441,9335169514964389724224),(1443,9445818456959444705440),(1446,101165808427141),(1447,120956547833989),(1448,15348254081409558028336),(1450,125909182521497),(1451,140754468741308),(1453,104466222637213),(1456,1139494274447351832),(1457,38388006967749041380261936),(1458,1873567272162672702),(1462,1026930676471988276),(1463,1116971880008785961),(1465,314470925859569906833156284448),(1466,2031702),(1468,66497856797758229383905413),(1469,129757741097012),(1470,1080990364070191145),(1473,16980385940),(1475,1720444885033402430),(1476,1135033560404074557),(1478,10537312390),(1479,614079015092254635833548767285),(1480,140754468577468),(1481,1153060609472446652),(1482,16980222153),(1484,210015244632123),(1485,828746454008995892),(1486,62871559003799854209179781),(1487,9408924951217557602464),(1488,77380587192420445796605976),(1490,14020097521898996146236),(1493,1148557009039663292),(1494,9445881489759759892637),(1495,14765154356),(1496,65803925514002631188525785215066701853),(1497,1153060608667033652),(1498,1603336998922854436),(1501,131948912115776),(1502,12101424440460527869977),(1503,12986944728737324965905),(1505,12101501009351378804744),(1506,153823748218492402459968619448435975823366),(1508,10920927381589449711621),(1509,14508622630532926236950536),(1510,61147023387114284271687726732105170990),(1511,1139543212379906212),(1513,8892262985418631422092),(1514,3468379719917845553172),(1516,122113314174702019414401056),(1518,38387896201692564689485856),(1520,38387896273750158592942105),(1521,314473645684265489936201023517),(1522,38387453493361539474243616),(1523,24181209923189713613799432),(1524,139104865722574),(1525,9445818439365111021713),(1526,16711991422),(1527,1117025213370474697),(1528,125357748551812),(1529,47152793000966896682016821),(1530,86),(1531,38388006895682650913603616),(1532,122408425186410819356295234),(1533,13577366650332836921392),(1534,4612194980714175078429),(1535,12987070831177568362525),(1536,34155733495824480477560849),(1538,9798992004),(1539,37782916652445147639054358),(1540,4612194975767178092576),(1541,120959433646132),(1542,4685909891719199326233),(1544,38387896273767753061204000),(1549,8892267488468502978700),(1551,16711860310),(1552,1753174),(1554,1144046262788169905),(1555,3579078225696647258134),(1556,1067478469435760772),(1557,1477295590097887300),(1558,7674638256168252850309),(1559,1117012568382750917),(1561,37783433354953239218593817),(1563,1085495068914458676),(1565,905324690909896837),(1566,9408979024647776108616),(1567,1153045213558153369),(1568,828750302635278483),(1571,1153060609002873052),(1572,1540298698834763798),(1574,4686036006802416902164),(1577,905324690909896839),(1578,101165338599559),(1581,828750302635262087),(1582,123709756219444),(1583,309514329740872988338164072470),(1584,9408924951217289167001),(1585,1139536614571606189),(1586,77378373754327766762922036),(1588,123708212748441),(1591,15369732297),(1593,10330568534579856220180),(1594,103365100068916),(1596,4612122917624860639254),(1597,37783101264009320020279328),(1598,8892344075503443386521),(1599,2251609936497299083896645445173292),(1600,4612194980714980483113),(1601,14056981996249889415216),(1602,10330568523584135995417),(1603,1013415480079679516),(1605,12618969110135473250311),(1606,15237906891035434999890),(1607,9445818456959444811977),(1608,2089208),(1610,1148550411231821977),(1611,14020097521897586565149),(1612,140752589643936),(1613,1085494519158644788),(1614,10330505473189151449105),(1615,14832746653),(1616,15369576596),(1617,139104060145821),(1618,1148557008569901229),(1619,139104932602013),(1623,51510160965148391766219091156899348486),(1624,11806208965891655467037),(1625,2398355985747843219478),(1626,13023838200941087367185),(1627,314474553079809162983594713168),(1628,1720444885033271361),(1629,1396185707835703318),(1630,125909182554260),(1631,15100780697),(1632,1153061707440685213),(1633,1153054010859290831),(1635,14093884498192760496193),(1636,169328817643540),(1637,4685765761686911189014),(1639,16979828889),(1641,14698111124),(1643,1387164214594281513),(1645,11806479192865823236121),(1647,5940423584625306542100),(1649,138554573168781),(1650,1013430876330598560),(1652,1148541614803345562),(1653,1153061706366836926),(1654,1712333),(1656,15348254081406537539601),(1657,2535581002713029497046704324870164),(1658,11437553330685716373529),(1659,1135039063399170237),(1661,14765236377),(1663,72845344589573134576918664),(1666,8560329696078257004680),(1667,172881056634404904272801227475779668123673),(1669,4612194978516762591264),(1671,111230510447942460804562992),(1672,8781695141206178521223),(1675,11806479192865823432736),(1677,833213764114645015),(1678,1860038328989302806),(1680,1144046262788145329),(1681,124830151204862002740256790),(1683,1153060607929049296),(1684,314468809833471633322033012780),(1685,10330613578272711319569),(1686,38388006895683748143276049),(1687,1139547611097506012),(1688,15101100189),(1690,1860038328989499417),(1693,16711942240),(1694,1540284404982276118),(1695,15385147558008279416877),(1697,4612235510914549817373),(1698,72846082459332233862955144),(1700,2031742),(1702,1000287590675154022842249773078),(1703,238047623168022),(1705,125908846583941),(1707,125908712800453),(1709,131957302001805),(1711,2576128491667288936085707345477676),(1715,15385156583353502965820),(1716,16711680064),(1717,1153045213155139729),(1719,136354543165644),(1720,1540282755445891091),(1721,1085491218744877213),(1724,140204377366732),(1725,1013423726082072711),(1726,1585320401457225760),(1727,139103657205788),(1728,1121506265894813760),(1730,1116979029519540358),(1732,14093884489945752133694),(1734,17047691390),(1735,2039934),(1736,262470492037476332790507159556),(1737,11363649242107862130708),(1738,626470203840285489743847989396),(1739,633897844408075202315341512864),(1741,119687567288493311217205314),(1742,120959769190533),(1745,1387177409069359124),(1747,262470492369526738817313333252),(1748,309519165997544756919495245870),(1750,1391638675888308232),(1751,1085491220019945617),(1752,3726512548007251353608),(1753,1860038328989302809),(1754,12618144956902162350105),(1756,129757943210021),(1757,1445703311289425927),(1759,8449347462419258081413),(1761,188022797295635),(1763,11363649242107862032389),(1765,4685968444013389815833),(1767,12987079838376689066064),(1768,106390158108042179981795401),(1769,828750302903738518),(1770,279807395833728110513388732462),(1771,4686035996358532931609),(1774,1540282755446284295),(1775,636367678234040732257176682636),(1777,12101424440460393652249),(1779,7708048547674324777418367776727048),(1780,11806425149670295044137),(1783,119688342123810798424244268),(1785,119989097659022580941733892),(1786,122105677222655503525879852),(1788,32038674249289998237229062),(1789,14905541226988472623148),(1790,125908846616709),(1791,8892402629996791210129),(1792,1787976885251268612),(1794,12987016787982040137801),(1795,869295893689606294),(1797,172884213875458019598408248001047025778717),(1800,10920981420936351916049),(1805,7305658334849832984711),(1806,8560226109437932413063),(1807,7564070381716679786631),(1808,7305658333200229924999),(1813,1711436585126035507),(1814,11363433064927097757716),(1819,115465033918153988346748953),(1820,13577312604387119996969),(1821,1819512527936544812),(1822,1085494517682479270),(1824,106113677393948),(1825,828750302635261975),(1826,9445881522749135691999),(1827,2080894),(1829,14020088505352482988085),(1830,14508622630536774728990728),(1831,124830151204862002941583385),(1833,8302034753246813429788),(1836,124826276785102179809828868),(1846,99136086609449548123275269),(1847,1148557009912299708),(1850,16980336836),(1851,136349710737540),(1852,1117016417277452433),(1853,10330613578271906013204),(1854,120409275465915),(1857,1116984526607818884),(1858,1139543212245655772),(1864,1139547611097530552),(1865,4612122919274396909628),(1866,1144024816203841636),(1867,172884213794315999365151217887529065201710),(1871,34154847921516098097430545),(1872,1148554259522642124),(1875,70126184003803232857030790),(1878,4685909891719199367190),(1879,1153045214564819104),(1882,2576145827664243249198766473297964),(1883,623994324093756122520821670036),(1884,16711975012),(1886,9150670551779823460556),(1888,1153054010859167904),(1891,986376289861664908),(1894,4169401061503622692881),(1895,7674777876553801015432),(1897,10330505479785952755729),(1900,2398355975300804952081),(1901,999903581619511438),(1906,1117002668414541833),(1909,16913473660),(1912,9445818460256972906672),(1915,1117003218775326857),(1918,4685896368825353682976),(1920,1044962114592628775),(1923,1540300897656692758),(1924,1153060608197370013),(1925,16711352344),(1926,279803768797938281253037219872),(1927,14905446628856175140881),(1928,4685765761686911189012),(1929,9150274191577006022788),(1930,8302034753246343667857),(1932,77380403053827703516528797),(1935,125909182669001),(1940,119687567306487366479626277),(1941,9445872508401713160352),(1943,3579060206902842753046),(1944,1396185707030372393),(1945,16979828883),(1946,29319845686869884097708052),(1947,14905469169393964777511),(1949,77380144655278989490118816),(1950,1459221261091119108),(1951,2213847997219260776468),(1955,1013423728363749521),(1958,62568921720526574835605640),(1962,3579060196456140087321),(1965,123709756571796),(1967,14905446626656480772125),(1969,8781650092566125265071),(1975,552147553871704218008820039700),(1976,1153060609002873057),(1981,72845455396146612939227281),(1982,1035913686403522593),(1983,11806479219254303629329),(1984,122113314174702018139258909),(1986,12986944719391476154397),(1987,11806488200064071442464),(1989,5192920853160968408155732638793927),(1992,983018086153642805922355101700),(1994,1121528813736173752),(1995,76473413554704755757129876),(1998,210023767433310),(2000,120959433679001),(2004,14698127508),(2005,15089733919008555704326),(2006,7637857366808617689224),(2008,2150098845719558013830939430526982),(2012,139104396026081),(2015,141304224686144),(2018,29318849481636657039179805),(2022,689119468974743604),(2024,1139547611097276600),(2027,37783433305411993916276796),(2030,16712073328),(2032,13577366650331427348521),(2033,4686035998007800348697),(2034,6936818032816577216652),(2035,14647043593583743614985),(2037,9482761497898112516288),(2038,1085491219013312672),(2040,38388006895679900657983505),(2042,1062977070777974990),(2044,11806479192864413949969),(2045,136349710721158),(2049,8052809885368284702762095335383058),(2050,4686035995257544769565),(2052,139104932864188),(2053,139104395731101),(2057,2064508),(2058,1148550411231764633),(2059,828750302903738504),(2060,138554371768461),(2061,14093884498192760496175),(2063,13134536689678197006341),(2064,4686035998007800373273),(2065,828748653367820424),(2066,11806488217657465602077),(2067,12986944728737727979552),(2068,2535581007851886648684505524068410),(2074,1878070867628875802),(2078,84122639843460),(2080,9298280541413594177693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711946 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202c3a3810f065d 0x43e2c781c50a76 0x268c73b824f1c35 0x22f41d88ac30a92) (w 0x374444685510322 0x1f8440d884714da 0x39b20e2c0ff0f06 0x2134318885700ea)) (q (w 0x32bc53487ab0fce 0xd147838dc300de 0x7144bb8973132e 0x83621f84410886) (w 0x119c66b8d230f49 0x83400242159276 0x43c2c78317128e 0x254435b892b12be))) (q (q (w 0x68445e420d9222 0x29444681911cee 0x7141df8a6d1ba2 0x1e343f3884d1036) (w 0x202c40389730e86 0x71c002820d0a76 0x43c2c786e5128e 0x24ac4af891f0b56)) (q (w 0x85448889510d6e 0x24ac4a389590b1e 0x240c4a385fb0d6e 0x5b2012c02503be) (w 0x43e0f589ab06de 0x240c0d0c09d0186 0x343a0e2c025000a 0x33c27a82ed11e2)))) (q (q (q (w 0x113c7108061111a 0x149473b81171226 0x33405f40619b3a 0x137444681df904a) (w 0x15f42da8a2f0892 0x7ac030855117d2 0x36c2106cccf117a 0x24ac03182b516de)) (q (w 0x85649d86b7000a 0x112444684fb03bd 0x8345f4857d03a2 0x333c0f588bd00c2) (w 0x90410a85fb0b1e 0x21344118347128e 0x1e943d587ad12ee 0x240c002831719ae))) (q (q (w 0xbc49d89591256 0x71435b895f004a 0x240c1668004804b 0x18ec2f780b280c3) (w 0x407c29b40b39352 0x1e9440588350832 0x2cc49d8cd7056e 0x24444a3900b117a)) (q (w 0x1adc495867512a2 0x1adc495858f123e 0x17c02d8c04838b 0xfe432f811705a2) (w 0x238c4a78d9d0a4a 0x38f40f58be91726 0xd141a383bf0482 0x1e944a389770bea))))) (q (q (q (q (w 0x1422b831719ae 0x35240e2803b1276 0x257c0128fbf00c2 0x25fc70240259206) (w 0x237a02dc55d1452 0x716465830305ea 0x163c391805b117a 0x24ac36386e503bf)) (q (w 0x256448f85ab0d6e 0x1406182959a92 0x1b3a14cc903004a 0x206c4be89731892) (w 0x1215ece05103a 0x240c14c809d021e 0x146a14cc0050186 0x3c1c15f84bd1616))) (q (q (w 0x265c07788230a76 0x28a4430886b12e6 0x163c48f89110aba 0xafe35b892b12c2) (w 0x145c13e88df16f1 0x39dc2a889470bf2 0xafc45e811f02c6 0x7ac33a830f18c2)) (q (w 0x106443042cb800a 0x39dc00d82cb0d9e 0x7ac48f891102c6 0x1af435b892b0b1e) (w 0xafc45e811f12c2 0x1433a830f18c2 0x6b41d689708597 0x5de0bb8af50a52)))) (q (q (q (w 0x13c40bb85511fad 0xb2c37c8097111a 0x163c0f5891f023e 0x258435e86b71256) (w 0xc3c63082bf117a 0x43a0d6c675000a 0xa640d682bf813a 0x9448180050186)) (q (w 0x2c244ce8fe0835b 0x151412c896a8533 0x34a432984410e1a 0xaf474985590532) (w 0x13bc2c786bd1032 0xbc61f88b2c8597 0x247c4a889110595 0x256435b892b12c2))) (q (q (w 0xc660d680251922 0x7218dc02f0b05 0xc6c18c401d901e 0xc660d6802512b2) (w 0x161c2c7865b12c1 0x1b3424b87d68637 0xc9e43087a51036 0x146c4f185591191)) (q (w 0x3bc69e853b097a 0xf341e5832712e6 0xc9e18b86bd1032 0xc6c4a3432d8bf6) (w 0x251a18dc6b71256 0x1adc4958911065a 0x244a18dc31b0cea 0x9b40498e771882)))))) (q (q (q (q (q (w 0xc62196c1eb021e 0x240c01281ad0636 0x6b60fd895e804b 0x103420882f511e1) (w 0x6ec2a68ff48633 0x1b5416786690386 0x13540e142cf91e2 0xb3c2048d2109b2)) (q (w 0x231405280470632 0x8b60f585f3045a 0x29a43bb806f1e51 0x1eec3a3802b132e) (w 0x234c413881d1036 0xc6604b8a40859f 0xacc18c82cf1119 0x2544488840911e2))) (q (q (w 0x257c13f85ab0262 0x4fc48f81ad12c2 0x1435b892b03d6 0x1a143158796859f) (w 0xac42686550e72 0xda440e88211562 0x223414588d303a2 0xb4c18682f50602)) (q (w 0x247c27789511222 0xaac7fd81628633 0x19540a3431b812e 0x206c4de802b132e) (w 0x223446981d1103a 0xefc462828d0636 0x244445e8319059e 0x4f4277827f12a2)))) (q (q (q (w 0x8b449d81eb027e 0x6b44ac8961128e 0x16ac098895f1256 0x51e48f86b7000a) (w 0x2bd40d6c6f902c5 0x51c1d88581023e 0x257c098800503d6 0x94481895f059a)) (q (w 0x25820a3c0050186 0x256436385ab03be 0x5da0efc6b71256 0x47c0b186f9012e) (w 0x7ac2a8855d117a 0xa540a34177800a 0x9fe48180050186 0x13c419486911119))) (q (q (w 0x21ac3a388230b5e 0x163c35e86cf10da 0x9fc1878c6112c2 0x1adc495891f062e) (w 0x30c0a3817703d6 0x240c0128131000a 0x51c15f8004828f 0x51e48180050186)) (q (w 0x207c41082b11275 0x247c4698003104e 0x9fe35b892b0b1e 0x19141458e7d0ff9) (w 0x17b423386e118c6 0x9444788be904a6 0x257c1558a411e9a 0x2aca129c1eb014a))))) (q (q (q (q (w 0x1b7436f86250aa2 0x94c16983f9080a 0x251c277895f0b56 0x247c4ac892b12c2) (w 0x133415786dc84a7 0xfc41fa890d17d2 0x94c1ea83f7118a 0x4c445e827f111a)) (q (w 0x240c01281eb028e 0x1adc4b0895f000a 0x3cf43f2425392b2 0x1cb437087d50c4a) (w 0x191c05d427f8036 0x9fc14acca30c8a 0x244444680031276 0x247c0a3813f027a))) (q (q (w 0x940f5811f0366 0x240c1d880051256 0xaae4af86b70b02 0x98a157ca411345) (w 0x1eec3c690350412 0xbb46e88827103a 0x244444682ab00f6 0x247c09f813d12a2)) (q (w 0x47c0d7816f028e 0x14495802503d6 0x1adc2c089030762 0xf5452042b192be) (w 0x47c15882fb1346 0x4c42d582530b02 0x14481802503d6 0x25844ac86b712be)))) (q (q (q (w 0x15442108a4e84a7 0x584158c5250a4e 0x25842c7825300c6 0x13bc35b892b000a) (w 0xf72129c91f12b2 0xafe3808ca51c8a 0x24ea129cc9104a5 0x1d1c66b89470166)) (q (w 0x23c2166c95f104e 0xb3e1898beb1482 0x23143ed85011d9d 0x251a167c313059e) (w 0x223416782b50166 0x25842c782cd177e 0x24ac48f800503d6 0x257c80588bd0b56))) (q (q (w 0x198c4a742cd8d6e 0x1bf42eb8d7917d2 0x4c41298fbf059a 0x257c0128903028e) (w 0x29e4120820c84a7 0x333c45e82ed03a2 0x746017893b000a 0x70c0dd85071139)) (q (w 0xb4c1df80eb1e9a 0x38841208a7914e6 0x113c0e8888d018a 0x7ac495858f128e) (w 0x1adc017893b000a 0x18940a7801283a3 0x13d453c86850482 0x12cc70f414f85da))))))) (q (q (q (q (q (q (w 0x22342d387fd0026 0x26e41ec85c1029e 0x48c60281d112c2 0x256410a8165022e) (w 0x25dc01281eb0262 0x1eac426872f0f4a 0x24ec66b87ad1046 0x51c4af8253005e)) (q (w 0x3442009c0051206 0x11e4290894f0d12 0x48c602844f1c3a 0x115c2fa8165022e) (w 0x2fa41848ef0829f 0x58448985251376 0x7ac0a78093010e 0x94c0098fbf128e))) (q (q (w 0x14481813112be 0x40d44394013804a 0x27cc3b6896d01e6 0xeaa043c4811a52) (w 0xbb438680870c5a 0x13bc2c78e9300f6 0x1cc403a870c8127 0x7742ac8771010e)) (q (w 0x4fc09e85b71b9e 0x1b3a079c58f09de 0x2074441897d0ab2 0x3a4c14c809301e6) (w 0x163c35e87b700b6 0x10141ee409389de 0x24c6a440f3860e 0x254448889590127)))) (q (q (q (w 0x1401281470292 0x1adc495891f0026 0x210c43986f0829f 0x14c420d879b0d56) (w 0x1bc13742538882 0x265c16e83b30d9a 0x1f8c3f0874712fa 0xc5c12984630fd6)) (q (w 0x2f0c043426f8d7a 0x1eac17082d70fce 0x1ec1378cd71b62 0x163c2788e931a5a) (w 0xf3428d896a84df 0x17c7008a550432 0x244425b865d0fe2 0x163c33a831712a2))) (q (q (w 0x251c35e86b71256 0x24442ac826e859b 0x247c4b0867512a2 0x373a16bc6b71256) (w 0x247c27882d714ca 0x258435e86b71256 0x1e944cb86f085af 0x94c3cd8cd71086)) (q (w 0x2772129c3170882 0x30146ab80c502f6 0x2941668afd0552 0x1408f85ab0262) (w 0x19d42c786bd04a6 0x247c4b0891112a2 0x251c2f786b71256 0xaa617888c4814b))))) (q (q (q (q (w 0x1bc36686350089 0x265c16e87e710da 0x335c3d287ab0e8e 0x244412980a51276) (w 0x163c33a891f12a2 0x258435e86b71256 0x47c2b082a9008b 0x154c2ac855d117a)) (q (w 0x22340f581310aa2 0x822052c00505ae 0x1d1c4cb8a6900de 0x1b3c43688610f76) (w 0x163c35e80a50413 0x4f44a8891112c2 0x324435b892b027e 0x240c0128147029e))) (q (q (w 0x744ac40a58026 0x29400986c7028e 0x251c2de8064803b 0x47c17e816508de) (w 0x157445e802f1f42 0x1b1c00281eb0aa2 0x29a40378598829f 0x1d1c4cb82dd04a7)) (q (w 0x1b3c43688610f76 0x25442c786bd029e 0x4f46a486b71256 0x7435b892b0262) (w 0x944818013014a 0x1cbc4774013828e 0xcbc3d287ab132e 0x380403a8219021a)))) (q (q (q (w 0x163c2ad85550fe2 0xaac57a89f8803b 0x4c09883b1023e 0x240c01281eb12be) (w 0x29a2052c551000a 0x1c342a287a504b2 0x36b4716414f897e 0x1d410c810d05c6)) (q (w 0x1e6c3628e010f2e 0x15540a7801d0fe2 0x244405288bd0ab6 0x1adc495802512a2) (w 0x7648f81470f6e 0x1eec3a3899704a5 0x7470288271036 0x247c4a8858f0f6e))) (q (q (w 0x24ac012813d028e 0xc4c4401d8d6e 0x274c206893b073e 0x25844dc83d9057e) (w 0x240c00281eb003a 0x4c0a380250262 0x764af8959123e 0x8c10c8b110fc5)) (q (w 0x14cc6cd87d31c02 0x254448880928047 0x51c01280050292 0x1adc4958959123e) (w 0x1584022401d803a 0x2544488826f111a 0x15442ac85530cea 0x238c4af855d117a)))))) (q (q (q (q (q (w 0x7ac098891f12c2 0x11600286b71256 0x2dc12184b7010d 0x23144e38a55051a) (w 0x22f408f8045077e 0x15442a985590aba 0x163c18b89511222 0x7ac471895f0d7a)) (q (w 0x1adc4958961000a 0x25842c786bd0412 0x4fc09e89511222 0x140f588e312be) (w 0x7464886b71256 0x4c0a380251206 0x240c1968004803b 0x1e6a009c01d0026))) (q (q (w 0x3d7c2ad85551e5e 0x1c64141401d8326 0x201c3a1884d0796 0x11666788bc804b) (w 0x4c4a88911003a 0x257c4ac80c30f6e 0x1adc495891f000a 0x434141401d92c2)) (q (w 0x1c6422d85990656 0x347442683cb1b86 0x263c3dd874712e6 0x163c413881b1042) (w 0x746e84087862e 0x4c4a88911010e 0x1edc27786b71256 0x14061896112b2)))) (q (q (q (w 0x1b24192401d923e 0x206c0a585668127 0x285c0498dd11302 0xefc20782d30a8a) (w 0xe041c988190e46 0x244400e86c70d7a 0x163c009837712a2 0x24ac4b085ab03d6)) (q (w 0x256427789030d6e 0x7600280c3123e 0x16dc3cd84bf1035 0x64c7af855b0aaa) (w 0x2232052c4ef0b1e 0x15444888ac304fe 0x51c001888c828f 0xddc002891f1586))) (q (q (w 0x24ea0a3c5510026 0xe4468003052a 0x257c0a3811f0366 0x22f400e813d027e) (w 0x25444ac87b7014a 0x30c2a881eb1222 0x14481801306ee 0x258435b892b123e)) (q (w 0xaa403f82ae8297 0x51c602814b05f6 0x29445e811f15ea 0xddc4a889110aa2) (w 0x1edc2d581eb0026 0x247c061896112b2 0x7409f813d0262 0x1adc49580051206))))) (q (q (q (q (w 0xd0440b414b92be 0x293c12f8967084a 0x1e5c2cc873900ea 0x213403787190f32) (w 0x1eec3c68997149a 0x209c40d881f1042 0x1edc277858f1ba2 0x32da0a7c13f027a)) (q (w 0xe4c36480930ca6 0x740a7814b0702 0x2544488895909de 0x24ac4b0891f0026) (w 0x7600280c30d6e 0x170c4a788c51e75 0x288c2728d288297 0x209c43d8d3d1b9e))) (q (q (w 0x2cc49d82b71016 0x163c4a88911128e 0x258448f900b117a 0x251a104c6b71256) (w 0xb3c28082b502ba 0x140f586b71256 0x2cc15b893a82bb 0x22345df8947104e)) (q (w 0x12dc104813102ba 0xe440a5855117d2 0x25447df900b117a 0x247c2c7801306ee) (w 0x25842d580c303d6 0x1448186b71256 0x39dc33640b3803a 0x16a405b87fd016a)))) (q (q (q (w 0x24441df8d29096e 0x2d60d9896112a2 0x110426f802708bd 0x27cc03a82190656) (w 0x90c31b8747149a 0x295409e887b10ea 0x156405a881912da 0x254448885510aa6)) (q (w 0xe0435e83170b1e 0x22f408f8b050726 0x247c1bb8005072a 0x1adc49589610b56) (w 0x29345e186f0804f 0x373c40d881f132e 0x1d62c7807b09e2 0x77479789e31821))) (q (q (w 0x1e5c422877500ea 0x254440c83cd0f32 0x258435e858f123e 0x373c4db86f080eb) (w 0xa2a03dc58f09e2 0xaa4057807f0586 0x6c602807b111a 0x1e643cb88450e72)) (q (w 0x7ac2d589511222 0x2584495891f023e 0x406c5298f30816b 0x2dc462866c8297) (w 0x5e405a84b70b52 0x16ac57a81b3035e 0x6c0f5811f160a 0x24444a887970e72)))))))) (q (q (q (q (q (q (q (w 0x69446281ba816b 0xc4c5e980af019a 0x327c25b807b111a 0x52c3cc8845016a) (w 0x1d4098813d027e 0xe041c988bd004e 0x2cc4af86bd072a 0x30c0f5801d0cea)) (q (w 0x240c002814912a2 0x258448f801306ee 0x1fb200ec6b71256 0x64c2ad8555079a) (w 0x163c1bf8391014a 0x8cc7cb40a589de 0x2bd473b81ac8167 0x47c0598005023e))) (q (q (w 0x29445e81f70167 0x144a889110aa2 0x7400983771206 0x1adc4958959128e) (w 0x99205ac91f12c2 0x1a9421f825b008e 0x14dc29d83cd0ca2 0x24443a480ef1a7a)) (q (w 0x256425f8947000a 0x265c2c7806f123e 0x11e4b986b71256 0xac3798e011bdd) (w 0xc6c204888d077e 0x254448888bd0632 0x1bc6ee8dc306ee 0x1c6449d81eb0b1e)))) (q (q (q (w 0x20bc0238131045a 0x206c4b98997103a 0x16ac4818947003a 0x213400984ef000a) (w 0x256405a8dd11042 0x1adc4958961123e 0xac2c080b28057 0xddc481800503d6)) (q (w 0xae4a3801d0026 0x240c01581df12bd 0x5da015c91f003a 0x1efc6e78551036a) (w 0xe5445e811f160a 0xefc4b688791046 0xc3c00281eb0812 0x7400983771206))) (q (q (w 0xac030895f0b1e 0x1adc4958961123e 0x12743f2888c8057 0x14a42b189f90842) (w 0x14ec0a384411cee 0x946e18ddd1a7a 0x1edc277801d0b1e 0x22f457a811f12be)) (q (w 0x7ac4888951014a 0x154401580051206 0x24ac48f801306ee 0xa012c9610d6e) (w 0x4f409f89f9028e 0x2bd40d980250262 0x154405288bd023e 0x4c1bb89511222))))) (q (q (q (q (w 0x1448181eb003a 0x258435b892b0056 0x21a001c95f123e 0x24440018dd1029e) (w 0x1adc495801312a2 0xac4b087b709de 0xefc4c74003923e 0x1c8c6e8814f081a)) (q (w 0x256400186c7004e 0x4c1bb89511222 0x7ac00e858f123e 0x24ac4b085ab0056) (w 0xe00289030d6e 0x223405b84b700f5 0x2bd417e89f90ef2 0x238c4af86bd0cea))) (q (q (w 0x9648f811f03d6 0xc4c5e980af0ef1 0x327c25b807b111a 0x1e640988845004a) (w 0x9c0a588bd00ea 0x1af41ca83810726 0xc33a88e312be 0x140a4895103d6)) (q (w 0x247c00983771206 0x7435b892b12c2 0x16e2001cc910056 0x2a8402c80e11b0a) (w 0xf6420488ff0a96 0x2d6c45e401d83ee 0xbd418083950516 0x30c0fd840912be)))) (q (q (q (w 0xf6400281eb06ee 0xbc6cb40259206 0x257c4dc8bab1722 0x2122013c9611206) (w 0xbc49d8bfb0952 0x2234015c4f505da 0x163c4b080250006 0x9600986b71256)) (q (w 0x16943f780f31131 0x11e04c83d903d6 0x2eb40d5817911a1 0x56473b800f015a) (w 0x3e0f5801d008e 0x9c1ca88bd004a 0x163c4b081eb07b2 0x1435b892b0b0e))) (q (q (w 0xc00983771206 0x155475a401d92b2 0x13d451784930d06 0x1cbc0e8402585da) (w 0x1e943d5891312ee 0x14946c98e77022e 0x4c2a881991b3a 0xadc4298827062e)) (q (w 0x24ec4a88ccf117a 0x24ac19680c3005e 0x240c00186b712be 0x74481e4047800a) (w 0x1ce400d8e77145a 0x3d479883e30f2e 0x1eac3d689770e5e 0x62c0c78d930f4a)))))) (q (q (q (q (q (w 0x944468099062e 0xadc413883510a6 0xe44481832d0186 0xbc49d801306fe) (w 0x744af8ccf117a 0x25444ac86b71256 0x16600180051222 0x1494412844917d1)) (q (w 0x2fa030c1591cee 0x244c06288db085a 0x18451681170246 0x1642da820d09ba) (w 0x944468099008e 0x209c0f5801d1222 0xadc4a38853106a 0x24ec1c8895912a2))) (q (q (w 0x24ac19680c3005e 0x333c45e837f1206 0x1adc4af8003000a 0xf64013401d8026) (w 0x4c1bb801d12c2 0x1448181eb0006 0x9606181c4803b 0x33427d86571ced)) (q (w 0x2c1444687fd145a 0x9408f88390056 0xc1bb85ab0e46 0x1448181eb12b2) (w 0x741ca88bd0d8e 0x68400140258026 0xa013c903000a 0x2564013801d0056)))) (q (q (q (w 0x39c6c281b68057 0x35e40588507095e 0xac4468099001e 0x741ca88bd004a) (w 0xddc481800503d6 0x240a007c0030026 0x251a00ec00503d6 0x3bdc2c2868b1a0a)) (q (w 0x144d6840f1376 0x251a012cb9309f2 0x239401283f51de2 0xc4af8fbf1726) (w 0x3c481801306ee 0x9046a7401d803a 0x251c3788e3d10f6 0x9625b83170cea))) (q (q (w 0x4c40b280fd1ded 0x20e458287fd004a 0x258400281f7023e 0x3c00183771206) (w 0x1af42c78395117a 0x9c0a58799108a 0xe4c35b892b12c2 0x4c00e838112a2)) (q (w 0x175c64f82fc8007 0x140fb811f173e 0x741ca88bd0006 0x240c0098377001e) (w 0x74c4e589fc8007 0x388400a8c04801f 0x3ac58184c70992 0x25c11582f70496))))) (q (q (q (q (w 0x4e4d180cb03d2 0x4c12a80fd13f1 0x3c45e8581023e 0x3b344a38131111a) (w 0x1448f84ef1d5a 0x257c4b083c70b1e 0xf844ac86b71256 0x2002009c5ab0006)) (q (w 0x20a200ec3c7062e 0x7445e85811072 0x1cac009802f1276 0x144a8891112b2) (w 0x163c00183e10b56 0x1adc495895f12c2 0x4343618d908027 0xc545ee84b909ca))) (q (q (w 0x74c1c389fd001e 0x4fc09e83c70b1e 0x2a0409c401d9d5a 0x270453d402583b6) (w 0xa043f54027862e 0x17b421f802708ba 0x180c13b8213128e 0x14a4210843d0ba2)) (q (w 0xf7c16480ad09ba 0xa24159884b1656 0x268c3108097055e 0x163c012888d0622) (w 0x4c400983c7062e 0x1604756813f027a 0x22f40f0895f023e 0x24444a8891f003a)))) (q (q (q (w 0xf8435b892b0b56 0x9600289610006 0xfb453d82db1bf1 0x4e441387d10f76) (w 0x1be43e6888d03b6 0xe141bc8af5160a 0xf1c2c7802506ee 0x1604756813f0026)) (q (w 0x22f40f0895f023e 0x24444a8891f003a 0x258400186b71256 0x8ec5e74025800a) (w 0x268c25182b5050a 0x78408f81630b02 0x223465a8138804f 0x9412a8947004e))) (q (q (w 0x3ab4098801d117a 0x144a88911123e 0xf1c495858f07c2 0x1adc4af89610006) (w 0x3cdc37940138026 0x13436289970e72 0x1f1c111821f020a 0xc5477e828f17ba)) (q (w 0x74c1c389fd1f8a 0x114012c3c7062e 0x257c009802f1276 0xc00289511222) (w 0x1adc49589610b1e 0x4c1c4887c8027 0x140a48317078e 0x24ac4b0858f0006))))))) (q (q (q (q (q (q (w 0x45c3cf40038d6e 0x3c4a013c0c50027 0x140431c402b8116 0xe6488002805f) (w 0x34fc1e280010bd5 0x1e343a3875912fa 0xe2417588531092 0x8c2ec4001862e)) (q (w 0x38e47f0862d0f36 0x16242c685ad0002 0x32041c482eb09de 0x370c54c87388003) (w 0xf8c1d98da31c76 0x1eec3a3875912e6 0xc5c1758853108e 0x368c1a88a688047))) (q (q (w 0x37744bb8a05068a 0x2c5440587c70f92 0x11618b83890eb2 0xe2468b8f0f07dd) (w 0x29a41a88d4c808f 0x28141f183b31b46 0x2f643e387c912ee 0xa3a026c389062e)) (q (w 0x34fc6e38e3b1c02 0x1e6c02387c9140a 0xe1c18b819f1b36 0x11e2c685890aba) (w 0x16662a801302d9 0xe241f789b50bd5 0x18fc009816680c3 0x24d422a82051cee)))) (q (q (q (w 0xc00289030186 0x11ec612827a80eb 0x33b473c851880f7 0x21e2b985cd146a) (w 0x22345f9873510b5 0x15dc2b881cf0322 0x254464c808712be 0xf1c45e81ed12b2)) (q (w 0x22e0028003126a 0x24ac045820b0e49 0x258400186b707c2 0x30fc5a087fc8117) (w 0x9aa052c1ed1932 0xb4c177888d018a 0x367407f80131e22 0x29439285730a4a))) (q (q (w 0x22f40f6838712b2 0xc49a800507c2 0x22c04e80a592c2 0x182059c075000a) (w 0xefc5448c09021a 0x12dc67581cf05de 0x1ff42a8895f111a 0x171c50a80871cf2)) (q (w 0x25444888c991d5e 0x7b41c38959062e 0x24d435b892b0b46 0x70a043c0050006) (w 0x3dfc44680c50dee 0x4c6d18a050f92 0x257c03a816501fe 0x39dc0f685a30dfe))))) (q (q (q (q (w 0x1400189351aa6 0x2d40b08524816b 0x10ec73b40b7800a 0x4343a040c382ca) (w 0x3dfc60487c900c2 0x25c44681cf05de 0x12dc6bd80130186 0x244405b85511076)) (q (w 0x7b41c3895912a2 0x1bfc4af80051256 0x1adc03a88bd010e 0x18600189350166) (w 0x1a1439c87c11be9 0x1d1c42480f510da 0x368c2b580430f5a 0x5bc29280ff0026))) (q (q (w 0x171426e87350a9e 0x88c10f85a303da 0x10e18b862714d6 0xf9c33f83c10851) (w 0x3ac3e8884d05a6 0x12dc066886d10d2 0x154441d85bf1c96 0x223410f80970086)) (q (w 0x24ec313882b14d6 0x256418b89511222 0x247c00281ed070e 0x21c37f895f1256) (w 0x2cc35b8075117a 0x1be2021c003126a 0x354c05a8e771882 0x14001893503da)))) (q (q (q (w 0x59c0488e76816b 0x20ec6bd80130186 0x21c0218061016a 0x1d445e81ed12b2) (w 0x2cc0018935000a 0x3fc2b587c88087 0x39dc4468b8f1efe 0xf840f68d9d1e2a)) (q (w 0x24d45aa893b0c4e 0x1864ac80050006 0x10cc7d6827108f9 0x5b47bf8e77111a) (w 0x21b400987d1171e 0x20ec2df8e4b1af6 0x24ec31380610aa2 0x168c4ac859b16aa))) (q (q (w 0x115c61e895f013a 0xf8445e81ed0086 0xc059893500ea 0x28d46174043800a) (w 0x2842030cc990b9a 0x37f437c80b39cee 0x18439281111e66 0x7e403a83e10d6e)) (q (w 0x24d40218c690aea 0x24ea05ac0050006 0xe24061888d10ca 0x17144af86f91cf2) (w 0x33042d186ff002a 0x247c0fc89590c86 0x47c00189350aea 0x10c03a80b5000a)))))) (q (q (q (q (q (w 0x2c8c05940b5923e 0x2ce0018935000a 0x2de5d28a331975 0x10c05a809d0165) (w 0x9c1904043800a 0x7b418880971a8a 0x3b0464c8ebc804f 0x2ce0f68709192a)) (q (w 0x6e4066883b0b89 0xc4404b8d45004e 0x15dc0e7888d0a2a 0x173c4af80b312c2) (w 0x1d41f0895103da 0x1400189350086 0x3b1c75e85c4804f 0x7e421c80391ade))) (q (q (w 0x1d608f8c690aea 0x39dc50886730df1 0x14001893500ea 0x9e0218027117a) (w 0x35bc2ee82c10869 0x20ec21b80611aae 0x35ec41d85230087 0x24ec0c382050026)) (q (w 0x99c4af802717fa 0x14001893512b2 0x334c22687fc80c3 0x286a03ac165037e) (w 0x1cd406a80a10016 0x1d41fb8c990b96 0x32f46b7820502ca 0x20ec021852a8017)))) (q (q (q (w 0x24ec030800b1af6 0x14102818717fa 0xc49a826712be 0x22f2005c959004e) (w 0x24d4002800b197e 0x382c52d400b8006 0x14bc34186850d9e 0x25dc426886d0432)) (q (w 0x1eac3a38a3b0532 0x332417684f30f4a 0xac5fe8395111a 0x381c07f8117117a) (w 0x2544488810f02ce 0x81401386b71256 0x99c4af86bd000a 0x247c0058003126a))) (q (q (w 0x7e46e9400b92b2 0x240c12a808b0087 0x24d400289610016 0x952005c0270006) (w 0x24d400580270cde 0xc03540618006 0x2814678888c80d7 0x3fc08b8da30056)) (q (w 0x7b44d3895f02ce 0x24d44ac80870dfe 0x1ac48180050006 0x22f2005c00b00c2) (w 0x14030800b0086 0x14ba005c003126a 0x1d1c5348cc9020a 0x1b3c43688610f76))))) (q (q (q (q (w 0x2ff449d8d530aa2 0x24ac4a88911072a 0x6c35e80270d6e 0x377c087401b800a) (w 0x31a43e28b4f0072 0x35bc00d88bd0aea 0x1410284390246 0xc49a826712be)) (q (w 0x258200dc0051cee 0x2c4ac801b00d6 0x7b45a68e768037 0x9c00d82550016) (w 0x2e0028003126a 0x1c847f68d6f0db1 0x140018935040a 0x24d40f680048037))) (q (q (w 0x264478840398006 0x5ac0b380ff0026 0x240c12a83870072 0x1401388bd0036) (w 0x140018935197e 0x28144be89988027 0x32ec24787b312be 0x22f400d89030072)) (q (w 0xc5c001893512a2 0x2c0098131197e 0x4e0028003126a 0x1400180b31269) (w 0x2e005801312c2 0x2ff4009cb551275 0xc49a8027000a 0x29201cc9590016)))) (q (q (q (w 0x257c5a18e7508da 0x7b42e284f70072 0xc49a80050016 0x99c4814043917a) (w 0x854052406192be 0x257c5a185f1070e 0x9c6b789470072 0x256400189350016)) (q (w 0x257a021c043117a 0x22f402185730072 0x254a01cc003126a 0x361473b826d07ee) (w 0xff40d74043823a 0x3bdc0bd804302da 0x171c2e2801509ee 0x24d4005857503f2))) (q (q (w 0x2e3a00ac0050006 0x314c51e8d851cee 0x2c013801504aa 0x14001893503f2) (w 0x1441c800a802b 0xc49a80151ade 0x73c2bb40158072 0xe400d89028073)) (q (w 0x257c45e888d12a2 0x24d400a81ed091e 0x6e4b080050006 0x240c2a88a491ff1) (w 0x10e2878c7d0b8a 0x394c481855113dd 0x61c287802718fa 0xc49a885512be))))))))) (q (q (q (q (q (q (q (w 0x35ba035c0050016 0x6c4b0806b1072 0x540058003126a 0x12c46b7401b800a) (w 0x144463e8daf0402 0x95402c406b8132 0x2c04c802700d6 0x24d400d8203002a)) (q (w 0x4a00ac0050006 0x30f4481895f1902 0x2c22b81ed0cde 0x540018935000a) (w 0x52009c02712b2 0x140058013202a 0x299a001c003126a 0x18ca002c3950aba))) (q (q (w 0x16c48a400b8276 0x4e494892f116a 0x1abc45c83b51295 0x13bc00240158006) (w 0x1af449488b5122a 0x24bc49680130b1e 0x163c00a8948800b 0x1adc00280030d5e)) (q (w 0x22ac37189628027 0x1adc00288b90026 0x72002c0030d5e 0x4a42db4013929a) (w 0x307c2c784ef16c2 0x1abc4a280030d6e 0x1abc45c8f7d0006 0xc35789190006)))) (q (q (q (w 0x1a3400186af1296 0xc3578f7d000a 0x42431788b2800b 0x1a3200ac6bd072a) (w 0x13bc0074005800a 0x4c35b8c210b1e 0xc03686af11f6 0x391c35b8c21152e)) (q (w 0x246400186af1172 0x1434680030d5e 0xa002c0030d5a 0x1b8c4a4400f8d5a) (w 0xd7402c40139142 0x9e0f4801b812e 0x252a02cc2c70005 0xd202dc6af0b1e))) (q (q (w 0xaec4cb88271f3a 0x2f544bd875d0ece 0x4ec642837f0722 0xd654b81091eaa) (w 0x18cc02e8025126d 0x2a5c4a08b611296 0x223a035c0030d5e 0x22aa013c8ab004e)) (q (w 0x252203ac90700da 0x16c035c6af00d6 0x1ac00140878006 0x16c01a808680d7) (w 0xd600280590006 0x9407f8ca11271 0x25345dd895d062a 0x1422b805b006a))))) (q (q (q (q (w 0xd60018059152e 0x18ca043c01b1101 0xc01a81cd03a6 0x22a402e893c806b) (w 0xd600780348117 0x25e450805d126d 0x28600186e30c65 0x29645588a30aed)) (q (w 0x3a52059c60d0c01 0x3fc3e4897d1452 0xe546798c81130e 0x2bbc4ae40b58aba) (w 0x1ca405280b3016a 0x15741ca86c70dc6 0x14050800f07c2 0x160018059006a))) (q (q (w 0x74c007c6330005 0x1d3a002c005039a 0x1abc45c40358c1a 0x1a3400280a18006) (w 0x1abc1ac88fa800b 0xc0028eeb055a 0x3bac1568149074a 0x245a052c003000a)) (q (w 0x2d618b892301da 0xc3444788890029 0x32743d381c70822 0x1ab435d8607016a) (w 0x4ec18b871f06b2 0x1eb43b28aa5077e 0x23ec1ca81091992 0x246200aca970d5e)))) (q (q (q (w 0x33243d6876518e6 0x1abc02c8109016b 0x222a061c3950006 0x71c0e48411061a) (w 0x1c7c1ac8661077e 0x30c00a8901154a 0x42400180a5072a 0xfea00ac00500b2)) (q (w 0x3a052ceeb00da 0xf1c5f64015802a 0x1abc0e5813b051e 0x33b437340c38006) (w 0x16206ac5c70b9a 0xab2061c0150186 0x38635788a106ba 0x2e0c1af815f01a9))) (q (q (w 0x1c441f08573055a 0x3560018eeb01c2 0x1ab444380391295 0x250445081ed0036) (w 0x6442bb40e18d5e 0x25046c789ef189a 0xc06a80e10d5e 0x560618015000a)) (q (w 0x5600a8fdd0005 0xc77587110f79 0xd2061c015000a 0xc6b480358e3e) (w 0x13b45fe893681ab 0xc06a86c70d5e 0x1400a84571776 0x15dc4a540058186)))))) (q (q (q (q (q (w 0x25a06ac1cb1282 0x1abc35680d50776 0x54001839508ae 0x229206ac0050186) (w 0x222c0e381cb0036 0x1ab44ae80390aee 0x1406180d5129a 0x28146d1401b8006)) (q (w 0xbac0848b1d0f92 0xc3578c81012e 0x5400186af128a 0x28400d80050186) (w 0x561ac81c4800b 0x143578ca71291 0xc35788fb0006 0x35c456d87388037))) (q (q (w 0x1f443b389730646 0x20fc2db88271036 0x363c27781d90b1e 0xe635789411216) (w 0x1ab409d8ead1295 0x1be481140a18d5e 0x228441b835d1e66 0x1abc49889490142)) (q (w 0xbdc13b40a1830e 0x5a061c607123a 0x28400d40d589f6 0xc00286b7183e) (w 0x7840a081128143 0x39a075c11f01c3 0x1d346ad80c7034e 0x39bc4d289950a4a)))) (q (q (q (w 0x221c756894b0df6 0xbac726806300ee 0x24dc0ec821b15fe 0x160401c891918de) (w 0x307c002813b0d5e 0x6c05080030d6e 0x6c77580028037 0x6c69d80028037)) (q (w 0x1abc66788a08037 0x252400d80050006 0x16ca00dc0030d5e 0x6c7ee403991c2) (w 0xd74070401b8006 0x2d5c0d38f2a8143 0x178404080c2818f 0x17347848d310a32))) (q (q (w 0x69c12486db146a 0x1e4406390091236 0x2e3479987110af6 0x47c1af40c39706) (w 0xab45c180c3014a 0x14001801b1dd6 0x13540d181948037 0x904168866b0996)) (q (w 0xaf42ac804b068e 0x35c1bb80cb1d26 0x221c0f2830d0eae 0x4ec7f181b1077e) (w 0x250448586e5062e 0x24641ac84ef0b1e 0xc357893111f6 0x29600d8059000a))))) (q (q (q (q (w 0x189c0eb8769026d 0x10c407f8937025e 0x2a5c35e85230a4a 0x30e1ac86af1282) (w 0x189c6d4804f06e1 0x1af42d78981103a 0x26c7d640c78b1e 0x31c27a8887061a)) (q (w 0x30c2a88c9f096e 0xefc1e683cb03ca 0x23ec005858f044e 0x1af435789411262) (w 0x6c00280a5152e 0x5204dc0590006 0x29635788fb0912 0x25604a80891809))) (q (q (w 0x11e4753844b193d 0x10c407c809518de 0x292061c60d0d5e 0x26e00180050136) (w 0x19841738dbb1f55 0x2963cd84810712 0x242c4a0891918f6 0x6c1c480030d5e)) (q (w 0x16342c4809b03b2 0x267406040c780b2 0x4ec03c40c182e2 0x1abc48589411232) (w 0x67468580590006 0x26c1c481d9018e 0x12dc05240798036 0x3fc3218a2b002e)))) (q (q (q (w 0x4ec099866118f2 0x2a5c0a486c71282 0x1641c481d91a16 0x1abc35b80790186) (w 0x6c04d80050006 0x251400186af1262 0x2fb203cc0030d5e 0x2b8204dc6af0b1e)) (q (w 0x2c16540a58276 0x31e35789411216 0x209c40d874702e9 0x31c1c080931ba2) (w 0x242c35e870d0532 0x1f427786af1282 0x12c7c887f08127 0x2d42ac810b0206))) (q (q (w 0x25044858e93057a 0x12e18b891909de 0x124702855300cd 0x24c00589750096) (w 0x1f44a0890b0136 0xc357801b1232 0x3643fc8f0c8093 0x1f4024838903b2)) (q (w 0x6c00186af1232 0x24da024c07900b2 0x1b1c357880f2082 0x194c3648cb68097) (w 0x29744418d291b9e 0x19e35e839309c6 0x13c69e84a91005 0x1e6435e822700ce))))))) (q (q (q (q (q (q (w 0x2c1c983810296 0x2504485804b1b1e 0x24da025c09b0d5e 0xbac64089c90f12) (w 0x26c025838903b2 0x1e402c80490d5e 0x34ec00180050036 0xc35789450006)) (q (w 0x228441b80a08093 0x382025c1870d5e 0x13e0c388ab107a 0x14024804b0005) (w 0x226c03688f280cf 0xd74356804e80db 0xc0248632809f 0x342c3cd804c80f3))) (q (q (w 0x2a5c0c385890002 0xf0481440018712 0x3a4c01180451c72 0x15fc00b84b70002) (w 0x246449b8fa909de 0x2a5c0c386af106e 0xf840608c810712 0x1a3403c801b1842)) (q (w 0xc03380490d6e 0x320404b4001800a 0x4033801b00f2 0x602480030d5e) (w 0x2512011cfeb0165 0x600186af0002 0xc357825711f5 0x11600280010aea)))) (q (q (q (w 0x1abc47d871f0029 0x5600280010006 0x165467a8a330525 0x1c144a58dd70b26) (w 0x16ac0c386af1282 0x1642ba8a970712 0x5400180050002 0x32fc78540158036)) (q (w 0x1400180150093 0x167423440158002 0x24640388937008a 0x5400d80591282) (w 0x23ec38f81ff146a 0xc00285750d5e 0x332c4a540458002 0xbac02c813b0d5a))) (q (q (w 0x6c35780450712 0xc02480150006 0x252a00ac0050002 0x16409d8937016e) (w 0x35a41c486af062e 0x1adc06180350d5a 0xc0028001002a 0x21c444340458036)) (q (w 0x189c10d8d6b0b9a 0x23ec49b81ff0e3e 0x6c2ba8c6f0d5e 0x140008015008a) (w 0x320449b40498006 0x1abc0228c6f0092 0x15d400180150036 0x3c022c0050002))))) (q (q (q (q (w 0x31bc67d889e8093 0x11402483890776 0xc00d801508ae 0x600280010aea) (w 0x22ec2c981d502e5 0x3f72002c13b1bae 0x172a000c0030002 0x5628a81f10dd2)) (q (w 0x3d5400dc3631171 0x24c44a488fb0e1e 0x16400080030d5e 0x1261ac89d0808b) (w 0x136387871d1209 0xefc02c813b12f5 0x42400d894880cf 0x104c20581c700ce))) (q (q (w 0xddc357830f06b2 0xc000804d008a 0x6e00186af11f6 0x5a022c65911f5) (w 0x2e542878cc31a4e 0xab42b98c470d72 0x4026801b1dd6 0x12445c401b8006)) (q (w 0xc35789310026 0x16436381490002 0x6c00186af11f6 0x442080028027) (w 0x19e37485c68093 0x3cfc45981c70aa2 0x19a038c6bd072a 0x19e4588c870aea)))) (q (q (q (w 0x19e033810900e1 0x19a038ca530de9 0x1ab435d89071a36 0x6c009871b0092) (w 0xc000860900b2 0xddc457835a8027 0x6e0a4832902a2 0x3fc0848a01116d)) (q (w 0x2684002401b8036 0x38dc499801b1dd6 0x28143b2880910f6 0x33d43d987b90f76) (w 0x4c00086750006 0x6e02c813b062e 0xa024cd8f0005 0x6c02440679b1a))) (q (q (w 0x92411f82768037 0x254602828505f2 0xec1088f33132a 0x1adc7b8811080f3) (w 0x1af41a640938002 0x363c04bc38919ea 0x3bac00980590006 0x24e00d80030126)) (q (w 0x27b464781c71edd 0x2e0c01e837701fe 0x1642b98c470dbe 0x6c0018eeb0002) (w 0x149201ec0590276 0x26e07f81091636 0x19840e386e70ac9 0x25c49189d50136)))))) (q (q (q (q (q (w 0xe2400180590d5a 0x6c049803d0026 0x15a466186be8037 0x22ea01ec57503ce) (w 0x6c3878eeb0276 0x4c00180590002 0x72c49980048127 0x19d4775809303b2)) (q (w 0x6c38d870f0026 0x252c00180590002 0xc00d87030d5e 0x10643ae40058002) (w 0x2c5078aed0216 0x19d400186af1282 0x163c54b80050002 0x402c7be401380b2))) (q (q (w 0x2a1200dc14911f6 0x1c747f183270626 0x19d447d800b110e 0x75c0e3858f152e) (w 0x4009801b1292 0x1400186af00b2 0x19d400186af008a 0xd5c47d40138002)) (q (w 0x400186af1262 0x3b0437387c48037 0xc5c3b58e411172 0x24c447d800b0e36) (w 0x6c4a4807d0002 0xc35780590026 0x2d1c00b400b800a 0x6e7608c990dce)))) (q (q (q (w 0x23cc1af864f11ed 0xc009800b0cb2 0x140a480010cea 0x24c41568a0a8017) (w 0xf841af80010cea 0x1400588950292 0x12400186af00b2 0x248c01d893e800b)) (q (w 0xc2c08d2e8017 0x1c6c01e40138002 0x12c00e88b8807b 0x1abc4a086331296) (w 0x1adc0028c21152e 0x71c04340458006 0x3ac45883b51a5a 0xc38e804d112e))) (q (q (w 0x30842c789cf0002 0x3a024c6b7000a 0x3c2c001400f800a 0x2d3c614404b800a) (w 0x7840b286db0a56 0x22e441b80130b02 0x1c3c756801d0262 0x3c22b8a970002)) (q (w 0x12c35b80051842 0x282c00186af1282 0x11400086750d5e 0x1ab40338003001e) (w 0x1af440a40138006 0x2ca00eccb90712 0x1b403a88970092 0x433a8659000a))))) (q (q (q (q (w 0x11c46040458006 0xd744f0804f12b6 0x255c005892303b6 0x19d42c780271156) (w 0x1140018001152e 0x1adc0028c210026 0x226c01d889e8017 0x19040458920804f)) (q (w 0x1e44484027804e 0x228c44d88ab004a 0x182454b86410e1e 0x11e00280030002) (w 0x255401280eb117d 0x11c45488e712c6 0x140138045152e 0x391a012c0030002))) (q (q (w 0x2c0128045003a 0x2e00186ad0026 0xc35b805b1841 0x1c3c1af86ba803b) (w 0x1444d88a90c16 0xc00086750cb2 0x25240358d7e804b 0x308400186af1232)) (q (w 0x9400e86b7000a 0x252a009c0130016 0x19d400186af1416 0x1b1c007801d8002) (w 0xc356800b0026 0x3bac7dc81108017 0x71c4488577001f 0x1ab4455801b007a)))) (q (q (w 0x185c42088a3112e 0x1434680010e36 0x2009c0030d6e 0x1adc3468003001e) (w 0x7b40f98896801f 0xc38d80050036 0x7b400d40258002 0x1b1c00e80248037)) (w 0x6e38d801a803b 0x1a34009801d001d 0x3e00186ad0016 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966133),(1,2031669),(2,434201),(3,136354811420724),(5,794677),(6,72845455315073572302602373),(7,598069),(10,140753663434897),(11,14631420108),(12,81922609283096),(13,136905372737689),(15,1261025489527685125),(16,1139547061341659337),(17,623997044287548741426204581928),(21,1116976830026489993),(22,515044718053547161499015979150),(23,596749668373782659737821872273),(24,1116996072687173660),(25,564563529583925776382690467982),(26,1121520015763841064),(27,56825601668094157741260933),(28,58488547095799759462919605856837566492),(29,16175112393),(30,136905372737693),(31,1153058407227531316),(32,7416329789343385321605),(33,22655962924716438555133835886246380918243783319569),(46,15369576601),(47,1117023565042466855),(48,136354542354496),(50,343045836812808012839680556864115559342228),(52,38387564128778437565685785),(55,210015244501051),(56,11474446838077609197630),(61,42207857236281419258029972921793970216),(64,80274080735272),(66,84121834545192),(68,110510113611816),(70,1013431976580063377),(72,84121834528808),(74,110510717607976),(78,110511187370024),(79,1148550411231813822),(81,7379382251952721133609),(82,240188780588218514046613454873),(83,77380144799411771899355281),(84,1032479775422553786822154231825),(85,126035128835749417312296977),(92,4787193422950786455203540353810564),(95,515044717463179285298995593348),(100,539804727765020336780639010951),(106,981899631423725713),(110,1085495068914720932),(113,140752589529248),(114,5030433766649328198130347169816625),(119,15237582622516415488022),(120,74962293128621577064292392),(123,314466089639706018971379728392),(125,8191210140627306176654),(126,86321730322579),(136,1139536065151549513),(138,828752501658509364),(140,693321382779975224727099850772),(141,10000425012),(144,6936804518167793008680),(146,10268876852),(147,8117414157133615767604),(149,10537312308),(150,10000310324),(154,1031419432960950324),(156,12986944728737325260817),(160,6789122479188268449832),(161,10268893316),(162,12953264180),(166,626470506219318860588716105780),(173,689133765310586932),(203,7564011834922329342097),(212,72846488539933675336630447),(216,3579091728798478155793),(224,5152346130126617733773764176887840),(263,9445818456959444811921),(267,767554864617677106719284707332),(270,32644723813277031559536645),(272,13134568224772871004165),(274,567611759503734255397161606097245829398557),(276,95118829191208),(279,90718635196456),(280,125905154768936),(281,127008962027560),(282,95118829854772),(283,125905692565556),(284,125905155432500),(286,1026915284114505769),(291,1459221259950268420),(292,96218475716648),(293,127005338427432),(294,127004801294376),(296,95668719894569),(302,6004066187765873623849580196397097),(304,107603732989098573951705156),(307,16980385985),(308,128104984256552),(313,6789194543930004275240),(314,8560118009300832780328),(315,8560081975006121230376),(316,8560118003803140194344),(317,8560118009300832550952),(318,8560118009300698333224),(325,12483674284),(329,63140905975320217622819762066220875804),(331,1927609367239819324),(333,2576135922632181341784726577864765),(334,139101174472756),(335,1153045214430617745),(336,39881302521181483182778978484463239301),(342,139104932864184),(344,5460673146664298029064),(346,9335079406134445023319),(354,76774980764686125607600270),(355,2039894),(378,106114751782952),(380,132503030849576),(382,8892321541560777023636),(383,72846488539946319787450513),(384,106114751766568),(385,9445602263833815261224),(386,72846340749789057327202344),(388,132504104681649),(389,132503634845841),(390,106114751537192),(391,132504104607784),(392,132503030603816),(399,93695662009124756369096708),(408,103916265316404),(409,103916265185332),(410,101715899752500),(411,103366442385460),(412,103366442254388),(413,101166076821556),(414,103365100077108),(415,846777896022474804),(417,2574904578716223888894788862364394205348266793294178197510),(421,106115287646248),(423,136902151184436),(425,106115556941876),(426,136901614051380),(429,1008892088639037473),(431,864792843481686057),(432,8052730660229118212312928069328921),(435,1116998273120534569),(438,869295894159401012),(440,1878069772278005813),(441,981889732597473426),(446,562985691508899862),(460,1819512526996881452),(461,106115557187636),(464,842263300809064500),(465,139100905914420),(467,106115557072948),(468,106115422724148),(475,139100905775156),(476,4685909894469454929945),(478,1135012671898640540),(488,103366442295348),(489,1116978479695929377),(491,479136350120297425260026517543042636890116),(493,2576175538829058658273076688789526),(498,13134536697924534214661),(501,240188780329896536974230421536),(513,77681158625073229311574068),(515,1116972981668618280),(523,59157582676319694354885823030704128004),(526,1044961017430327348),(533,1468216364308684806),(542,1026932878649892996),(547,262472305979671135590703185948),(553,963883583378350214),(563,9150666052578913615913),(564,125909182660814),(565,19647332181201487462137878),(568,9150670547930928742545),(576,15053020595190753755202),(578,132506789158952),(582,707149264204210309),(589,59152937974807478921969944492704645156),(591,129661279064764051601522700),(594,70126220726134249444401192),(595,1085478024068079751),(598,68916889186249585466777652),(604,11843381705806361255968),(609,1153060607593291828),(615,1085494519159013581),(619,8228180198765087563912),(635,123709689569481),(641,72846304058972241673969799),(642,7416419867933874323508),(646,139653479407679),(651,8892371076208741384232),(670,38386973832963681685807126),(675,15495837029652341907482),(676,990895282651799686),(690,1153045214564786336),(694,7674764375102713897012),(700,574460400068223070638363279400),(703,125907839983764),(712,38387564173818284277743648),(715,2150173131189928839054456693186604),(743,139104395993241),(749,15100780596),(750,123709756670112),(753,1085493417432350760),(761,128108608659496),(762,132506789404744),(764,132506789404712),(765,16644890750),(766,128108608430120),(769,132506789388328),(771,136904835899432),(772,136905372803112),(774,136904835670056),(775,136901613223976),(776,8855486620552901754921),(778,1044961020785098792),(779,1121528813467148328),(780,38388006895682650913644573),(781,633901471333153047983961800845),(782,8781695141206379520040),(783,72846082373759442560811048),(785,1080994217999302828),(788,77378373754336014173110312),(792,539068416266718458408634578121970246172713),(793,16710631448),(798,9298280541413594177588),(804,1135039063399366828),(805,1135039063399170220),(806,1031430429889372212),(807,1121528813467541688),(812,136902150586440),(817,1153061708514443439),(818,70126183868674899044253736),(819,8818584112559427944598),(824,1153027620096901265),(827,15385156583353502965852),(828,2576145827663911225812140488392726),(829,812122821947332581836175253529),(832,15680241429891399680048),(838,1835104),(858,1085491219885859020),(859,215),(864,65804493416521889230372855713733558332),(883,1153045214631919776),(899,2292174755704676234238833057022001),(902,4685981949314176983048),(918,1751936540138848260),(919,3481897),(923,262473514794756239832709087236),(925,1842008532686258180),(929,1544804497485185046),(930,14765203508),(932,15237582613719651172374),(933,1148557007965921332),(936,72845824349043035194138760),(937,3547409),(941,12987079838376621506589),(944,3449113),(947,3547417),(951,15200626076827186176032),(963,1135039063399112893),(965,72846230033291969760231464),(966,3547433),(969,1783483730447679532),(971,1819512527466643500),(972,1842030525603495980),(973,14942340130748496445506),(974,38387453493360439626801177),(977,11252991316006586122306),(980,72845344589571485041041544),(983,1085480223628271656),(984,22065183820427447075282966),(989,3547447),(993,1085494519158571117),(1000,3547457),(1006,3318087),(1007,314470926228392185669124931588),(1011,3481929),(1012,3514697),(1016,14610298737421724516418),(1021,4132570614954423885868),(1022,136354073264332),(1023,1062976521021718568),(1026,3449175),(1030,131954348261448),(1033,1085491218207932468),(1036,4686035996358532907030),(1041,3514721),(1047,3416421),(1048,3449189),(1053,136354543149262),(1055,3468379739159299039239),(1062,3481969),(1063,10330505459994743455761),(1067,119998505593084561550655492),(1070,9335169526511141658664),(1087,103366442131508),(1090,123708817088660),(1110,1013422629590343732),(1122,12953575596),(1123,12101573072442572177416),(1126,103915527053364),(1127,77380587588826831726772276),(1128,106115355779217),(1130,106115557081140),(1131,101715093651496),(1132,932349587209011350),(1134,1135037413527888044),(1140,21104030014093391959346481738845511724),(1141,14020097521898996146268),(1142,9445746381770670342316),(1146,76473450466214450726142097),(1150,101166747983924),(1156,1720444883154198590),(1159,279803768797969806449153613832),(1161,136349240836228),(1170,1153060607593136180),(1171,101166680801332),(1185,10920801280799883427865),(1202,68009752068149049088393352),(1206,1720444885033271358),(1207,28412966809682178847457288),(1209,3383639),(1211,3383607),(1212,2287567419519688425480),(1214,3416445),(1217,37783433354953239219109920),(1218,37783433323428041827393568),(1221,3468379716619109343251),(1222,232759024547822918320613670929),(1223,1589840493758890006),(1227,3383679),(1229,13489971252),(1230,3121521),(1231,37783433377478385121067088),(1239,1121486477437599796),(1240,16979828788),(1241,136350247157824),(1243,3137889),(1246,38387453493361538668937248),(1247,1720444884831944769),(1250,1603336998251692068),(1252,29319919527907518755242016),(1258,15101173961),(1259,125357748543540),(1260,1153027619828146228),(1261,2398355979149968146454),(1263,8560320688878599569460),(1265,4132570614954423861292),(1266,86321931657268),(1267,9445602264933461328017),(1268,123708884222109),(1269,8191061518541202309262),(1270,9445818456959310438560),(1272,136349710721076),(1273,262470492037476332793191841836),(1274,29319919527919614054105110),(1275,103366442246196),(1276,614073875866217661653094383761),(1277,140754468700221),(1279,140754468184116),(1281,29319919473864323361013792),(1283,24181209932196912868540424),(1284,70126183868681498664402984),(1289,38388006895683750760792096),(1294,38388006967750141495722032),(1297,115465033918152339079282710),(1304,4686036004055584063548),(1306,1153045214430617760),(1307,127558717841460),(1308,14765236276),(1311,180758893067900761519392292881),(1314,127558718398628),(1315,1121502422705012788),(1318,3449161),(1320,38388006967745191277461552),(1323,15385147569556373078084),(1324,9298240004618901356740),(1325,170430141284371),(1327,3449129),(1329,1860056473280561217),(1334,911223011752752159996109987857),(1336,1441221704109391904),(1338,76774980764684476340158606),(1342,1711437685778513980),(1343,68010194789996373361197108),(1345,29319919527907518889558048),(1347,16980353230),(1349,12987016787981905764384),(1351,633901471333153050184327495884),(1353,37783433354935644885319712),(1355,67),(1359,12987016787982039916561),(1366,136900204765236),(1367,37782916774043986040168465),(1373,6789122479187865673780),(1375,574473998380409086857487581209),(1376,1860056471401144342),(1378,19647332181191590783664148),(1381,1265581320588238870),(1384,1261030437799796743),(1386,19647332181193240051105812),(1388,8215069157966257656968425051930630),(1390,1212509),(1392,240188780329932554224498057238),(1395,1860034479557951510),(1396,309519164669266573278274854934),(1397,19647258394216945212899336),(1398,10330505466592283009046),(1399,4686035995257544867872),(1401,139100570230836),(1402,990895282853224595),(1403,62870636653085369849487502),(1408,70126146921143557438939268),(1410,986391683225854100),(1415,16711745608),(1420,589329584920166268652518318088),(1423,88514981232656),(1426,1139538264442904628),(1429,8892267488468502978696),(1433,129757740572709),(1434,2292093045615756970904989290602504),(1436,1153058409375014964),(1439,14093884491595489370191),(1440,1153045213423935648),(1448,15348254081409558028336),(1453,104466222637213),(1457,38388006967749041380261936),(1458,1873567272162672702),(1462,1026930676471988276),(1465,314470925859569906833156284448),(1466,2031702),(1469,129757741097012),(1470,1080990364070191145),(1473,16980385940),(1475,1720444885033402430),(1476,1135033560404074557),(1478,10537312390),(1484,210015244632123),(1485,828746454008995892),(1486,62871559003799854209179781),(1488,77380587192420445796605976),(1490,14020097521898996146236),(1495,14765154356),(1496,65803925514002631188525785215066701853),(1497,1153060608667033652),(1498,1603336998922854436),(1502,12101424440460527869977),(1506,153823748218492402459968619448435975823366),(1508,10920927381589449711621),(1509,14508622630532926236950536),(1510,61147023387114284271687726732105170990),(1511,1139543212379906212),(1513,8892262985418631422092),(1518,38387896201692564689485856),(1520,38387896273750158592942105),(1521,314473645684265489936201023517),(1522,38387453493361539474243616),(1523,24181209923189713613799432),(1525,9445818439365111021713),(1527,1117025213370474697),(1528,125357748551812),(1530,86),(1531,38388006895682650913603616),(1532,122408425186410819356295234),(1535,12987070831177568362525),(1536,34155733495824480477560849),(1538,9798992004),(1539,37782916652445147639054358),(1541,120959433646132),(1542,4685909891719199326233),(1544,38387896273767753061204000),(1549,8892267488468502978700),(1551,16711860310),(1552,1753174),(1555,3579078225696647258134),(1557,1477295590097887300),(1558,7674638256168252850309),(1561,37783433354953239218593817),(1563,1085495068914458676),(1565,905324690909896837),(1568,828750302635278483),(1577,905324690909896839),(1581,828750302635262087),(1582,123709756219444),(1583,309514329740872988338164072470),(1586,77378373754327766762922036),(1593,10330568534579856220180),(1594,103365100068916),(1596,4612122917624860639254),(1599,2251609936497299083896645445173292),(1601,14056981996249889415216),(1605,12618969110135473250311),(1606,15237906891035434999890),(1611,14020097521897586565149),(1612,140752589643936),(1613,1085494519158644788),(1615,14832746653),(1617,139104060145821),(1624,11806208965891655467037),(1625,2398355985747843219478),(1628,1720444885033271361),(1629,1396185707835703318),(1630,125909182554260),(1631,15100780697),(1635,14093884498192760496193),(1645,11806479192865823236121),(1647,5940423584625306542100),(1649,138554573168781),(1650,1013430876330598560),(1652,1148541614803345562),(1659,1135039063399170237),(1663,72845344589573134576918664),(1667,172881056634404904272801227475779668123673),(1680,1144046262788145329),(1681,124830151204862002740256790),(1684,314468809833471633322033012780),(1685,10330613578272711319569),(1690,1860038328989499417),(1693,16711942240),(1697,4612235510914549817373),(1700,2031742),(1711,2576128491667288936085707345477676),(1715,15385156583353502965820),(1716,16711680064),(1719,136354543165644),(1721,1085491218744877213),(1726,1585320401457225760),(1728,1121506265894813760),(1732,14093884489945752133694),(1735,2039934),(1736,262470492037476332790507159556),(1738,626470203840285489743847989396),(1747,262470492369526738817313333252),(1748,309519165997544756919495245870),(1753,1860038328989302809),(1754,12618144956902162350105),(1756,129757943210021),(1759,8449347462419258081413),(1765,4685968444013389815833),(1768,106390158108042179981795401),(1770,279807395833728110513388732462),(1771,4686035996358532931609),(1777,12101424440460393652249),(1779,7708048547674324777418367776727048),(1780,11806425149670295044137),(1785,119989097659022580941733892),(1789,14905541226988472623148),(1791,8892402629996791210129),(1800,10920981420936351916049),(1806,8560226109437932413063),(1813,1711436585126035507),(1820,13577312604387119996969),(1822,1085494517682479270),(1825,828750302635261975),(1827,2080894),(1830,14508622630536774728990728),(1831,124830151204862002941583385),(1836,124826276785102179809828868),(1850,16980336836),(1851,136349710737540),(1852,1117016417277452433),(1853,10330613578271906013204),(1857,1116984526607818884),(1858,1139543212245655772),(1864,1139547611097530552),(1867,172884213794315999365151217887529065201710),(1871,34154847921516098097430545),(1872,1148554259522642124),(1883,623994324093756122520821670036),(1884,16711975012),(1894,4169401061503622692881),(1897,10330505479785952755729),(1900,2398355975300804952081),(1901,999903581619511438),(1906,1117002668414541833),(1909,16913473660),(1918,4685896368825353682976),(1920,1044962114592628775),(1923,1540300897656692758),(1925,16711352344),(1932,77380403053827703516528797),(1935,125909182669001),(1943,3579060206902842753046),(1946,29319845686869884097708052),(1955,1013423728363749521),(1965,123709756571796),(1969,8781650092566125265071),(1981,72845455396146612939227281),(1982,1035913686403522593),(1984,122113314174702018139258909),(1986,12986944719391476154397),(1987,11806488200064071442464),(1989,5192920853160968408155732638793927),(1994,1121528813736173752),(2004,14698127508),(2006,7637857366808617689224),(2008,2150098845719558013830939430526982),(2012,139104396026081),(2015,141304224686144),(2022,689119468974743604),(2024,1139547611097276600),(2030,16712073328),(2032,13577366650331427348521),(2033,4686035998007800348697),(2034,6936818032816577216652),(2035,14647043593583743614985),(2038,1085491219013312672),(2040,38388006895679900657983505),(2049,8052809885368284702762095335383058),(2050,4686035995257544769565),(2052,139104932864188),(2053,139104395731101),(2057,2064508),(2059,828750302903738504),(2060,138554371768461),(2064,4686035998007800373273),(2066,11806488217657465602077),(2067,12986944728737727979552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711946 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e0c4f680ff19bd 0x1c6c00285731742 0x2d92009c0010006 0xe2435e865106e2) (w 0x27540098eeb151e 0x22ac01d850f078e 0x185c304889b112e 0x1964002868d0e36)) (q (w 0x4e00180010cea 0x1444d835f0c9d 0xc00086750cb2 0x400180130036) (w 0x1ab4007800b0d1a 0xa446340018006 0x23144f3400380e6 0x16338839f075e))) (q (q (w 0x1cdc3f88df308c1 0x3e26780168017 0x1ad2009c2130f85 0x409c3cd401b8a12) (w 0x74c7c2875b17f2 0x9628380d4803b 0x1b9a013cb9d1809 0x9a022c5651682)) (q (w 0x9e0f78313094e 0x2e7460280830191 0x9a023c02511a2 0x7cc02240278a26) (w 0x221467289e88093 0x37a025c1e70aea 0x65c00b404d8ea6 0x1fc602404f960a)))) (q (q (q (w 0x8c446b833a80b3 0x328a02dc001024a 0xfa033c001076e 0x1f447c3406b8e1e) (w 0xe2c1bd882713c6 0x2a0c5f285b3096e 0x1b60e98551150e 0x1f1c02f86a11919)) (q (w 0x409477e8bdd0cbe 0xf1c2c783770746 0x1b4370800103a6 0x251c2f78067117a) (w 0xf1c31d86750b1e 0x4035407380b6 0x1ce02e807300d7 0x22f428681d31405))) (q (q (w 0xbac27789ff128e 0x51448f89590e56 0x1b942d5805b00ba 0x1d600080730b1e) (w 0x25147668b9b110d 0x1e6000858f078e 0x1cc03a86af06aa 0x39da039c001024a)) (q (w 0x1cc6a4407596f6 0x30840398d8f1842 0x1cc5c1868c80e7 0x240a039c001024a) (w 0x404c35b80730c66 0x1ce0008149028a 0xce203fc0011361 0x3efc5d940878002))))) (q (q (q (q (w 0x22e00083e10c76 0x17cc4ac8e4f0edd 0x163c0ec8947179e 0x41188007123e) (w 0x244c06280e48127 0x4ac08d8ad51602 0x8cc1188b8301fe 0x22340f885f3164a)) (q (w 0x3a144ac83c71d3e 0x4003891f0ae6 0x25c03f83d2812f 0x24c49a89470276) (w 0x1adc4958073114e 0x24e4818d4912be 0x3ec46fd86c517b9 0x3e1c0ab8ad90f26))) (q (q (w 0x209c3e887671962 0x20fc1b0898b1762 0x1f448889510b1e 0x22f46a4809783b2) (w 0x1c48f863b00ce 0x2f1457040678002 0x163c04b80f7107e 0xbac0ec807d1222)) (q (w 0x25646a4800109de 0x229c003891f00ce 0x257c35b892b00e6 0x19e00080931206) (w 0x257c0338fb91269 0x2b147d88aea80cf 0x1ec445e83d3048a 0x4ec1e3806915e6)))) (q (q (q (w 0x24ac488895106ce 0x247c03e895f0d6e 0xbac03988a7000e 0x240c049806712b2) (w 0x2582033cd490002 0x209c3a585b70b1e 0x39ec79a87670aa2 0x3fc277813b039a)) (q (w 0x1fc19f8959117a 0x247c118834b10ba 0x99c49a829d000e 0x163c05240938002) (w 0x7346a4809789de 0x22c4ac807f117a 0x19c13389350126 0x257c003891f1256))) (q (q (w 0x435b8073114e 0x3a42045ceeb00cf 0x24e00086070c1e 0x2e0c15683332011) (w 0x1cc785409b8002 0x8c452240a180ce 0x3962052c0010c0e 0x209c40d8767003e)) (q (w 0x251409d84ef0b6e 0x24c42c788b9039a 0x24c57980a5161e 0x307c05086af0c1e) (w 0x22c033809b0d6e 0x2b2c57640938002 0x2464498858f0276 0x27fc1a78d6906b6)))))) (q (q (q (q (q (w 0xec38785ff0d76 0x296000809b0d5e 0x9409d8c01110d 0x10c430289df1cea) (w 0x1abc2c78919128a 0x26c35789310002 0xd3c3898004804b 0x243c0d888fb110e)) (q (w 0x13bc03e86af0276 0x1abc2c789450002 0x24c05280251262 0x307c05086af00e6) (w 0x22c033809b0d6e 0x229a012c0671b1e 0x4409405b80b6 0x1ce0a288a680cf))) (q (q (w 0x5ec59587a908e1 0x7a44f58a75058a 0x17b412e8b5a8117 0x135c22882d30616) (w 0x17bc64d804f0cce 0x30ac2f640938002 0x197c1278b2b0842 0x24c19888cd0bce)) (q (w 0x17448f80c50116 0x3f401589f903d2 0x22e00085ef024a 0x24e00082391b7d) (w 0x24c60286e50115 0x409280fd0056 0x37a43648e388057 0xac4ac84ef1ba2)))) (q (q (q (w 0x208c5ff8947117a 0x1f443c68a4d109a 0x21e448f888d0262 0x206443d887510ee) (w 0x163c1e38cc71fe2 0xae481802500ba 0xba451f8013155d 0x1d2009c38f039e)) (q (w 0xbc7bd8a750d1e 0x1544009888d019a 0x7b46b785cb0b8a 0x251c64d8cbf117a) (w 0x247c1e380250dca 0x317400b84fd00ba 0xac3468125197a 0x73c57740138002))) (q (q (w 0x28d2017c025071e 0x223202ec1f90aea 0x172c2a88e79005e 0x22f40f68d6f146a) (w 0x1b1c009872500ba 0x317400b80250dca 0xac3468125197a 0x16c5ba89030002)) (q (w 0x16740074013914e 0xd4c027400f8b42 0x1cc009402b8002 0x1e1c2f340138002) (w 0x9436385f30ffe 0x28da017c0010462 0x4c6a4404f8002 0xd1412183988027))))) (q (q (q (q (w 0x46c19d405b8692 0x41a5836c80bb 0x1ffc0178eb680e7 0x4ac11880250d8e) (w 0xc443c540758002 0x22e00080631dca 0x2dd401290211a91 0x172049c9350026)) (q (w 0x3a0c13a405d8002 0x180c1878a3704fa 0x4118834b00ba 0xddc7f386c08137) (w 0x1d9c4be833f02aa 0x209c40e80ff0202 0x2a2c63c8f2f1e6a 0x157404d895909de))) (q (q (w 0xd2c03988bd039a 0x9449a80931206 0x247c4a88231152e 0x4c0038b750276) (w 0x30dc14540938002 0x20ec3fe8ce90306 0x1c24750809f0cc6 0x41df83c712c2)) (q (w 0x31d458280f0813f 0xc2050c0010256 0x4ec6038377071e 0x111c22f40318002) (w 0x2b9c43087e10da6 0x92c04585ed087e 0x2843438377119a 0x72c4468575041e)))) (q (q (q (w 0xc40e381d507a6 0x20642c385950b26 0x178c31289610842 0x27c4a387ff0d66) (w 0x2a5c012860301ba 0x247c4a882310292 0x4c0038b750276 0xc600080930b56)) (q (w 0x1a02045c4f317cd 0x1d8c27982ef0ca2 0x15c0aa888d0bda 0x93413b80630102) (w 0x192c63a82a3083a 0xbc30a86250956 0x1b1c4a385f30ffe 0x4ec48f8231004a))) (q (q (w 0x25645ba8013000e 0x251a02bc0010062 0x71c1e9857500ea 0x4c0a4803100ae) (w 0xbc19b40318126 0x251c00082310696 0xbe01889030136 0x2bc26d86690515)) (q (w 0x13fc066817908a2 0x29fc2a481b30b42 0x4ac1a985750056 0x17b2018c001040e) (w 0x156051805508a2 0x223418985010ea1 0x40842c789030362 0x1542fd80578276))))))) (q (q (q (q (q (q (w 0x942f7865d009e 0x5c48f802f128e 0x5245ba857f1f52 0x409580070026) (w 0x1f42c782b080ab 0x1c48f84ef0256 0x2dd4009805512b2 0x251c2fd8001005e)) (q (w 0x1d743288a6280ab 0xf1c09d81551632 0x23f42f082fe80c7 0x17bc095833b0a52) (w 0x3b6444685150002 0x5241f083c706ce 0x1acc4b085750276 0x2dd44a38055126a))) (q (q (w 0x5a03ac02f0026 0x29c34d854d0cba 0x6cc05d83130a2a 0x1c841a981ff14fe) (w 0x17bc02780751206 0x32f42ba89471936 0x40958055126a 0x39e41bb8b0480eb)) (q (w 0x164c78c888d07b6 0x375c38687251db2 0x4ec36386e5078e 0x79c1f085750256) (w 0x17ec000895900fa 0x4d405d4081928e 0x6cc6718b7b0062 0x240c0ff857506a6)))) (q (q (q (w 0x24d40958cbd0102 0x94363807500aa 0xbc0098b75128e 0xc60008007123e) (w 0x15635e81cb00c5 0x18e0e6855d157d 0x244c14583090a05 0x1ff42a781810306)) (q (w 0x3c2f7804f1076 0x1d60008c9b118a 0xd1c489845100bd 0xc24715837502fe) (w 0x1a6c2a8862507f2 0x13f432e85c90d26 0x1c84027813b00ea 0x24d400788131366))) (q (q (w 0x240c64d88c500c6 0xc445e85ef00aa 0x247c03e8b75128e 0x94009802f000e) (w 0x1d744bb875f12fa 0x15b45f5400f8002 0x3c427888d0a2a 0x18c49a87210276)) (q (w 0x1544818c9b118a 0x251c01888bd0bde 0x1c48f807d16ea 0x40128013005e) (w 0x15448189b31fda 0x17bc031893500fa 0xbc4a38031117a 0x4c5ba8007123e))))) (q (q (q (q (w 0x251c2fd8001004a 0x13e0e68096801f 0x16a02ac1c90115 0x18e54b879b0b2e) (w 0xb8c3258db91c99 0x348c7838063051a 0x1d74273897712e6 0x1c3409d815517ce)) (q (w 0x1d652c842100fa 0x18b4273849f052d 0x322c7838d908103 0x22e54b897712e6) (w 0x1f84369867b1285 0x20404588610f06 0x41c0c68191031e 0x1f4386813b0202))) (q (q (w 0x378c27380628103 0x25cc69187e71e0e 0x1d743b182e312ee 0x4ec0408c731796) (w 0xcf2040c07d0e1a 0x20410985e519ee 0x1b1c52c842100ea 0x24d465e894712a2)) (q (w 0x3c4ac8025009e 0x247c5ba8031117a 0x4009802f000e 0x1d42ef833c80eb) (w 0x2ba448184dd0ada 0x2134536888d0276 0x32f43b1872f0fce 0x2564012804f126a)))) (q (q (q (w 0x2dd401888bd001e 0x4c0178007123e 0xb4c01640758002 0x84c11b8e4d005b) (w 0x3d6c00b80cd067a 0x2f9c26e856d00ea 0x32f457489b31206 0xc445e804f126a)) (q (w 0x944268a6d111a 0x1cbc3f3800f12b2 0xbc03e81550ec6 0x247c0098b750276) (w 0x19f2040c001000e 0x136c32886ef11d2 0x2a5c5038fe1087e 0x21343ae89970d7a))) (q (q (w 0x22e03e81550ec6 0xa403182e31795 0x116439b853b020e 0x5c066808b09ce) (w 0x2042108f5b1cf2 0x21347838a6d111a 0x25dc4b9872f0fce 0x17440aa875d0ec6)) (q (w 0x1c3409d8951152e 0x24d403e8cbd1ade 0x3c4ac8025009e 0x247c5ba8031117a) (w 0x4009802f000e 0x322c1a181528053 0x1eec3b3897310a2 0x1f8c3f087e9149a)))))) (q (q (q (q (q (w 0x1f4386813b0fd6 0x1b4c4ce867c8103 0x1cb43ea82470c5a 0x4040838191031e) (w 0x3c1c5cc8bcc8117 0x1d8c4b98997109a 0x19440458c730eba 0x39e400b80cd09b6)) (q (w 0x108421f84431eb6 0x4ec54b8de3177a 0x35bc03e870d00d2 0x151a045c1c9111a) (w 0x6440058f07100a 0x2e08081070312 0x84c11b802d04c5 0xa8c074402d8002))) (q (q (w 0xb42f48ce30c96 0x1cbc7ad8017019a 0x2c639876300ea 0x20404584dd09ce) (w 0x32f401481c9111a 0x254454b86c70ba2 0x13c4d989350e1a 0x3c4ac8ae900fa)) (q (w 0xc445e802f004a 0x1c5ba891f0276 0x18a005c0010026 0x3c1c511831f084a) (w 0x120c24384688053 0x19f43758856805b 0x34a46d48631084a 0x378c7f080290796)))) (q (q (q (w 0x1f43868069152e 0x16a014c13b1e0e 0x70c1df88c5051a 0x139c05f879b00a6) (w 0xb46b7802909ba 0x3c1c536888d018a 0x265c39787e7109a 0x1d743b1897712e6)) (q (w 0x46c0968c731226 0x24d44d9800b01fe 0x254454b870d009e 0x2564574890300fa) (w 0x22f40178025001e 0x2dd448f813b0062 0x35240008013000e 0x2822005c2c7000f))) (q (q (w 0x10dc1de8cf70d1e 0xcec2f385e50256 0x183c30383370d76 0x1abc01286c70462) (w 0x18f2007c001000e 0x400380250d8e 0x10041cd85788027 0x430786bb066e)) (q (w 0xb61f0800e8053 0xd540fa8e431031 0x1abc09588a1110e 0x42c78ff1078e) (w 0x22e45c49024805f 0x331c43d87d1005e 0x176a017c6af0d8e 0xfc45040318002))))) (q (q (q (q (w 0x1abc017868d0e36 0xf4498404f8002 0xec0278fe30d5e 0x2c0128007005a) (w 0xb7c3fd403d878e 0x2bac40c837d0982 0x2e2403e81cb17c2 0x4ec01e89191172)) (q (w 0x1abc00586c7009e 0xf1c01286bd005a 0xf6003803b0cea 0x18144ef8f1f09ed) (w 0x13e00080070862 0x59c0b6815b0285 0x49469d835503da 0x1abc01288a1005e))) (q (q (w 0x4016800b000e 0x4ac7d4808c80b7 0x3b642c388b9110e 0x13c48c8dd715d2) (w 0x1c35789451262 0xf1c0128fe30276 0x2c01e805b0002 0x363c003402d805a)) (q (w 0x18cc003402d805a 0x221a02dc02d007b 0x363c2c781b113b2 0x360447d834f0e3a) (w 0x1c35786750076 0x2c02d813b005a 0xa4007403b8002 0x28dc118805d180a)))) (q (q (q (w 0x400386070c1e 0x4ac1a98a46801f 0x5242c78ae11efa 0x435784ef0276) (w 0x23ec00989191b1e 0x16c01d800f128a 0xb400580070d5e 0x24c41a78f948027)) (q (w 0x400386af11f6 0x39343258b328053 0x2df407181c900aa 0x27640f988b9110e) (w 0x246403e80310c9a 0x24c41a7804f0e3e 0x4ec007894511f6 0x1b1c0098029007a))) (q (q (w 0x2c00386af004a 0x1992003c001005a 0xcda005cc050122 0x21413c82490746) (w 0x92c1d1400f8002 0x2c048812104f2 0x408a800f180a 0x74c00e8f808017)) (q (w 0x4e3e88823001f 0xea200ec1d31171 0x2aec60240258002 0x44f281f518b6) (w 0x20c0478c048053 0xee0008234805b 0xcea01ec001066d 0x41a7404f8002)))))))) (q (q (q (q (q (q (q (w 0x16e00083a680ab 0xcfa02ec0010679 0x409540758002 0x22e000811a8103) (w 0x4b2046c0010665 0x419a408f8002 0x24e000829c8123 0x1d1204bc001076d)) (q (w 0x44f8409b8002 0x28600088cc813f 0x249a051c00111a9 0x41d140a58002) (w 0x2ce00088ce814f 0x275a05ac0010959 0x44cd40b78002 0x2fe00088fc8177))) (q (q (w 0x28e2060c00110fd 0x426140c38002 0x3260008aac818f 0x141206ac00113fd) (w 0x459c40d78002 0x376000892481b3 0x2db206fc00107a1 0x45d740e18002)) (q (w 0x39e0008c0a81cb 0x27da074c0011f99 0x400c40eb8002 0x3b600084028033) (w 0x31d2078c00118c9 0x40ad40f38002 0x3de00088ac81eb 0x317207cc00115e5)))) (q (q (q (w 0x409241018002 0x41600083548207 0x2792084c00113b1 0x41a9410b8002) (w 0x43e0008224821b 0xe82089c001135d 0x40a641158002 0x46e000860e822f)) (q (w 0x235a08ec0010289 0x41a5411f8002 0x48e000822e8243 0xfa092c0010451) (w 0x4314403f8002 0x4ae00083048253 0x162000c001024d 0x1660858165091a))) (q (q (w 0x3012085c05500cd 0x314c61d81431882 0x4b6109805c824f 0x21a033c12100cd) (w 0xa4446412f821a 0xb8c16c87968053 0x1c7c02a86ba8267 0x10fc328805e826b)) (q (w 0x265c5738349170e 0x244252405f92ee 0x3942928c05012a 0x2f409180408123) (w 0x4ac0f081e90286 0x12143d7812702d2 0x2d2020c103013a 0x25e00380970b02))))) (q (q (q (q (w 0x22e045808f1809 0x2f60478123009d 0x3e3e4881d001d 0x16dc1f680db02a9) (w 0x2b044c787c70eba 0x1ba06dc1d9078e 0x35a095c5b7136e 0x231420440d7838e)) (q (w 0x188a09bc10d03ca 0x24c06386e10e2e 0x49413940c7800e 0x4a209ec1210602) (w 0x4a6049830f0e2e 0x301409fc12300e9 0x4da00cc0eb0032 0xc0c0928723061e))) (q (q (w 0x3014047813e826f 0x1cc0868136811f 0x20409740738242 0x23e075808e825f) (w 0x2314092c1250079 0x4a604981210252 0x4de1cb83830f31 0x30140568fe50019)) (q (w 0x24ea09fc1e3171a 0x47c4534143800e 0x11ec7c58016828b 0x121404e87af17de) (w 0x4e40144147800e 0x3ea40a3891f016e 0x1862014c0070206 0x208c01488bd0aba)))) (q (q (q (w 0x37a014ccc710f2 0x114a06fc517014e 0xb942f689e3096e 0xfac159824b0cbe) (w 0xddc053812b137a 0x223400c891f09e2 0x37c15a8085013a 0x251c0e983c70bf2)) (q (w 0x14b407c88bd1206 0x1c5fa81450b1e 0x664ac9013114e 0x2fd42c780291205) (w 0x256437286c70e4e 0x660a28019114e 0x35f478384bb0f45 0x263c3a185b705e6))) (q (q (w 0x14f406d82910572 0x30346e583c703b2 0x2a5c2c789511206 0x665fa80190276) (w 0x1b84044868f04f5 0x121405380dd011e 0x9ec07280948053 0xa6242802905f2)) (q (w 0x25608d86091d21 0x36404386d70135 0x2544a240a78c1a 0x25600c86af2026) (w 0x327c46e84f90351 0x30c0528bf105f2 0x1c05e8081017e 0x15740748890814b)))))) (q (q (q (q (q (w 0x36664b88908187 0x25f406c804101c1 0x2fd42c78cb910e6 0x1b1c05280c3017a) (w 0x10600386090236 0x2fc407480d717ed 0x324043812306ee 0x2fd402088970206)) (q (w 0xfa020c0070236 0x10445280230e52 0x25436380190dca 0x10681088fa8047) (w 0x643578bf50046 0x48c0704019812a 0x8f2011c0070192 0x45c128805d050a))) (q (q (w 0x38f422484f91c3a 0x1c29280bb150e 0x25622b89470bea 0x296130842101cd) (w 0x369a04bc1e1012d 0xfa4659855b0972 0x2941f283771506 0x163c351869f0d86)) (q (w 0x3c41781d3078e 0x21ec0098878801f 0x22f4036800f137e 0xf1c04a891f012e) (w 0x256449d89510b1e 0x229c0038bf5013e 0x6454b90131206 0xe480187f0801f)))) (q (q (q (w 0x2722009c1d91afa 0x163c16f838b1a0e 0xf0c3c9403983b2 0x1b145f1406d8792) (w 0x208c4848012812b 0x1f3c25c89970ec2 0x1e4c7c387c70f96 0x7642c7898b012a)) (q (w 0xd8401c806d0072 0x4e4a889110b1e 0x257c009807f1179 0x64007890317ea) (w 0x4c407e8058801f 0xf1c446881903ea 0x22f4453809f1fe2 0x4e35e858f1a86))) (q (q (w 0x3c00c890317ea 0x240c8108bf48073 0x2512007c00f0072 0x228435781051fa2) (w 0x40c03c40398d5e 0x2284357810500d6 0x1abc5fa90130072 0x1c3c4fd4039801e)) (q (w 0xee44a4853d0aa2 0x1abc4a286af0276 0x35a40078bf50072 0x4140434039801e) (w 0xa9405d823c80b3 0x40c064805900d7 0x16635788a1000e 0x3c00c802f17e9))))) (q (q (q (q (w 0xe45fa90210072 0x3e00786af11f6 0x223200cc12912bd 0x34ac4af809311ea) (w 0x251c2fb8d230eba 0x474453858f0276 0x3c22b880d0032 0x4a44ac401997ea)) (q (w 0xefc69a402f92be 0x2bb4446875d17d6 0x22f448f81cd0362 0x257c04987172016) (w 0x474453813b0b1e 0x3c00c802f12b2 0x474453401997ea 0xdac1cb8c7e805f))) (q (q (w 0x26145098c1113ea 0x7342ae8c2718be 0x22f201cc6bd0b1e 0x254449d8039025e) (w 0x2fd454b802f0276 0x1c00781210032 0x1e6017800e80db 0x31e45fb829b1305)) (q (w 0x2a5c35e858f130a 0xbf40328946812b 0x196040810d03ca 0x3cc57b80ad0479) (w 0xc4c01380cd17a6 0x12dc04a81d7111a 0x2fbc0328551193e 0x2c142c788190d8e)))) (q (q (q (w 0x22f4040810d03ca 0x4ec4a8893b0072 0x2362013c007152e 0xcc029852b034a) (w 0x2f4c02b8501027e 0xc4c0158197019a 0x247c05b81b1111a 0x4340408b05004e)) (q (w 0xefc01c88bd03ca 0x20644a8893b12b2 0x163c54b80790276 0x1b400c8bf5001e) (w 0xf843194019800e 0x1c4c0028886804f 0x1abc2c789490362 0x9c09d865900aa))) (q (q (w 0x16007801917ea 0x22e2015c007126d 0x4bc01589410072 0x9c09d80550d5e) (w 0x3c00c8005152e 0x48c73b400597ea 0x5a44a385fd0016 0x229c081891f013a)) (q (w 0x1c1a005d013028a 0x375434285d30846 0x21344df89090d3e 0x206c410882f132e) (w 0x16dc0958655103a 0x2c27781c10b22 0x3e44a888bd03a6 0x1b948098143028a))))))) (q (q (q (q (q (q (w 0x2a5c00286750b1e 0x2e5fa8903078e 0x4ec60686791b95 0x145fa858f03b2) (w 0x74c5b9400f878e 0x50c00580d5117a 0x163c481800f2026 0x1433a872b17ea)) (q (w 0x7d480b400b8dca 0x2a7c047888d010a 0x28c445e882306ee 0x32e41e38d4310f2) (w 0x50c0a286271206 0x6635e858f114e 0x64013d0211205 0x66005800517ea))) (q (q (w 0x2fd401380131205 0x29a005c0190016 0x2dca009c1030236 0x3ae200cc8fb003a) (w 0x4c011401d800e 0x2c80986af1142 0x4c00788fa8027 0x72007c00b0d5e)) (q (w 0x163c809807f0032 0x2c357800517ea 0xfc44d400f801e 0x4e08d86bb0c1a) (w 0x115c00cc03f1141 0x1ac04340238d5e 0x414081803f0226 0x1abc01180131142)))) (q (q (q (w 0x1abc5fa8041000e 0x3c36387290016 0x2e37280050cea 0x1e742418551018d) (w 0x9ec09e86511a42 0x1b942fe80890c3a 0x2712007c24d0242 0x105c29b8003084e)) (q (w 0x207c4178973149a 0x13bc2db881d1036 0x4ec4a3800f123e 0x24c04786750b1e) (w 0x3e445e81cd12a2 0x229c0a1895f0242 0x2c08e800517ea 0x24c38980b28007))) (q (q (w 0x48433a8949001f 0x1400180070d5e 0x4cc10e40038016 0x1f7c3528dd50fba) (w 0x2cfc1e682450856 0x36cc6da853700de 0x25cc4cb874901de 0x4e54b813b0b1e)) (q (w 0x206c568801f07ad 0x262c61380130eba 0x73454b813b0b1e 0x2bd458280468027) (w 0x22f40408581004a 0x254404984570026 0x4ec600888d03de 0x15446ca40138b1e))))) (q (q (q (q (w 0x31cc6e888bd01fe 0x2b843ae881b039a 0x247c23384ef1c9e 0x251c44681ef0026) (w 0x4ec600895f0126 0xc00286750b1e 0x2c08e88a70286 0x404a001c00717ea)) (q (w 0x1c02a8675001e 0xe002800b0006 0x24ec01c80731179 0x4ec36386e512a2) (w 0x2a5c5fa8003005e 0x8f2007c0070016 0x234408a8179006e 0x22f40868081081e))) (q (q (w 0x223401c8b1f01e2 0x30041df814312a2 0x4ec54b800f1fc6 0x1b9439183e10b1e) (w 0xc01786750d8e 0x1c5fa80050016 0x30cc09788b8801f 0x1af42c7801d0c4e)) (q (w 0xf8402a86330d5e 0x145fa8003001e 0x24d469d80038016 0x157c74b40038006) (w 0x2e0a08166800b 0x40c001811f03da 0x4e040804a801f 0x7e08d86090d75)))) (q (q (q (w 0x76003801d1275 0x2e0a011c0670005 0x8f401e40258116 0x5f40d740278182) (w 0x1974050828b002e 0x406405786970cbe 0x14542fc861f19fe 0xae00381fd0622)) (q (w 0x7a019c0310005 0x40c005401f8e36 0x3c453400b83da 0x444010891e801f) (w 0x145ee4021800e 0xe3c1be8aef1526 0x25445fa88bd07a6 0x7435e83c71222))) (q (q (w 0x2bd4203802a800b 0xa4c7698377111a 0x25442d588610eba 0x79c0c3895f1222) (w 0x4c48f80810aea 0x3c045c3402b8006 0x25dc4cb8ae70692 0xac66d88bc806f)) (q (w 0x16542c980370f8e 0x4ec4a385f91bae 0x844af802b878e 0x240c0018bf50a5a) (w 0xa201bc00f0242 0x1c5406e80250492 0xa4088891e8053 0x14b400190130ae6)))))) (q (q (q (q (q (w 0x1b1c0154029800e 0x2fd400780370052 0x21c04088bc8053 0x240a015c377071e) (w 0x2fc2011c0290046 0x5b4093816701ea 0xa6003810303da 0x402e82a70479)) (q (w 0x600380810366 0x3eb201bc5cf0005 0x10c169888d0132 0x22f42a8838f200a) (w 0x4c2928d6f002e 0x1af408e890301ee 0xc0f681010206 0x25f456e8a7c8073))) (q (q (w 0xe3c081896d10e6 0x30b201fc11d1206 0xba45f8888d019a 0x154441d900505a6) (w 0x6c01f85870b8a 0x7b401c8033117a 0x404c00181030202 0x240c1e38023006e)) (q (w 0x6e00388a7023a 0xf4c00282d508d5 0x10f42944005878e 0x32c60d800d0162) (w 0x223428a80bf0512 0x4c2ba80811db2 0x257c002800703ce 0xf841e383670042)))) (q (q (q (w 0x524011852d0006 0x165fa801b0276 0x4346b985750169 0x1c2006c00703fe) (w 0x18d46ff831f0ca2 0x63c0c886d10c4a 0x31cc0aa888d020e 0x34d4430875d109e)) (q (w 0x257c35e813b12a2 0x22f45fa801d04ce 0x11448f807d001a 0x1448181f30e42) (w 0x86011801b0006 0x1cec35386350441 0x120452d834500c6 0x91441780ab12ee))) (q (q (w 0x213c4bc875f0eba 0xde03e813b0392 0x20ec5e9865d0c35 0x223428a8313041e) (w 0x161c2ca8593006e 0x254400e85ab0042 0x247c133895f1222 0x1144a3800d117a)) (q (w 0x1448181f30e42 0x2fd400d80230006 0x2a46944021800e 0x1a9428e84410156) (w 0x213c4c6896f0ebe 0x745fa813b0392 0x186c60d403780fa 0xc4c5f580a30cbe))))) (q (q (q (q (w 0x1c0f987210a2a 0x1cbc6f389f28073 0x16542c9897d0156 0x213c01b875f0ec6) (w 0xf341e58039111a 0x1f44a38021077e 0x114006891f117a 0x4ec48889510046)) (q (w 0x1af43908bf50036 0x7cc00e826712be 0x1600180051206 0x12006c003003e) (w 0x1abc00c800d00b2 0x6600180050e36 0x6e2b9808d0dbd 0xf1c76c8015110d))) (q (q (w 0xc38d86af0276 0x64006800517ea 0xc08588fa801b 0x1600680050d5e) (w 0x2562006c02f1205 0x160028fdd000a 0x294200ac5730135 0xc400282eb1712)) (q (w 0x143298d888033 0x7fc000401f97ea 0x8608d81448003 0x11ec2658d210121) (w 0x1b942fe844f0c3a 0x22400480050cea 0x44448f8025128e 0x15cc5fa852d0236)))) (q (q (q (w 0x1872011c0070006 0x17f4126844f00f6 0x22400286750dca 0x247c0128947005f) (w 0xc01182ad0222 0x8e0038bf50a5a 0xc357800b1141 0x10f2005c00f0042)) (q (w 0x172428585290542 0x375c4468587053e 0x4c0f3891f1d3e 0x19d400185750102) (w 0x2fd409d83c7000a 0xe3c549400f800e 0xf1c00788bd07a6 0xf8433a86e50e4a))) (q (q (w 0x8c80986270d7a 0x2c0a4801d000a 0x2e240e58c06801f 0x2fd41e3813b1172) (w 0xcc00290130c4e 0x8c005800f0d5e 0x54453400b803a 0x414450400f8006)) (q (w 0xc445e40138d5e 0x3c8098a51071e 0x2c1758003003a 0xa4450400f800a) (w 0xc00786af0026 0x2e0c388801a801f 0x126a009c00306ce 0x2f24353831d042e))))))))) (q (q (q (q (q (q (w 0x297c65d801f0b26 0x25dc4cb8ac1105e 0x1f1c3e487cb0486 0xf1c09d8a7113b6) (w 0xab407c895107a6 0xf8454b8bf50026 0x2c175801d0006 0x560078149000a)) (q (w 0xc35780192025 0x660058015003a 0x641b3802b14a1 0x3c0a480152026) (w 0x1400e800b05d6 0x46c156400b87c2 0x3e001901300c2 0x2cd200ac1210249))) (q (q (w 0x187421f891f1dca 0x223412680050bda 0x2ed46af86ec8033 0x211c417810f132e) (w 0x287433f83cd1092 0x84c13480190ca2 0x724043803d01fe 0x1024169830d111a)) (q (w 0x254435e8015118a 0x189c0908bf50276 0x6600380051276 0x6200dc02f123d) (w 0xe0c1cb808f1366 0x3c54b85ab06ee 0x4bc45e8947001a 0xc00589030242)))) (q (q (q (w 0x102400a88c48033 0x22c29240158242 0x33c069883b003b 0xc5c3865105a2) (w 0x13742e2401f8496 0x1bb433e883b0b0e 0x33c16886510cd2 0x24ec31386bd0006)) (q (w 0x3d8a010c007000a 0x16fc41d84490cd2 0xc442801d1ade 0x41c08c401d8116) (w 0x1bac16884170196 0x24ec4a880050ca2 0x8e0038bf5123e 0x3b40658edb080d))) (q (q (w 0x161c26e84f3111a 0x247c01186ed0cfa 0x23b400f8021003a 0x28c02d824b07aa) (w 0x24ec31386bd002a 0x48409788bd000a 0x23a00ac0070006 0x223405184f30036)) (q (w 0xb4c18682f50d0a 0x24ec3138121002a 0x21344d98007000a 0x1d9c4b989971062) (w 0x21b4430886710d2 0x16ac4a38019174a 0x24ec00780050006 0x240c5fa800d0276))))) (q (q (q (q (w 0x19da00ac0070016 0x213c51a875f0aa2 0x32640718887002e 0x22e448c81f30212) (w 0x23ec01980350e3e 0x14319813b126e 0x1abc005800f17ea 0x1c00180150236)) (q (w 0xab40818012801f 0x404c0308b8304ce 0x4e007800b0006 0x608685750001) (w 0x1444062808312c9 0x33407d802c802b 0x35bc00b8fad1e8e 0x177400a808b110a))) (q (q (w 0x13200cc0030a22 0x1a145b188530336 0x19445a8401b800a 0x3442a884db14ae) (w 0x10b46b780170b8a 0x1774002893b0842 0x2e200bc0070006 0x35bc2dd82870c92)) (q (w 0x14c0dd81c3030a 0x177400b847500a2 0xc02286c70cea 0x44002888d05da) (w 0x2122004c0070012 0x189c342801b1ace 0x113c004401b800a 0x1e340968e108013)))) (q (q (q (w 0x17142a888eb10da 0x2404588851ade 0x1dc176801b09ba 0xff400c888d0392) (w 0x1402283f7080a 0x24ec0018001117a 0x64c0aa401d800e 0x21843ae8ba511d6)) (q (w 0x139c4cf401f800a 0x320c5d240218abe 0x12043cd81370266 0x3c1c1e586eb0042) (w 0x7c4b9805f1a46 0x119c034807d0e1a 0x4ec35e8675123e 0x25444a380050c4e))) (q (q (w 0x2a5c49d800f17ea 0x1c005800d0026 0x3ac01d8c04803f 0x22c1f988c500ea) (w 0x223400ac0150032 0x11400282d305da 0x27546b740198006 0x11d40288053037a)) (q (w 0x113c0048373002e 0x2600185dd0022 0x1e347088213009d 0x17142a888eb10da) (w 0x2404588851ade 0x72403b801b09ba 0x24ec45e8005111a 0x112004c0070006)))))) (q (q (w 0x9a008c003002a 0x2400883070802 0x7c022801d0032 0x16ac00088bd1366) (w 0xc00789471206 0x1c005800d0026 0x1abc00588fa8003 0x12430840098002)) (q (w 0x3c0028675026a 0x4004871f0d5e 0x3524000c0070006 0x1ab40008e468007) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h51 h52 h58 h59 h64 h79 h106 h108 h122 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,Z820,Z1647,Z2685⟩,⟨⟨Z173,Z3903,Z173,Z173⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),(R Z2883 u64 64)⟩,⟨⟨Z460,Z4075,Z460,Z460⟩,Z1219,Z2047,Z3294⟩,⟨(R u79 Z657 79),Z1507,(R u106 Z2374 106),Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,Z1712,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z190,(R Z3933 u51 51),Z190,Z190⟩,(R u85 Z1105 85),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨Z499,Z4112,Z499,Z499⟩,Z1288,(R u106 Z2161 106),Z3310⟩,⟨Z704,Z1532,(R u79 Z2417 79),Z3546⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,Z936,Z1770,Z2793⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3960,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1154,(R u37 Z1972 37),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z539 79),(R Z4148 u51 51),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u27 Z1358 27),(R u37 Z2278 37),Z3331⟩,⟨(R u79 Z774 79),(R u27 Z1554 27),Z2477,Z3602⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,(R (R Z1014 u28 28) u52 52),(R (R Z1842 u44 44) u52 52),Z2840⟩,⟨⟨Z382,Z4026,Z382,Z382⟩,Z1194,Z2017,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z605,(R Z4166 u60 60),Z605,Z605⟩,(R Z1442 u91 91),(R Z2351 u42 42),Z3434⟩,⟨(R u79 Z804 79),Z1606,Z2586,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),Z1653,Z2689⟩,⟨⟨Z177,Z3912,Z177,Z177⟩,(R u85 Z1066 85),(R u101 Z1894 101),Z2888⟩,⟨⟨Z471,Z4080,Z471,Z471⟩,Z1223,Z2051,Z3298⟩,⟨Z672,Z1513,Z2383,Z3512⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R u1 Z45 1),(R u1 Z45 1)⟩,Z920,(R Z1734 u42 42),Z2765⟩,⟨⟨Z261,Z3938,Z261,Z261⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨(R u106 Z503 106),Z4129,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R Z1311 u28 28) u58 58),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3314⟩,⟨Z715,Z1538,Z2429,Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,Z1797,Z2801⟩,⟨⟨Z333,Z3994,Z333,Z333⟩,(R u85 Z1166 85),(R u101 Z1986 101),Z3178⟩,⟨⟨Z565,(R Z4152 u51 51),Z565,Z565⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2304 101),Z3341⟩,⟨Z788,Z1562,Z2485,Z3615⟩⟩,⟨⟨⟨Z149,Z3877,Z149,Z149⟩,Z1028,Z1851,Z2851⟩,⟨⟨Z403,Z4033,Z403,Z403⟩,Z1199,Z2024,Z3226⟩,⟨(R Z615 u108 108),Z1447,Z2359,Z3443⟩,⟨(R u79 Z808 79),(R (R Z1629 u28 28) u64 64),(R (R Z2592 u113 113) u122 122),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z868 65) 85),Z1657,Z2693⟩,⟨⟨Z181,Z3918,Z181,Z181⟩,(R u21 Z1078 21),Z1905,Z2905⟩,⟨⟨(R Z484 u42 42),(R Z4097 u60 60),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1227,Z2055,Z3302⟩,⟨Z684,Z1517,Z2390,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,(R u106 Z1752 106),Z2769⟩,⟨⟨Z288,Z3946,Z288,Z288⟩,Z1128,(R u101 Z1940 101),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z512,(R Z4134 u51 51),Z512,Z512⟩,Z1325,Z2185,Z3319⟩,⟨Z721,Z1542,(R Z2457 u44 44),Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z983 u91 91),Z1810,Z2806⟩,⟨⟨(R u79 Z344 79),Z4010,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1180,(R u101 Z1996 101),(R Z3183 u58 58)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4156 u60 60),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1434,Z2329,Z3397⟩,⟨Z792,(R u79 Z1582 79),Z2541,Z3619⟩⟩,⟨⟨⟨Z155,Z3881,Z155,Z155⟩,Z1033,Z1863,Z2856⟩,⟨⟨(R u1 Z408 1),Z4066,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1203,Z2029,(R (R Z3234 u59 59) u64 64)⟩,⟨Z625,(R u85 Z1475 85),(R u106 Z2366 106),Z3470⟩,⟨(R u79 Z812 79),Z1633,Z2676,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z185,Z3927,Z185,Z185⟩,(R u21 Z1083 21),(R u37 Z1910 37),Z2909⟩,⟨⟨(R u106 Z492 106),(R Z4107 u51 51),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u57 Z1242 57),Z2060,Z3306⟩,⟨Z690,Z1524,Z2409,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,Z929,(R u106 Z1756 106),Z2777⟩,⟨⟨(R Z294 u69 69),(R Z3954 u51 51),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R u123 Z3085 123)⟩,⟨⟨Z521,Z4144,Z521,Z521⟩,(R (R Z1337 u89 89) u122 122),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨(R u79 Z768 79),Z1546,(R (R Z2461 u44 44) u64 64),Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1001,Z1819,(R Z2832 u51 51)⟩,⟨⟨Z358,Z4019,Z358,Z358⟩,Z1189,(R u101 Z2000 101),Z3204⟩,⟨⟨Z594,(R Z4162 u60 60),Z594,Z594⟩,Z1438,Z2343,Z3412⟩,⟨Z796,(R u79 Z1589 79),(R (R Z2567 u52 52) u58 58),Z3644⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,Z1039,(R Z1868 u108 108),Z2869⟩,⟨⟨(R u65 Z437 65),Z4071,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,Z2043,(R Z3261 u125 125)⟩,⟨(R u79 Z647 79),Z1501,Z2370,Z3491⟩,⟨Z816,Z1643,Z2680,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,Z821,Z1648,Z2686⟩,⟨⟨Z174,Z3906,Z174,Z174⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z462,(R Z4076 u60 60),Z462,Z462⟩,Z1220,Z2048,Z3295⟩,⟨(R u79 Z660 79),Z1510,Z2375,Z3508⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,Z1724,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z191,Z3934,Z191,Z191⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨(R u106 Z500 106),Z4113,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1293,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3311⟩,⟨Z705,Z1533,(R u79 Z2418 79),Z3551⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,(R u27 Z941 27),Z1774,Z2794⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3984,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1156 85),(R u37 Z1974 37),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z543 79),(R Z4149 u51 51),(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2281 37),Z3333⟩,⟨(R u79 Z775 79),Z1557,(R Z2482 u108 108),Z3610⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,(R (R Z1015 u28 28) u52 52),(R (R Z1843 u44 44) u52 52),Z2841⟩,⟨⟨Z386,(R Z4027 u51 51),Z386,Z386⟩,Z1195,Z2019,(R Z3210 u122 122)⟩,⟨⟨Z612,Z4167,Z612,Z612⟩,(R Z1443 u91 91),(R Z2354 u42 42),Z3436⟩,⟨(R u79 Z805 79),Z1609,(R (R Z2588 u113 113) u122 122),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),Z1654,Z2690⟩,⟨⟨Z178,Z3914,Z178,Z178⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1895 101),Z2898⟩,⟨⟨Z473,(R Z4089 u51 51),Z473,Z473⟩,Z1224,Z2052,Z3299⟩,⟨Z674,Z1514,Z2385,Z3514⟩⟩,⟨⟨⟨Z61,Z3773,Z61,Z61⟩,Z921,(R Z1737 u42 42),Z2766⟩,⟨⟨Z262,Z3939,Z262,Z262⟩,(R u85 Z1110 85),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u106 Z504 106),(R Z4130 u60 60),(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R Z1312 u28 28) u58 58),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3315⟩,⟨Z718,Z1539,Z2435,Z3568⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3828,(R u1 Z99 1),(R u1 Z99 1)⟩,Z969,Z1798,Z2802⟩,⟨⟨(R u79 Z334 79),(R Z4003 u51 51),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z566,(R Z4153 u51 51),Z566,Z566⟩,Z1431,(R u101 Z2311 101),Z3384⟩,⟨Z789,(R u27 Z1566 27),(R Z2486 u108 108),Z3616⟩⟩,⟨⟨⟨Z150,Z3878,Z150,Z150⟩,Z1029,Z1854,Z2853⟩,⟨⟨Z404,(R Z4043 u51 51),Z404,Z404⟩,Z1200,Z2025,Z3231⟩,⟨(R Z616 u108 108),(R u21 Z1449 21),(R u106 Z2361 106),Z3447⟩,⟨(R u79 Z809 79),(R Z1630 u64 64),(R Z2593 u122 122),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R u65 Z27 65),(R u65 Z27 65)⟩,Z883,Z1658,Z2696⟩,⟨⟨Z182,Z3921,Z182,Z182⟩,(R u21 Z1079 21),(R u37 Z1906 37),Z2906⟩,⟨⟨Z486,(R Z4098 u60 60),Z486,Z486⟩,Z1228,Z2056,Z3303⟩,⟨Z687,Z1518,Z2394,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,Z925,(R u106 Z1753 106),Z2770⟩,⟨⟨Z290,Z3949,Z290,Z290⟩,Z1129,(R u101 Z1941 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u27 Z515 27),Z4135,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1326,Z2188,Z3321⟩,⟨Z723,Z1543,(R (R Z2458 u44 44) u64 64),Z3574⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z988 u91 91),Z1813,Z2814⟩,⟨⟨(R u79 Z346 79),(R Z4011 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1182,(R u101 Z1997 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4157 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1435,Z2332,Z3399⟩,⟨Z793,Z1583,(R (R Z2562 u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨Z156,Z3882,Z156,Z156⟩,Z1036,(R Z1865 u108 108),Z2858⟩,⟨⟨(R u1 Z417 1),Z4067,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1205,Z2030,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z640 u5 5) u15 15),(R u85 Z1487 85),(R u106 Z2367 106),Z3472⟩,⟨(R u79 Z813 79),Z1636,Z2677,Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,Z898,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z186,Z3928,Z186,Z186⟩,(R u21 Z1085 21),(R u37 Z1911 37),Z2910⟩,⟨⟨(R u106 Z495 106),Z4108,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u57 Z1245 57),Z2061,Z3307⟩,⟨Z691,Z1527,Z2411,Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,Z930,(R u106 Z1758 106),Z2790⟩,⟨⟨(R Z296 u69 69),Z3957,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u27 Z522 27),(R Z4145 u60 60),(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R Z1338 u89 89) u122 122),(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨(R u79 Z771 79),Z1547,Z2464,Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1010 u28 28),Z1825,Z2837⟩,⟨⟨Z372,Z4022,Z372,Z372⟩,Z1190,Z2009,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z596,Z4163,Z596,Z596⟩,Z1439,Z2344,Z3417⟩,⟨Z797,(R u79 Z1595 79),Z2579,Z3645⟩⟩,⟨⟨⟨Z160,Z3886,Z160,Z160⟩,Z1040,(R Z1869 u108 108),Z2875⟩,⟨⟨(R u65 Z443 65),(R Z4072 u51 51),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,Z2044,Z3291⟩,⟨(R u79 Z648 79),Z1503,Z2371,Z3495⟩,⟨Z817,Z1644,Z2682,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,Z822,Z1650,Z2687⟩,⟨⟨Z175,Z3910,Z175,Z175⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z465,Z4077,Z465,Z465⟩,Z1221,Z2049,Z3296⟩,⟨(R Z669 u69 69),Z1511,Z2379,Z3509⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,Z1725,Z2753⟩,⟨⟨Z247,Z3936,Z247,Z247⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨(R u106 Z501 106),Z4125,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1305,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3312⟩,⟨Z706,Z1536,(R u79 Z2424 79),Z3563⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u27 Z944 27),(R Z1788 u51 51),Z2796⟩,⟨⟨(R u79 Z331 79),Z3988,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1157 85),Z1983,(R u57 Z3118 57)⟩,⟨⟨(R u79 Z545 79),(R Z4150 u51 51),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u37 Z2291 37),Z3337⟩,⟨(R u79 Z776 79),(R u27 Z1558 27),(R Z2483 u108 108),Z3613⟩⟩,⟨⟨⟨Z146,Z3875,Z146,Z146⟩,Z1018,(R (R Z1844 u44 44) u52 52),Z2842⟩,⟨⟨Z400,(R Z4031 u60 60),Z400,Z400⟩,Z1196,Z2022,Z3211⟩,⟨(R Z613 u108 108),(R Z1444 u91 91),(R u106 Z2356 106),Z3437⟩,⟨(R u79 Z806 79),(R Z1627 u28 28),(R (R Z2589 u113 113) u122 122),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z849 1) 21),Z1655,Z2691⟩,⟨⟨Z179,(R Z3915 u60 60),Z179,Z179⟩,Z1076,(R u101 Z1898 101),Z2899⟩,⟨⟨Z476,(R Z4090 u51 51),Z476,Z476⟩,Z1225,Z2053,Z3300⟩,⟨Z682,Z1515,Z2387,Z3515⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,Z922,(R u106 Z1749 106),Z2767⟩,⟨⟨Z284,Z3943,Z284,Z284⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u106 Z505 106),Z4131,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1313 u58 58),Z2170,Z3317⟩,⟨Z719,Z1540,Z2439,Z3569⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,Z1800,Z2803⟩,⟨⟨(R u79 Z335 79),(R Z4004 u51 51),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1170 85),(R u101 Z1988 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z586 u28 28),Z4154,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1432,(R u101 Z2317 101),Z3385⟩,⟨Z790,(R u27 Z1571 27),(R Z2487 u108 108),Z3617⟩⟩,⟨⟨⟨Z151,Z3879,Z151,Z151⟩,Z1031,Z1857,Z2854⟩,⟨⟨Z405,Z4044,Z405,Z405⟩,Z1201,Z2026,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z617 u108 108),(R u21 Z1452 21),(R u106 Z2362 106),Z3449⟩,⟨(R u79 Z810 79),(R (R Z1631 u28 28) u64 64),(R Z2643 u113 113),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,(R u37 (R u1 Z1666 1) 37),Z2697⟩,⟨⟨Z183,Z3922,Z183,Z183⟩,(R u21 Z1080 21),(R u37 Z1907 37),Z2907⟩,⟨⟨Z488,Z4104,Z488,Z488⟩,Z1232,Z2057,Z3304⟩,⟨Z688,Z1519,Z2399,Z3522⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,Z926,Z1754,Z2771⟩,⟨⟨Z291,Z3951,Z291,Z291⟩,(R u21 Z1130 21),Z1957,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z516,(R Z4138 u60 60),Z516,Z516⟩,Z1328,(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨(R u79 Z762 79),Z1544,(R Z2459 u64 64),Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,Z1817,Z2815⟩,⟨⟨(R Z349 u69 69),(R Z4012 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1187,(R u101 Z1998 101),Z3199⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4158,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1436,Z2333,Z3401⟩,⟨Z794,(R u79 Z1587 79),(R (R Z2563 u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨Z157,Z3883,Z157,Z157⟩,Z1037,(R Z1866 u108 108),Z2859⟩,⟨⟨Z429,Z4069,Z429,Z429⟩,Z1213,Z2031,(R Z3237 u59 59)⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z1496 u89 89) u125 125),(R u106 Z2368 106),Z3473⟩,⟨Z814,Z1637,Z2678,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,Z899,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z187,Z3931,Z187,Z187⟩,Z1102,(R u37 Z1913 37),Z2911⟩,⟨⟨Z496,Z4110,Z496,Z496⟩,(R u57 (R u27 Z1248 27) 57),(R u57 Z2076 57),Z3308⟩,⟨Z697,Z1529,(R u79 Z2412 79),Z3540⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,Z932,Z1761,Z2791⟩,⟨⟨(R Z297 u69 69),(R Z3958 u60 60),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u57 Z3106 57)⟩,⟨⟨(R u27 Z528 27),Z4146,(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R Z1339 u89 89) u122 122),(R (R Z2218 u105 105) u108 108),Z3328⟩,⟨(R u79 Z772 79),Z1550,Z2469,Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1011 u28 28) u52 52),(R (R Z1839 u44 44) u52 52),Z2838⟩,⟨⟨Z376,Z4024,Z376,Z376⟩,Z1191,Z2011,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z599,Z4164,Z599,Z599⟩,Z1440,Z2345,Z3432⟩,⟨(R Z798 u15 15),(R u79 Z1599 79),Z2580,Z3649⟩⟩,⟨⟨⟨Z161,Z3895,Z161,Z161⟩,Z1041,(R Z1870 u108 108),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4073,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1217,Z2045,Z3292⟩,⟨Z654,Z1504,(R u106 Z2372 106),Z3500⟩,⟨Z818,Z1645,Z2683,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3721,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z823,Z1651,Z2688⟩,⟨⟨Z176,(R Z3911 u51 51),Z176,Z176⟩,(R u85 Z1062 85),(R u101 Z1891 101),Z2887⟩,⟨⟨Z470,Z4078,Z470,Z470⟩,Z1222,Z2050,Z3297⟩,⟨Z671,Z1512,Z2382,Z3510⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,Z906,Z1728,Z2764⟩,⟨⟨Z258,(R Z3937 u60 60),Z258,Z258⟩,(R u85 Z1108 85),(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨⟨Z502,(R Z4126 u51 51),Z502,Z502⟩,(R (R Z1310 u28 28) u58 58),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3313⟩,⟨Z709,Z1537,(R u79 Z2428 79),Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z959 u51 51),Z1796,Z2797⟩,⟨⟨Z332,Z3992,Z332,Z332⟩,(R u85 Z1159 85),(R u101 Z1985 101),Z3158⟩,⟨⟨Z547,(R (R Z4151 u51 51) u60 60),Z547,Z547⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2299,Z3339⟩,⟨Z777,(R u27 Z1560 27),(R Z2484 u108 108),Z3614⟩⟩,⟨⟨⟨Z148,Z3876,Z148,Z148⟩,Z1027,Z1848,Z2849⟩,⟨⟨Z401,Z4032,Z401,Z401⟩,Z1197,Z2023,Z3225⟩,⟨(R Z614 u108 108),(R Z1445 u91 91),Z2358,Z3439⟩,⟨(R u79 Z807 79),(R (R Z1628 u28 28) u64 64),(R (R Z2591 u113 113) u122 122),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z862 65) 85),Z1656,Z2692⟩,⟨⟨Z180,Z3917,Z180,Z180⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),Z2900⟩,⟨⟨(R Z481 u42 42),Z4096,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1226,Z2054,Z3301⟩,⟨Z683,Z1516,Z2388,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,Z923,Z1750,Z2768⟩,⟨⟨Z287,Z3944,Z287,Z287⟩,(R u85 Z1112 85),(R u101 Z1939 101),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z506,Z4132,Z506,Z506⟩,(R (R Z1314 u28 28) u58 58),Z2183,Z3318⟩,⟨Z720,Z1541,(R (R Z2456 u44 44) u64 64),Z3570⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,Z981,Z1801,Z2804⟩,⟨⟨(R u79 Z343 79),Z4008,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z587 u44 44),Z4155,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1433,(R (R Z2325 u105 105) u125 125),Z3395⟩,⟨Z791,(R Z1577 u15 15),(R Z2511 u51 51),Z3618⟩⟩,⟨⟨⟨Z154,Z3880,Z154,Z154⟩,Z1032,Z1860,Z2855⟩,⟨⟨Z406,(R Z4047 u60 60),Z406,Z406⟩,Z1202,Z2028,(R (R Z3233 u59 59) u64 64)⟩,⟨Z618,Z1470,Z2365,Z3456⟩,⟨(R u79 Z811 79),(R (R Z1632 u28 28) u64 64),Z2674,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,Z896,(R u37 (R u1 Z1672 1) 37),Z2699⟩,⟨⟨Z184,Z3925,Z184,Z184⟩,(R u21 Z1081 21),(R u37 Z1908 37),Z2908⟩,⟨⟨(R u106 Z489 106),Z4106,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u57 (R u27 Z1239 27) 57),Z2058,Z3305⟩,⟨Z689,Z1520,(R Z2406 u15 15),Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,Z927,(R u106 Z1755 106),Z2776⟩,⟨⟨Z293,Z3952,Z293,Z293⟩,(R u21 Z1131 21),Z1958,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u27 Z520 27),(R Z4141 u51 51),(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R Z1336 u89 89) u122 122),(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨(R u79 Z765 79),Z1545,(R (R Z2460 u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,Z990,Z1818,(R Z2829 u51 51)⟩,⟨⟨Z353,Z4017,Z353,Z353⟩,Z1188,(R u101 Z1999 101),Z3200⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4160,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1437,Z2339,Z3408⟩,⟨Z795,Z1588,(R (R Z2565 u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨Z158,Z3884,Z158,Z158⟩,Z1038,Z1867,Z2863⟩,⟨⟨(R u65 Z434 65),Z4070,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2042,(R u123 Z3244 123)⟩,⟨(R u79 Z645 79),Z1500,Z2369,Z3488⟩,⟨Z815,Z1639,Z2679,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z188,Z3932,Z188,Z188⟩,(R u85 Z1103 85),Z1931,(R u57 Z2923 57)⟩,⟨⟨(R u106 Z498 106),(R Z4111 u60 60),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u57 (R u27 Z1251 27) 57),(R u57 Z2080 57),Z3309⟩,⟨Z698,Z1530,Z2416,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,Z934,Z1765,Z2792⟩,⟨⟨(R Z298 u69 69),Z3959,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),(R u37 Z1971 37),(R u57 Z3111 57)⟩,⟨⟨(R u27 Z532 27),Z4147,(R u27 Z532 27),(R u27 Z532 27)⟩,(R Z1340 u122 122),Z2276,Z3330⟩,⟨(R u79 Z773 79),Z1553,Z2475,Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1013 u28 28) u52 52),(R Z1840 u44 44),Z2839⟩,⟨⟨Z379,Z4025,Z379,Z379⟩,Z1193,Z2016,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z603,(R Z4165 u60 60),Z603,Z603⟩,(R Z1441 u91 91),Z2349,Z3433⟩,⟨(R Z801 u15 15),(R Z1601 u91 91),Z2583,Z3651⟩⟩,⟨⟨⟨Z172,Z3896,Z172,Z172⟩,(R u21 Z1044 21),(R u37 Z1873 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z459,Z4074,Z459,Z459⟩,Z1218,Z2046,Z3293⟩,⟨(R u79 Z656 79),Z1506,(R u106 Z2373 106),Z3501⟩,⟨Z819,Z1646,Z2684,Z3684⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
