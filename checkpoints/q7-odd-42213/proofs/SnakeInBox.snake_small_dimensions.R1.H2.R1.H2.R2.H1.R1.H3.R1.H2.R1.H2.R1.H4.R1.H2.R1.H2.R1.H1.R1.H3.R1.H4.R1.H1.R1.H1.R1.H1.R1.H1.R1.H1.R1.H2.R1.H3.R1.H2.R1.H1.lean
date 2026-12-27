import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 57349) (lf 57349)) (lf 1433773) (lf 127008023044231) (lf 9076870068535266164902)) (node (node (lf 918828892453707908) (lf 109963242962996) (lf 918828892453707908) (lf 918828892453707908)) (lf 11289668611578937106450) (lf 14966972615) (lf 1958125)) (node (lf 118209782145159) (lf 4094124083) (lf 47834259308566) (lf 17114816699)) (node (lf 95119098552453) (lf 17114325179) (lf 123710025195735) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 119310502125765) (lf 128108608659657)) (node (node (lf 7674638256168252850316) (lf 123158187999296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101716973740181) (lf 15101206735) (lf 2056437)) (node (lf 121506572230805) (lf 68723570860061) (lf 136903762043081) (lf 69827176546366)) (node (lf 56628003282983) (lf 12953526449) (lf 53332622835744) (lf 3211559))) (node (node (node (lf 4765048839) (lf 1474612) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 181425459019852) (lf 15638012073)) (node (node (lf 14161240211) (lf 136353669906516) (lf 14161240211) (lf 14161240211)) (lf 34088551858214) (lf 5839151123) (lf 16712114389)) (node (lf 14966546583) (lf 103916399665309) (lf 14967070875) (lf 17114603713)) (node (lf 127005875364007) (lf 125907840344261) (lf 486445941139456068) (lf 3326259))) (node (node (node (lf 9740061023700435124228) (lf 116558702215196) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702697) (lf 8707854109071898083468) (lf 1135037413527748780)) (node (node (lf 117108525670533) (lf 138555109113976) (lf 117108525670533) (lf 117108525670533)) (lf 101717107974313) (lf 121510599237829) (lf 16577781943)) (node (lf 15100813469) (lf 69823350956087) (lf 139103053652125) (lf 3260675)) (node (lf 468400752277356552) (lf 47833655336967) (lf 61029808365639) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 1646665) (lf 57731273498697)) (node (node (lf 11745222791) (lf 105565330604086) (lf 11745222791) (lf 11745222791)) (lf 12550856883) (lf 8781650092566125265038) (lf 1941737)) (node (lf 12550643867) (lf 12819325107) (lf 135804653068487) (lf 68727732019261)) (node (lf 125905424130181) (lf 17114325167) (lf 15101321431) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 128107668906181) (lf 15638257833)) (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (lf 101716973625493) (lf 14027432137) (lf 2056439)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 1008925627905638600) (lf 17114816751)) (node (lf 56628540203047) (lf 46734412161093) (lf 8302034753247350751392) (lf 3162411))) (node (node (node (lf 11208351879) (lf 1736788) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 14631420108) (lf 68726792429613)) (node (node (lf 46731190509587) (lf 126458199326806) (lf 46731190509587) (lf 46731190509587)) (lf 101717107957927) (lf 14698586323) (lf 16980549813)) (node (lf 999903581619568790) (lf 106115557138589) (lf 123709890977949) (lf 2072769)) (node (lf 1035923583082487942) (lf 125908377247941) (lf 130307497681061) (lf 3277117))) (node (node (node (lf 110512261111943) (lf 136349911810076) (lf 110512261111943) (lf 110512261111943)) (lf 11879686313) (lf 7449747535) (lf 1648378493358686254)) (node (lf 954848892909928580) (lf 136901614297257) (lf 9003002018649834406084) (lf 9187586568371679461560)) (node (lf 1351717) (lf 11732417495893935570990) (lf 9298167940976408625308) (lf 3350935)) (node (lf 101716705222823) (lf 12027664488512367419398) (lf 495453140528414790) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 57729796874309) (lf 57731273269289)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 53331750395977) (lf 1007715)) (node (lf 14698111123) (lf 16845856923) (lf 9076770979996205891734) (lf 68727664902204)) (node (lf 125906229436549) (lf 35738356260897) (lf 17114587355) (lf 3244321))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 7969930299079227113608) (lf 16712016101)) (node (node (lf 5570224147) (lf 126457259802696) (lf 5570224147) (lf 5570224147)) (lf 9002857885867424759956) (lf 15101206729) (lf 2056419)) (node (lf 8117414157133615890572) (lf 68723570810925) (lf 1794139) (lf 17114833145)) (node (lf 10847144912193109417990) (lf 46734143692805) (lf 15504023779) (lf 3309867))) (node (node (node (lf 13356032135) (lf 1884262) (lf 13356032135) (lf 13356032135)) (lf 35737416605737) (lf 7315497029) (lf 15906676941)) (node (node (lf 46732801187861) (lf 126458870415456) (lf 46732801187861) (lf 46732801187861)) (lf 135802102669463) (lf 14698569875) (lf 17114800375)) (node (lf 1318945) (lf 139100905971885) (lf 123709890928845) (lf 1843393)) (node (lf 22542605918217) (lf 954875284611965060) (lf 9003074085041039229092) (lf 3211583))) (node (node (node (lf 110512261177481) (lf 100066832859176) (lf 110512261177481) (lf 110512261177481)) (lf 11879653521) (lf 7449862223) (lf 16040911023)) (node (lf 1252030384766599174) (lf 136902151184553) (lf 9003002017000365523092) (lf 8389615675)) (node (lf 55528894308389) (lf 12953575611) (lf 53332690001999) (lf 3293449)) (node (lf 8560081976655523119240) (lf 127007486189767) (lf 495452590436827174) (lf 3342663)))) (node (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 468414498119122952) (lf 66527500509225)) (node (node (lf 97316511015049) (lf 139650191573046) (lf 97316511015049) (lf 97316511015049)) (lf 32988906012708) (lf 12396644407632502292496) (lf 811059)) (node (lf 33537319477275) (lf 35738222026781) (lf 119311441764553) (lf 9335178535360133824700)) (node (lf 1026919682631049348) (lf 35738289143840) (lf 17114587343) (lf 3227941))) (node (node (node (lf 2617319431) (lf 1179664) (lf 2617319431) (lf 2617319431)) (lf 12819243183) (lf 8560262142083443753096) (lf 136904835899561)) (node (node (lf 14161191059) (lf 117661971955796) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 5839167571) (lf 1859763)) (node (lf 12819112087) (lf 95509714830349899919622172) (lf 14967087323) (lf 2089209)) (node (lf 100616656707719) (lf 11953868503918762827780) (lf 55531981545509) (lf 3244337))) (node (node (node (lf 40133315338247) (lf 92369446043676) (lf 40133315338247) (lf 40133315338247)) (lf 11215841098488869093392) (lf 15906480325) (lf 15906480301)) (node (node (lf 99516339626131) (lf 138553766936676) (lf 99516339626131) (lf 99516339626131)) (lf 9076626847213796245654) (lf 5704925204) (lf 17114783975)) (node (lf 53330676293649) (lf 1564735) (lf 139103322218653) (lf 3195139)) (node (lf 216195324652584968) (lf 1630279) (lf 9003074085041038983332) (lf 3326271))) (node (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 3959857203) (lf 14027448519) (lf 140203773452463)) (node (lf 118209782145171) (lf 1116998273120780456) (lf 47834326425623) (lf 17114833147)) (node (lf 10773132750418941878276) (lf 12953575599) (lf 69825364418639) (lf 3293461)) (node (lf 385069) (lf 127007083520135) (lf 9076870068535266394310) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 155653) (lf 155653)) (lf 1532077) (lf 963883583378350214) (lf 9076870067985174806694)) (node (node (lf 9731956871) (lf 123157382692916) (lf 9731956871) (lf 9731956871)) (lf 12282405043) (lf 16040714439) (lf 1958121)) (node (lf 1269787) (lf 8254906427) (lf 51682885550102) (lf 16846119099)) (node (lf 125905692598437) (lf 12819292335) (lf 15101321435) (lf 3293463))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 110514274869385) (lf 128108608659625)) (node (node (lf 7674638256168252850312) (lf 125357211287616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103915996995749) (lf 123709085573265) (lf 2007267)) (node (lf 103914386186381) (lf 35738221977645) (lf 123709622493385) (lf 69827176415294)) (node (lf 30239321546759) (lf 12953526433) (lf 6510329888) (lf 3227943))) (node (node (node (lf 10134560903) (lf 1490998) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 1695949) (lf 9150634525732254580904)) (node (node (lf 7748434236364146507923) (lf 139652204838996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34088551858198) (lf 6107586579) (lf 16712114357)) (node (lf 14966841499) (lf 139100906021045) (lf 14698569883) (lf 2072825)) (node (lf 127005338427527) (lf 125908377215173) (lf 486445941139456036) (lf 3178813))) (node (node (node (lf 9740205138888510980100) (lf 117658213859356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702673) (lf 1695823) (lf 1957999)) (node (node (lf 117110136348821) (lf 139654620758136) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297269) (lf 121510599237781) (lf 16577650871)) (node (lf 12953329809) (lf 69823350956079) (lf 9298167940976811344076) (lf 3293443)) (node (lf 101716168335525) (lf 56629748359175) (lf 61029808365607) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3293535) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 44535120453701) (lf 57731273498665)) (node (node (lf 13892706439) (lf 109963377180726) (lf 13892706439) (lf 13892706439)) (lf 12282388627) (lf 1712209) (lf 1941713)) (node (lf 14698127515) (lf 12819325083) (lf 9076798002144061571270) (lf 8389607532)) (node (lf 99517413499013) (lf 9371810785588751548590) (lf 15101321423) (lf 3293467))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 119310502109321) (lf 136904835915977)) (node (node (lf 3422724115) (lf 139650862661696) (lf 3422724115) (lf 3422724115)) (lf 103915996881045) (lf 114912724066449) (lf 2023651)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 1117015867454570708) (lf 17114816735)) (node (lf 56628540137479) (lf 55530505183301) (lf 1859683) (lf 3195179))) (node (node (node (lf 13355835527) (lf 1753174) (lf 13355835527) (lf 13355835527)) (lf 35737416622121) (lf 1679437) (lf 1639370194458083372)) (node (node (lf 46732801122323) (lf 138552827412566) (lf 46732801122323) (lf 46732801122323)) (lf 105015777091751) (lf 14295916691) (lf 16443547861)) (node (lf 999903581619568782) (lf 106115557073053) (lf 139103053766869) (lf 16980385985)) (node (lf 1035927981531652230) (lf 117111747289221) (lf 128108474179749) (lf 3309885))) (node (node (node (lf 92918464454789) (lf 138548935098396) (lf 92918464454789) (lf 92918464454789)) (lf 11879686289) (lf 6375989319) (lf 1648386740299874350)) (node (lf 1237015) (lf 106115288703145) (lf 8117540287063797563540) (lf 2056315)) (node (lf 29140078370853) (lf 11732696719620923932718) (lf 1826911) (lf 3178761)) (node (lf 101716168335497) (lf 12027736546106405347334) (lf 495453140528414758) (lf 3227975)))) (node (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 44535120437257) (lf 66527500738633)) (node (node (lf 1771031555610981269512) (lf 125356540198966) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 33538661834773) (lf 53331750395921) (lf 1007699)) (node (lf 14698373275) (lf 9224227824150620029082) (lf 9076798002144061472918) (lf 8389492796)) (node (lf 810742502202318980) (lf 35738356162593) (lf 140202699579599) (lf 3293473))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243471) (lf 8560226109437932765320) (lf 15638241481)) (node (node (lf 10134659219) (lf 136352864600136) (lf 10134659219) (lf 10134659219)) (lf 9002839869819446395028) (lf 14027399313) (lf 2056403)) (node (lf 10805797015) (lf 68723570810909) (lf 6376087635) (lf 2089213)) (node (lf 100617059377319) (lf 55530236715013) (lf 15436906723) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 2031736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941055115281) (lf 14027432133) (lf 15906676909)) (node (node (lf 46732801122309) (lf 139653010145376) (lf 46732801122309) (lf 46732801122309)) (lf 7010591510958326464662) (lf 981902380739747986) (lf 16712130791)) (node (lf 35736342732817) (lf 139100905971869) (lf 139103322218709) (lf 1144052860462039232)) (node (lf 57727112241189) (lf 1026932878649892996) (lf 8707908163813707907236) (lf 3244351))) (node (node (node (lf 900812293645844612) (lf 109962437656616) (lf 900812293645844612) (lf 900812293645844612)) (lf 12953460881) (lf 6375989263) (lf 17114718415)) (node (lf 1252047976952643590) (lf 864792845495992488) (lf 9003002018649834291348) (lf 8523833435)) (node (lf 55528088969221) (lf 106115691372719) (lf 69825498701911) (lf 3178773)) (node (lf 8560118005452542083208) (lf 113812943986823) (lf 128108608413863) (lf 3162443)))) (node (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 468418346611163144) (lf 13282128667113555558440)) (node (node (lf 6493974569610265067656) (lf 109964048269376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32988906012692) (lf 123709085573321) (lf 679987)) (node (lf 33537051025429) (lf 68723839311931) (lf 136903762043093) (lf 2089087)) (node (lf 1368103) (lf 292768064666468384) (lf 1843297) (lf 3260709))) (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 647245) (lf 128108474212521)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 34638307680295) (lf 6107603027) (lf 1728691)) (node (lf 14966595735) (lf 95509714816837451367415836) (lf 16846135515) (lf 17114800321)) (node (lf 127005875314855) (lf 11953940561512800755716) (lf 59930430971973) (lf 3227955))) (node (node (node (lf 40134925950983) (lf 100066027552796) (lf 40134925950983) (lf 40134925950983)) (lf 11215908654132681342992) (lf 13758931085) (lf 139104127590605)) (node (node (lf 117108525670547) (lf 139653278580836) (lf 117108525670547) (lf 117108525670547)) (lf 9076653869361651826838) (lf 46734747664404) (lf 17114783959)) (node (lf 1297071879269613584) (lf 35738356244535) (lf 139103053717709) (lf 3219847)) (node (lf 468400752277372964) (lf 47834058006599) (lf 1892455) (lf 3350935))) (node (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 14966989007) (lf 131407143362735)) (node (lf 12282159239) (lf 1116998273120764072) (lf 52232641372183) (lf 16980599003)) (node (lf 10773348923201055662084) (lf 17114341567) (lf 12913153249393756520526) (lf 3326229)) (node (lf 483373) (lf 127008023109831) (lf 9076870068535266394278) (lf 3342667))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 155655) (lf 155655)) (lf 1532079) (lf 1035941177416278150) (lf 1908841)) (node (node (lf 11745239183) (lf 125356405981236) (lf 11745239183) (lf 11745239183)) (lf 12550840499) (lf 13893165199) (lf 1958097)) (node (lf 1270046982634954770) (lf 12819341499) (lf 119311441748167) (lf 1144052860663316666)) (node (lf 99517145063557) (lf 140200551833775) (lf 123710025162959) (lf 3326231))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488437388) (lf 119310502125705) (lf 16712016103)) (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447589) (lf 14027448465) (lf 2007251)) (node (lf 103914386137229) (lf 35738221977629) (lf 136904298930389) (lf 69826371108926)) (node (lf 56628540153895) (lf 7121298999747529801888) (lf 53332622835744) (lf 3309863))) (node (node (node (lf 11208302727) (lf 1572928) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 1794253) (lf 1941613)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 30239925518358) (lf 12470404365078758055954) (lf 16980549861)) (node (lf 855771900466610318) (lf 139100906021021) (lf 9224371956933029675162) (lf 16980582593)) (node (lf 127005875298439) (lf 117111478853765) (lf 468429893160960036) (lf 3195197))) (node (node (node (lf 92918464454791) (lf 125354795368476) (lf 92918464454791) (lf 92918464454791)) (lf 106114751766697) (lf 5436465223) (lf 69826438291535)) (node (node (lf 117110136283269) (lf 139654889193596) (lf 117110136283269) (lf 117110136283269)) (lf 106115288719529) (lf 119311307415701) (lf 2039929)) (node (lf 15100813457) (lf 69823216705591) (lf 9298167940976811344028) (lf 3318163)) (node (lf 92919941079177) (lf 56630687948871) (lf 56631493189671) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 57729259987013) (lf 66527500755017)) (node (node (lf 13892968591) (lf 116560447045686) (lf 13892968591) (lf 13892968591)) (lf 12550824083) (lf 53331750412361) (lf 1941681)) (node (lf 120407060603027) (lf 16845889723) (lf 8191327264458147414166) (lf 68727664902204)) (node (lf 125906229502117) (lf 1581121) (lf 140202699612375) (lf 3178785))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 119311039013001) (lf 136904835915945)) (node (node (lf 5570207763) (lf 117661166649416) (lf 5570207763) (lf 5570207763)) (lf 6936804533563976614036) (lf 123709085556881) (lf 2023635)) (node (lf 8117414157133615939724) (lf 68723839311901) (lf 1117015867454570696) (lf 17114783983)) (node (lf 10846928735012546469894) (lf 42336097181701) (lf 6913040483) (lf 3244331))) (node (node (node (lf 11208417415) (lf 1835104) (lf 11208417415) (lf 11208417415)) (lf 26941189333009) (lf 5436448837) (lf 1639378441399271468)) (node (node (lf 29139004465157) (lf 139652339056726) (lf 29139004465157) (lf 29139004465157)) (lf 105015777091735) (lf 14698602707) (lf 16443547829)) (node (lf 999903581619536014) (lf 139101174472861) (lf 121510733455517) (lf 2040033)) (node (lf 1384489) (lf 125907840311429) (lf 130307497435301) (lf 3326269))) (node (node (node (lf 110510650499205) (lf 139648446742556) (lf 110510650499205) (lf 110510650499205)) (lf 106114751733905) (lf 7449731143) (lf 17114718439)) (node (lf 47832446984211) (lf 136902151184565) (lf 9003002018649834406036) (lf 8523849851)) (node (lf 55528357437477) (lf 11732696719070832541742) (lf 53332690034775) (lf 3211529)) (node (lf 101716168319113) (lf 12027736550504854511622) (lf 468430992672604198) (lf 3260743)))) (node (node (node (node (lf 2483101701) (lf 3228003) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 468418346611163204) (lf 66527500738601)) (node (node (lf 2951695242168969052172) (lf 126456051843126) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 29140480991253) (lf 53331750363153) (lf 1007667)) (node (lf 981886983818403986) (lf 1548349) (lf 9076798001593970114710) (lf 16980599005)) (node (lf 1026915284316102788) (lf 35738221944865) (lf 14967038159) (lf 3178789))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 8560262138234951729288) (lf 15638241449)) (node (node (lf 10403094675) (lf 138551887888456) (lf 10403094675) (lf 10403094675)) (lf 9002857884217955877012) (lf 15101206673) (lf 2056371)) (node (lf 12819112091) (lf 68723570745373) (lf 8255168603) (lf 17114833121)) (node (lf 96218610196615) (lf 55531042086981) (lf 1876069) (lf 3178801))) (node (node (node (lf 1122313) (lf 2064508) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 14832771277) (lf 16980484301)) (node (node (lf 10182836931262867980292) (lf 126459138850916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 9076653869361651925158) (lf 1744981) (lf 16712130775)) (node (lf 53328528777233) (lf 139100905906333) (lf 123709890928797) (lf 3162371)) (node (lf 57727649128487) (lf 1026937276696404100) (lf 9003056068993060733092) (lf 3277119))) (node (node (node (lf 86321394720901) (lf 117659019165736) (lf 86321394720901) (lf 86321394720901)) (lf 1466419) (lf 7449731087) (lf 17114718383)) (node (lf 12282159251) (lf 1116998273120780468) (lf 1761367) (lf 8523833403)) (node (lf 55528894341157) (lf 12953575607) (lf 69825498701903) (lf 3227925)) (node (lf 8560118009301034123400) (lf 127008023060679) (lf 127008828350631) (lf 3195211)))) (node (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 468418346611146760) (lf 15638257893)) (node (node (lf 7674566190327676371080) (lf 116561118134336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 29140413874196) (lf 14027448521) (lf 67076786634802)) (node (lf 33537319477269) (lf 33539064504349) (lf 123709622509769) (lf 69826438225983)) (node (lf 30239724216359) (lf 35738289045536) (lf 53332689952801) (lf 3309861))) (node (node (node (lf 2617434119) (lf 1277980) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 745549) (lf 16712016073)) (node (node (lf 12013723795) (lf 125358553464916) (lf 12013723795) (lf 12013723795)) (lf 34638307680279) (lf 5704933395) (lf 9224480056518695862450)) (node (lf 10403111055) (lf 106115557187765) (lf 14832853147) (lf 2089185)) (node (lf 127004935774343) (lf 11953940565911115702276) (lf 57731139018789) (lf 3277107))) (node (node (node (lf 40134925950981) (lf 105563585773596) (lf 40134925950981) (lf 40134925950981)) (lf 106114751783081) (lf 15906611405) (lf 139104127590573)) (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 9076653868811560468630) (lf 5704810516) (lf 17114783927)) (node (lf 10805813393) (lf 69823350956091) (lf 121510330736797) (lf 3227907)) (node (lf 468396903785332744) (lf 56630151028807) (lf 61029942616135) (lf 3178821))) (node (node (node (lf 95118293049477) (lf 139649252048936) (lf 95118293049477) (lf 95118293049477)) (lf 3959873587) (lf 16040730831) (lf 140203773255855)) (node (lf 14429642887) (lf 1531963) (lf 51682885648454) (lf 16980598971)) (node (lf 10773348927599370608644) (lf 12819325111) (lf 12913288357932669026382) (lf 3211543)) (node (lf 483375) (lf 118211393151111) (lf 8781695141208057757862) (lf 3178833))))) (node (node (node (node (node (lf 141838207991812) (lf 3211615) (lf 141838207991812) (lf 141838207991812)) (lf 12483674284) (lf 1035945575865442438) (lf 66527500755045)) (node (node (lf 13892722831) (lf 126455917625396) (lf 13892722831) (lf 13892722831)) (lf 12148170899) (lf 16040714383) (lf 1958065)) (node (lf 10537361555) (lf 16845873339) (lf 119311441649815) (lf 2072701)) (node (lf 125906229469349) (lf 17114325175) (lf 140202833862871) (lf 3195163))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (lf 1433647) (lf 114912455598217) (lf 15638257865)) (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (lf 103916265447573) (lf 123709085556937) (lf 2007219)) (node (lf 6936696433977169445004) (lf 68723839311925) (lf 136903762026697) (lf 572024230268092478)) (node (lf 56627600613383) (lf 1613893) (lf 6510215200) (lf 3326247))) (node (node (node (lf 13355786375) (lf 1638472) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 1794255) (lf 68726792429645)) (node (node (lf 29139004465171) (lf 125358687682646) (lf 29139004465171) (lf 29139004465171)) (lf 34088551759894) (lf 14430150867) (lf 16980549845)) (node (lf 999887088542466190) (lf 106115557138605) (lf 123709890978005) (lf 2072801)) (node (lf 819750800968704134) (lf 125907571875973) (lf 486445941139210276) (lf 3244349))) (node (node (node (lf 110510650499207) (lf 126454307012636) (lf 110510650499207) (lf 110510650499207)) (lf 97318390276241) (lf 6376005711) (lf 69826438291503)) (node (lf 810733704834072708) (lf 136902151184567) (lf 121510330671253) (lf 16712114361)) (node (lf 1008911880453062800) (lf 69823216672815) (lf 9298167940976811278492) (lf 3326211)) (node (lf 128104447402149) (lf 56630687883271) (lf 61029808136231) (lf 3162439)))) (node (node (node (node (lf 9798992004) (lf 3342687) (lf 9798992004) (lf 9798992004)) (lf 7315267629) (lf 40136939708425) (lf 66527500754985)) (node (node (lf 927837190414786694) (lf 117659958689846) (lf 927837190414786694) (lf 927837190414786694)) (lf 837769598330101906) (lf 53331750412305) (lf 1071986469257216176)) (node (lf 12550627475) (lf 12550824091) (lf 9076798002144061571222) (lf 8389607484)) (node (lf 125905692565637) (lf 35738356260913) (lf 14967070935) (lf 3211553))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 8560262142083443769540) (lf 128108608430249)) (node (node (lf 3422740499) (lf 125357748158536) (lf 3422740499) (lf 3422740499)) (lf 9002857885867424759972) (lf 14027432081) (lf 2023603)) (node (lf 8117414155484147122316) (lf 33538661785629) (lf 1117015867454554312) (lf 9408965512754617893054)) (node (lf 10847144907794660253702) (lf 55531042054213) (lf 194620404039779) (lf 3260715))) (node (node (node (lf 13355901063) (lf 1867876) (lf 13355901063) (lf 13355901063)) (lf 35737416622097) (lf 7315529805) (lf 16980484325)) (node (node (lf 46731190509573) (lf 125359358771296) (lf 46731190509573) (lf 46731190509573)) (lf 101717107859607) (lf 14430134419) (lf 16443416757)) (node (lf 999903581216882830) (lf 103915996946589) (lf 139103053766813) (lf 2040001)) (node (lf 26940786663461) (lf 125908377182341) (lf 9003074085041039229124) (lf 3162431))) (node (node (node (lf 110512261111941) (lf 98967321215016) (lf 110512261111941) (lf 110512261111941)) (lf 12953460905) (lf 5302181903) (lf 16040911055)) (node (lf 47832446984199) (lf 136901614280873) (lf 9002984002601856041108) (lf 8389615707)) (node (lf 29139809902597) (lf 106115691405495) (lf 69825498701915) (lf 3227913)) (node (lf 8560118009301034123428) (lf 118211393167559) (lf 495453140528185382) (lf 3293511)))) (node (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 360328107062231048) (lf 57731139051561)) (node (node (lf 2951695242168969052168) (lf 138550679928886) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 33538661720085) (lf 12396576851988690042896) (lf 811091)) (node (lf 1286173) (lf 35738222026805) (lf 123709622509781) (lf 139105067049149)) (node (lf 1026919682362613892) (lf 35738289143856) (lf 17114587351) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3342715) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 8560262142083443769480) (lf 136904835899593)) (node (node (lf 12013707411) (lf 139651399532616) (lf 12013707411) (lf 12013707411)) (lf 9002857885867424645268) (lf 1728595) (lf 1859795)) (node (lf 14966595739) (lf 95507501207548606221221916) (lf 549490837693284378) (lf 17114833089)) (node (lf 127005338443943) (lf 55531042021381) (lf 59930162520133) (lf 3211569))) (node (node (node (lf 22541129293831) (lf 2080894) (lf 22541129293831) (lf 22541129293831)) (lf 35737416572945) (lf 14832738501) (lf 16980484269)) (node (node (lf 10182981046450943836164) (lf 136354743648356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9076653869361651925142) (lf 5704925252) (lf 16712130743)) (node (lf 53330676293661) (lf 9298023808194401632412) (lf 123709890863261) (lf 3187075)) (node (lf 57727112224777) (lf 1026937276964839556) (lf 9003074083391570215076) (lf 3309887))) (node (node (node (lf 95117487743109) (lf 123156577386536) (lf 95117487743109) (lf 95117487743109)) (lf 3691421747) (lf 4058707078566841466894) (lf 140203773452495)) (node (lf 14429642899) (lf 1116994424628740264) (lf 52232641470487) (lf 13946306041455445753914)) (node (lf 55528894275589) (lf 140200686117047) (lf 69825364451415) (lf 3277077)) (node (lf 8560118009301034107016) (lf 118210990497927) (lf 131407143297191) (lf 3244363)))) (node (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 114912455614661) (lf 136904835916005)) (node (node (lf 7674638247921714299016) (lf 117660629778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32988905898004) (lf 114912858284177) (lf 2023669)) (node (lf 33537050976269) (lf 68723570860085) (lf 136904298930391) (lf 69827176546398)) (node (lf 25841275035655) (lf 35738154827808) (lf 6510329936) (lf 3326245))) (node (node (node (lf 4764917767) (lf 1376296) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 745551) (lf 16712016041)) (node (node (lf 14161207443) (lf 126458065109076) (lf 14161207443) (lf 14161207443)) (lf 34638307581975) (lf 6107619411) (lf 16712114405)) (node (lf 12819062935) (lf 106115557187741) (lf 16846151899) (lf 2089153)) (node (lf 100617059360903) (lf 117111747322053) (lf 59930162274341) (lf 3309875))) (node (node (node (lf 40134926016521) (lf 109961632350236) (lf 40134926016521) (lf 40134926016521)) (lf 97318524493969) (lf 15906480269) (lf 139104127393965)) (node (node (lf 99516339626117) (lf 139653412798566) (lf 99516339626117) (lf 99516339626117)) (lf 106115288719541) (lf 121510599237843) (lf 16577781975)) (node (lf 12953329821) (lf 35738356211759) (lf 139103053717661) (lf 3252619)) (node (lf 468400752277372936) (lf 56630687899719) (lf 57731273252903) (lf 3195205))) (node (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (lf 3691405331) (lf 14027448463) (lf 1144045712428351662)) (node (lf 14429905047) (lf 4228358203) (lf 51682885648406) (lf 17114816731)) (node (lf 99517413531813) (lf 140200551866551) (lf 12913288357382577635406) (lf 3227927)) (node (lf 163831125229612) (lf 127007486173319) (lf 9076843046387410583718) (lf 3293521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb6a473c3df09f9 0xada169c2d30d5e 0xd3c156c2ad0d4e 0xb5a15bc0df0316) (w 0x61415642db8506 0x1bb439148e981be 0x23b625c84fe91d7 0x1c2c477c69309ad)) (q (w 0x23ce349872291e3 0x164e36d85930a15 0x176247ac3df0a05 0xb022e9c5d30d46) (w 0x5ec0ff8367033a 0x1d5c3af87950f5a 0x176600387550eba 0x17ea122c245011d))) (q (q (w 0xb0a47bc6af0d72 0x160c22448f98d2a 0x1a6c27f48fb8b16 0x23fe06d800e91fb) (w 0x240627484ed005e 0x13ae27986a509d5 0xb0a279c6b309d9 0x12e426c490384ee)) (q (w 0x241e36d850e920b 0x143428786df0809 0x41c06c81269213 0x143435685129217) (w 0x144e2c283ef0a1b 0xb4634f82d10561 0x394486c3c509dd 0xdc41bc8206921f)))) (q (q (q (w 0x24462d685e886f3 0x214c42385271091 0x245625c84fc9227 0x1fd248bc675048d) (w 0xe241034919906a 0x24761c382d29237 0xb5a48fc6970b89 0x2112490c6dd070e)) (q (w 0x248e421883f05ca 0x214a492c3f50a21 0x249e41f884505e2 0x13f4494c6930e3d) (w 0x24b60c385d49257 0x24be41f82eb1089 0x1432498c3bf09d1 0xd84391493387ee))) (q (q (w 0x24de0de8052926b 0x1e1a49cc607119d 0x1df40784787906a 0x24f60bf82069277) (w 0x3ca49fc6af0561 0x99410349418efa 0x25161df84ea9287 0x1e0a4a3c2770539)) (q (w 0x20343fc47658eca 0x1e0e0ff84410f62 0x81a4a4c0b7001d 0x6e416c494b8cea) (w 0x253e14382b0929b 0x374007495181ba 0x11bc23a892a92a7 0x11d61fb800e88df))))) (q (q (q (q (w 0x1ece0ff87690f65 0xb5a495c4c709d9 0x1a642e249558dba 0x1dfe418877e92af) (w 0x25662af86c709d9 0x15344adc55d0891 0x10d4229843692bb 0x1e163b4878492bf)) (q (w 0x14424b0c217040d 0x36c275496387ee 0xac24b2c3bf0aba 0x6cc169496786a6) (w 0xdfe1bf820692d3 0x1c8a4b5c4b909b5 0x1aec16c496d8de6 0x153c224496f8d5a))) (q (q (w 0x25ce34d84da92e3 0x11223d8c7b103fd 0x15124bac53908ae 0x13fa086c4d1021a) (w 0x1b8c16c497791e6 0xa0c364896692f3 0x190413781f492cf 0x71c102828e92f7)) (q (w 0xa6a178c2f105da 0x25fe13b897d864a 0x24024c0c3330e1d 0x165c45b498392ba) (w 0x254e0728952930b 0xad24c3c2770535 0x11541ab84390046 0x3c1df84eb0ab6)))) (q (q (q (w 0x1aec26484cb0892 0x262e29d86bc9313 0xefc0078449050e 0x262427784ed078a) (w 0x384275498992a6 0x1124007855d077e 0x26364c184c90996 0x11244c7c55d1289)) (q (w 0x14ec2b349918992 0x13bc27689830796 0x13bc4ba84ec9327 0x14fc395870492eb) (w 0xa8435e472b840a 0x1c3a150c72b12ea 0x265e42b89958dda 0x3c07289930e5e))) (q (q (w 0x20f4484832d01ee 0x212426389830542 0xe342cd82f310aa 0x1ce442b42a18572) (w 0x210417188429327 0x266e375870e9333 0x210c19382c90d7a 0x266437384c710aa)) (q (w 0x26761b082c08dcf 0x264a484c9751211 0x21044cfc277133a 0x20fc0dd82ef1086) (w 0x1b0437489270336 0x26524d0c6e50da6 0xf0c2ea49a3864e 0x5a40b8884f134b)))))) (q (q (q (q (q (w 0x26a638186bc934f 0x26ae1df84a90871 0x26244c180e31321 0x26260e38201040a) (w 0x1b044d383330531 0x269e42082771323 0x269c41f81eb1355 0x267442b41eb8a4e)) (q (w 0x1cc63a28731108a 0x66c13b81eb10aa 0x264442a41eb9082 0x1cbc42b49918e86) (w 0x1c3a4d6c573134f 0x21544c889af8d2a 0x211441f83250e86 0x7ac42182e705d2))) (q (q (w 0x1b0429386e91082 0xbbc171898883d7 0x1b0429386e905da 0x264634d829a9313) (w 0x1bac37d898110a9 0x26ce1ac82c09363 0xccc4ca88570e5e 0x25d4276854b10aa)) (q (w 0x1af413a88410a4e 0x269a4bac4c90d82 0xc242748539133a 0xbc414783c5108a) (w 0x210c4ba80b7001e 0x26c435e82750592 0x21040f584490992 0x1ba44c6883d1312)))) (q (q (q (w 0x66c36983f10a4e 0x17d42fb85f300a2 0xbc4a441eb8d82 0x1cc42b384e909da) (w 0x1af413a82c91086 0x45c360819b0b36 0x13f41ac89ac851f 0x15cc27e43098582)) (q (w 0x2626397885712eb 0x9dc184498d8596 0xa3c25b898d1086 0x1ba4028819b07b2) (w 0x1d1442a428f8d82 0xc261928333108a 0x1bac3a1870f10a9 0x100c2238481051e))) (q (q (w 0xa3e184805109ea 0xbc184c0b3001d 0x14fc27484ed0a1e 0x24223a2c4c70a76) (w 0xbcc17880bd016e 0x1d1435e82f18592 0x131c4d08449039a 0x144147884b07f6)) (q (w 0x1ba40f585f50bee 0x21042f986d30d82 0x131c36082f0851f 0x9dc398872a85e3) (w 0x1cae0cd8843038e 0xb9c42287430dcd 0x1b04374872b0572 0x81438246e7839a))))) (q (q (q (q (w 0x9dc398872b8e76 0xb3c42182f3038e 0xbc435e86e70a1e 0x100c4d084c7039a) (w 0x66c1478443088a 0x1ba40f585f500a2 0x210436085f30da6 0xbcc39581c6851f)) (q (w 0xc9c4ca899285e3 0xbc40e689270dcf 0xbc642088550dca 0x1ce43828311029d) (w 0x157c17882cf0596 0x240422384850902 0x1ba402886b31306 0x20f42f986d30d82))) (q (q (w 0x2464413428f851e 0x2622178c6690882 0x131c42584030902 0xb2c16486bd096e) (w 0x1441ec838d05e6 0x1cae0b481da8593 0x1b4c374874f05e5 0xbce0e686c10be6)) (q (w 0xbcc17382c91089 0x1ba42fa85f7039a 0x7ac14785f30da6 0x267c421428f8d82) (w 0xa3c493883f0376 0x1ba40cd86e51082 0xa3e2f986d30d82 0x2674164c6951269)))) (q (q (q (w 0x1d0c15042f38ae6 0x215c179884b07f6 0x21140e3823d0e72 0xbb417782e31332) (w 0x1b4c374828f0522 0x17dc2f980510336 0x7ac36084d50bea 0xa86192839e851f)) (q (w 0x20e2176c1590b49 0x20c43ae42f380be 0x1d1600387ad0e63 0x24061a18351040d) (w 0x168c08181510295 0x1fd422084bf0a6e 0xd8c33488270eb6 0x15cc475871f06b2))) (q (q (w 0x1cc43fb41038dda 0x40a398c441000e 0x191438641038922 0x260e2b9859e9213) (w 0x1c3ac875b1275 0x211c08189828eb7 0x100c240848508c6 0x40e42a884b00a2)) (q (w 0x1af406183110e09 0x40c422493b850e 0x146c2ed874f0e86 0x1cba081c1eb051e) (w 0x24f415941eb8d6a 0x262613b8298851f 0xaca4c6c8310fed 0x40c4c9499f8506))))))) (q (q (q (q (q (q (w 0x26861d784d68207 0x269e4c984b912e9 0x26b608183d91092 0x26c6085854f0a89) (w 0x17424dac65b0b9d 0x9dc16049b78cb6 0xd141aa82069373 0x25c62b08970868b)) (q (w 0xe2a4ddc1710b89 0xc2e0a681470616 0x30a1c5c7690ecd 0x24b44274767850e) (w 0x215a3b4c3a7075e 0x1d3c39c88451346 0x13724dec841125b 0x1c0c49d89bf818a))) (q (q (w 0xa1c35e817f040e 0x1af418382ae9277 0x7dc1348207050a 0x270e322870a9383) (w 0x27040c2893b001d 0xbbc37485050a0e 0x14439c892d1082 0x105a282c84910aa)) (q (w 0x14161ec850500aa 0x26f249dc6c31379 0x215449d85050ed2 0x1a5c2e045059092) (w 0x1bb44e1476989ae 0x9c442b868f137b 0x122c24a88390e72 0x17cc36981b70a0a)))) (q (q (q (w 0x215442585f50bee 0x86c10345058206 0xb6c15982b106fa 0x36400745f38506) (w 0xa0c15885f581be 0xcb44208999107a 0x270615c8315064e 0x1c3a4e2c2890d79)) (q (w 0x1440e389c19382 0x1d3c42289ad0a0a 0x215439c88570dda 0xec406a45058e86) (w 0x1a6c13f84d709b2 0x1ea43ab87730582 0x85418d832d03fe 0xd84376870b0e1e))) (q (q (w 0x89c0e08843125a 0x1ce442288570a0a 0x212442a819b0e9e 0x215449d87430206) (w 0x3644a745058e86 0x24ee0b881da925b 0x212a4a7c289040d 0x141442383f5134e)) (q (w 0x40e081884907b2 0x1362282c3611371 0x1a5416049a781a2 0x271e193870e935b) (w 0x272645183af1135 0x71a4e5c6510b9d 0x81a0f4c23703d2 0x163c28749cd8e02))))) (q (q (q (q (w 0x27461a58378939f 0x169a4e9c61703b9 0x1bb438549d58916 0x27664e185d093af) (w 0x1d763af875d000d 0x173a3afc69b09b1 0xebc26e49db8d7e 0x1d7e3af829c93bb)) (q (w 0x23c24efc37505ad 0x17442ea8645074e 0x278e084814893c3 0xb1a4f2c3af0831) (w 0x13344d449e781d6 0x22041d788849353 0x27a63d9882e910b 0xb5a4f5c4510e15))) (q (q (w 0x27be0e089ed929e 0x81a4f8c283055d 0xec445749f3836e 0x1d140ff49f5876e) (w 0x27de0c689f08e8b 0x169a4cfc2e3133d 0x1eb40ff49f9892a 0x27ee34c82c08f5b)) (q (w 0x27f626c86930e15 0x17024ffc6950e15 0x1fdc2204a018d22 0x280e19e82068fef) (w 0x28161a78341040d 0xa3e35a8307051d 0x135c503c6930e1d 0x164408585449413)))) (q (q (q (w 0x193c2e84a0b8dfe 0x283e0118072941b 0x892508c21b0561 0xb8c4f84a1380f2) (w 0x285e17182da942b 0x1a50cc6950e45 0x140a3aac7570eaa 0xe1c397475781d6)) (q (w 0x28762c8872e9437 0x15ac2d14a1f8dfe 0x288e1d384d69443 0xb1a512c10b0891) (w 0x12e42804a2786b2 0x227c173888e9453 0x19a41ae89e885cf 0x28ae38f8723046a))) (q (q (w 0x274a516c2770589 0x149c37449d382e2 0x140434d82c4945f 0x28ce1e785d49463) (w 0x242251ac5730b45 0x41c0954909864e 0x28e603c80a0946f 0x25d251dc9af0535)) (q (w 0x1bb44c04a3d8d36 0x28fe13580a09303 0x13aa176c49505d9 0x9243474a41879e) (w 0x132c14586bc9487 0x36c08380c2948b 0x2926265828b148f 0x4aa525c3810e5d)))))) (q (q (q (q (q (w 0x131c2874a4d8216 0xc4418786bc949f 0xc4612b839e861f 0x24662208919100d) (w 0x1c045254a518afe 0x23e11f808e9497 0x280a529c69309f9 0x86c1ab4a03868e)) (q (w 0x295e322871294ab 0x5340a484851449 0x16242d44a2591f6 0x40c3a688d294b3) (w 0x296e26384ee91a7 0x234a52ec4cf0d79 0x1a642e148d38e72 0x1b045174a5f853a))) (q (q (w 0x1b0428d86e8945f 0x298e31e86e894c3 0x81a532c0850145 0x4c21b9c36f06e6) (w 0x16142854a6780f2 0x3e4267851094d3 0x247c26d4a6b8dc6 0x3e40074a6d875e)) (q (w 0xcfc1a5820694df 0xd2e41a87de867f 0x1f7e027805105b1 0x29c633286670f05) (w 0x10e2539c6970bd9 0x16c42fd4a758962 0x29e631586e894ef 0x23aa53dc6490e21)))) (q (q (q (w 0x1afc3744a7d86b2 0x295253fc6d30c3e 0x295615982b1060a 0xb52540c085048d) (w 0x29cc2804a838382 0x2a1e0848312950b 0x2a2636e837705a9 0xab2527c517149d)) (q (w 0x17e2545c0210046 0x183c4584a8d8cc6 0x1340e34a8f8c32 0x2a4e1ef85009523) (w 0x17fa4b0c23912c1 0x1ae41574a95808e 0x1ae41594a978d46 0xe2c0034a998d46))) (q (q (w 0x187436f85fe8717 0x17c20e4a9b8b62 0x2a7e0e282d8953b 0x532550c3df0bdd) (w 0x20c0514aa3810a 0xdfe1c2837e954b 0xaca1c2c20506ad 0xb62553c6cd0322)) (q (w 0x2aa614182db047a 0x2aae35486fd040e 0x2a0a556c5ad0bd5 0x1b8416d4aaf8dc2) (w 0x284650882b29563 0xb4a2c3c587120d 0x1af2559c19b06b2 0xdfc16d4ab5860e))))) (q (q (q (q (w 0x2ae60148130956f 0xf7c55dc5ad0bd9 0x17ce55485f2957b 0xb6a55bc6dd156d) (w 0x10da1bbc3770dba 0x26a55fc4b10c4e 0x3a2560c0450092 0xb52074c00d0012)) (q (w 0x154c2764ac3809a 0x19441e085ce958b 0x2a361ec8a8c958f 0x1c82564c5b10bf1) (w 0xfe455f4acb8dda 0x23741968866957f 0x11044c687e0959b 0xebc46c498d8776))) (q (q (w 0x8740ca4acf916a 0x121c1224ad18052 0x23e024808e848b 0x2852289c51d0a25) (w 0x1b5c50b4a158d86 0x267e361899e942f 0xdda530c6d514c1 0x1abc168437785be)) (q (w 0x26de36289b685a3 0x28ca4d2c6cb1349 0x182455e4a338d96 0x27be37089ee957b) (w 0x2892147c6a1051d 0x15e42374a2582c2 0x1d8e3b1800688df 0x1a3acc759000d)))) (q (q (q (w 0x1ea40ff40078ec2 0x1ea63d581fe8ec3 0xa020ffc7af03fd 0x1ef414047ab8f76) (w 0x1eee3df82808f5f 0x1102140c7c10501 0x1fd422047bd8fe6 0x1f063fc84408f7f)) (q (w 0x1312220c7fb0881 0x201426247f39006 0x1fd640a85ae898b 0x16ba3fcc8190b5d) (w 0x205c2d747fb9026 0x16be40885ae9007 0x1f3a37bc8370ded 0x20cc3f347cf9066))) (q (q (w 0x1d8641987608fcf 0x16ba3dec8330f79 0x20d43cb45af9066 0x1f1641a87c48f2f) (w 0x1ea23acc8350eb1 0x20d43df47a9906a 0x1fee41a87fa8f7f 0x1dd23b7c8310edd)) (q (w 0x20c43cc47759062 0x1e8e41887a28f33 0x1faa3f0c8310fc1 0x20c43d547eb9062) (w 0x1fce41887f28f57 0x1e6a3fac8310fe9 0x20ac3f6479b9056 0x1e41580068fdb)))))))) (q (q (q (q (q (q (q (w 0x1dc20ffc82b03fd 0x20343bc4771901a 0x1e2e406878a8ef3 0x1f8a3c9c80d0f25) (w 0x20343f747e3901a 0x1ffe40687fe8fdf 0x1d8a402c80d1015 0x20343e04763901a)) (q (w 0x1f663ed87d88f83 0x1e9a3cfc7db0f3d 0x1f6c3bd47a78fb6 0x1f363ed87cc8ef7) (w 0xb4a140c7db0501 0x5c452f47db93de 0x20360b885c69017 0x20460b889570531))) (q (q (w 0x22ba409c3c5001d 0x1d1240ac6190c2a 0x10e240bc27b04f2 0x206625886330786) (w 0xacc50880230329 0x20c637085fe9057 0xd5c15848338376 0xd5e35a87011422)) (q (w 0x1c060c382870565 0x13ba41ac37f12a9 0x1e0a41bc4b7074e 0xf843ae495588a2) (w 0x27be27f85030982 0xa0c52fc1850565 0x184c46d4ad38d92 0x1a841ab4ad5916e)))) (q (q (q (w 0x25bc0dc800e86af 0x19b40dd85fa95af 0x1b7431a85b115b3 0x40456082d895b7) (w 0x198c3904add8dc6 0x1ac4375860315bf 0x2b8e01682ae95c3 0x1c2a572cad10261)) (q (w 0x1cc2573c5c30d22 0x1712574c4bd0976 0x31434b82ad02d2 0x1452575c4dd09ae) (w 0x25cc14d4aed8ad6 0x6840d3874495df 0x2bce0cd81da95e3 0x25b257ac3590749))) (q (q (w 0x1acc288496d8ade 0x2be60d28aac95ef 0x26c257dc285150d 0x26c637d858f099a) (w 0x2bf626780f70185 0x2bfe06c8107050e 0x1372580c0070f01 0x9fc1614b0388a2)) (q (w 0xb7c07f89de960b 0x1a724efc6e30506 0x31426d4b078b6e 0x2c2e2b785a29613) (w 0x2262586c1b103b5 0xb0a587c37506f6 0x7fc3e44b118d36 0x85c0ca433b8676))))) (q (q (q (q (w 0x20622d80808f93 0x13b2589c1a50bd9 0x1b242af8b1581c6 0x164e1f78592962f) (w 0x13b258cc55b1261 0x163c2244b1b81ca 0x2c7e0d182c4963b 0x2c8603a806d0149)) (q (w 0x26a552c0671549 0x24ca591c08300f2 0x1f0c19b493381fa 0xdac0ff87d48f87) (w 0xf4a593c2ff164b 0x4c4278845b0056 0x13b2594c6cf01c6 0x2cb60718b2b8a32))) (q (q (w 0x1a724b1c0fd12c5 0x1bc43874b2f84fa 0x1cba599c3211663 0x1b3c4874b358db6) (w 0x3dc07e800e921f 0x2ce60808a6e966f 0x2cee115822d0e41 0xab415a828305f1)) (q (w 0x1ef440f864c967b 0x8a44d68b3a967f 0x1d843da49ad8456 0x1ef43fe425b84b6) (w 0x142a5a0c4970f6b 0xac25a1c6df07ea 0x143a5a2c28305be 0x2a025a3c4c70a32)))) (q (q (q (w 0x1a642f64a818706 0x8ac11482c69693 0x2d3611582c09697 0x1da25a7c20d0e25) (w 0x2cc25a8c647076a 0x28043854b538636 0x22aa500c647089a 0xfc2f64b558b2e)) (q (w 0x8b41148aac96af 0x2d6e2d685c296b3 0x11ac5aec4710bd1 0x2d5e01e8b5696bf) (w 0x17025b0c30306d5 0x1d244444b638b5a 0x3fc16e4b65912e 0x131c5954b678dc6))) (q (q (w 0x2da637a87229657 0x1d244554b6b86ba 0x1cfc4724b6d8e66 0x17e25b6cb6d1152) (w 0x19b43138b6f87ea 0x2dce2d68b5696e3 0x10ca5bac4c709e1 0x19242e34b778966)) (q (w 0x1694234871e96f3 0xd741cc4b7b8aea 0x1b3c2638b2c96fb 0x2dfe246841a965b) (w 0x7725c0c031001d 0x83c5a74b838032 0x2e16336872e969f 0x2e1e26385191249)))))) (q (q (q (q (q (w 0x13c25c4c56b11d5 0x2cf25c5c4c701c6 0xd643914ae595ca 0x11342278768971b) (w 0x2e3e41486688ed3 0x1c8a5c8c5bf0e25 0x1bd43904b938aea 0x13bc22b8566972b)) (q (w 0x21c25280a0972f 0x19bc1fd84889733 0x2e6e2ca8087094a 0x2e76226844f11e1) (w 0x2e7e3e088230c95 0x20bc3344ba1842a 0x2e9619587449747 0x17ea5d3c6ef0e1d))) (q (q (w 0x2df25d4c6270cda 0x9443d84b7d8636 0xd8c1ce4bab8496 0x19c40e085fa975b) (w 0xdb63ea836c975f 0x19b428a86b70bf1 0x169a5d8c62707ea 0xc544ca4bb38922)) (q (w 0x2ede297850e976b 0xe625dcc35f0739 0x1cba5ddc31b06b6 0x4042884bbd8d62) (w 0x14521fbc6e307ee 0x2dac3c14bbf898e 0x46e08d85369783 0x1c625e1c4bb09ad)))) (q (q (q (w 0xb241614bc58dfa 0x2f1e2d685c48593 0x1b3c1a480e31689 0x20b64168668968b) (w 0x17b25e4c44f0e15 0x16b43058af908da 0x131c5a14bcb834a 0x12a42244b438a32)) (q (w 0x115c1e94bcd893a 0x3745e7c4ed09de 0x57404e4bd18016 0x111c04384a50ace) (w 0x2f562dd870a97a7 0x18025ebc36111d5 0xe9c20c4bd98ce2 0x5b45bc4bdb89de))) (q (q (w 0x2f760cf81de96f3 0x1f025efc32d0e1d 0x2ee25f0c5750ade 0x15bc3fb4bb98496) (w 0x1a544ce4be38aea 0x2f9e24685a497cb 0x24825f4c6630e49 0x120c3974beb81fe)) (q (w 0x2fbe24985a697db 0x2fc607583d90a29 0x2fce28a86b70bfd 0x2bae57583151411) (w 0x2825fac3ef0891 0x131c4874bf784c6 0x2fee377870a97f3 0x2ff61f785950a15))))) (q (q (q (q (w 0x14442a083bf17e9 0x3dc06184ef168e 0x1506263828701ba 0x3a5ffc067086d) (w 0x2fe40074c0181ee 0x1b0c36a85210a82 0xb261b082c88a83 0x17fc2fc8241038d)) (q (w 0x10dc012842e9807 0xf5e1eb842e980b 0x1c4a603c0dd09dd 0x2b8c1584c09862a) (w 0x302e0d281da95c7 0x3a606c9e70a19 0x1bb438f4c0f899e 0x304e1418bea9823))) (q (q (w 0x1b5426389630a81 0x1ec09845418a42 0x98c04280a092c7 0x2a0e1c18a82982b) (w 0x38c60bca050561 0x306e041809a9833 0x307656886bb0569 0x123420a846b0b49)) (q (w 0x3086195839e983f 0xe72611c5bb09ad 0xf745ae4c2596b2 0xeac32385c096bb) (w 0x30a622c83d2984f 0x10525aec5ad16b9 0x2d7c2d24c2b87ba 0x30b602083e896bf)))) (q (q (q (w 0x192c1dd87e31045 0x136410a801b185f 0x30ce2dd8bc29863 0x30d632383b511e1) (w 0x30de1af81a90581 0x17a261cc1ab0589 0x2d7c61dc46908ca 0x30f6413866a96bf)) (q (w 0x7e051801f0141 0xe7a61fc66d0d1d 0x6cc16a4c4184aa 0x31162c6850a9887) (w 0x2dc2623c21302f1 0x18a456c4b718db6 0x1cbc33185ea95b3 0x312638786eb0d22))) (q (q (w 0x1c6c2fc88d30bf5 0xc9c38646d18da2 0x15a4222856491a7 0x1d8440f864a8acb) (w 0x312e07781ae8ad3 0x101a626c1570b45 0x1b042774c4f8902 0x314e2b584fc98a3)) (q (w 0x2a5254fc6e1153d 0x6fc1694a95808a 0x143c240840498ab 0x183443d4c578a22) (w 0x2a642ea487b90e6 0x1d543ee83ba98b3 0xacc508819498b7 0x317e03c80a498bb))))))) (q (q (q (q (q (q (w 0x239a630c65d0e31 0xb4c0cd8a7394e6 0x318e47a835901d6 0x3196329818d0ba1) (w 0x40e2fc81030bf5 0x1102633c5b10ba1 0x26a634c48d0ef6 0x3a635c085046e)) (q (w 0x31be07a8c6d81f6 0x2af2638c4c70a21 0x2b0c50b4c738336 0xb4a561c2830dae) (w 0x16c40814c758336 0x2cfa63bc6d30c3e 0x11bc23b4c798426 0x5e43cc87f688df))) (q (q (w 0x11de1d384e882f3 0x18de31b85210dd1 0x171253cc52114f1 0xf0c2744c7b875e) (w 0x145c4954c7d8a46 0x31fe11b81c89257 0x2a9a4fbc34f13ed 0x4046384c8181be)) (q (w 0x4ec0a0812898e3 0x5062b685a28277 0x320e1958b4f073d 0x1af2642c53309b1) (w 0x322635f8c878b62 0x13b2645c6ed0d39 0xb12646c4e9005e 0xcb44ca4c8f834a)))) (q (q (q (w 0xac41438b809923 0x3132649c4f1055a 0xf142754c958ae6 0x12c42d44c9781c2) (w 0x2e1636c8b849933 0x19dc64dc3f10bf1 0x9dc34e4c9d8db2 0x328636f8b6e993f)) (q (w 0x25f2645c2771915 0x329613b8ca381a2 0x1442380c6cd0e01 0x87c0c94ca78dbe) (w 0x249636f89249953 0x1c62655c3c309dd 0xf5a656c6c70abe 0xd841cb43d7980a))) (q (q (w 0x143c2408510995f 0x1b5428d850e9963 0x32d61b083989967 0x32de276845709dd) (w 0x9625cbcb9709d9 0x95c1ce47b78f6e 0x161e07e85869973 0x32ee285804f0a1d)) (q (w 0x32f607e83fd0a19 0x1b54263851b1975 0x1c2638485c0997f 0x143423d84cd0891) (w 0x148421b895f0a22 0x11ee022804d0daa 0x145256fcadf18ed 0x1342884cc181fa))))) (q (q (q (q (w 0x1b4633686d09987 0x3316327865507a5 0x32aa663c57317ad 0x1b1c58c4cab8d96) (w 0x145258cc4c70a32 0xccc14d4cc987fa 0x333624e84389997 0x24ca667c48b0b3d)) (q (w 0x9dc6654cd18b12 0x334e25385a89997 0x32aa66ac4cb09d9 0x16c42ea4cd78996) (w 0x336e2c585a899b3 0x337636f83f50c01 0x337e2ab81610b51 0x1ba2670c3610585))) (q (q (w 0xc9c14c4ce38c5a 0x300c23d85fe99cb 0x11ee31583f50daa 0x292601c77f01e5) (w 0x1f1a673c4af00f6 0xf0c2174ce98eea 0x33ae1f7849d0c66 0x190a676c1690ba5)) (q (w 0xfc421b4cef839a 0x33ce0ab839899e3 0x143a4e7c4cd139d 0x1adc2e74cf5899a) (w 0x175465485ce99ef 0x7ca654c6a50d6e 0x194c2e94cf98376 0x33f637182dc99f7)))) (q (q (q (w 0x286a67fc2310cd5 0x6ec16c4a1b8dba 0x340e34085d09a03 0x341614186cd0565) (w 0xb72683c6530ba1 0xac2684c6dd070e 0x61c6824d0b85c2 0x7ac6844d0d85c2)) (q (w 0x17b42f4819b0cc6 0x343e193839883d7 0x2bea688c8fd0589 0x81c4e68a050702) (w 0x344e135826315f7 0x14342878401181d 0x20c49b4c0f8dbe 0x2a43a249378802))) (q (q (w 0xb0461b82c506b6 0x61c14282ae9a2b 0x250e12e89429a2f 0x34660db826103e9) (w 0x101a68dc6e105a9 0x10bc21c8483008e 0x347e36c85f89a3b 0x27125c3c6df170d)) (q (w 0x1b6430049c58dc2 0xd9c3c14d218cda 0xc40c94d2386ca 0x17b411881ac9a4b) (w 0x16c44194d278bd2 0x81c1a28bc49a53 0x32c069838a978b 0x205e40b829a9a57)))))) (q (q (q (q (q (w 0x311636d84cd1889 0x34a2696c3310e1d 0x15444984d298c46 0x3bc58f817a9263) (w 0x1ec43d687630f32 0x34c610987129a5f 0x1402699c3310532 0x34d607782c50082)) (q (w 0x25da69bc46507d5 0x23b269cc3610ae6 0xd641cc4d3b8ae6 0x1b3c0728a5e9a7b) (w 0x2536080894c9a7f 0x30a5fcc51917f1 0xe0c16940c38d4a 0x29da6a1c1b31a83))) (q (q (w 0x1b845414a778382 0x2a6e1fa8a9a9507 0x2dc2494c92909fd 0x1aec1594d458b62) (w 0x131c28c8caa9a8f 0x352e18a87189a93 0x2dba49bc065126d 0x114420a4b6f8b62)) (q (w 0x353e0bf81ee9a9b 0x14526a8c45907a1 0x143a6a9c72f0d66 0x15cc38f4d558d66) (w 0x15cc49a4d578dda 0x356e325870c9ab3 0x35761d7861315d5 0x345a5ecc1b717b1)))) (q (q (q (w 0xcf617586cd067a 0x100a68bc40b0b3d 0x13c26afc5fb0906 0x20ca6b0c6cb0786) (w 0xba43744d5f9abe 0x97c5324d638dae 0x359e379869c9acb 0x2dec232869312e9)) (q (w 0x29de3708a769ad3 0x1b426b5c289150d 0xc41e846d18c4a 0x1b1c28b8ac49adb) (w 0x1b2c2764ac5898e 0x2b0e1718ac29adf 0x3342659c4c71965 0x148c40c4cd18a3a))) (q (q (w 0x2b4e1708ad29033 0x2aea5c5c6cf1715 0x181c5b94abb8c0e 0x40e369810296e7) (w 0x29e256cc6d915b1 0x1b344fb4a798da6 0x31f63658c7c93ef 0x31c2644c6d31911)) (q (w 0x1b3c58d4c718dc6 0x2536371894c9637 0x346249bc0fd126d 0x14646754d198c52) (w 0x2f663148bd899d7 0x2ec21abc6f906ad 0x181c5ad4bb18db6 0x2f463678bd09ae3))))) (q (q (q (q (w 0x324a60cc6cf1831 0x1aa45704c938d9e 0x2be63058af895c3 0x18025e9c44317a5) (w 0x2f422fec5fd0d56 0x5c44a346018996 0x26ee2d689ba97a3 0x211a43dca8f10f5)) (q (w 0x2d5c3a242f385e6 0xa6411582ff0152 0x26e416281db053a 0xa626b9c1a504ee) (w 0x9dc6b981db041a 0x2d640ed4d73834a 0x35cc009829c9aeb 0x69430581dd04ee))) (q (q (w 0x35de0b88d738b5a 0xaf41c587f90d39 0x23ac1f083df01da 0xebc1d884fd09fe) (w 0x35e625c84d70972 0x208a6bdc1770539 0x69455e4d7d8ffe 0x35b622b8d6c9aff)) (q (w 0x360617f83010581 0x8ac4fdc9fb0bd5 0xf7c2f44d83845a 0x1af26c3c5ad1b0b) (w 0x201c2be4d898dba 0x10842764d8b8f7e 0x363e4a984f11b1b 0xb126c8cc5b09ad)))) (q (q (q (w 0x135a6c9c0ed04fe 0x6c5d24d9593d6 0x2e9626c84d70e1e 0x365e3aa877301a9) (w 0x5f26ccc20b02f9 0x5542d34d9b8f2a 0x1ca435e4d9d892a 0x19e439747298e5a)) (q (w 0x3b40778d968e5b 0x131629984c49b3f 0x1c3a685c2831a15 0xf40794da18656) (w 0x18026d1c2c30582 0x1432380c0dd0e02 0x1c7a6d2c043008e 0x1c826d3c6f30aee))) (q (q (w 0x1fc41f548f991f2 0x15dc2bc87829b53 0x12b425184489b57 0x1a8c35b84f08947) (w 0x358e31c8d62895b 0x36b6429851b1095 0x36be3b187a5035d 0x36c644986071129)) (q (w 0x1e0a5b7c62116dd 0x21526d9cb4104aa 0x36b44244db58e86 0x188c2fd4dad8dca) (w 0x11026dbc5b10376 0x19fc3474db99a56 0x87c10b868e9b77 0x36fe3aa876a9b7b))))))))) (q (q (q (q (q (q (q (q (w 0x37060bd87630f39 0x6b63d687a30359 0x1c926e1c5790e49 0x11943984dc58ae6) (w 0xe7c1ad8baa9b8f 0xf6c20a4dc98732 0xa1c0074dcb891a 0x26e26e6c2af1516)) (q (w 0x143a6e7c1a906ce 0x374626786e301f2 0x4de09781370261 0x17f26e9c1710539) (w 0x646e04dd593e6 0x174a6e0c2990536 0xf6c27e4dd7831e 0x34ac3fc4dd98af2))) (q (q (w 0xdb26edc3df07c2 0x5d414c436d83fe 0x377e17089f09bbb 0x1fda6f0c0a91b2d) (w 0x19a26f1c5710ada 0x6cc4a74de5845a 0x28ea6f3c2d3106a 0xdfc3974de981a2)) (q (w 0x37b61d487309bd7 0x34fa680c6e11a01 0x5c43af4d3f85c2 0x36de3708db69bdf) (w 0x100a6f8c57311d5 0x18742fd4df3808e 0x1fdc3f583ea9beb 0x33062008cc09bef)))) (q (q (q (w 0xb026fcc5e30581 0x15cc6bc4dfb834a 0x6940ef4d798dda 0x37ee13b8dfa9bfb) (w 0x18de36a86bf0c6d 0x36a26ffc31f0f61 0x1ecc5d14e018716 0xb741ec87569c07)) (q (w 0x174469285ce8eaf 0x3816260869c9a4b 0x3a703c0ed09fd 0xb0205ac02f016a) (w 0x131c6464e099432 0xb52705c5530d8e 0x13ec1634e0d8506 0x84410a85c29c1f))) (q (q (w 0x384e47988e69c23 0x2bc270ac6a705a9 0x267270bc27904f6 0xbea70cc1a51692) (w 0x250270dc2d30506 0x387613f89418eb2 0x18a539c3df14e5 0x3bc5424dbf9b7e)) (q (w 0x6945394a8587ce 0x38863cc87ac9c3f 0x2d260d28b490581 0x388e34f86af055d) (w 0x1d6a712c56b1c11 0x383c7044e278196 0x383e0d283611c32 0xa62661c0511985))))) (q (q (q (q (w 0x1bb43864e2982d2 0x38b61b087249c57 0xa62717c7630f49 0x12e426b4e3182e2) (w 0x12e02584049c67 0x170271ac02d0325 0xa6271bc5c5188e 0x199438f4e3984f2)) (q (w 0x145c2d44e3b8aea 0x2f0a71ec5550b12 0x15dc27e4e3f875e 0x2eaa720c3df097e) (w 0x9440f04e438ec6 0x1ed424c4e4582da 0xa2c07a8a468933 0xedc2e247b58996))) (q (q (w 0xf9c55d4a4782e6 0x1b1c5954e47834e 0x392611887b29657 0x1d7252cc51d14b1) (w 0x1c32725c7ad0346 0xb6a726c6f1063e 0x1ea43d04e4f85c2 0x3146b74e51835e)) (q (w 0xd8c1ae87b09adf 0x39565b98a289ca7 0x77c07780150eb9 0x365272bcd9303b6) (w 0x3845204e598972 0x396e34885ea9483 0x1e0a72ec1a51b25 0x3bc3ae4e5f8ada)))) (q (q (q (w 0x398e0d58a849cc3 0x399611782350bd5 0xa62733c5971709 0x9dc1cb89b9039e) (w 0x2c065808da29cd3 0x247a735c02507a1 0x32e248fc9a1075e 0x1a6c4d34e6d82b2)) (q (w 0x11c28a4ca39946 0x39c6069875c9cdf 0xfac01d804103bd 0xe7c1948e529ce7) (w 0x13f401f8de09ceb 0x28a273bc4b911da 0x1fac06a8e730152 0x39e622087f70ef6))) (q (q (w 0xe5a73dc01d03c1 0x140273ec39d023a 0x68c3ac4e7f88d6 0x11041dd8bc29d03) (w 0xdc5144e838fca 0x3a160d383e703be 0x13f4743c46d1821 0xf9c72a4e898af2)) (q (w 0x3a2e69b84fc9cab 0x394c2bc8de51729 0x1da42d34de58f5a 0x110471f83ea9d1b) (w 0x8a40d84e8f8fe2 0x1122748c1dd03c2 0xb42749c5490aae 0xb4c16a886d0692)))))) (q (q (q (q (q (w 0x772168c2df1512 0x7ec3dd486d8082 0x1bc46ad4e9582fa 0x1bc43864e97903e) (w 0x77c0fc81b09d33 0x3a6e7488d9902fa 0x1c8274ec44d0b4d 0x1e7474d4e9f86c2)) (q (w 0x3a863ac87630f42 0x68c22083a91c01 0x15dc1b08e0f058e 0x3a8e25c850108d6) (w 0x6946fe8d9903b9 0x3a963b18e010f3a 0x3a9e0ee8d9903bd 0x3aa600b840f18b5))) (q (q (w 0x2dac5d58e750739 0xa7c10a864c9ceb 0x3ab63b187ba9d57 0x15e43768e590881) (w 0x5d414f4eaf8aee 0x1fbc4164eb18646 0x1d1c426482d87d6 0x29ee1958a7a9d67)) (q (w 0x215a39ac73510a9 0x3ade4268eb58e7a 0x215a75cc27d0f61 0x215275dc84d0e82) (w 0x1e9c74d4ebd8e8e 0x3afe2d787f90f2a 0x3a625f4cbe90bf9 0xf6c3984e998636)))) (q (q (q (w 0x1ccc42b47318762 0xf940d087829d83 0x39ee00b8e7a9d87 0x17fa762c74910a9) (w 0x2e3416b4ec7838a 0xb5a5c6c6a90dd6 0x4c5c14ec986e6 0x1d6a765c2bf1707)) (q (w 0x640f04ecd819e 0x189c6904ecf8026 0x3b4e76088549da3 0x3c23a5c74b1099) (w 0x39d45d5811d195e 0x39d6054884516d6 0x1c9a76ac03f0eb5 0x3b5e21f86f30cd2))) (q (q (w 0x39d276cc3a90881 0x2a43b187590efa 0xfc26b801b1bc2 0x241447684b909fa) (w 0x8d43d64e758522 0x30444758b33066a 0x9343d64edb932a 0x1d2e3a58e749dbb)) (q (w 0x3b5a73acedb10a9 0x3a9c398819d057e 0x20bc1d783a907be 0xfc3b1879d0716) (w 0x3b5e47684b909fa 0x37843ae874b1ce9 0x135c27e801b007e 0x241425c88ed0152))))) (q (q (q (q (w 0x34c713474b8522 0x39d610781e09c4f 0xea43988ddb1acd 0x3b6e06584b9075e) (w 0x3a8600d83af1d41 0x69476fc46d0cd1 0x9f437a82c10e4e 0x3b5a393c1fd06ca)) (q (w 0x3b5e25c84fd081e 0x202a3a5c74b1081 0x3a42405c1711d56 0x36fa748c40f07be) (w 0x5ac2ec4095812a 0x24122ecc17104ee 0x12e427e803f1c4e 0xd9c3d64eab91da))) (q (q (w 0x14a770c8eb0662 0x3b8442a40538106 0x20bc39385d90532 0x24140698d2b0eba) (w 0x1d2c755827701da 0x23b427e803f1d66 0x2a4766474b8972 0x3b8e00d84d69d9b)) (q (w 0xfc7668ee59cee 0x3b3647684b909fa 0x3b5c232844d092d 0x200426b859f02aa) (w 0xfc6f0838b0b46 0x23b405484b909fa 0x12e44828ee31d9a 0xbfc391474b8e96)))) (q (q (q (w 0x8340ed48018dea 0x3b361b082bf0672 0x26e4392819d1dbd 0xa647708ecd1bf6) (w 0x20bc3e387270bb2 0x24140698d2b0eba 0x269c755827701da 0x12e427e803f0e96)) (q (w 0x16c468f472791da 0x200a3a5c61d0cda 0x1b7416e4eab8f82 0x94e1298edc9d9b) (w 0x3b5e467855910c9 0x3b7632786330ba5 0x94c1148dbf03b9 0x38e276fc75d0f5a))) (q (q (w 0x103c7504e39863e 0xc843884ea187be 0xddc4214ee78de2 0x77a774c8451082) (w 0x3b7c0ed4095812a 0x17940ed4eeb95e2 0xce437b820d0d3a 0x1d743e38eeb0662)) (q (w 0x1bde054875a8673 0x1c9c75b4eed807e 0x3aee75d88449ddf 0x3bc60ed819d0f59) (w 0x251a779c19d03b5 0x3bc277ac0d302de 0xa6419183171756 0x3b6426b4ef784ee))))))) (q (q (q (q (q (q (w 0x3be622887129db3 0x1eb277dcd9109ae 0xc0c34e4efd8456 0x1bbc08d43038582) (w 0xb0208dc4b9174e 0x345c26b4eff93fe 0x167a780c4b909fa 0x2a40698c5b089a)) (q (w 0x13f401f84d909ae 0x3bbc78088ed0972 0x3c0e3938ed29e03 0x3c1601f801b0ded) (w 0x3a942d081551b7d 0x345c62d843b089a 0x6c01f8e771e0a 0x23b405484d709fa))) (q (q (w 0x3c044828eef0972 0x36fe25c8ee49a2f 0x1d8c3ae8ef70eb5 0x23b425c84fd007e) (w 0x76c6c082529cef 0x2b3c76888dc9d4b 0x3a940cd874911ca 0x34dc2d0815b108a)) (q (w 0x3b5413b8d730532 0xf644d385b50e4e 0x1d743c88d2b0fe2 0x136406980cb1cee) (w 0x5c427e88ed007e 0x12e477784d71342 0xc7c5d345a19a2e 0x119469b8eeb0882)))) (q (q (q (w 0x2b9c4d0859f0c92 0x32c3f885a1186a 0xfc26c80d31a56 0x12e40b888ed09fa) (w 0x371a2d0cd171dde 0x36fc2cf83b70236 0xfc7818c3509ae 0x12e447680a909fa)) (q (w 0x16844828d171dde 0xea41f087308237 0x1c9e01d886c8b43 0x2152398c03703b9) (w 0xf439847918e66 0x3aca393c7270a02 0x3b4c08d87318ae6 0x1d24450486d90aa))) (q (q (w 0xa6a68bc8550e8e 0x9e47754d4b9a96 0x371e07685009ae7 0x37ec2f782350cd5) (w 0x1a746ed8803034a 0x10fc21e85351d06 0x39de41784b904ee 0x1e0c02d8bab17b9)) (q (w 0x1d825eec98d0f82 0x192c0ef881f0496 0x11ac2808037007a 0x3a442804bdd97ba) (w 0x1c442288c5b0eb6 0x1d643d082930d2a 0x34c25c82950e4e 0x241425c84d70196))))) (q (q (q (q (w 0xa56228864a8527 0xc9c6998e918e26 0x14d434e4ea5904a 0x14042d08ddb1da7) (w 0x12e406580d30eb6 0x16c43368df49bb7 0xce47004df58db2 0x3bec2808297063e)) (q (w 0xeec21d843d0eb6 0x1f947578ea51bb6 0x32c06989a71a56 0xa4e48284b90526) (w 0x2e9c389845117b9 0x1c4a19cc4b916a6 0x1f8c4118bdd8c96 0x140401b841b0776))) (q (q (w 0x34c6c5846b08ce 0x12e4393829702d6 0xa5c4ca8ba71df2 0x241425c82930e4e) (w 0x2e7a6edc11b10da 0x15c42b6871308a2 0x1c9c0b582971bb6 0x46c43689050526)) (q (w 0x3c428042938972 0x1c220878108d6 0x32c06984b91a56 0xf8402d8418800f) (w 0x1e062bc8eba81e3 0xa4e25c829309ad 0x35c434e86491ae5 0x14d42808e010b5a)))) (q (q (q (w 0x1c3ad89a1087e 0x1c9c48280d30196 0x12e4149817116a2 0x17ba149c86d0236) (w 0x1d8c73b4d73834a 0x34ac7578ef50196 0x12e413b8d35120a 0x94c77987b09bb7)) (q (w 0x1c4c0ad8297063e 0x113422885a71a66 0x203c13b84410afa 0xa640b58bdc9cef) (w 0x76a5eec43b04ee 0x1ec40ce89b90456 0x1bc45ee82970662 0x11c46b987f90d3a))) (q (q (w 0x3a946ed8e7708d6 0x2094757878d09ae 0x34ac3aa87630eba 0x269c08d89050196) (w 0x9dc69a8ef510da 0x26e24d3c2930972 0x1ec40ce893b0456 0x32c18f83310ec6)) (q (w 0x269c0b889470532 0xa4c13b8ef51a6a 0x3a6a149c4b910da 0x269e2808a93081e) (w 0x1e725eec79d1d29 0x106c75383bb0fc6 0x119c2808037007a 0x14026edc00108d6)))))) (q (q (q (q (q (w 0xf8402d8ea7007a 0x376c3e0898d0f3a 0x1e944d34e778002 0x14024d3c0a90f3a) (w 0x6c25c875b1d42 0x3a5274dcc5b1d2b 0xea473b87c1134e 0x26344d3c4b90036)) (q (w 0x15cc7604ea18036 0x3aee30e85ce9d4b 0x772582c0ed1609 0x364c1c5801d002e) (w 0x6c2d08e009dcb 0x3bbe01d8ea68b43 0x3bbc2804ef38346 0x1e5c3ac80ef0346))) (q (q (w 0x1f9c0d283ea9ddf 0x1e7c3ee8ef31dca 0x3bce21e8e830776 0x3a8c16381a30715) (w 0x3792751c361160a 0x1d8c73e824b04a2 0x3a8c0778d9f0eba 0x12e400d8eef104e)) (q (w 0x37967078361160a 0x3aea751cdf510a1 0x1c1c4364ebb8b62 0xc0e13e83029def) (w 0xb025b0cb610d39 0x17b43358699046a 0x110277dc1a51ae6 0x365c1c581571d3a)))) (q (q (q (w 0x2d845824e9d8036 0x3b941c5819d0156 0x39dc5b0c7d90036 0x15c42208de30fea) (w 0x1402772c56d0ae6 0x34d46cf8b611b52 0x169c34a8691023a 0x114442a8e590e26)) (q (w 0xa4c25c844d0752 0x46c2b985711dee 0x46c25c8ee50036 0x8445864da98526) (w 0x1e9c19b81f9169e 0xfac3f487f10f8a 0x5f23e2cde10a02 0x844586c7770f36))) (q (q (w 0x1f14002872701aa 0x1c4c2d386f1023a 0x3a8422684511cb2 0x12e46d4886d134e) (w 0x46c2b685710526 0x84c0be47c58036 0x12e43e284d69b53 0x192c77387ae8f8b)) (q (w 0x1de4412869d01aa 0x1e7c3cd820b0b5e 0x3a9c0ef87950f3a 0xf8402d8501007a) (w 0x1a723d7c727000a 0x1f743f185af17ba 0x1400d87af0776 0x14d475047af8e4e))))) (q (q (q (q (w 0x46c25c8ddb0f5e 0x3afa3d7c86d0526 0x2ac280869d081e 0xa4c25c8e950152) (w 0x16bc34e47e38036 0x36441dd80ab0fba 0x12e475085350fc6 0x1ebc00d82930236)) (q (w 0x16bc37b8e7e8b5f 0x12e400d811b0f5e 0xf401b8ea68b5f 0x1c9c6cc8e730a02) (w 0x1bdc1f585008f5f 0x20243cb87ed0f5e 0x11444eb857d100e 0x16bc21d843d0752))) (q (q (w 0x21b4149811b0972 0xb7c42145af8036 0x135c3e285ae8fc7 0xf847794bdd8972) (w 0x12e40778e770a02 0x192a6c8c2930236 0x14d43858ba7042a 0xe2c41284410236)) (q (w 0x46c06487811b22 0x1e0600d8bdd0f8a 0xdac0fd82ff1ab5 0x1fe43fa87d91042) (w 0x1fe66c585350d3a 0x26544eb82151a45 0x2c140ce87f90aee 0x36446cb80ab1b26)))) (q (q (q (w 0x1e046cf850108d6 0x1f14149811b0972 0x3bdc42a801b17ba 0x1fb43d78b608f03) (w 0x202440787970ff6 0x1ebe00d857d100e 0x1ebc3fcc9d710a9 0x10ec21e83a908a2)) (q (w 0xa4c08d84b90f02 0x135c5ee87c51dee 0x1bc459747818972 0x1c3c19a864a8f5f) (w 0x207c5ab86910e16 0x26343de838b1526 0x47438947c58882 0x1f1422684510b4e))) (q (q (w 0x46c2b685710192 0x1f1625c84d70036 0x1dec54980a901a9 0x203e00d8441131a) (w 0x1c9c742879b1b31 0x12e406a8d970eee 0x9240ed479b8526 0x208615683a502d2)) (q (w 0x22640cd828305a1 0x2c3c3f1873f1042 0x1e6c72e8841108a 0x169c3898151062a) (w 0x1f14407844d08a2 0xa4c25c84d70036 0x15cc2b88781018a 0x3bdc42a811b0ada)))))))) (q (q (q (q (q (q (q (w 0x1f1639f885685a3 0x11ac6ed86f70a01 0x1f14422480f8876 0x1bb472c8ea09043) (w 0x135c41085770af2 0x2266149811b0972 0x2cbe6b984711df5 0x11ac1ef8ef30af9)) (q (w 0x209c40382d1165e 0x46c1c58eaf1dde 0x2a141498b8309ae 0x22643c081a51b26) (w 0x241477b88550972 0x1e0607d82d285a3 0x1f9c44cc1a11ce5 0x14043b6876b0f52))) (q (q (w 0x76c0f086f700c6 0x22640ef4a858e4e 0x1405480630a02 0x1d843b8877901aa) (w 0x5f43ca879d0fce 0x5641958395150a 0x11442d3871302ae 0xa4c75089a7089a)) (q (w 0x2d4c08d856d0ae2 0x12e426b801b05a2 0x3a7464183388ee3 0xa4c0648157065a) (w 0xb4408d856d0ae2 0xce625c84d70036 0x3a723f3ce5d0f35 0x226658282c70346)))) (q (q (q (w 0xcac0f08da90e25 0x1e0c3cc8bab081e 0x15c46f187c1131a 0x1c4a207cb530ada) (w 0x113422885a70722 0x140444c835f081e 0x6c3b883391b3e 0x12e42b8856d09ae)) (q (w 0xce616882930236 0x1c4c2288e771d35 0x33c19684d7174e 0xa4c08d84b90192) (w 0x6840ed440f85a2 0x1c4c19587a902fa 0x201422887971756 0x16bc2be8d8b100e))) (q (q (w 0x2d4c19c82930236 0x12e416884d70036 0x1c9c58680d48ee3 0x92c0ed4899800a) (w 0x17943cf87b31b52 0x1404549869d1d06 0x2fec05480ab1b42 0x1dc43cd843d0a6a)) (q (w 0xce4149811b0b5e 0x135c00d8b53081e 0x6c40784b905a2 0xa4c08d84b909ae) (w 0x14042358d8a881f 0x39f415f81da8b5f 0x14043ca8bab1b52 0x34d423587550ec6))))) (q (q (q (q (w 0x1c4c40386950afa 0xcb47778ba70e1e 0x12e406480cf1666 0xce416882930236) (w 0x3b4c2be4771881e 0x7fc3d688090fea 0x365c0558d93033a 0x367c280846b1132)) (q (w 0x1c4c2288d8a8afb 0xce42be832b174e 0x140423587e716a6 0xa4c26b801b1b3e) (w 0x12e4168840f0ee2 0x3a8426b43398236 0x15e42bb82930972 0xce43768e590236))) (q (q (w 0x103c6f284d6881f 0xa4c08d84b90672 0xb4625c84d905a2 0x21b219cc35f0f61) (w 0x9345a042d185a2 0x77c01b8500849b 0x169c1268e73081f 0x1e0c389819f023a)) (q (w 0x391c393816d0b7e 0x15b46f187eb0eba 0x1a72126cb330ae2 0x16fc2db87271d5a) (w 0x215a2bec53517f6 0x11ac28080eb1dd2 0xa4c126857d1b16 0x2d4406780c90236)))) (q (q (q (w 0x12e426b82d11342 0xa04583424d9666 0x9343768eaf13ae 0x46c25c84d71666) (w 0x93606482d10526 0x1e0a140ce11066d 0x19242becec31aea 0x1bc414087130b7e)) (q (w 0x14046fb85ad0d3a 0x35400280a90156 0x378c22087750f9a 0x135c1db83af076a) (w 0xa4c25c85710ada 0x1dc612682d10236 0x1404235857d1bed 0x16fc32487271bc2))) (q (q (w 0x2e9c38787130de2 0x26845a882930236 0xb4425c84d7076e 0xa0637882808afb) (w 0x1c9c34e80ab1b2d 0x14d45fd85bf0b6e 0x1f2c140870a8f37 0x1c9c3bc85b90b7e)) (q (w 0x140405486f701aa 0x15f43cd8d8b08d6 0x1dc4126811b0526 0x12e426b83b716a2) (w 0x2ac34e428185a2 0x275c3bd85b701aa 0xedc14086ed1d5e 0xa4c08d84b909ae)))))) (q (q (q (q (q (w 0x12e426c824d05a2 0xa0605485ae849b 0x16be118822f1595 0x21123b8c7610f85) (w 0x1f2e42687c38ea2 0x77c11a8e6d00c5 0x1ecc00281a1155a 0x2eac19580d51cf2)) (q (w 0xedc2be876f0eea 0x11043e089a116a6 0x15b426b89051bc6 0xa4c08d84b90ae2) (w 0x103a3b7c2d116a2 0x1d845d5846b033e 0x365c3b987790f7a 0x2c1c4eb419f81aa))) (q (q (w 0x67c05582810dda 0x15f41db832b0f36 0x12e448284d716a6 0xb445a882930236) (w 0xa06126819f8ede 0x39f40ed822f0f59 0x19243938edf0eba 0x1c4c06480cf0b7e)) (q (w 0x2ccc48289a109ae 0xb4425c8281065a 0xbfc388424d849a 0x1f645b0836b0b6e) (w 0x37dc74785350aee 0x364c582819d034a 0x268426c8b51000a 0x12e4168824d09ae)))) (q (q (q (w 0x77a140c11b08d6 0x9f4163816d1dfa 0x34d40d187270076 0xa0406a8d970eea) (w 0x135c1db8d9f0a02 0x93414984b909b2 0x348c6c5428185a2 0x103e76f8ef08527)) (q (w 0x1d742db86490f5e 0x103e3ae840e8a6b 0x103c34883350e21 0x1c9c29a8ee70b86) (w 0x16fc5fd87f6881f 0x33c207875d16a2 0x268426b84d90192 0x93416884b90502))) (q (q (w 0x2541158efe8a6b 0x11cc389811d023e 0x1eb40ce853508ce 0x1ebc0b6811b0eba) (w 0x33c20785bf0b72 0x135c4d084d90192 0xb4412682810972 0x2544ff8d34812b)) (q (w 0x324067840f0b7e 0xa0426c89a109ae 0x256168824d0972 0x33c1968b91081d) (w 0x268426b819f0192 0xb4412684b909b2 0x2a0204ac855012a 0x46e0e082630ce2))))) (q (q (q (q (w 0x20fc04acef70129 0x9360388430833f 0x36e2140c3871a35 0x241413b83b51a6a) (w 0xb4625c884109ae 0x34d2207c73f1089 0x14d6695847384ee 0x61c31a86cd18b1)) (q (w 0x18d40c18d068afb 0x1dbe6998dc08e23 0x1e6e31a818319f5 0xad23ecc0370835) (w 0x174c35c86451812 0x1a7c49f47e78baa 0xa144a5872e900f 0x395442848098d6a))) (q (q (w 0x21b6695880f909e 0x1cbc3418d1d110a 0x13d429583a7170a 0x14d2442c4d50dca) (w 0x3bc5a545358972 0xd7c582839d0eba 0x24fe64187b09133 0x81c68e82fd159e)) (q (w 0x2e1439786750d06 0xe9c40482b10d42 0x9f43d949a7900e 0xe643ae820d1a6a) (w 0x269c1ac8b05073a 0x378c22087c11132 0x13d4245844d0b3a 0x135c2b685710ad6)))) (q (q (q (w 0x190421c49a78972 0x20e442380710966 0x169c42781591342 0x2632540c4d7074e) (w 0x198c542c8b1155a 0x140439784390816 0x66c0dd81e503ce 0xdfc16a80eb0d42)) (q (w 0x210c1418ab71a16 0x2a04245844d134e 0xab42be880702fe 0x3142b685710ad6) (w 0x12e426b801b074e 0x13d4295819f120a 0x79e2cd84d50dca 0x11cc06582770edd))) (q (q (w 0x21541688841064e 0x15b42b880951086 0x2732168c4b9120a 0x16d444286b51886) (w 0x3ac280840b131a 0x1b7400d84b91bce 0x1dbe22684410916 0x1ac456c886d1081)) (q (w 0x11043b7879b110a 0x1b741d3848b089a 0x1144549898c8edf 0x21446f3871301d6) (w 0x16d456d879b064e 0x1dbc54088551082 0x15c42b582d1070e 0x135c00d83a70ada))))))) (q (q (q (q (q (q (w 0x14ac0cf89050972 0x166c26a86e509ea 0x2b3c2048b4085a3 0xd6c3d88c8304aa) (w 0x6c44c839f0732 0x135c22687c1120a 0x3474542476f8972 0x1cbc20586630d06)) (q (w 0x6ec075828f0a02 0xb5416b819b0366 0x113424583a709ea 0x210c69e86dd0506) (w 0x11342ce8de30ede 0x15f40f38a81062a 0x15b42b8856b05a2 0x135c00d83a7018a))) (q (q (w 0x14ac0cf89050972 0x166c26a86e509ea 0x21545a9893e83cf 0x378c3e088431132) (w 0x15b42b8844d0b3a 0xa3e25c84d70036 0x61c31a86cd0fcd 0xb841478a8110aa)) (q (w 0x135c1d38905018a 0x13d4295819f0972 0xa3e2cd84d50dca 0x2b64420880f000d) (w 0xae42b588850d62 0xc9c62442d18dba 0x140442a8851007a 0x2634420840b000e)))) (q (q (q (w 0x110416885b515b6 0x15c42b5848b089a 0x12e426b801b0ada 0xe1c36e82b9033e) (w 0x166c14782f5120a 0x1e1c681e70dca 0x191434a8e290ba5 0xc9c38982d18e1e)) (q (w 0x215442086350afb 0x79c14780071502 0x13d426a819f0a56 0x1b9425c84d7074e) (w 0x192438940078b36 0xa3e03a803283cf 0x2082341c3270e25 0x1a5414c4007800e))) (q (q (w 0x21044e388548edf 0x203e170819e8fcf 0x215a436c9c71081 0x1cf44264007800e) (w 0x1e42b8007110b 0xe5a44cc62319b1 0x24fe14c8dc10416 0x269e18b83230f61)) (q (w 0x1c3a540c8250c95 0x2ade2df8a858ede 0x2b3e4888cff1575 0x2b6631a864f0ba5) (w 0x1402003cec1000d 0x3444204adb87c2 0xe243964b07907a 0x3bc56d472d8db2))))) (q (q (q (q (w 0x1b340c3889895b7 0x2c36042809a9133 0x2cbe1308269040d 0x4ac03c8109040d) (w 0x5ea095c3450262 0x61c6ef4b618f2a 0xdf41034b838d9a 0x16b46934b918706)) (q (w 0x1cde39b885497bb 0x102c41c824d108d 0x167c1d381590916 0x14ac25c84d70b46) (w 0x166c26a86e509ea 0x67c20784fd07b2 0x389a003c0070972 0xe6a126c4fd007e))) (q (q (w 0x17d441e439b96b2 0x14ae37785368817 0x1c62003c0071109 0xc8c6ee465f8cbe) (w 0x1e003885696b3 0x6ba604c2831a01 0x364c5828c49845e 0x336608e899498b3)) (q (w 0x3b142b985a31b7e 0x211267dc007108a 0x33ec4824cff9d8a 0x34763a8884c99f7) (w 0xb5267dc84519f6 0x6e43c04d278d72 0x24045c889688f03 0x3241c58ed892d3)))) (q (q (q (w 0x1e9c5d14d3d819e 0x8c40208ba3835e 0x140447c82c70bce 0x1c1b085790972) (w 0xec46f648f9812a 0x179c1188ba29ab7 0xd843928e0908da 0x12e427e803f012a)) (q (w 0x310a5d1c00711da 0xacc5028b910d3e 0xa0c0c288e9056e 0x284463789689887) (w 0x25a63648ad31a16 0x16dc34e80ab0f75 0x6c4c68b5313ae 0x20f23ddc7c10dda))) (q (q (w 0x135a569c00f1886 0x15e42bb84b90f76 0x1bb467d8e59120a 0x34f45694c43800e) (w 0x67c62183e1120a 0x12e428085790aee 0x210c07d80f5000e 0x311a569c843101e)) (q (w 0x16b42e285c10032 0x12e43dd884f10a2 0x39642bc8577012a 0x33ec757879f0dda) (w 0x203c6048d0d000e 0x210c5698905033e 0x1eec54988508f77 0x2b4c421880f1812)))))) (q (q (q (q (q (w 0x3a3ddc4b9033e 0x25a442a4ad381ea 0x82c1cf49698506 0x210c40789689887) (w 0x2f723ddc19f0f76 0x1e9c427885116e6 0x13ec00380951d5e 0x1eec0758c091a1a)) (q (w 0x25a40cf8843101e 0x2560cf8843101e 0x3abc1c584b91dc5 0x23e40778361160a) (w 0x13ee0038cfb012a 0x24123ddc5b110a1 0x61c76e44fb89f6 0x211c22083b5109e))) (q (q (w 0xe9c00d8d5b0716 0x15dc0cf84b909ae 0x3bc1b08b050af2 0x23e427d8855000e) (w 0x256482809519f6 0x25427dc0c51209 0x23ac1b18ba4812b 0x13f401f8b6b0dda)) (q (w 0x23e600388ed0972 0x23e25d2c2350cd1 0x23b425c84db0152 0x136c062896891f3) (w 0x67c421880f0972 0x67e67d809511f2 0x23b425c8f0509f9 0x2e8c4828095033e)))) (q (q (q (w 0x2564208cfb012a 0x2b2a0cfc2130531 0x278c103480f9ca6 0x2cec1cb48f99722) (w 0xa443f387ca93c7 0x1c37687070ae6 0x1cc400347cb812a 0x23b2398c7cb10aa)) (q (w 0x12e426c8731049a 0xd94770424d812a 0x359a3e5c8eb132a 0x34dc1dd84410b5a) (w 0x345c2cf8465089a 0x24545d18edb0f96 0x1d743f287f10e62 0x136406580d30a6a))) (q (q (w 0x12e4239827709ae 0x1e1268095000e 0x8d404ac2150ee1 0xac44808a54849b) (w 0x1cc603e81268a6b 0x27e23e5c6710bf5 0x30c15847e782b2 0x30e14380d9020e)) (q (w 0x6d613081b503e9 0x105248ac32d0e25 0x19459149f9889e 0x2c8e11c814c94ab) (w 0x17ea5d1cd510ba1 0x38025eec7210cc6 0x1b4c6714c478082 0x17440178d5099c7))))) (q (q (q (q (w 0x1d3c4224cfb8baa 0x34642128bd89a2f 0xab4142893c9a6f 0x34f6502893d8562) (w 0x79a52ac26714a9 0x19f439741e78656 0x19441e085d28cfb 0x359e2d886d09aa3)) (q (w 0x278a670c27719c1 0xe9c58449e386c6 0x35d633185fc9613 0x18ec0c483c70ba5) (w 0x2bbe00e8aee9b17 0x364634f86ab0ba9 0x311a6ccc159092d 0x140447682c508d6))) (q (q (w 0x1f7c0074c478972 0x72e11b81ca9b53 0x2c9a57ac31515e9 0x120c6f94db9845e) (w 0x376e745859e9b7f 0x10ca6eec38305b9 0x4a26efc05507b2 0x359c42b4de58216)) (q (w 0x1e8c6f14d67909e 0x20cc21281f49bc7 0x6ac3a244258376 0x20ce1ec8d748e8b) (w 0x5ea6bac0870145 0x379e14d829d0646 0xce26f6ce2102f5 0x1f2c103433986b6)))) (q (q (q (w 0xb7435c82891c03 0x106a710c6e11722 0x15842244e29892a 0x5be0b785d88ac3) (w 0x17f22ecc4951539 0x1c46b24a9d8cde 0xf1c0c885d49acb 0x391e3378448878f)) (q (w 0x13646ed8d2b0fe1 0x156443b4ddb8972 0x156676b861510b2 0x395643b8615119d) (w 0x213a506c6c51419 0x11b42d04e5d8c2a 0x39ce327884e8b43 0x25aa73bc2751505))) (q (q (w 0x16f600389470b7a 0x2a7273cc7491089 0xf044da4a9d87e2 0x29961318a64936b) (w 0x326a73fc74310a5 0x35ac1034c9b8cde 0x2d6e3058b5a9ad7 0x37ea741c63d108d)) (q (w 0x5640314e8586c2 0x76c5c88c7480c7 0x1bec2a7871898eb 0x3a2e0cd88328a9f) (w 0x81a1c0c3811235 0x1ac437e891b975e 0x3a565c8814c9d1f 0x1f6a633c61d18cd)))))))))) (q (q (q (q (q (w 0x123c2d247db9722 0x269e3b189a69d37 0x1c6432e8b911ad5 0x3a760b782989ad7) (w 0x3772717ce2f0361 0x5ac14c4ddd8382 0x37763708ddc9d43 0xc4c060854309a5)) (q (w 0x77a060c289138a 0xac040431380b6 0x150e1418d3e8103 0x382a5b7c6df16dd) (w 0xb846044d3f8a2e 0x35463198d509813 0x26ea54ec6271539 0x58471e49bb8c16))) (q (q (w 0xf1e36683c69c17 0x326a5d7c6e1175d 0x183c6fe4c9b8c4e 0x37ae36e8dea9bfb) (w 0x363a5f9c6df17e5 0x18540ed4d8f8d9e 0x202635788089c7b 0x10924b4c2e112d1)) (q (w 0x6a46c144258c5e 0x2e3635a8b8c9b07 0x2e5262cc00518b1 0x1b146b54ea786ca) (w 0x1b241a9892c9ad7 0x10ac21481b49d5f 0x81c276845907a6 0x2410f8195050a)))) (q (q (q (w 0x1aec27885cd1926 0x157c15886b50e32 0xd4c07182ad0d92 0x10a63048d86836b) (w 0x2952215c03b1d51 0xccc6f444f182ba 0x29561a28d6a8b9b 0xb72649c4790bf1)) (q (w 0x1c626b5c6a90d6a 0x2a8c47c4d878d62 0x42c0a44aa39722 0x3afe0ab883c9d53) (w 0x10e2761c1571969 0x19f2769c0230062 0xc2a33ec5990712 0x12cc6b2430b9646))) (q (q (w 0x2cbc0d981f49647 0x1b2468583431202 0x24f6480893c8687 0x714103818b001d) (w 0x42409982dd1bba 0x4bc0988135020e 0x2b4656886e10506 0x25d400d8eed09fd)) (q (w 0x156426c84d70ae6 0xae400384b915a2 0x15661a981171cfe 0x2cf2439c81510e5) (w 0x39e41c683530ab2 0x156673f86e50d92 0x16c4568ca230b9d 0x12e42ac864f165f))))) (q (q (q (w 0x39fc36480070c0a 0x21dc30788d08ab3 0x3596307885090ef 0x1c2ac8ed7907e) (w 0x185443245599cfe 0x1c72a8c9510b2 0x193c3648b2e9cab 0x21643078866965f)) (q (w 0x39545978877192a 0xbec30284b90ab2 0x1b9473c838d05f2 0x20fa2acce7f000e) (w 0x13ec2ac48599cba 0x21e22acc73310ae 0x21ce40a88730c26 0x21e673f8859000d))) (q (q (w 0x21f643e860f11bd 0x376a2acc7470ab1 0x2cbe25c84ff007e 0x325625c857312ea) (w 0x25d47048e8b0e49 0x326c2244ddb8ae6 0x107c22983d09cab 0x135c2d08904883f)) (q (w 0xd84076896d0e4a 0x13fc4ba803f112a 0x168625c8e790ae6 0x376a24dc49b19b5) (w 0xe9c7194cdb86c2 0x193c36285b10b9e 0x1c30288791db3 0xedb9cfe))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(15,7674638256168252850309),(37,1035941177416278159),(41,7305658333200229924999),(49,653661659850430338636724617220),(64,108313439338637),(71,113260906021007),(74,32945590042491546430193692),(90,108312298430598),(96,41543324348218522390642658449754120375),(97,6936804533562567213203),(116,116558702747783),(120,3837314620635906121735),(129,9187550532977523703905),(134,9224371956933029240979),(141,127005875363985),(149,76472675441732034132869265),(155,8228238752157111845004),(157,8228238735114278961292),(160,53332421566496),(183,314454301432251563378183651334),(188,222852783928990245327164710916),(207,490925348289396781),(214,17531416839961858464342022),(218,1139527816062607517),(229,1035927981732978822),(243,68726255263789),(244,833265998501306502),(245,42374132388109499931057606114581168198),(255,220455974060076),(290,131401304367238),(294,274855634311405921422960656412),(297,1783457341564592145),(301,2361444477154332344336),(320,9408879910273146044582),(327,59243416400319521383055493),(329,237713202851774116047855476780),(330,1639370194458026028),(336,292763116058705949),(342,846777897163456660),(347,828761848849604741),(356,572008834085085206),(360,70126147029208504864309301),(361,855785096552431766),(365,9076653869361651949718),(371,9187442420738211446838),(374,436900845800923153),(376,4095636601008770613294),(377,109960826789897),(385,441397847418920998),(388,83023128215684),(389,628940642424331268322118254734),(391,9076897086833086128283),(392,292766963879641105),(393,3837251556495415623687),(412,1819489987813892140),(413,37478951172067865758367772),(414,1031430430090764457),(415,106115557081245),(417,626467784365166144965158535304),(418,139100905914525),(421,3219781),(427,77078282130749907755303060),(438,4648863265240792809516),(441,106115691372716),(443,1148524020133961878),(444,12953575596),(447,140200551833772),(448,17114325164),(450,9298023808193663434908),(453,224851335888900),(461,257522661737749244834262409248),(483,8560320698774204096645),(491,574473094970082798742581878982),(507,7969961829224622252167),(517,99515802632220),(519,2089024),(527,954878033323925636),(530,571996610465446166234165280937),(532,495452590638293065),(533,3689691127350883926025),(544,224306412503116),(567,38387453479846891496267846),(569,391858251249393671),(570,968384434159108228),(571,9003002018649834405957),(573,75264155684704446714396840),(588,3542180230654153293840),(589,8302025743848468717728),(593,123709689569425),(598,1022438075987951764),(610,14757823148216879308818),(629,990910679573102740),(632,779215654804922503),(633,9261364524272049627284),(637,9999933525),(642,571992890495377446),(646,999917878962077846),(649,1013428127551529110),(661,563001636575395866),(666,4949383369999090273135759551856788),(672,1121514519011074229),(673,959367338091946117),(679,9335151509363181977757),(684,1139512421825306709),(688,1139532216391024797),(690,1135030266232471708),(692,4021840609816753848364),(702,8560320682276428455989),(707,9408852906269715611783),(713,9408812373322977894601),(720,626467179828217116341058592853),(727,69827377356839),(734,36573732677505322381123604),(742,68725181423645),(745,1062977070777794724),(748,3837359656632179826705),(761,74357940746170613403664532),(762,99516339626118),(766,1071984270166769830),(768,8412688192242479177875),(795,1121522215726686392),(815,76473782561661419192287405),(830,1148555360443424943),(833,68726725025845),(872,140204444541154),(883,136897586798645),(891,243207025671061508),(896,65289853472986468395065491),(900,37783470230429187420225597),(904,1099004218327802025),(915,3837314625581896466439),(916,9408938487307757568178),(917,743151116342337574),(918,1148555359436914863),(920,56825896815999337094086789),(922,17114603644),(923,17114341500),(930,255033179546521786635035754500),(933,140203236565190),(938,213856219611140),(939,609126650398519927660924878935),(940,216055242866692),(941,243207025469734916),(942,218254266122244),(943,46732801245204),(944,213858904293420),(945,222652312633348),(946,3318039),(947,7748447747163028619411),(948,468429892288651341),(951,67623992074276),(952,19345063877848428137775132),(954,3252501),(956,3318037),(957,3350805),(959,3252503),(960,855785096552456327),(961,3320765255823988736044),(962,3350807),(963,3219739),(965,3318043),(968,2089084),(969,3318049),(971,3219749),(972,3252517),(973,125907236135081),(975,3350821),(977,3252519),(979,3350823),(980,216057927548972),(981,14646976032994075500562),(982,217707194990636),(983,563003834994483255),(984,222105241501740),(985,224854020571180),(986,117110270566547),(987,14462468055461750177808),(989,15369789542),(990,213861052039244),(991,216060075294796),(992,222657145061452),(993,1843264),(994,1581182),(996,1026918033095172228),(997,9076843046387410395302),(998,3350845),(999,3187007),(1004,3837283095438648598535),(1005,1040432681274671254),(1007,9076694401758298259591),(1008,3252549),(1009,106115288703030),(1011,53331213426705),(1013,3252551),(1014,3285319),(1015,3318087),(1017,14647120165776485146642),(1018,218259904036963),(1019,217709342736460),(1020,16912474220),(1021,216060880781411),(1023,3318097),(1024,69825297096763),(1025,222108194734179),(1026,3318111),(1027,1112492474403037332),(1028,9408839381174900383916),(1029,901257829137542566309928443924),(1030,3984965149812410720297),(1031,14905541237436853002284),(1032,3837377668281373466665),(1033,959377234770149510),(1034,1026930674324283433),(1035,18135842856281024290144260),(1036,1031448024021803144),(1040,1032256),(1045,604183654732200676539210301577),(1046,33551454981417354465230854),(1048,8560329705973257527462),(1049,1044962118283944007),(1050,9408668240540568223894),(1051,9002984002597694365765),(1068,125355600846953),(1078,98964436107329),(1081,1026930677478531177),(1083,8486511172590022500448),(1084,1139536061325303893),(1085,1035937876733272169),(1086,9371981909726180876393),(1090,2089056),(1100,1040457421158785193),(1129,563017030878896181),(1139,463922444504809545),(1140,6936804533563372576901),(1141,69827377741886),(1142,51682885672982),(1143,8255086660),(1144,68726725189700),(1145,69825297276990),(1146,463922444504735766),(1147,1071984270166614182),(1148,67102135280663800793243798),(1149,15101321420),(1150,51682885394454),(1151,959353042293014660),(1152,139100905971886),(1153,34088551882774),(1154,5839167508),(1155,9408839395470833500310),(1156,1067421839351357493),(1157,6936791011218812985484),(1158,73752444949314405024301189),(1159,7969952822025367494789),(1160,495453140528439366),(1161,119305065365576),(1162,68726725025821),(1163,9408695258289840373902),(1164,192970331111500),(1165,74357498236005666696650924),(1166,1148519072331514006),(1167,468429892288585764),(1168,1148519072331612310),(1169,101709120978984),(1170,8523368657784919367830),(1171,101712879157288),(1172,572017632124526614),(1173,9003024538847128756372),(1174,9002857885867424587923),(1175,101716972797992),(1176,73752777004220180550230217),(1177,999917878962102407),(1178,572024229194113079),(1179,1040449722765156487),(1180,8412724170455587283040),(1181,3837377660034230853670),(1182,76473560930495114478166164),(1183,2028401911310838193864330094723078),(1184,387322213545590788),(1185,106115355779241),(1186,8117540287063462060180),(1187,30240126828564),(1188,98416291004548),(1189,140203773083820),(1190,7932928714643804070023),(1191,100617327853740),(1192,9002970478057333629075),(1193,117110136283270),(1194,32946549349750620708782124),(1195,468429891147554852),(1196,9335025395928627650708),(1197,995415378712182941),(1198,121510330744989),(1199,8560262140434176327816),(1200,105015844151461),(1201,66498484090639526938181777),(1202,7969952819276588228755),(1203,9334881264245931221140),(1204,824258248953725052),(1205,47834460618772),(1206,69825498669118),(1207,950360688727212182),(1208,139103053660317),(1209,46733808001044),(1210,572010484829143110),(1211,572008835561537558),(1212,7932928714643804045462),(1213,7416460413525734768776),(1214,292763116192899092),(1215,292764215905853460),(1216,69827377405981),(1217,69825498636368),(1218,1004420927826411592),(1219,32989040254996),(1220,32989040255012),(1221,74357940935342691024781490),(1222,30226466255621554296102916),(1223,7969952819276588228756),(1224,45633759518740),(1225,2039934),(1226,8523849788),(1227,17046675516),(1228,136901613240372),(1229,16845348924),(1230,571992890495352870),(1231,1121496924677243028),(1232,55531042127945),(1233,69827377504309),(1234,8560320698775009566884),(1235,19647295310230786880356356),(1236,74357940935341591244529842),(1237,8560262144832491298952),(1238,69822679752751),(1239,8389099571),(1240,139102919516317),(1241,105007051849766),(1242,76473561146694288360972489),(1243,9335097462319832735908),(1244,34088551882790),(1245,463926291520200745),(1246,15905841277),(1247,9999917124),(1248,75264635106351043864117313),(1249,15905824890),(1250,75566866777478066511241399),(1251,68727664549941),(1252,8412616123095850721344),(1253,9003056068993060806852),(1254,140204578291884),(1255,1108005919353659542),(1256,106115691421853),(1257,3726571094801937383432),(1258,14026547232),(1259,8523849836),(1260,73753035317191151377686650),(1261,9187541525778134745284),(1262,55531042054164),(1263,118210453495989),(1264,73753035317191151377686613),(1265,572024227247915055),(1266,3837377677628094857224),(1267,83017289097254),(1268,201764276387884),(1269,68727664648261),(1270,74355948497810652302508182),(1271,14647138180724011745284),(1272,9002857885867559002276),(1273,1040433780048076967),(1274,1026930671908069381),(1275,8449437548707872874653),(1276,4021858624766025973828),(1277,4058752127206357917734),(1278,68726725189652),(1279,8389492787),(1280,563007134804615245),(1281,106115557138606),(1282,103915996954781),(1283,8389287996),(1284,68725181546556),(1285,1148538865957093533),(1286,1139538264443338916),(1287,900812295524917382),(1288,9002839869819446468756),(1289,71333560125763489279221905),(1290,1121499673590669476),(1291,1121500773102297238),(1292,69825297104947),(1293,1148555359906676919),(1294,9408965512754617868478),(1295,1148553160883396798),(1296,14966071328),(1297,13221142610),(1298,8301953676907440742550),(1299,105007051751446),(1300,47834460635158),(1301,38387896237737305700835372),(1302,30240126844950),(1303,9187586561773334503608),(1304,391851654179504150),(1305,8560320698775009263749),(1306,69825498636320),(1307,8117414157133615890579),(1308,62870636653085369849487502),(1309,68723503702036),(1310,572010484829044787),(1311,7674624745369370738828),(1312,8449599696438547423365),(1313,1071986469257216049),(1314,75566940623001156706558099),(1315,3837377684775725506565),(1316,959367336481177747),(1317,1148553160883421371),(1318,8117553784115428565140),(1319,9076811516241478590614),(1320,4649007398023202455628),(1321,67626274054214),(1322,76473782494107423305220253),(1323,15905824828),(1324,8302025743298780012704),(1325,9002984003701568995476),(1326,75566940623001156840734867),(1327,73751264213560905203613829),(1328,1121523864994226360),(1329,9187586568370605596856),(1330,936844940499099784),(1331,66497856833787026402869393),(1332,74357239914028594649227462),(1333,972895730301067411),(1334,3837377677628094578708),(1335,968374535333134468),(1336,38387490413869084560539692),(1337,3837386689776091471910),(1338,8560302678878136598664),(1339,8781695141208258961583),(1340,9187577554024458166456),(1341,563017030409134125),(1342,105011884302430),(1343,1121523316177961144),(1344,1837528578062385196),(1345,1040432681274720431),(1346,68723503702052),(1347,9224227824150620029085),(1348,9408708773487305965734),(1349,846777897163235461),(1350,9076843046387409870919),(1351,1035937873579024425),(1352,819750800968704151),(1353,463918595878494230),(1354,9076843046387410083975),(1355,1022420481855627428),(1356,1022418282630906004),(1357,1040457422434017446),(1358,127007486189734),(1359,8523224525002509566087),(1360,4058752127208035786790),(1361,67102135271650004267352209),(1362,7674750854956036792455),(1363,8449437547608159715461),(1364,9076626847213997645974),(1365,76473819184913246393303190),(1366,495453140528439334),(1367,8523251547150365376687),(1368,8523251547150365401238),(1369,828762946816958503),(1370,74357940935336641697374386),(1371,4612176966316739493941),(1372,66497856797758229383905413),(1373,544992186539229222),(1374,463926292795432998),(1375,8523409190730717003911),(1376,6494006103054195196039),(1377,1121500773102297223),(1378,1139534415213011092),(1379,9003056068993060806857),(1380,9076870068535266418886),(1381,69827377872958),(1382,9298194926832661831741),(1383,906210194384796718875747663942),(1384,73753182904656193364074578),(1385,100615448477828),(1386,9371972920119112179817),(1387,63777626210742464689619076),(1388,1139536612960837796),(1389,391858252457369607),(1390,4361173682034490242070852326752391),(1391,75264155698166861782589502),(1392,9261305965378909757502),(1393,9002857885867424759941),(1394,337600654064376536975033733186398970945684),(1395,563009334029361188),(1396,3136320334185749331972),(1397,55617265986634759698817092),(1398,9076766473646993752159),(1399,3136216737647807332357),(1400,31131979875570177766735876),(1401,752158315597078564),(1402,7121271971551084273725),(1403,9261373529272213880982),(1404,495452590638030889),(1405,1148517422460141725),(1406,968371786755506323),(1407,118209647976595),(1408,25994192765705135744663556),(1409,59929088598036),(1410,47832917008403),(1411,98966516178965),(1412,108311895253074),(1413,69825498669088),(1414,6494042131851214160008),(1415,106115690905654),(1416,45633893752854),(1417,3837386691973973729321),(1418,73752592536779443454517405),(1419,9335025395928627847325),(1420,1139528917520589001),(1421,8117540287063797440645),(1422,122609976590540),(1423,247725470047715335),(1424,62871559003799854209179781),(1425,905319743711608977),(1426,4648867771589467684908),(1427,4648867771589669011500),(1428,4624934147632914851794182187778205),(1429,9335043411426850447508),(1430,8117535783463566090397),(1431,252569087933722976595961503797),(1432,8389099579),(1433,8389091357),(1434,9408965508355497582782),(1435,14429642884),(1436,118209782145156),(1437,69827176046639),(1438,614092011044941609281114112148),(1439,4575283472122610548780),(1440,3320778767723590647824),(1441,1040453574143418569),(1442,959372835784401053),(1443,9076798001594171465878),(1444,3837386676580274069545),(1445,30239858483222),(1446,247725470584791078),(1447,8389009453),(1448,563007134804648013),(1449,8389140539),(1450,1004420927289540672),(1451,468430992672219143),(1452,454899300049502253),(1453,486445391383175204),(1454,3837386693624919089225),(1455,3837386691975785865248),(1456,14315123785353289572356),(1457,486445941273698372),(1458,100063880151094),(1459,968378385771675814),(1460,69825297104955),(1461,69825297129531),(1462,8456732736),(1463,1071983720276877513),(1464,1148544913740849353),(1465,544992186538844167),(1466,9003002018100078477460),(1467,8560194582591139094664),(1468,4612154448318535409705),(1469,572024229395554336),(1470,572025876515348512),(1471,3837359659931050491912),(1472,108312969494662),(1473,1031427681043259561),(1474,1148555359436914878),(1475,1040449725718405270),(1476,122604070346814),(1477,8117535783463230546077),(1478,9261094287949012394078),(1479,1783486482179801134),(1480,12819292332),(1481,572024229395554366),(1482,69826370846779),(1483,5111771402567281864138860839272596),(1484,932341890627543180),(1485,127008023109777),(1486,68725181653069),(1487,4021840617514677665836),(1488,4021840617514677665853),(1489,4949482416688578056022604863799428),(1490,1648378493358686271),(1491,8389353532),(1492,9408947490108965724326),(1493,1819489987478298665),(1494,571992890025566240),(1495,1044962122311065775),(1496,9408879931166014644374),(1497,53331481927712),(1498,12684615805),(1499,5030646715912979893412611724214422),(1500,292764215503298592),(1501,562985691509088288),(1502,9408947493957323702462),(1503,9076798001594171441302),(1504,314465183056012789434441646124),(1505,6107603012),(1506,76473561164703735578198173),(1507,468430992873914404),(1508,68727664681037),(1509,463926292258414633),(1510,14631444681),(1511,604183655912936430039030988932),(1512,454893802491289620),(1513,76170591772475986719899784),(1514,563017030677864517),(1515,572025878461554743),(1516,1108012515215138985),(1517,4949442797771027061301771655233544),(1518,609136625549358410580089585726),(1519,68727664549917),(1520,1824027674583752780),(1521,1783495277937418316),(1522,572024777003687974),(1523,436900846203641888),(1524,70126220825214540153864254),(1525,1148536114828992690),(1526,77078245480477032680317118),(1527,53331481591825),(1528,9076798001593969074199),(1529,70126220933327874010955926),(1530,981902929958609095),(1531,7674633752568625479820),(1532,968391031363379333),(1533,8389492827),(1534,9076770979996205965513),(1535,70125667467947571359654023),(1536,118207634522244),(1537,1787976332609732614),(1538,8560262142083443769477),(1539,73752444949314404689027219),(1540,1040432131384615062),(1541,3837386668332997222436),(1542,67103352950434537419497510),(1543,8523395679932774531204),(1544,69827377872990),(1545,1148536114828992693),(1546,936844940499099788),(1547,73751264213560905539231892),(1548,7859141737249454276765),(1549,6493974569610130817159),(1550,604183655728356383366185123981),(1551,3837359659931050475552),(1552,562985690770808864),(1553,490950090522533970),(1554,31435871794158843363450912),(1555,4612154448320548937801),(1556,1067478469435760772),(1557,3837386682078973206596),(1558,12027664488512367419431),(1559,32946918275626545650696196),(1560,269901154846019095143719149629),(1561,490950090522583125),(1562,68726255427661),(1563,463906499438460975),(1564,463901001544548359),(1565,468430992672694351),(1566,1765480330611507246),(1567,9408902454662783434928),(1568,292766964148076561),(1569,292766964148117536),(1570,1148538315999994054),(1571,2069021206831636285093404989341700),(1572,10847144917140509089798),(1573,727939573918184966781059522583),(1574,53332622712861),(1575,1035950524204638342),(1576,9187451443338951557268),(1577,122601385640006),(1578,7010591510958125006983),(1579,609136020532996765652469596294),(1580,10847144930335655264275),(1581,30225949719762040749342724),(1582,604183654732200676539210301572),(1583,62870636653085369849487496),(1584,76473782561666368001245357),(1585,3732416484562157569832648654241855),(1586,9003056068993060610221),(1587,1099008066954502308),(1588,10219933115482406223945),(1589,6457112614906776092808),(1590,100615448576132),(1591,12282159236),(1592,7969961830873688367239),(1593,752157769398411337),(1594,455617249159622868925638058020),(1595,1121527164602982497),(1596,4575283472122610548773),(1597,3837377684775725768740),(1598,8449622216635707965641),(1599,1035925232349929606),(1600,8449437547608159789189),(1601,68723839180832),(1602,52232909922324),(1603,75566940623003906559590578),(1604,9224493560170953719986),(1605,4686035998557220560949),(1606,9003002018649834406021),(1607,463901001544704022),(1608,69827377504285),(1609,74357719601440902302277839),(1610,38387158345452511361040437),(1611,8117540287063193264261),(1612,8302034753247350694048),(1613,1108012517094449353),(1614,9408884439714182586569),(1615,549493036112338997),(1616,8781695141208057897161),(1617,46733606690845),(1618,382841706145816605),(1619,8523368657784919343254),(1620,70126147096801536703266948),(1621,8449581680390569533588),(1622,9335178530960543547549),(1623,571992890830938160),(1624,9076770979996205965462),(1625,1121518367436087446),(1626,571992890830938144),(1627,9002984002601856114836),(1628,292768063391268881),(1629,9076798002144061571207),(1630,999917878962151559),(1631,1121518367436087431),(1632,9076838537839242788999),(1633,9076770979996205637767),(1634,1139541011276013700),(1635,4686035998007800373303),(1636,74357129229057803783684231),(1637,562980193548083220),(1638,8560262141533687939208),(1639,14026547294),(1640,123709488177287),(1641,68010268698602297154412704),(1642,9003002018649833898131),(1643,8449581680389965119635),(1644,572025874367619093),(1645,574473998380409084108373237815),(1646,8781695141207319584934),(1647,8302034751047790600349),(1648,571992890495377430),(1649,9187577554024525136041),(1650,562985691106394148),(1651,7563957791726800871560),(1652,2597141),(1653,1031442526463713481),(1654,1062977070777794597),(1655,9150634525732254580777),(1656,70126220906302428560302216),(1657,436884902144081949),(1658,9076798003793396162710),(1659,9003074085041039106244),(1660,70126220762173494038659208),(1661,604184865318429938479321612437),(1662,7932955736241568268438),(1663,1015872),(1664,8523224525002509721750),(1665,9003087595839921340580),(1666,8449437548707872800916),(1667,9003056068993060544676),(1668,1148518522240155798),(1669,9002857885317668872340),(1670,1031424932129874068),(1671,562985691710398496),(1672,423386197419933718),(1673,1148517422661345425),(1674,2089249138005804045390101610545156),(1675,2039872),(1676,1040432680737775752),(1677,8523251547150365376678),(1678,1581152),(1679,9408911461862038323398),(1680,1148545463832068262),(1681,38386715538020300621275180),(1682,604186074354943536044875022504),(1683,9076820505846466666662),(1684,1040457421293019305),(1685,1842018980395655174),(1686,68727664451629),(1687,16617114660564635238629881849370001412),(1688,68723503636517),(1689,68723033915437),(1690,391858251249369095),(1691,74357461279453380464730281),(1692,4685909891719199383574),(1693,572010484829167638),(1694,73751264213558706180432020),(1695,1139534415213011077),(1696,828762948495523990),(1697,828762948495548566),(1698,1148544913942175945),(1699,9002961468658854166676),(1700,1031442526463664276),(1701,626473226745202411854532853780),(1702,4021858626415561875526),(1703,70124486754715918436475046),(1704,125907840344228),(1705,631423777755100336306609701014),(1706,9261373532570816012438),(1707,572025879535558743),(1708,4686022487208918261815),(1709,27203967239142594794635270),(1710,55617265986644105547653193),(1711,40878466961410820634091620507504132230),(1712,8449599694789079015572),(1713,9187577552925013500073),(1714,126451958226985),(1715,136904700837988),(1716,4685909891720273322016),(1717,1130507972356915350),(1718,995412079304810661),(1719,8449599696438547857429),(1720,544994935452770340),(1721,4058752127206894788649),(1722,7674777876553801015432),(1723,463926290647785513),(1724,38388006895679902000422967),(1725,454892702778163205),(1726,2990417),(1727,3800484190580187258921),(1728,33539064520742),(1729,468430989786751023),(1730,4058752127208774099017),(1731,9335151509363719110844),(1732,77078245471472032650027186),(1733,1062975419631083653),(1734,604181237950603220591673122964),(1735,66498779337646440900370566),(1736,1112516666678870180),(1737,47832447107091),(1738,563017029335531597),(1739,1918587496001439842308),(1740,831925025839625061987854589985),(1741,14315123789751604518916),(1742,53331213131793),(1743,26296165952668867930267652),(1744,68727664549933),(1745,10256777048639016419346),(1746,999917878961578119),(1747,69826371084375),(1748,74356280539203979342659716),(1749,38386900045993434027507756),(1750,136903760986196),(1751,30829305680793252013326340),(1752,8486529194685113376822),(1753,1825617434191872281639170223775790),(1754,2039932),(1755,1071983720276615337),(1756,4648867771589668995111),(1757,628944875140655635248625090734),(1758,1071984268623061157),(1759,1076477972109123721),(1760,247606143699950350403966746630),(1761,572017631654699070),(1762,572017632325853246),(1763,391858252256043027),(1764,14905261978522136944672),(1765,3837359664329499680836),(1766,73751411801025942693945478),(1767,572013781216305199),(1768,999917878961954963),(1769,454892702778335252),(1770,71939646596761015184359593),(1771,8707908163811694452869),(1772,572004986935435337),(1773,574473998380409084108373213239),(1774,1040432131183337622),(1775,8560226109437797523465),(1776,1918587497101152796676),(1777,1328615222764298316),(1778,8117553768722064375948),(1779,722987208486467894123423760388),(1780,562996686692458525),(1781,9408965508355497320620),(1782,30225285519868054475153412),(1783,454910295165706260),(1784,572025878663061566),(1785,963883583378350217),(1786,140203236565158),(1787,30830929165428868883472390),(1788,4095641109555126394930),(1789,463904850171043881),(1790,4464575966839121977352),(1791,14905532195049400811564),(1792,74357498236005666696560806),(1793,4095636594410358423596),(1794,549493036447842323),(1795,423386199232012307),(1796,572008833883758630),(1797,1013428127954239645),(1798,9076653869361651949734),(1799,38387232159450402621153321),(1800,468429893160902701),(1801,4685936917166730846270),(1802,9076901570639759335590),(1803,31131795439656287464644612),(1804,38387232159441056772317225),(1805,614076294935477123709356261526),(1806,3173087706696638316548),(1807,31435871762645741338026025),(1808,8560329682332012560534),(1809,1112492474403037348),(1810,1004372540053184550),(1811,3136189716049103593478),(1812,3837359656632313847816),(1813,69827377856572),(1814,572017632124346423),(1815,30829600855720029130375172),(1816,454896551270432809),(1817,5839167556),(1818,810742502202318997),(1819,722988418740655753939327975428),(1820,68723436593188),(1821,572024229798355023),(1822,4464566955791106752548),(1823,55531444805705),(1824,572013783632502857),(1825,19647184611749197334495236),(1826,3837377666631099293704),(1827,131407143452876),(1828,1842033274382549031),(1829,143617668984422448746939432964),(1830,68726724976693),(1831,9076653868811761819798),(1832,30829748429675369062522886),(1833,1819524072808636460),(1834,9076838540038467322057),(1835,982955826473883111824445194263),(1836,563017029469773901),(1837,554003234286264358),(1838,125352446599209),(1839,240189082819664412155060797484),(1840,14647106637931078631428),(1841,468430991934283783),(1842,468430992672546863),(1843,1148555359436857534),(1844,2398355985748178935849),(1845,954875284611965065),(1846,436884902143926289),(1847,74357129229057799958372487),(1848,14647097629632178044934),(1849,16980484196),(1850,4021858607171692167176),(1851,1040432681274695731),(1852,2072640),(1853,468412297619251205),(1854,292768063861006357),(1855,2072696),(1856,14499388562457818710020),(1857,16712015944),(1858,4685936901221664596009),(1859,572025878461669447),(1860,572025877991931983),(1861,1044962114592628775),(1862,3837377684225969987616),(1863,76473819464163364680687788),(1864,13429792690594187280428),(1865,123709890871453),(1866,8191178622027588354190),(1867,117270416639039205540323372),(1868,68726725025851),(1869,436900846203306001),(1870,2576014589999930154452790685089798),(1871,572024230267854903),(1872,270245118056177705),(1873,140203101831270),(1874,139094731251799),(1875,69826370822199),(1876,8191340761509778399382),(1877,3763586205431351590988),(1878,17531416866987303042596868),(1879,1139511872942481555),(1880,454899300049461268),(1881,2072672),(1882,1843326),(1883,1032288),(1884,1819484489450373164),(1885,1099008066954502340),(1886,1843324),(1887,85768417058849),(1888,2072702),(1889,4685909879624235933725),(1890,1581180),(1891,74357498236005667501957255),(1892,74356059178275094828253334),(1893,31434395847454166983286789),(1894,9408695262138332397718),(1895,468400752277233669),(1896,1148544912062988454),(1897,8560262142083443499141),(1898,319785261900906500),(1899,126455112474729),(1900,9335097463419544723541),(1901,1139537710592745557),(1902,1139536613296603300),(1909,17282053211673979174780475922614108164),(1914,382836208453361669),(1916,68724644683836),(1919,563009331210412070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c76d873310f9 0x2cbc443487d9cfe 0xb5a597c0070bba 0x2b4476fc6ab0d72) (w 0x21c2568c64f0d8a 0x2b441b088950c1e 0x1814597872506b2 0x21ec20488790ab2)) (q (w 0x15cc27f80eb12ea 0x21f40038edb10ee 0x21ee73f84b91cf2 0x173c35584fb0be5) (w 0x193c36285590c0a 0x15cc27f80eb10f2 0x21f40038edb10ee 0x288c43d8e7f0972))) (q (q (w 0x38b443844fb8972 0x13ec2d0860f0bba 0x3b6c43b857312ea 0x39e400384b910fa) (w 0x1c6227dc7471cfe 0x15122acc54f0ac2 0x181c46f41138226 0x24e4468456191b6)) (q (w 0x21de30388508b43 0x184c2ed8c951099 0xd643924879800e 0x17f435c866305ba) (w 0x13fc1ec80eb0bfe 0x21ee2b986e112ea 0x1c30284b91106 0x21ec467487d8376)))) (q (q (q (w 0x12e40dd887d10f2 0x135a43cc0070c0a 0x369c6e18441076a 0x34c6958daf0462) (w 0x14142de8473160a 0x12e464a889106c2 0x16f600386130bb6 0x21f643f8cdb1105)) (q (w 0x16f44678cdb1125 0x1c30284b910fa 0x3b0427d81cd10f2 0x21dc3a38e7f1cf2) (w 0x16f64278e7f000e 0x336c4ba8ed509fd 0x181476c48798ae6 0x21f62de8e7f000e))) (q (q (w 0x13fc01f8e2709b1 0x21fe25c857312ea 0x2132441c5dd09f9 0x36ba467c2b910fe) (w 0x141439285df0462 0x21fc164803f06c2 0x1c25c857312ea 0x39fc73c84fb039a)) (q (w 0x6a44d3893e90ff 0xd84282827708e6 0x233c43f88d11122 0x12e448280cb01a6) (w 0x16f42da84fb039a 0x210473c8ec110fa 0x1b2449e44738e8e 0x21de43b884e8b7b))))) (q (q (q (q (w 0x21f641e840b12cd 0x1c30284b910f5 0x213427d81bb1cfe 0x336c421487f9d82) (w 0x213400386050972 0x21fc73f8e791d82 0x2246303886490ff 0x21fc73f8877000d)) (q (w 0x61c5118ad890ff 0x11cc27d84b910fe 0x184c30388b088e7 0x22bc30688d489f7) (w 0x37cc6ea44fb89f6 0x21fe10286711a32 0x6c2239c74708e5 0x156c22441b18072))) (q (q (w 0x132c4ac48b18a96 0x19c02948cf81b6 0x235601684ea91a3 0x234246dc3cf1466) (w 0xb72468c1c507f2 0x28d442b493984ea 0x2954614493d8e66 0x14b435a84e9195a)) (q (w 0x71446882d912de 0x292409880e1001e 0x80403c855f06aa 0x5643ed883d1072) (w 0x13d449e815102ae 0x1b1c370859b0dca 0x234642284731092 0xc541a28e770535)))) (q (q (q (w 0x157c03a80e10262 0x3d441e8839001e 0x5440ab815901f6 0x211417d88d1127a) (w 0x11cc37288411092 0x1c9c3ad48d18e92 0x210c4688e7e8e4f 0x24fe1258bac91a3)) (q (w 0x42c09e84a30139 0x128e043814c827b 0x18844d2458b8b16 0x234475946218b62) (w 0x8e611c820691a3 0x259e0dd86e11abd 0x198c2fe88f70ead 0x1a4c479871f06b2))) (q (q (w 0x1d5e370857310f6 0xb345c8818119f1 0x21ee07d80f5001e 0x4f24b7cc290e31) (w 0x1ec209ec07502c2 0x14da511c3190652 0x15dc25f85378de6 0xc7419787b09493)) (q (w 0x35ec1d9895695a3 0x114c1e9495782ee 0x6ec314875695b3 0x30a613c829a965f) (w 0x21344218b2f1d81 0x24a2468c8d10e8e 0x36c51b4c959d16 0xc8c621829e946f)))))) (q (q (q (q (q (w 0x18ae3158a2e9887 0x1bac37c8d5910ad 0x28be3148cda8df3 0x336e1b0857311e6) (w 0x33e6422884d1d82 0x33e441f8bd11ce5 0x1d1c42686f90e32 0xc54192883d0abe)) (q (w 0x11cc42486c7130e 0x1be642088d1108a 0x23462b988f31bb5 0x3bc16280410a05) (w 0x1be63a486f899f3 0x312e6708c4b0a09 0x1aa435886eb17b9 0x346612b81e097bb))) (q (q (w 0x2e3a6acc3c90891 0x140c49489ef08da 0x13fc11a88f293df 0x13fa494c9ef1252) (w 0x1e8c62549ef897e 0x73c0d74b8f8f5a 0xc9473e8299135a 0x1d643b987a101ae)) (q (w 0x14141b082770eaa 0x1d543b980d6835f 0x73c00c8298839f 0x5c4310884e9897) (w 0x13047034d5f82d2 0x4ae0ae812a9b5f 0x176407588391bba 0x1aec25b83a709fe)))) (q (q (q (w 0x21242af895909d6 0x20dc4ba4dc388e6 0x24a43ad803f01e2 0x370c41e80cd018e) (w 0x212436380c50bb6 0x186415c857308e6 0x166c27a84090a5a 0x5642d140f190a6)) (q (w 0x1d24422812b1072 0x11cc42485730abe 0x211c31387570382 0x24a634d8298906f) (w 0x334063832510f2 0x189c0628837107a 0x2cbc41f88471abe 0x1d2442284731092))) (q (q (w 0x1be4597883f01e2 0x331465640f19082 0x13ac3598299062a 0x157c4ac80110032) (w 0x2124062883d039e 0x3340d78e78906f 0x13d4204852d106e 0x36bc2cd84730bb6)) (q (w 0x20de13b857319f2 0x189c46883611cf1 0x3c44218837108e 0x210442b86f91d66) (w 0x1bdc26084fe81e3 0x1d0c07846f7839e 0xd9c0ce89b881e3 0x20de679883c8df3))))) (q (q (q (q (w 0x27243cc73301e1 0x1bac6a5409d8106 0x1122597c7231432 0x2c7a662c45308fa) (w 0x640d74b1f81de 0x6be13b89870532 0x2b4406380cd0ec5 0x352e3628c6695a3)) (q (w 0x32aa6afc2771c61 0x193c1e1863319ee 0x3346bd4cf78d8e 0x152c26484e89b87) (w 0x21448b4dd58d8e 0x323e13b8c8e922f 0x13f26edc54b0891 0x184470f4df38d2e))) (q (q (w 0x31ce63982d48c23 0x180a703c4bf11cd 0x70e33d81c307fe 0x7821ffc0b301cd) (w 0xd943d84e1f85e6 0x2ee45118dc89c4f 0x1ea402e8e449773 0x8c433488270eb2)) (q (w 0x23cc3928e091bb2 0xb241b08daf01de 0x3462164cb6b1afe 0x21e44284d1980be) (w 0x2104071883c9aff 0x8c4236882c9b93 0x286416089750bce 0xd8407788f30e4a)))) (q (q (q (w 0x1bda416c5731a72 0xd9474e4d399d9e 0x38b613b8b1f1b5e 0xa6458f8b6902dd) (w 0x5be13b8daf1c5a 0x29cc47381d11251 0x98e131820683a3 0x24a60f081b103b5)) (q (w 0x9ec47e801b0e4d 0x5c4718829f0d36 0x20e20b7c16f1022 0x73a0aac83d02aa) (w 0x307409847279b5e 0xf944884a739652 0x78401c8d3896d3 0x202e0b8880b1276))) (q (q (w 0x20bc0ed87a70361 0x28ac334816d1c8a 0x5cc75641b1926a 0x179c34e81db015e) (w 0xe440b781b10b5a 0x13fc27e803f0726 0x215a0b7c363126a 0x1ccc62681b18ae6)) (q (w 0xd4c53947a79cf2 0xb24405884101c6 0x5645d584970812 0x167c5b5855f02a2) (w 0x20f43fe881f0b46 0x1c1c3de87c110ae 0x185473c86c708e6 0xb2639987a7107e))))))) (q (q (q (q (q (q (w 0x1bcc4b6816f1b4d 0x12fc2d1885716d6 0x20fc30a8e790592 0x35a442b416f8e66) (w 0xb260b787330b4a 0x1b1c071835315c9 0x19945b446f38abe 0x20f437980f110a2)) (q (w 0x5bc164815110ae 0x185473c838d0dca 0x5be39987a7107e 0x2104227844d1019) (w 0x54441e86f30b3e 0xe34372816f0b46 0x1e9c41f86151cf2 0x5be42787330362))) (q (q (w 0x6c61948251073d 0x1c7a164c6630d1d 0x1a4c47986f3974a 0x13fc01f8df68f4f) (w 0x11dc20c47fd89fa 0x11de47383df096e 0x295438c81251829 0x4962e786b1095a)) (q (w 0x112447381c310a1 0x1ab425b86b70992 0x4ac27584ed0792 0x157c520800f0d8e) (w 0xe440e841c3919e 0x21044288477165e 0x70c06280e301e2 0x1b1c27a84090a5a)))) (q (q (q (w 0x56441c859b0dca 0x215c0ab883d0abe 0x12cc092884281e3 0x211c41683c30c66) (w 0x1ccc327885701e2 0x56441c81510d8e 0x20fc0ab883d0abe 0x3a9473c893d02de)) (q (w 0xf0c3dd85ce81e3 0x18643078605108e 0x193c07886c7107e 0x640e740f182de) (w 0x5be6258986824b 0xc8c3928231171d 0x2dac0d7850506c2 0x70e0768e60835f))) (q (q (w 0x2af43df82311879 0x5c1de41d18852 0x1ea21dec41b082a 0x13046e3447786b6) (w 0x5c030876d0eb2 0xf7c73184150836 0x1db624f8cf080c3 0x36cc3d484930f6d)) (q (w 0x127e24f8d748f6f 0x1e920b7c27702dd 0x28bc42847a58fde 0x23cc39284fd0bce) (w 0x215c2b983611c12 0x1c9673c873301e2 0x1eee31d83c30865 0xa6c14c80190ded))))) (q (q (q (q (w 0x25dc1f3880b8722 0x4aa1f3c8fd0a06 0x12cc219843709ca 0x211c32080711646) (w 0x20362af83d907be 0x1a5c4798b571015 0x13f21f3c3e70d36 0x1ccc42b83e7101a)) (q (w 0x11cc43c884110a2 0x20e40a8872501e2 0x24f40ab883d02b2 0xb840da43e79cf2) (w 0x202c75283e69017 0x39e449e8157107a 0xf9e39280f11086 0x1c96421882d10ad))) (q (q (w 0x61c42383c31db9 0x183430380f1109e 0x181c451480b87ce 0x21dc1f3480d914a) (w 0x24d63068846905b 0x15cc67c8daf035d 0x221c13b873311be 0x6be07881cd08e6)) (q (w 0x6bc30687330e49 0x21420d7ce7907ce 0x6be42181af1016 0x210a392c61310c9) (w 0x6bc399885719b6 0x22da0d7c0f11cf2 0x2142405c8df0c1a 0x22de1f38887926a)))) (q (q (q (w 0x1aac76f81e305b9 0x2e4463788df8d72 0x362c3cd8edd0b9e 0x181436388b70786) (w 0x20b432781af07ce 0x22de43c882d81e2 0x1c0449acc6d1811 0x1c062a182e10a5a)) (q (w 0x34dc5ec842309dd 0x132c06e83430b7a 0xb8437086c7126a 0x13d445b87010a86) (w 0xf9c302859b0dca 0x213407881af105a 0x1a6473240f18e8e 0xd0e2648a0a835f))) (q (q (w 0xf9e21c8047085d 0x2a4a211c0fb05b9 0x70c61c45bd9622 0xd6c19c87ad0ec6) (w 0x20b63488d848e03 0x100a45bc1ed0871 0x24d62fc85fb00a2 0x3832211c1c50845)) (q (w 0x24f60dd82e10dc2 0x7c24bbc0a9039d 0x81c54a88f70476 0xa1c142800f13e6) (w 0x3c4429423b8d5e 0x46e08d812a8d5f 0x1c8a505c29110f1 0x158a517c6f506ca)))))) (q (q (q (q (q (w 0x394553453d8a7a 0x2b9630785e88ac7 0x2c4626385170a15 0x2b22188c1590621) (w 0x1a942854ac98cde 0x2cbe07f8a4e9647 0x13625b4c0ff05ad 0x19fc6de49919322)) (q (w 0x2e3e10084430952 0x76a5d2c6530325 0x6747254c1d802a 0x160c2a385a8987b) (w 0x30ec2338df29897 0x141c3ef840299b7 0x17ec2ff82d90cde 0x6a60d48aac8a0f))) (q (q (w 0x17ec2fc8051038d 0xebc3048b628fbf 0x2d8e0788848955b 0x3852678c05105b9) (w 0x11cc4254d378d3e 0x35a61f7850a9a73 0x35a26bace5b0e41 0x5ea6b4c5850a3a)) (q (w 0x1adc3014d85865e 0x371e35b850a9b17 0x2bda591c69f1645 0xcd45934af78d52) (w 0x15341a14df3865a 0x19dc1fd8d1e8687 0x304441984fc8cef 0x30861288c209067)))) (q (q (q (w 0x347e195831b1b55 0x38366418b530f59 0x38563a580511be9 0x1bda716c3311d41) (w 0x2a6451946f78e4e 0x8440ed47278322 0x39161278b409533 0x24ae36780e31255)) (q (w 0x174a5a5cb4b0739 0xa6c0b486951212 0x36ea484c327053e 0x22ea6ddc44308a6) (w 0x1a3a45dc47301e2 0x1fac3d64e4b8cc2 0xc0c3d44e6187d2 0xc0e1f48ae90fd2))) (q (q (w 0x5b45ad820f03b5 0xb1413e87a895d3 0xc0c3358b57104e 0xc9c4c44303800e) (w 0x352e3278d4a9ce7 0x30aa2bdc9190af5 0x155c66949199876 0x32c0698b009857)) (q (w 0x11ac3c14b0184ee 0x12142438d529877 0x39c2243c14d0db6 0xf8c3ae4cd38196) (w 0x32c25e84d89ce3 0x39f623c84049cef 0x17a2745ca0709b1 0x3422616c5eb185a))))) (q (q (q (q (w 0x15544954d0981fe 0x3a7607f8aa29257 0x3142576c0eb15d9 0x1b3c2744c518a36) (w 0x3a9603c81269d43 0x32ea6c4c2831b11 0x160465d4ead8b0a 0x3b5634989a09d83)) (q (w 0xb7c1bb804d1511 0x3b5438543778506 0x16b4732839a9dab 0x16b47328c248737) (w 0x3b66033809c984b 0x36ba4d7c9af1c61 0x18aa6f1cc591bc6 0xfec564462b8da6))) (q (q (w 0x3b6e1938a849593 0x32a246ac03111a9 0x11fc04d4ee18786 0x3b84655447f814a) (w 0x3b8e5e684389dc3 0x3142772c5710a05 0xb46284ee7898e 0x3b22628c4c70062)) (q (w 0x12046ac494f929e 0x131c60785110a72 0x15fc2cf4ee98dbe 0x1b7c1fd8a688aff) (w 0x301e3678c0694d3 0x3bb610a820f073d 0x301a777c2e512f5 0xc7c61e4c078996)))) (q (q (q (w 0x168c23384969de3 0x148c2d44ef38b4e 0x3bde2c08cf48b53 0x7ba77dc58f1ab1) (w 0x13b277ec2eb04de 0x1a443844f018a9a 0x16a62aa85a88e13 0x1b3c26580dd09d9)) (q (w 0x252601689489e07 0x169a782c32d1969 0x2f843d84f07973a 0x111c2b34f09927e) (w 0x2fd42884f0b8886 0x131c58c8b470b1e 0x12bc60a4f0d81fe 0x2cde59b8c0e9e1f))) (q (q (w 0x2cba607c00901cd 0x10046384b2f8dc6 0x3c4613e8c3c98e3 0x3c4e1b283670ee1) (w 0x52a606c3d91819 0x1440f44f158216 0x13f278bc5f90bf6 0x1af2546cc11151a)) (q (w 0x2cc05b850f0a7e 0x3ba405e86bc816f 0x2dc27684ef0a76 0x16c436f86cb098e) (w 0x2f636f8ac8816f 0x356429fc6511d75 0x3fc37185149593 0x109c36583d29dd3)))))))) (q (q (q (q (q (q (q (w 0x109e27584ed08a6 0x114e3a58e150805 0x1a6c25e8c3d0589 0x3c4e1b08f129e33) (w 0x30e278dc6531d75 0x1a0438c4c3996ae 0x1adc65086b31e3b 0x6c4c64f1f8d4a)) (q (w 0xec400c84da9e43 0xea426b43b182fa 0x2f630e80bc89b7 0x1052379c6f30e45) (w 0x15d4246871f08da 0x107401d83ec88db 0x57474e4f23882a 0x15d4246859e9d3b))) (q (q (w 0x1c2c1268c109e4b 0x1bb4475899505fe 0x329e2008ca6849b 0x1b8c14580f905b1) (w 0x1a41f987ba9e4f 0x3ca607088fe8f77 0xc2665f83091965 0x2bf2653c0fd194d)) (q (w 0x3c242d1410f821e 0x1e0c19583689967 0x1c8c60882351002 0x3c263e087d70dda) (w 0x1512607c00d181d 0x379205ac4e9016a 0x1a842a24de58a9a 0x3cb6106839c9e57)))) (q (q (q (w 0xa2c088c11115f9 0x3cbe25780a095fb 0x2dd2050c0830141 0x1e0a798c6cb079e) (w 0x252c6f54f339dda 0x3cd61b08e6c9297 0x3cde015845b07a1 0x8e266dc46519b5)) (q (w 0x2ea211cc3050432 0x3b625d4c6a30d3e 0x8d44f444ab8956 0x369c47586f31002) (w 0x392a4f4c6ed0aee 0x2f6443f844308f2 0x40c35c8c1904c2 0xbbc315863f14c2))) (q (q (w 0x5c1dc44438da6 0x100c2408bec8773 0x1b841fc8ec690ff 0x262e268898a97b3) (w 0xa0c15882cf0ecd 0x29dc12182dc8ecf 0x100a121c6e10382 0x120c563c449158e)) (q (w 0x3436685b11062 0xac25f6c4d1099e 0xb2e14183050596 0x174422c8e5507a1) (w 0x30455882a50baa 0x2c36685b10dc2 0x2fc26784cb0d66 0x2fb42fd40bf89a2))))) (q (q (q (q (w 0x1b8405c80bf0596 0x2b1a05cc6cd0b62 0x17ec16e848301f2 0xc34381800d1062) (w 0x16c414180b90d7a 0x395205fc6cd0dc2 0x33ec2ea85d108b2 0x3740598ab10552)) (q (w 0x1c0c18680bf0ece 0x2e435e830f060e 0x1b3414185b10dc2 0x70463282068173) (w 0x2fe05c86cd0b62 0xb6410382a91a0d 0x1b3414180b30486 0x1b842d880bf0172))) (q (q (w 0x174411082b48183 0x3804110c6cd031a 0x1b8405c80bf0182 0x2ad205cc2830b62) (w 0x111c15a820709a6 0x17442018cfb0ca6 0x1b340048191078e 0x2f641e3800e817f)) (q (w 0x71405f800e8183 0x1b842fd85f914ee 0x2fe05c82830b62 0xbc67d8bd9001d) (w 0x16c40c682210baa 0xbe05c86cd0506 0x11141e886810b9d 0xb7418686bd09a6)))) (q (q (q (w 0x2f640e28831009e 0x1b3414185b10dc2 0x2e400780bf0172 0x340a110c02f040e) (w 0x1b342d882210322 0xf1c2014221817e 0x90c418804f001e 0x16c411081c10cf6)) (q (w 0x2fe05f80b90506 0x1122110c6cd18c9 0x1af42648d591396 0x100c02782dd061a) (w 0x81c36682830bee 0x2fc2d88baf0442 0x3a121c66f0dc2 0xc1e0e282cb8322))) (q (q (w 0xc1c186ca33001d 0x90c2ff8307838a 0x1b8405f85b10172 0x3c0c8830c8487) (w 0x16c418385fa861b 0x2fe37080bf0172 0x16c405f80c10485 0x2e418640bf8172)) (q (w 0x100476340c18b62 0xf3472342438dc2 0xb2c2ea4307801e 0xbc10389a9060e) (w 0x1b842ff85f90382 0x30405c86cd0506 0x7062d880bf0486 0xf3422489a91235)))))) (q (q (q (q (q (w 0xbc00781910baa 0x2e436682830dc2 0xfec2d882430182 0xca017c0bf0382) (w 0x1874017403381be 0x6341a882b4805f 0x156c38c40b98d9a 0x3063708422817f)) (q (w 0x21220e0c101153d 0x35642e742cb9a72 0x153460743078d96 0xc3626484ef09d2) (w 0xb72187c4bb0a55 0x6ec41943cd9c36 0x13f460885dd10a2 0x100e00384b90c0a))) (q (q (w 0x151c211c5510891 0x1b2c1e18f1a89a3 0x8ac227878289a7 0x2d4c1cf83990e26) (w 0xbfc04a452b9906 0xec01c8a30812b 0xfac3d28c488073 0x3aec6b68d4a8bbb)) (q (w 0x1b2c643467b8c9e 0xb0c62482c48ecf 0x275c1d689f88f4b 0x199c53887b10ec6) (w 0xe5c107870c875b 0x37e43d748318656 0x15dc1d684f704fa 0xf7c4758b050b7a)))) (q (q (q (w 0x12fc1d645bd9cc6 0xd9438e8daf11ce 0xeb61ef8e630b7a 0x11a432583b30829) (w 0x113c6a645bd8f82 0x1f643ae491b93ae 0x13043c185bd08d2 0x304428184fd097e)) (q (w 0x1ecc3d68dab104a 0x8d460845bd8f62 0x71a4e5c8eb0fb3 0x12243708049047e) (w 0x25424fcc5f90bfa 0x162459749518d9e 0x43e146810e9463 0x162a146c6c51369))) (q (q (w 0x394393416582ca 0x1c9e29189308b17 0x2fa498c4cd1d81 0x184c4f240bf8d8e) (w 0x121e2cc8486936b 0x3a3a2eec0410bb9 0x57455149e58d52 0x116622c8dba94ef)) (q (w 0x3b92551c60b15d1 0xd7c5a54ab587b6 0x29ce0718a72958f 0x36ca283c6e10a0d) (w 0x183446e4ae99c8a 0x250c6a748b5916a 0x6ec49e836f06e6 0x250e239885486df))))) (q (q (q (q (w 0xc9c1d382d10d05 0xcf44f98efc85a3 0xcf62d88221030e 0x31415a83151c55) (w 0x191475a885512d6 0xf1c63383a70476 0x1b340c388990442 0x16c4003860508e6)) (q (w 0x210c64588408477 0x27ce25c847310aa 0x100c72c85790f7d 0x215442b86ed13e6) (w 0x15dc2014b2f88e6 0x215442b8b2f13e6 0x20743fd873d08e6 0x102400381cd0c36))) (q (q (w 0x8ee11d85db0b6a 0xd6407589390d39 0x12e43768acb1452 0x100c72c8eaa8807) (w 0x13f42bc8da70dda 0x13623fdc8550972 0x15e440ec4d71e42 0x1bb472c8a8d0aee)) (q (w 0x181425c86e11286 0x16c42da8409000e 0x27ce3228eba9273 0x2a343fe869f17f6) (w 0x16c42ed80070c0a 0x3aea546c4b91d12 0x2cbe34f8d91174a 0x66c3d9820d03b1)))) (q (q (q (w 0x1f7c2fd8301044e 0x2d2e32286811c56 0x2b2c15e8e531111 0x64c1048dbd0cc6) (w 0x28a45978b4b0ba6 0x5c30d869d1bee 0x1fd40088001003a 0x1fdc3e0898d1036)) (q (w 0x2a342bb87bd0882 0x1c3028e33074e 0x176c2da84b10812 0x1bb472c823b0b62) (w 0x1d4425c8e891272 0x27e215ec47310aa 0xf0429f461b87e2 0x3a24298881c8a7f))) (q (q (w 0x12e420486ed1cb2 0x1124337861a9037 0x1c30287fd0ad6 0x39642ed84b10812) (w 0x186e25c8e890dda 0x2e9c5fd821513d1 0x250c744881b0c36 0x12e415e86cd0a7e)) (q (w 0x8ec2d885db0b6a 0x2fec6188bc28477 0xaf625c843d174e 0x1a3c2fd82370fbd) (w 0x8ee11d8eb4887b 0x1ef45388d1f1d2d 0x186e3e0880f0cce 0x61c6868b090ba5))))))) (q (q (q (q (q (q (w 0x203e3228e2a8f7b 0x1ef65c187bd062a 0x186a40dc8831821 0x21145eb83611062) (w 0x3a2442188510ea2 0x3ad437682bd1cb2 0x8ec2da84090972 0x268c420461b9286)) (q (w 0x181430d87bd108a 0x250c75a84b9000e 0x1d4411d80071dae 0x2fec61982bc8477) (w 0x308c4eb42bd800e 0x2154427873d10ae 0x186e00384b908e6 0x8dc2fd423b8476))) (q (q (w 0x1ef636c86b1139a 0x219e42f860d10cd 0x2e8a441c0d1128d 0x16c43668899030e) (w 0xf6433184029133 0x100e6948db70dc2 0x11046ad8d2b12d5 0x3a242bb84031116)) (q (w 0x181425c88331cb2 0x9ec34c8695000e 0x6f401a847310aa 0xf6433187fa8807) (w 0x11cc6948db70dc2 0x1f023fdc5b50bb6 0x376441989398aee 0x1bb472c869d1006)))) (q (q (q (w 0x100c3fd888b112e 0x181425c847310ae 0x6f42da85db000e 0x20cc74489388807) (w 0x1bb472c869d1006 0x176c00386050972 0x9dc0de85b51286 0x215c11d873d0806)) (q (w 0x135444c88410e7a 0x2411d80070c0a 0x1c30c88468807 0x100e201883f0476) (w 0x1fee445802f1101 0x1864438802f10dd 0x15dc22047fb8ff6 0x213a2bbc82f0de6))) (q (q (w 0x211c20180070c26 0x34b432544038476 0x1bb4695882513ae 0x20ce4b388429007) (w 0x8ec003860509ea 0x20fc30d85b10806 0x12e456d80070c32 0x2262437c23b108e)) (q (w 0x2c14420838b0022 0x21141b085771346 0x176c003860509aa 0x1bb472c84b91d12) (w 0xe2e0038619107e 0x241440188330ff5 0x16d430284f50716 0x1bb472c80070b62))))) (q (q (q (q (w 0x241440188408717 0x39642da8605067a 0x21bc003838b0dda 0x3ad411d84030c36) (w 0x211c0038619107e 0x214423988550476 0x8ec42380070c1a 0x38ac1098988867b)) (q (w 0x8041c2438b8662 0x100e23988bc870b 0x15de03f865908c1 0x380a30dcb4d03b5) (w 0x167c538823508d2 0xb0a32cc8eb1822 0x12aa180c30105fe 0x36c66a44ab80f6))) (q (q (w 0x61c20f843c8ff7 0x16c436f85f90322 0x1b3430e8ebb18ce 0x10f62ef8c46883f) (w 0x2fda2fcc2ef19c5 0x3c445f4803896a 0x11ac743483388e6 0x11a42338c1090df)) (q (w 0x1c46388820688d3 0x1c42438c10119f9 0x32b2388c6b90512 0x8d42f74881868a) (w 0xb8452f4899845e 0x15242a248bd8506 0x151c63e49398216 0x109428349678992)))) (q (q (q (w 0x136c6f144258376 0x2c1451485df0bba 0x1c25c80ed1b26 0x141e61b870081db) (w 0xe22eec2e30dd1 0x2b444a34039806e 0x363c71a45df9312 0x2f3421847019ac2)) (q (w 0x15cc6318e1292d7 0x12f46ad49f987be 0x297e26e84d90976 0x14da4bcc28312f1) (w 0x157c5c545378976 0x309c34b89a0951b 0x348c3c28da295a3 0x1a6c25d84bd0882))) (q (q (w 0x88c22f866095b7 0x19247088e2a8447 0x265408c824c88bf 0x29262b98a490b46) (w 0x20ba584c5731395 0xfe45ff4b2f9c92 0xeac500841c9697 0xf6e1ed8b7e9403)) (q (w 0x98a5a6c3cb09d5 0x1afc6b1426384d6 0x32a401189a496ff 0x2f9c5e04ba38d6e) (w 0x23ac1ac8c72974b 0x11043258bfa97db 0x3bb47154bf7904a 0x275c04a870e97ff)))))) (q (q (q (q (q (w 0x1b2c6334c238dda 0x28fe03c8a3e9863 0x3182388c6a70e21 0x314c3974c338d8a) (w 0x1cba623c6b3096e 0x1c622fbc5150bee 0x165c5a346a78d4e 0x1102624c6dd01fe)) (q (w 0x14ac2d34c5399b6 0x17ba630c32d0a57 0x22641ce8229045a 0x7ae36e81ea98c7) (w 0x14325e4cbc90b3d 0x12cc5524c658a5e 0x1ecc5fb4aa584e6 0x31ce5f08c1098cf))) (q (q (w 0x31f651481571b3d 0x1a5c1628bf10bd9 0x1d825f8c69b096e 0x4641874c8786be) (w 0x31860ab8c608233 0x3862477c8ef0e41 0xd840d2860f181a 0x322e6e38ca0981b)) (q (w 0x186a025c4850095 0x18743ef4485833a 0x186e36c866d0b62 0x1c823efca031081) (w 0x280e1b081a517ca 0x11225f2c0f110a9 0x882498c9311d5a 0x322a110c5b10c3a)))) (q (q (q (w 0x322e36f83f50a3a 0x2932201c0f10805 0x19542304a4d8a9a 0x2b242244ca1895e) (w 0xd5c4204ac98d96 0x335613f8f1086af 0x2c4a67dcc8d001d 0xa5426e4d079cc2)) (q (w 0x56c249864a9a3f 0x1ecc3b088250f1a 0x34a65388e028927 0x348a2c1c5831271) (w 0x1bb41c588eb1792 0x163408684749273 0xc7c598410d8dfe 0x34ae2288c2e8b1b))) (q (q (w 0x2a143898d398b7e 0x1a4c06984d71a66 0x353613b870f1476 0x137400e85bf185d) (w 0x1d12617c94713fa 0x9dc48182c5045e 0x25162a889448e8b 0x3bca1f9c3f3085d)) (q (w 0x14647864d4f9e0e 0x358e2ca8ee89ab7 0x34da6b6c27b1c09 0x8ec4254d378366) (w 0xe9c676423b9092 0x11402182d299db 0x198610086609b4f 0x2e7a4a2c5231289))))) (q (q (q (q (w 0x136426e89eb0976 0x1c3c3af821502e2 0x21026d9c6ed13fa 0x2d144204db793be) (w 0x371e3658b749b77 0xa7a1b4c7d106d1 0x37661988e2b0426 0x113c24b8d7d0c95)) (q (w 0x21641b78876892f 0x212a16fc2df0c0a 0x2124003836f93be 0x277e420883d168a) (w 0xb7c0178b831dad 0x210441e834913be 0x277e2b9836e85bf 0xc845248bc90cb1))) (q (q (w 0x19663768995066a 0x277c16f838d06de 0x2bd44ca42df9082 0xb7c42a436f91d6) (w 0x1d243e28751109a 0x277e5fa851485bf 0x232257ac021001d 0x22ec46248339066)) (q (w 0x23163718d5a9177 0x23ac1b4c7a906d1 0x10925a2c5731612 0x2ebc17486870e22) (w 0x215a174c5b10c3e 0x3b6c42044259aae 0x16c42e88169005e 0x40c35f88550d02)))) (q (q (q (w 0x210c3a1861f0b62 0xa2c2678c888d0f 0x187c2d882431702 0x32266ab889e8e23) (w 0x80c22287050e22 0x1744692803107a2 0x198c35f868113b6 0x1b44455861f0206)) (q (w 0x1d0c454802f0b62 0xba45bf40318e9e 0x198c28d8c888407 0x1d0c454861f0206) (w 0xba62d886d11156 0xb9c12180b71701 0x276c2e883cf1aae 0x22a41748a7f0d02))) (q (q (w 0x198c01887431592 0x1afc36888ab0cde 0x187c2d881030406 0xc6421874f0d0e) (w 0xfd426682cf0a21 0x1b4c29086371536 0x14fc45484491912 0x19bc45580310e86)) (q (w 0x210c35f86d10e9e 0x187c2d881030cc6 0x164475440318d0e 0x40e3a6884c816f) (w 0x86c0f740318062 0xcac3d942038432 0xb9e35b89248433 0x26ba174ca050261))))))))) (q (q (q (q (q (q (q (q (w 0x19c422143d1864e 0x110e0718d3d0402 0x2152222c6610d1d 0x257464645118596) (w 0x19bc1fd85fc8b23 0xa0c5418c188c3f 0xa0c0e089c08cc3 0x210c43686c305c6)) (q (w 0x36d442586ed1a2e 0x1afe4d18db48d0f 0x198429446d19a2e 0xb8c37481030b36) (w 0x189436986c31086 0x345c626885f0cc3 0x1a1c081857309ea 0x254a382c6d11082))) (q (q (w 0x1c4614185f3153e 0x1c440758ab51455 0x15cc2ed886514f6 0x14a43308c4d0dda) (w 0x1b0c17186e90e0a 0x15cc6da86d11082 0xc4369868709ea 0x210c081859b0c4a)) (q (w 0x15cc42540319a2e 0x14a668b8103189a 0x102a2fac5f510c1 0x14a414185f3153e) (w 0x210c1718a790da6 0x37c43146618062 0x3ac0598d3b001e 0x3afc51a88628d0f)))) (q (q (q (w 0xa0c1588a83140a 0x1c1407d86868e0b 0x2abc2fa8c168d0f 0x218414182e31586) (w 0x1a1c45c857314fa 0x18ac42a85290cc2 0x210c08182e314f2 0xc60188d170e86)) (q (w 0x2102294c9a310a9 0x345a018c0310da2 0xc436188411346 0x1772018c74310aa) (w 0xc442b45dd8d86 0x14f409340318e72 0x17d636185f88a7b 0x17e614380dd0569))) (q (q (w 0x18ae0368067001d 0x27ba330c327130d 0x16445e746878ada 0x11244ae8b4c8da3) (w 0x4c409a812e8e0b 0x140a097c55d00fe 0x10da09ac0ef07c2 0xf8621a85fd198a)) (q (w 0x15cc62684431079 0x211439c874310ae 0x298442585b50e9e 0x338c292884d0c5a) (w 0x340a21bc8490d82 0x213c2d88c77030e 0x1494426862d086e 0x10de42486c119c6))))) (q (q (q (q (w 0x215c221ccc71089 0x21e442a87390e9e 0x212c292884d086e 0x18b40188a6119c6) (w 0x215a21bc8490d82 0xc4292c739198e 0x73437289270e23 0x163c4ad87fa90c3)) (q (w 0x187c2c88b37001e 0x2f7c0cd883d194e 0x1ce442b86ed0a0a 0x21844258dad098e) (w 0x2124360862d0062 0x21040e686e5124e 0x10dc0818db505de 0x3bc00c8762886f))) (q (q (w 0xa6414d8b590672 0x9dc4dc82c51b26 0x164601e8b0081df 0xd846708505053a) (w 0x1c4442246c184ee 0xb2c42a884b0e9e 0x10de081843709aa 0x20e45f981591441)) (q (w 0x100449b80fd037a 0x20f457f88e9001e 0x1bb44ca8bdf062a 0x147c42682ef1326) (w 0x36d421b862d0bea 0x10dc3738840886f 0xb0c2c882c0886f 0x66c5f9451f84ee)))) (q (q (q (w 0x1646670850501d6 0x10de68b84371b69 0xb1a2fac5830891 0x39a2316c2c319aa) (w 0xcc477846e7864e 0x21860228d8a8e23 0x219606580d30e21 0x3c02436c171123d)) (q (w 0x149408148798992 0x149642580311a2e 0x345c01883611325 0x1484173847a9153) (w 0xb02173c0310572 0x6434d84bd187a 0x26843848b5314f6 0xebc48f8a0913ba))) (q (q (w 0x22a468b80310c2e 0x300223dc437107e 0xb9c5a58709980a 0x211c259852107ea) (w 0x40c736883908f6 0x189441f88a91a2e 0x2a42173c4370a4a 0x32c466181e9088a)) (q (w 0x1124337861f094a 0x20e40718cb710f2 0x1bb45ef8e6d107a 0x1ce437484c710ae) (w 0x20fc1738dad1092 0x10dc15c86d30d86 0x345c08187070062 0x22a4312852509ea)))))) (q (q (q (q (q (w 0x1b9c41f41e98b6a 0x345c45481e91082 0x213a018c031086e 0x22a408186ed15be) (w 0xc60188d670062 0x13243b382a30e31 0x36d20f4c6fb0a96 0x157c43140318062)) (q (w 0xb9e18c87828547 0x52e04283890295 0x52c57d8a051d49 0xf820a5c0d9020e) (w 0x351a026c043009a 0xf8658d80e511aa 0x227a21bc4710af5 0x1c32222c89d08e6))) (q (q (w 0x21020cfc331033e 0x3dc28742ef85de 0x22dc6a8447b899e 0x321a292c4a90782) (w 0x98c00f462586b6 0x13342c781128da7 0x1b9e1a488408227 0xaba44ecd5909d1)) (q (w 0x2a1a1a3c18d068e 0xd261a4828506e2 0x1d746e086470fed 0x1bbc06380cd1a6a) (w 0x1c3c4c387130d26 0xdc613b83331a66 0xdc4387846514a5 0x16ec40e44658666)))) (q (q (q (w 0x207625c8e590e16 0x207434a843d0589 0x24140768a290036 0x2102076c0071c66) (w 0x1664251443d95c6 0x22a625f8c9e8947 0x1e0c5a285ad1492 0x275c5e486491c06)) (q (w 0x20045848d570dda 0x260424948b7932a 0x168c5848801116e 0x26544eb82151306) (w 0x124c32c824c8927 0x124e499800e849b 0x2102400c62719b9 0x16fc26e48b7925e))) (q (q (w 0x23ac6918f0891ab 0x11a42ba859e924b 0x26c0238e7c924f 0x24be02580791472) (w 0x246c3878ba113ad 0x24de2ba856f0dda 0x11224adcbff1ca5 0x1d45ba83cb1bca)) (q (w 0x21024e0c15d12ba 0x38c420492b9256 0x193c6ac8eba93b7 0xc9c51d49ef8d96) (w 0x285e50b88409443 0x67a143c2871081 0x3a643c14a298d36 0x38e07182e89457))))) (q (q (q (q (w 0x371447985e712e9 0x234c105876e85d3 0x1dbe1918eed073e 0x21021a7c34f1081) (w 0x5fc420418b8316 0xabe157884082ff 0x2102159c2b31081 0xb6c42042b7856e)) (q (w 0xac6158884085b7 0x2102171c2e31081 0xab442042b5856a 0x234e4858840855b) (w 0x39a474c8e91081 0x37c42040e78522 0x36606c884081bf 0x210206ec0dd1081))) (q (q (w 0x39442042a7854e 0xaa6154884081cb 0x2102361c6c31081 0x1b3c42046c98d92) (w 0x1b3636688408d9f 0x2102175c2eb1081 0xb844204185830a 0xa0e141884085c3)) (q (w 0x2102142c2851081 0x61c42043418682 0x6360c68840830f 0xbea0c8c1911081) (w 0xa4417b42fb8522 0xbd614882f485ef 0x65a0c9c2910325 0xa440cc41978522)))) (q (q (q (w 0xa9615288408333 0x2102155c2ab1081 0xd44420435386a6 0x23ce4f8884086a3) (w 0x2102485ca151081 0x281442045f38be6 0x267e4cf884093e3 0x2102502ca8b1081)) (q (w 0x24044204a119422 0x285655488409203 0x2102524caa71081 0x2c5c4204a53952e) (w 0x29f657f884094f3 0x2102415c82b1081 0x2cf44204a7f9716 0x2a1e59488409507))) (q (q (w 0x2102300c6011081 0x3064420490f921e 0x254e4a988409517 0x2102548cac31081) (w 0x2cb44204a979826 0x15062a08840953f 0x21024fbc9f71081 0xa446544aa79902)) (q (w 0x2abe5fc88409553 0x210255acd0d1081 0x344c4204ac39a0a 0x2b8e6c7884095bf) (w 0x210257fcd0b1081 0x373442045438a86 0x2c5e71188409603 0x210258dcd5d1081))))))) (q (q (q (q (q (q (w 0x2aac4204b299c9e 0x1f8e3f188409557 0x2102558cab11081 0xa4458348099012) (w 0x25a64b48840960f 0x2102205c40b1081 0x2bec4204b2d9812 0x14d629a884095f7)) (q (w 0x2102061c0c31081 0x201c4204b3d9706 0x24b64968840900f 0x21020dac1b51081) (w 0xf1c4204b459d5e 0x21f643e8840878f 0x35fa49ec93d1081 0x29cc4204b4b8522))) (q (q (w 0x162e2c5884094e7 0x21021ffc29107fd 0x3a844204b4d9e06 0x2e0e6c4884096ff) (w 0x21025c5cc5d1081 0x25444204ba1980e 0xdde1bb884092a3 0x2102017c02f1081)) (q (w 0x2e442040338066 0xc36148830c8173 0x21025f9c291181d 0x107c42045638ac6) (w 0x25e64bc8840883f 0x2e8a546ca8d1081 0x22f44204ba38522 0x17762ee8840917b)))) (q (q (q (w 0x3b822fcc5f91081 0x88442042918522 0x2bae57588408443 0x21020f4c1e91081) (w 0xf84420414b8296 0x2c5658a884087c3 0x21021a3c3471081 0x38c42043498692)) (q (w 0xedc4b98d7a81c7 0x1c8421b88ea9083 0x2bbc14f44378dda 0x5ac14f497381a6) (w 0x15c4232859e95df 0x299c57d437186e2 0xd0415a446593e2 0x1b2c44e4a67850a))) (q (q (w 0x2efa44ec517098e 0xc6c10c4bbf8db6 0x30f418987628433 0x131c28c859297f3) (w 0x33cc0d88e528b27 0x23fa5ffc1570f82 0x1a242304c07992e 0xffc01080270872)) (q (w 0x1a7c5bf8589149e 0x129c1df84c70e4e 0x129c70589450a3a 0x32347958448804f) (w 0x35a452783ff0266 0x4ce01384c70a3a 0xffc28980b50891 0x147434f86a9191a))))) (q (q (q (q (w 0x326205ac027098e 0x2d467a41338266 0x2cc28984490b02 0x9c28e800d169a) (w 0x147434f8cfa801b 0x360068cd1098e 0x340998cd112a5 0x382a006c51d0b12)) (q (w 0x13aa006c00d0962 0x13b434f89311026 0x147401384c7001a 0x33d405d8544816b) (w 0x35a405a84490b02 0x34276869f0d42 0x36263851d004e 0x2f1a013c99510a9))) (q (q (w 0x2d61d385f902d2 0x151c22480f70a25 0x2bd205dc00d0aa2 0x4ce27384311b4a) (w 0x131c099890d001d 0x147466883ef1646 0x161425880bb001a 0x342a385510892)) (q (w 0x344464a8502801b 0x3c1018a048177 0x3d407d8b9110f6 0x6ec1708b2d127a) (w 0x23ac4188daa8267 0x348c56542038dda 0x76c1078e2a8863 0x30ba107c16b0662)))) (q (q (q (w 0x2502230c9fd1606 0x1a6c25e82c51872 0x139e0b58e74894f 0xf0432886330b9d) (w 0x13742288ada8783 0xc0419d450389b2 0xc061b0839919c2 0xc9c19282a31195)) (q (w 0x18ec0c385d28547 0x15163198ee28a27 0x2d822a8c4cb179d 0x147c4c485f98c4a) (w 0xb44504472781a6 0x8d44dc42d1864e 0x2e4416942358462 0x243613f80f290f7))) (q (q (w 0x2d244ce82c7007e 0x380c3bf81a50c1e 0x227a498c3610f5a 0x11542b342a38546) (w 0x2c0e1998a3a95eb 0x2c8e42681550b4d 0x10bc24584b10966 0x216a5a6c6330786)) (q (w 0x1b844a388971606 0x32ac06289490ece 0x5a42b384c90a76 0x3c2c20386210a7e) (w 0x2d3436584f501e2 0x31458147678b36 0x2c646ea84489293 0x21545b0cceb0786)))))) (q (q (q (q (q (w 0x212c6a4883d1292 0x154c45d47678ece 0x22ee3b3884c8aa7 0x1bc0108ba31955) (w 0x242442249498786 0x335c42a80c50ea2 0x22ec40c8949001e 0x1d9c31983c30aa6)) (q (w 0x154c006884c8aa7 0x1a2c2e945538ece 0xf0c010802d0872 0x238a345cd490c66) (w 0x241c47088691302 0x352434583ff0612 0x14940c94309898e 0x18cc39c86e9171e))) (q (q (w 0x10e401188531aa2 0x14242b38af51aa2 0xfd45b083090a72 0x18cc1e186cb001a) (w 0x214a184c553169a 0x1d0c78545098aa6 0x142401884070e9a 0x159a184cb4d0612)) (q (w 0x1adc03483c11032 0xc346558cf70522 0x1b2c184800917e6 0x39a148c6330786) (w 0x13ac35b84cb11b6 0xf0c365829109d2 0x333422440e78c66 0x2aa400783c100d2)))) (q (q (q (w 0x29043fd86b70992 0x18cc1e186cb09d2 0x12743dd429181ce 0x132c2248aa9001e) (w 0xfca184c6330786 0x32aa186c449093a 0x1534186830911fe 0x18cc07382910aba)) (q (w 0x25242a243f38786 0x39c148854d07e6 0x3a073c6330786 0x21e435b830d078e) (w 0x1b2c4ed898f1956 0xf0c0738ba10c66 0x39c5d0800e8523 0x12a41f343f38786))) (q (q (w 0x1adc487430d861a 0xc341f94407878e 0x18cc07384070786 0xa442458b22861b) (w 0x3c1f384b312ce 0x39c5d08633080e 0x215a073c30d0786 0x11240aa83431306)) (q (w 0x12cc28c85a71096 0x39c24584a9093a 0xc36078884a8523 0xf9e322864f0ff1) (w 0x11221f9c30d10a9 0xa4442644078992 0xb52148c0e70a46 0x17b4347819b0742))))) (q (q (q (q (w 0xdcc21983d90906 0x1ae43558dd70046 0x18cc1e185cf0b56 0x1a0450e43a18d96) (w 0x11402182dc89d3 0x23410340438866 0x19cc2cc84891496 0x14261e08448811b)) (q (w 0x174a027c04f19e1 0x2132292c653031a 0x212a2a2c0e70a46 0xa8a2a9c0e70a32) (w 0xa8e5f288cb0e92 0x12fc71d8bc91249 0x1a7442588510ae6 0xa6415186ed0716))) (q (q (w 0x9dc4a380c51ac2 0x151407385190a26 0x173c2d586b71d76 0xf9c2e981690d96) (w 0x2152151c6330786 0x260c7078cdb049a 0x214476b80f10ae6 0x39c28c884b107e)) (q (w 0xf9c3658ebb0a8a 0x17b2126c2a30786 0x3b5c0d281dd1bbe 0x18cc1e1883f10a2) (w 0x1c2c42a42a38522 0x1a442d585cf0c8a 0x18cc1e186cb0546 0x3a643d442a381e2)))) (q (q (q (w 0x19ac39f8827108a 0x1540ef8d830416 0x17ac1ec83e50866 0x3b5c42a81a51626) (w 0x191441f885710a2 0x5a44d285d30b56 0xa4431983c30546 0x1af2151c0f1049a)) (q (w 0x339437585391012 0x27fc38588450892 0x101c380823d0e7e 0x1d2c30d86d91bea) (w 0x215c3228c9d1c2a 0x3aec269885502d2 0xa8c2d886210a7e 0x93431983c30d96))) (q (q (w 0x2ef2151c0f10572 0xa8c2a943e78d56 0x5a473981868547 0x19cc2cc83e6897f) (w 0xa8c3cd838089a7 0x1122269c4d30786 0x35442e984d309d2 0xe0435886ab0c66)) (q (w 0x134e1e182a30f36 0x12fe42a84bf081d 0x154c07882a309a6 0xc22269c24d10ae) (w 0x12fc42b43098992 0x154c07884d3134a 0x936319824d0546 0x15f2151ca570ba5)))))))) (q (q (q (q (q (q (q (w 0x3c442a86330786 0x12fe07385191096 0x15cc2d1815106dd 0x248c137873f10ae) (w 0x3c442a84bf108a 0x151407385191096 0x2082264c1cd049a 0x191425f885513ae)) (q (w 0x18cc1e18edd0ba6 0x198c339842489a7 0x13a64de8856884b 0x3b5c428873f0742) (w 0x64c011843307e2 0x153422484251b7a 0x2a14199883d0aba 0x212c25f8855108a))) (q (q (w 0xa4428c86330786 0x5a407384c90a8a 0x39c28c830d09a6 0x210a186c24d1086) (w 0x198c52143a1849a 0xf340cd85eb03b6 0x16ac3078c6f1722 0x5a40c888750d56)) (q (w 0x3b7407888330b9e 0xb7c55a87530c9e 0x146436583a1005e 0x138c14885230a4e) (w 0x18cc186852501ce 0x13c00743cd8786 0x159c22487b5011a 0x1b2c5c183c70a76)))) (q (q (q (w 0xa0c07384df0a46 0xf0c319852506fe 0xf34399830d0dba 0x2152046c6510522) (w 0x172454183150e26 0x2ad429382df011a 0xc341e6873309c6 0x23632286cb01ce)) (q (w 0x15742a6867d0891 0x20f4212c6b115f6 0x12fe3898845065a 0x119c227856d173d) (w 0x3afc2d385a31906 0x215425f8845084a 0x16d4425808d0b9e 0xf0c31985250d96))) (q (q (w 0xc3416f85190dba 0x39c1e687330a8a 0x103a046c24d1086 0x18cc1e188551212) (w 0x10a126c733018a 0x28f414e4043809e 0xf3642583d9061b 0x10cc0f681e510f5)) (q (w 0x31414880b3079a 0x215c0b480e70a32 0x194c0c98545049a 0x269401683c30b9e) (w 0x3c36586330742 0x2ce31989a5005a 0x232c76d8eef113d 0x1a421983d9061a))))) (q (q (q (q (w 0x194c0c980b30372 0x5a401688570c9e 0xf0c36589a50b9e 0xe842a282910c66) (w 0x39c28c824d018a 0x36f446f81928167 0x23f4331835901d6 0x154c2b9871f0e46)) (q (w 0xa44319829d0d2a 0x5a405980c50742 0x15141268857005a 0x3c1ac8042805b) (w 0x2c0c41e80db0e46 0x1bb435c86ab018a 0x2cc1d082910c66 0xf0c0168edd10aa))) (q (q (w 0x39c28c884b0ae6 0x2ce12688570a8a 0x2cc0708b031079 0xb476e80c510aa) (w 0x2e44021402d8786 0x275c46540b3801e 0x120c6f5885712ea 0x8c21983d9189e)) (q (w 0x193c3298c9b0012 0x12dc20383090c8a 0x173c1e086ad0d66 0xb42568d61134a) (w 0x146431983c30d96 0x2342a2829101ce 0x132c059402d8742 0x12b46b083c70d5a)))) (q (q (q (w 0x18cc292808d0522 0xe8401682830786 0x173c1558d868167 0xf0c365864f1dba) (w 0x2cc016808d0c66 0x1b7427485ce811b 0x10c4a9424d8d56 0xa443658b91049a)) (q (w 0xa0c1e186330a4a 0x21541d0802d0166 0x1024489402d811a 0x10e073802d09aa) (w 0x196203fc07f026d 0x12c42d4408d8ae6 0x39e4ad83988167 0x4de1a7818b0569))) (q (q (w 0x2e62126c18d0569 0x25b2148cadf00ea 0x2e7c3b08be10fb2 0x192c792881f1046) (w 0x8d611a87208557 0x3132184c55d12c5 0x1bbc2d38c6108ce 0x1b5c2ee430d8e1e)) (q (w 0x10602081ac8743 0xaaa0d6c3171851 0x275c5e482ff042a 0xaae37688eb0e1e) (w 0xf3603a80df0261 0x2fda212c20b1311 0xbc20f443388ce 0x13267968398897f)))))) (q (q (q (q (q (w 0x4c3b18dff1b2d 0x2ecc20e84bd023a 0x2e7c1d484911b2a 0x275c1f1821514be) (w 0x15bc2ba870f126e 0x30b2269c6ed0c1a 0x1c843d486910fd2 0x8a472d44df972a)) (q (w 0x199c56544e99676 0x14e672987b10a27 0x1b8c26780f90a29 0x26e401e89028a77) (w 0x9dc6998726807b 0x2a022a2c3271442 0x136c341817b0f3e 0x16d43878693150a))) (q (q (w 0x136e51080d3064e 0x136c2a9c6951a65 0x27ca26dc3270e1e 0x115c29e4567874e) (w 0x297a29ec5651e6e 0x394c679456599a6 0xe744d68a228afb 0x17264d687b68b53)) (q (w 0x28222eec9bf0569 0x186e1938683156e 0x2102310c66b1859 0x1a44236464b81a6) (w 0x171e2e385c5167e 0x400a83ed1369 0x1efc3cf87e91c6e 0x1a5c63d84bb0882)))) (q (q (q (w 0x23b42b880ec87db 0x3b64a189051b3e 0x2122189c6190625 0x11f46494659960e) (w 0xb2e07882ca88fb 0x240c3d0835f08ed 0x9dc00280a90f4a 0xafc2608a9288ef)) (q (w 0x54c12c45078a0e 0xd9c11a42598f72 0x19f66bc8942846b 0x27c4496843d001d) (w 0xa0c5948d430d3e 0x27c2345c2e10f02 0x37c47488bd1a6e 0x1a2e170868b18de))) (q (q (w 0x297234fc0e11381 0x16cc0bf800f1556 0x240459e88f3087a 0xa0c4a68d010d92) (w 0x29ba355c6e3142a 0xe3c4944701929a 0x1e8c4eb86470406 0x2bfc3d68169107e)) (q (w 0xae418a831b056a 0x1bb453d86cf0506 0x21242ed89db132a 0x2114017884f000e) (w 0x1c9e648883c8e47 0x29ca391c8450e46 0x276c2aa80b315fe 0xc541968151107a))))) (q (q (q (q (w 0x278c426856b073a 0xd8c58489cb1676 0x1c42486cf0e46 0x2ce01786ed108a) (w 0x2cc302813310b1 0xe3c10140b3805e 0x1f92099c31b0496 0x76c1dc81a10432)) (q (w 0x2f1c4f5813303c2 0xad457f8169107e 0xc54196883d13b6 0x1b3c26a86ed0506) (w 0xb44278877004e 0x214442a88450812 0x20fc0998e1e805b 0xc5415a8aff02d2))) (q (q (w 0xf7c48d8283132a 0x2144423860d108a 0x16f45fd42038166 0x118c0ed87c10342) (w 0x5a441f84490266 0x2bfc52683090a72 0xc5418d832b056a 0xf7c48d86cf0506)) (q (w 0x2114306815d13b6 0x1b3c4ed8203132a 0x4ce42380b310a2 0x1fdc24c87e10779) (w 0x19942bc846e8407 0x4cc393430988d2 0x21540598845005a 0x2cf418a870e805b)))) (q (q (q (w 0x21240038ed710ee 0x215437680b3005a 0xb627a82cb10ae 0x1834059c043108d) (w 0xb2e428813390ee 0xb8459685430e01 0xb2c0178859071f 0xa0c1c743b98506)) (q (w 0x2e2c0e08952871f 0x17f20e0c02f0506 0x2b8438c8f1d0d12 0x21c420084e306b2) (w 0x254c15381c518e2 0x1122153c6c90506 0x163c4808657017e 0x20e45cd8ddd1722))) (q (q (w 0x1454570884d1cda 0x21c4200851706b2 0xa0c0e2810118e2 0x20fc42284c70dc6) (w 0x2e6c41c41c5871e 0x2dd42ad87e70892 0x2ecc0b485c7074e 0x3afc15a82091616)) (q (w 0x1ed457e8901040e 0x145c426810f1bba 0x3e45c38847179e 0xa0c0e082a7001e) (w 0x213c26386c90e0e 0xe3c1dc8845005e 0x6c465941c1838a 0x20f475f82fd1766))))))) (q (q (q (q (q (w 0x2e040c58a8d040e 0x3fc6ee8901056a 0x2abc69f8847109a 0x7140e089530016) (w 0xa0c422838f107e 0x1c545ba400b8d92 0x213c2d980b50d7a 0x131c0c580b9001e)) (q (w 0x1b244a982b510a2 0x706511857c816b 0x29c3da8763107a 0x27c75f89d4838b) (w 0x3c5c08029151a 0xbcc02d805d038a 0x76c0ee822704a2 0x66c0e48c7f047e))) (q (q (w 0x1b8c05a8b9116ce 0x211c41f81690016 0x1d1c42688c5141e 0x212c42288570772) (w 0x254c15a8aff005a 0x1102014c6c90506 0x2c2c5d98be117ce 0x94405ac7b10f66)) (q (w 0x3afc1cc839f06ba 0xf3c59c41c5908a 0x112435e8cb10b66 0x13b465b854b0e2e) (w 0xa9e26386e314b6 0x211c4b481c5107d 0x2b1442682a70a32 0xc541a98901044e)))) (q (q (q (w 0x1c1c14189530052 0xb4425800b0d92 0x89c0e2402990ae 0x71618a83531202) (w 0x4040df838319f9 0x2dd42e58642854f 0x12bc32a855b0d1e 0x924179867f0892)) (q (w 0x76c0ee85950b1e 0x2d9c027819b0a2a 0x20fc08084c70dc6 0x38ea237c2a702d2) (w 0x17142288b3f0dd6 0x16cc2d68b5b0d7a 0x25b410480b9109e 0x5a423783591722))) (q (q (w 0x146442381c5056a 0x131c38382830dca 0x215c00588510772 0xb8441f8ac5109a) (w 0x40436486e30be6 0x716016884b0052 0x13b465b8cb11bb5 0x131c36486e3038a)) (q (w 0xb442580290202 0x11be75f85a2838b 0x32ec2b58747109a 0x276c26386e3108a) (w 0x29c437587208933 0x132432b83190e32 0x2c2c1ac8b910732 0x6c42b58ba48a73))))) (q (q (q (w 0x13c41f8515127e 0xa9c48085391652 0x213475f8b0b1766 0x138c28c8517108e) (w 0x7144ed883d0932 0x2c42880290202 0x1b8c141884510ae 0xb442584c70d92)) (q (w 0x860108a5a8017 0x211a014c6271915 0x191c014857b1c7e 0x2b2c4eb866308e2) (w 0x15ac426833d1096 0x5a41318a128053 0x8c473681db1072 0x380c41f88591676))) (q (w 0xc6c07f8645165a 0x2b2c41e8315064e 0x1c3c2ba884b13ae 0x1bb4014857317be) (w 0x23ac10485db0b6a 0x21141ac8b9106fa 0x2986ea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(5,76776124557402535655055412),(6,123709488275657),(15,7674638256168252850309),(16,73752444958323253210849413),(19,16912474172),(20,571986031109812642404457291861),(22,9371810781186342182964),(23,127008962437172),(24,2040039),(25,59243416400315122732539956),(28,47832446869511),(30,34088551882759),(32,21460573363691889757585447),(33,15369674953),(37,126457260597391),(38,574474001738252496559116836999),(39,9076694405056833142919),(41,7305658333200229924999),(48,257522661221307970811783872528),(49,653661659850430338636724617220),(63,67405731934249298007662740),(64,108313439338637),(70,38388006895679900590964765),(71,113260906021007),(74,32945590051500394952376348),(78,7674566190327542120583),(80,7674638256168252833927),(89,15369674824),(90,38386973769909437672554528),(91,9408825870374608806038),(92,9335083923479846879284),(93,70126220505419381507285014),(94,127008962699471),(95,9335178530960543686844),(96,1040435979809603719),(97,6936804520367957893172),(108,86321663205428),(110,117107988783156),(111,86321663090740),(113,66498779175494311507755060),(114,117107988668468),(115,14905541237433833062432),(116,116558702747783),(118,164712784304815400009048508664720407101444),(119,30528586971505176942649382),(120,139102516093015),(129,2039904),(134,631415919036265033522105000068),(135,118210050556051),(136,986406527840714899),(137,1126020867820282043),(140,37782400260717318534078493),(141,76473081477279882985767057),(146,3099219652963989602310),(149,9335043388883103547537),(151,64382863919840119001161876),(153,1035945020404605031),(154,423386198628032519),(155,73751042816591677388529716),(157,8228238735114278961292),(158,68007870329103000978653317),(160,53332421566496),(165,77077212075463598836686900),(170,85771571437601),(178,1013423728363749521),(183,25389656068923176257732614),(188,222852783928990245327164710916),(191,95119098552372),(194,92919806599220),(195,125905424130100),(197,95118829854772),(198,125905692565556),(200,125905155432500),(201,774711505958502453),(203,1026913085091250229),(204,1026915284114505781),(207,563017027187785773),(212,4058752127208975163439),(214,35738087759892),(215,468430990323638319),(216,292758717542432797),(218,1139527816062410804),(224,122106193690957169941643293),(225,1787976884513071108),(229,1035927981732978822),(231,3099179116718851145732),(232,311992023466418580665611681865),(243,68726255263789),(244,42041825443646537109557233356562014260),(245,5172564151739347282571593406758982),(255,220455974060076),(257,17281992423875962987930555386316767248),(263,38388006927186405009727526),(268,1842040971433844782),(272,127008962355252),(273,138554371768461),(282,572024226576769071),(284,12819341489),(285,1013427578131259513),(289,8560329705974398378119),(290,131401304367238),(294,73752924452052736723288116),(297,1783457341564592145),(300,980468157966578024442530897949),(301,2361444477154332344336),(305,12483698833),(320,9408879910273146044582),(321,12282388532),(322,12550823988),(323,12013690932),(326,9335097462319832735945),(327,59243416400319521383055493),(328,77076658673141387415822388),(329,237713202851774116047855476780),(330,1639370194458026028),(336,292763116058705949),(337,8560320682279046193212),(338,103916265316404),(339,968374537145409671),(340,101715899752500),(341,4686035999657739141193),(342,846777896022474804),(343,9002857885867223318580),(344,9002857885867223187508),(345,9002839868169239298100),(346,9002857882567748780084),(347,828757449729155124),(350,4612231004015917965384),(356,1062977069368344687),(357,126458132373609),(360,8560320643241081315381),(361,855785096552431766),(365,9076653869361651695668),(367,106115153993780),(368,101717107875892),(369,136901614297140),(371,222852783929048801468572074013),(372,38387195238944507204976679),(373,106115288604724),(374,436900845800923153),(375,136901614182452),(376,4095636601008770613294),(377,109960826789897),(378,1116998273120780341),(379,1116994424628641845),(381,1116998273120665653),(384,2576173048440578835925082298351638),(385,6328060360181115262208229231664379880652867770237225066086404),(387,71335183677961896652873934),(388,4686036001306335371334),(389,628940642424331268322118254734),(390,4612122903329397538845),(391,563001636575420442),(392,436884902009708561),(393,4464440855001540378631),(412,1819489987813892140),(413,37478951172067865758367772),(414,123703179010133),(415,106115557081245),(416,103916399468596),(417,140202431127709),(418,139100905914525),(419,73752924474574033730773044),(420,1126006022265348148),(421,3219781),(423,103915459944500),(424,139100905906228),(425,139100905775156),(427,77078282130749906077515828),(436,2361467000100808409132),(438,4648863265240792809516),(439,58337459990946486665846878),(440,37782510923150869070675997),(441,106115691372716),(443,1148524020133584948),(444,12953575596),(447,140200551833772),(448,17114325164),(450,1135012671898640540),(453,572025875844210733),(455,8523364153083968167988),(461,31435871794158843229233184),(464,1121523865061089332),(470,2576175538225112369901912153579564),(472,722987209224468274106188791845),(476,7933059319029172084788),(478,802216581217963559589350285382),(480,1099004218328064201),(483,8560320698774203703348),(486,66497856775238581174181940),(488,563005483121025065),(491,574473094970082798742581878982),(493,3837359664329499680776),(496,73752592536779441709293620),(499,1148548762098712766),(502,11053765909917265863006104869530280946202715783208),(505,117662039375993),(507,7969961829224622252167),(511,702644564997996597),(513,1139536058171293783),(515,117112150016204),(517,81922609283100),(519,2089024),(527,589330793846625478553500041268),(529,1013431426824708302),(530,270246217769164845),(531,544758907139085357161963921540),(532,495452590638293065),(533,3689691127350883926025),(536,314474552969038610054706028588),(537,123315045737122798183743532),(539,38388006891177951707627582),(542,9002857885867223064628),(544,224306412503116),(545,7084121750183130882103),(546,1139528367697559616),(553,9408879935014238273736),(556,76775349870719781284741294),(559,4686036001857030864941),(560,37782068133739105630912532),(562,631415917375810344716061515828),(564,69827377635407),(566,38387896246746154290192452),(567,85768417296449),(569,16979255381),(570,968384434159108228),(571,252559415088166876883751968787),(573,1108007568621101203),(574,9076843046387410673871),(575,7637744768020833730696),(578,3837170492802037260324),(579,9408807865323961450646),(585,8191327264457543008388),(587,32946918298147842523758608),(589,8302025743848468717728),(591,7637857366808617689224),(593,9408771827179080302737),(595,2109625644049722315817837926858756),(597,7564070381717485133959),(598,1022438075987951764),(607,71939794170730649237487668),(610,14757823148216879308818),(612,35738289020960),(616,123709890928846),(617,21104030033898618977853749853470400558),(621,69215615241802052503248936),(623,21103725755664602350500046195415957548),(627,4021858611570007154696),(628,4685968447862754123823),(629,990910679573102740),(632,779215654804922503),(633,9261364524272049627284),(637,1035953272043544681),(641,314469716380293918000402497556),(642,571992890495377446),(643,17115575196125202663735135928985116676),(644,9003042556544374390985),(646,999917878962077846),(648,14363033724),(649,572025879065509935),(655,3173222820734921252885),(658,1044961020786090036),(660,138546988458037),(661,37782510936674313141977120),(666,4949383369999090259622760438464564),(667,572008835830161434),(669,999917328065290387),(670,5111721884058794651221616871342228),(671,1099005318041018569),(672,1121514519011074100),(674,309515236140058256838337404968),(679,9335151509363181977757),(680,604183655912936424537983180932),(681,68727731560493),(684,76473782561670215352418461),(688,9371981942711529709673),(689,8449568153646620778548),(690,14647097643379563339782),(691,1099005318040232005),(692,4021840609816753848364),(699,8117504253867792375965),(702,122106193690957170881167389),(703,105785658232685275244003406),(705,1126023616599310493),(707,9408852906269715611783),(709,8560320691626237272116),(710,8389091381),(712,4706091023448653364388929567383605),(713,1148536116775346377),(720,8486529217774857560160),(724,1000293937535716012892723871773),(727,69827377356839),(740,1416229364620517914509950446743378447099592744),(742,68725181423645),(745,1062977070777794724),(748,3837359656632179826705),(750,73751411773994993778720820),(751,2029380564179484909574),(761,74357940746170611323273268),(762,9224385462233481183389),(763,42374213577181429352227435052864430230),(764,247607655226182268162763169796),(766,1071984270166769830),(768,8412688192242478899252),(776,3800452665382795665449),(781,563005484463300661),(783,1044962121573064870),(784,60818793184683017401603868676751687726),(786,1751935993403334700),(789,110510717673609),(790,2287643987311497232388),(795,1121522215726686392),(805,55531041890309),(812,116558701961237),(815,76473782561661419192287405),(816,562985691240636436),(827,9408884439714182652111),(829,76473561142190688398115016),(830,4685909891720541708343),(833,68726725025845),(835,53332421566486),(837,855784545857019956),(847,73752408055824055629127813),(851,9335178530961013309619),(853,76472491019339938500100148),(855,139104865656919),(863,136897721016373),(864,38386567995586860485615652),(865,16712114228),(868,16980549684),(870,16443547700),(871,16443416628),(872,4949472509238775234883043886080148),(873,7674683292164526555269),(883,106115556941876),(889,13503588686185123004494),(891,28412966872730374338822148),(892,571987392802971689),(898,65894427121817113412665477),(900,574469468155712448460435415174),(904,309503447969474753250602401796),(914,8412417925680925843484),(915,85770430816321),(916,9408938487307757568178),(917,743151116342337574),(918,1148555359436914863),(920,56825896815999337094086789),(922,17114603644),(923,17114341500),(930,255033179546553311831286497284),(933,140203236565190),(938,213856219611140),(939,70126220757660545743331415),(940,216055242866692),(941,243207025469734916),(942,218254266122244),(943,46732801245204),(944,213858904293420),(945,222652312633348),(946,3318039),(948,468429892288651341),(950,70126220906301878401376392),(951,562985691106353184),(952,19345063877848428137775132),(954,3252501),(956,3318037),(957,3350805),(959,3252503),(961,3320765255823988736044),(962,3350807),(963,3219739),(965,3318043),(968,2089084),(969,3318049),(971,3219749),(972,3252517),(975,3350821),(977,3252519),(978,88859811125191751070040070),(979,13503588675189469765710),(980,216057927548972),(981,14646976032994075500562),(982,217707194990636),(983,563003834994483255),(984,222105241501740),(985,224854020571180),(986,117110270566547),(990,77078282337941882249027756),(991,216060075294796),(992,222657145061452),(993,1843264),(994,1581182),(996,1026918033095172228),(997,9076843046387410395302),(998,3350845),(999,3187007),(1005,1040432681274671254),(1007,106115557081140),(1009,106115287662644),(1011,53331213426705),(1013,3252551),(1014,3285319),(1015,3318087),(1017,14647120165776485146642),(1018,218259904036963),(1019,217709342736460),(1022,252568181091784311385539313736),(1023,3318097),(1024,1071983719337238694),(1025,8301823051074750234764),(1026,3318111),(1027,1112492474402766900),(1029,9371981927318366920809),(1030,8486529200182671515712),(1031,130300651741244),(1032,3837377668281373466665),(1033,959377234770149510),(1034,1026930674324283433),(1035,18135842856281024290144260),(1037,38388006931717495716503634),(1038,2535603289563668006457667412885573),(1045,604183654732187160241427783732),(1046,4538394495273078022217),(1048,563017027993190445),(1050,9408668240540568223894),(1051,702614872546328636),(1068,125355600846953),(1072,74357719596926305678991495),(1074,309510701745762383706624155669),(1075,8486403079601895841820),(1078,3837377677628094717993),(1079,69827377619015),(1081,1026930677478531177),(1083,126459139006569),(1084,9002997515050206601364),(1086,9334881264242776244252),(1087,631424986976031819071848169606),(1088,9335178530960543432861),(1089,382836208453320733),(1090,2089056),(1091,126457259958377),(1096,8412417925680926089244),(1100,468430990793498671),(1102,69219305198682468769243342),(1108,4501446956782230888501),(1112,139103053717710),(1114,9298194951023394496617),(1115,101709120962600),(1118,9002835359620735737908),(1122,1139528917520556215),(1127,1139529467276009619),(1128,70126220505421030774784055),(1129,6936696433976699617332),(1130,490947890425143316),(1139,463922444504809545),(1141,69827377741886),(1143,572017631520391230),(1144,68726725189700),(1145,9002857885867558862900),(1146,463922444504735766),(1147,1071984270166614182),(1148,67102135280663800793243798),(1149,15101321420),(1152,139100905914420),(1153,34088551882774),(1154,5839167508),(1155,9408839395470833500310),(1157,1121499673590530100),(1158,10256777044790457065478),(1160,495453140528439366),(1161,119305065365576),(1162,68726725025821),(1163,9408695258289840373905),(1164,3837386691974577856580),(1165,4686036001855420047430),(1166,1148519072331514006),(1167,468429892288585764),(1168,1148519072331612310),(1169,101709120978984),(1171,69827377766479),(1173,1013428127953821748),(1175,569512871704852527901645709457),(1176,172883549220833401560516293576421726847017),(1177,999917878962102407),(1178,609138438975003871660595593416),(1179,314474552747722727613100793926),(1180,314474552489441285133971152949),(1181,3837377660034230853670),(1182,1040435979809529908),(1183,571992889958408224),(1184,387322213545590788),(1185,8322211925),(1186,1013427027905683604),(1187,30240126828564),(1189,9408965499556988379308),(1191,74356059178275094559817878),(1192,959370087072161844),(1193,117107988676660),(1194,32946549349750620708782124),(1195,3837377671029682503685),(1196,9335025395928627650708),(1198,121510330744989),(1199,8560262140434176327816),(1200,105015844151461),(1202,7969952819276588228755),(1205,8043753304171084284040),(1206,69825498669118),(1207,5132068673496403010087977756360836),(1208,139103053660317),(1209,46733271146501),(1210,572010484829143110),(1211,3099179117818564100100),(1212,7932928714642998607924),(1213,7416460413525734768776),(1214,292763116192899092),(1215,292764215905853460),(1216,69827377405981),(1217,69825498636368),(1218,1004420927826411592),(1219,32989040254996),(1220,32989040255012),(1221,74357940935342691024519315),(1222,30226466255621554296102916),(1223,7969952819276588228756),(1224,46733271146516),(1225,2039934),(1226,8523849788),(1227,17046675516),(1228,136901613240372),(1229,16845348924),(1230,571992890495352870),(1231,1121496923536261172),(1232,55531042127945),(1233,69827377504309),(1235,19647295310230786880356356),(1236,74357940935341591244529842),(1237,8560262144832491298952),(1238,69822679752751),(1239,563005482785480745),(1240,139102919516317),(1241,105007051849766),(1243,9335097462319832735908),(1244,34088551882790),(1245,463926291520200745),(1246,15905841277),(1247,9999917124),(1249,15905824890),(1250,75566866777478066511241399),(1251,68727664549941),(1252,8412616123095850721344),(1254,140204578291884),(1255,1108005919353659542),(1256,106115691421853),(1257,3726571094801937383432),(1259,8523849836),(1260,73753035317191151377686650),(1261,117108525670452),(1262,55531042054164),(1263,609133602755144512689227243670),(1264,73753035317191151377686613),(1266,9335183032362355581100),(1267,83017289097254),(1268,314474552673895213422917165100),(1269,68727664648261),(1270,74355948497810652302508182),(1271,9335092958719668560078),(1272,103915527053364),(1273,1099005318040944749),(1274,1026930671908069381),(1275,8449437548707335872564),(1276,455617247499208736162452267081),(1277,4058752127206357917734),(1278,68726725189652),(1279,8389492787),(1280,4612154448319139618824),(1281,4685968447310448222249),(1282,846777894210412596),(1283,8389287996),(1284,68725181546556),(1285,139103723774005),(1286,1139538264443338916),(1288,9002839868169843277876),(1289,71333560125763489279221905),(1290,9076626847213594787892),(1291,1121500773102043188),(1292,69825297104947),(1293,1148555359906676919),(1295,1148553160883396798),(1297,1819489987679600669),(1298,8301953676907440742550),(1299,105007051751446),(1300,563017029201076269),(1301,309517654139239919536956620844),(1302,30240126844950),(1303,69825297080375),(1304,123709488275639),(1305,8560320698775009263749),(1306,69825498636320),(1307,8117526762517664342163),(1308,62870636653085369849487502),(1309,68723503702036),(1311,7674624745370176069774),(1314,75566940623001156706558099),(1315,3837377684775725506565),(1316,8449437545956878884916),(1317,1148553160883421371),(1318,8080633274370245238932),(1319,9076811516241478590614),(1320,4649007398023202455628),(1321,1022420481855488052),(1322,76473782494107423305220253),(1324,8302025743298780012704),(1325,9002984003701568995476),(1327,382848854179086342),(1328,1121523864994226360),(1329,9187586568370605596856),(1330,936844940499099784),(1331,9002853371271070253108),(1332,8523409190731657134287),(1333,972895730301067411),(1334,3837377677628094578708),(1336,38387490413869084560539692),(1338,8560302678878136598664),(1339,8191178622027387027601),(1340,9335025395928627650612),(1341,563017030409134125),(1342,118208037281844),(1343,8117535783463230349364),(1345,614092011044941602134019964980),(1346,68723503702052),(1347,4624934147632914851794180778467380),(1348,9408708773487305965734),(1349,7859141735599918260276),(1350,9335020892328060756020),(1351,1035937873579024425),(1352,1121500773101920308),(1353,463918595878494230),(1354,9076843046387410083975),(1355,1148536114828992564),(1356,3837197513300155637798),(1357,1040457422434017446),(1358,127007486189734),(1359,8117535783463565893684),(1360,4058752127208035786790),(1361,463926289976598566),(1362,905329638712156295),(1363,8449437545957482864692),(1366,486445391383535689),(1367,968391031362986036),(1368,8523251547150365147188),(1369,828762946816958503),(1372,66497856797758229383905413),(1373,544992186539229222),(1374,463926292795432998),(1375,8523409190730717003911),(1376,6494006103054195196039),(1377,8449437548706731819060),(1378,1139534415213011092),(1379,292764215503224854),(1380,1040457422635442382),(1381,69827377872958),(1382,9298194926832661831741),(1383,906210194384796718875747663942),(1384,4612154448319676522569),(1385,100615448477828),(1386,9371972920119112179817),(1387,63777626210742464689619076),(1388,1026935627428962436),(1389,314462765019928638537383469100),(1390,4361173682034490242070852326752391),(1391,1148515222295814196),(1393,66498779337646440899985460),(1394,4464607518428148318249),(1395,563009334029361188),(1396,222853690697250034379781521457),(1397,55615199856721261712932916),(1398,9076766473646993301527),(1399,270245117720600596),(1400,31131979875570177766735876),(1401,752158315597078564),(1403,1130522268155822230),(1404,495452590638030889),(1405,1148513574035103796),(1408,73751411801016595033145396),(1410,47832917008403),(1412,572025878663061551),(1413,69825498669088),(1414,6494042131851214160008),(1415,106115690905654),(1416,9076811516241478590662),(1417,3837386691973973729321),(1418,73752592536779443454320692),(1419,1112492474402897972),(1420,1139528917520589001),(1421,55615199933282455378272308),(1422,122609976590540),(1423,391843407506776071),(1424,62871559003799854209179781),(1426,4648867771589467684908),(1427,4648867771589669011500),(1429,9335043411426850447508),(1430,1040432130579152948),(1431,1652882090032988199),(1432,8389099579),(1433,8389091357),(1434,9408965508355497582782),(1435,1040453574210543748),(1436,118209782145156),(1437,69827176046639),(1438,1031427681043161140),(1439,4575283472122610548780),(1440,3320778767723590647824),(1441,1040453574143418569),(1442,1139511871331786804),(1443,9076798001594171465878),(1444,3837386676580274069545),(1445,139095066730549),(1447,8389009453),(1448,563007134804648013),(1449,8389140539),(1450,1004420927289540672),(1451,468430992672219143),(1452,454899300049502253),(1453,486445391383175204),(1454,3837386693624919089225),(1455,3837386691975785865248),(1457,139096341798996),(1458,100063880151094),(1459,968378385771675814),(1460,9076766462650938220722),(1461,69825297129531),(1462,8456732736),(1463,1071983720276877513),(1464,1148544913740849353),(1465,544992186538844167),(1466,9003002018100078477460),(1467,8560194582591139094664),(1468,4612154448318535409705),(1469,572024229395554336),(1470,572025876515348512),(1474,1148555359436914878),(1475,1040449725718405270),(1476,122604070346814),(1478,9261094287949012394078),(1480,12819292332),(1481,572024229395554366),(1483,5111771402567281864138860839272596),(1485,127008023109777),(1486,68725181653069),(1487,4021840617514677665836),(1491,8389353532),(1492,1148552610657673382),(1493,1819489987478298665),(1494,571992890025566240),(1495,1044962122311065775),(1496,9408879931166014644374),(1497,53331481927712),(1498,12684615805),(1499,5030646715912979893412611724214422),(1500,14905261975772418277405),(1501,562985691509088288),(1503,9408839394920943370390),(1504,314465183056012789434441646124),(1505,6107603012),(1506,76473561164703735578198173),(1507,468430992873914404),(1508,563017030140936269),(1509,463926292258414633),(1510,14631444681),(1511,604183655912936430039030988932),(1512,454893802491289620),(1513,76170591772475986719899784),(1514,563017030677864517),(1515,572025878461554743),(1516,8560329705973458854023),(1517,4949442797771027061301771655233544),(1518,9261310487120478986302),(1519,68727664549917),(1520,1824027674583752780),(1521,1783495277937418316),(1523,436900846203641888),(1524,70126220825214540153864254),(1525,1148536114828992690),(1526,334868425006228203623285606944654391697481),(1527,53331481591825),(1528,609133602643964089856338354214),(1530,981902929958609095),(1531,15053106169081231933484),(1532,67294276837966923028887300281303449604),(1533,8389492827),(1534,9076770979996205965513),(1535,2576106207235092483328596299292701),(1536,118207634522244),(1537,1787976332609732614),(1538,8560262142083443769477),(1539,66498890031621679220957318),(1541,3837386668332997222436),(1542,4503229787092090940668270696914985),(1544,69827377872990),(1546,936844940499099788),(1549,6493974569610130817159),(1550,3837138962656239099909),(1551,3837359659931050475552),(1552,562985690569449504),(1553,38388006747047917942849564),(1554,3837386693622905561120),(1555,4612154448320548937801),(1556,32989308690452),(1557,68010268680581851062206621),(1558,807170154911494033511581073480),(1560,1062976521022120100),(1561,9335178527112722612397),(1562,68726255427661),(1563,463906499438460975),(1564,3837386691972967055367),(1565,28715308972093318854197292),(1566,17531453724441157293981700),(1567,9408902454662783434928),(1568,292766964148076561),(1569,292763115857379348),(1570,1148538315999994054),(1571,77078097870489597529219142),(1572,1148536116775297207),(1573,8302021240249244057760),(1574,53332622712861),(1576,1121514519010779269),(1577,123314270987379752888311884),(1578,7010591510958125006983),(1579,609136020532996765652469596294),(1580,10847144930335655264275),(1581,30225949719762040749342724),(1583,62870636653085369849487496),(1585,3837386676580475330592),(1586,614085967522769794792330674326),(1587,37782621563094459889336364),(1588,10219933115482406223945),(1589,6457112614906776092808),(1590,100615448576132),(1591,12282159236),(1593,14942434725584272367692),(1594,455617249159622868925638058020),(1596,4575283472122610548773),(1597,3837377684775725768740),(1598,16118654228998587932967902911433711620),(1601,68723839180832),(1602,52232909922324),(1607,463901001746030614),(1608,69827377504285),(1611,8117540287063193264261),(1613,1108012517094449353),(1616,9335043405928150999180),(1617,46733606690845),(1618,382841706145816605),(1619,1040450275608510599),(1622,9335178530960543547549),(1623,571992890830938160),(1624,9076770979996205965462),(1626,571992890830938144),(1627,9002984002601856114836),(1628,292768063391268881),(1629,9076798002144061571207),(1630,999917878962151559),(1631,1121518367436087431),(1632,9076838537839242788999),(1635,4686035998007800373303),(1636,74357129229057803783684231),(1637,562980193548083220),(1639,14026547294),(1640,123709488177287),(1644,572025874367619093),(1645,468430991934496847),(1647,8302034751047790600349),(1648,571992890495377430),(1650,562985691106394148),(1651,7563957791726800871560),(1652,2597141),(1654,1062977070776754213),(1655,9150634525732254580777),(1657,436884902144081949),(1660,423386197420032007),(1662,7932955736241568268438),(1663,1015872),(1667,1159778962943551258738346680586494669800939526),(1668,1148536114761842854),(1671,562985691710398496),(1674,2089249138005804045390101610545156),(1675,2039872),(1676,3837251565841264443409),(1677,8523251547150365376678),(1678,1581152),(1679,13429720633001222963220),(1680,1148545463832068262),(1681,38386715538020300621275180),(1683,9076820505846466666662),(1684,314470320990746151607964385324),(1685,4021840607618468773892),(1686,68727664451629),(1687,16617114660564635238629881849370001412),(1688,68723503636517),(1689,68723033915437),(1692,4021714505177957179396),(1696,828762948495523990),(1698,1148544913942175945),(1701,139103724937380),(1702,4612068863982159978549),(1703,101554380970543175994441744),(1704,125907840344228),(1705,631423777755100336306609701014),(1706,9261373532570816012438),(1707,572025879535558743),(1708,1031444175731146949),(1711,454896551404675113),(1713,968389382498730167),(1714,126451958226985),(1717,1130507972356915350),(1718,549493036447866899),(1719,8449599696438547857429),(1720,544994935452770340),(1721,4058752127206894788649),(1722,4685968447862754230310),(1723,463926290647785513),(1728,33539064520742),(1729,468430989786751023),(1730,722987208338893936035987955716),(1731,9335151509363719110844),(1734,604181237950603220591673122964),(1736,1112516666678870180),(1737,47832447107091),(1738,563017029335531597),(1739,1918587496001439842308),(1740,831925025839625061987854589985),(1741,14315123789751604518916),(1742,53331213131793),(1743,26296165952668867930267652),(1744,68727664549933),(1745,10256777048639016419346),(1747,855785096552194183),(1748,74356280539203979342659716),(1750,136903760986196),(1751,51682885427219),(1752,8486529194685113376822),(1753,38388006841631756521906196),(1754,2039932),(1755,118210453495860),(1756,4648867771589668995111),(1757,959372835784204340),(1759,1076477972109123721),(1761,454892702778236933),(1763,8449599695888791928980),(1764,117107988004892),(1765,3837359664329499680836),(1767,572013781216305199),(1768,999917878961954963),(1769,454892702778335252),(1772,572025875709927444),(1774,1040432131183337622),(1776,1918587497101152796676),(1779,722987208486467894123423760388),(1780,562996686692458525),(1782,30225285519868054475153412),(1783,454910295165706260),(1784,572025878663061566),(1785,4649142491166938611741),(1786,140203236565158),(1789,463904850171043881),(1790,4464575966839121977352),(1793,4095636594410358423596),(1795,463922444773285961),(1796,572008833883758630),(1798,1783494176277905440),(1799,38387232159450402621153321),(1802,140203236565127),(1803,31131795439656287464644612),(1804,38387232159441056772317225),(1806,3173087706696638316548),(1808,8560329682332012560534),(1810,1004372540053184550),(1811,14905541203348301398060),(1812,3837359656632313847816),(1813,69827377856572),(1814,562979093835259945),(1815,30829600855720029130375172),(1816,454896551270432809),(1817,5839167556),(1819,722988418740655753939327975428),(1820,68723436593188),(1821,572024229798355023),(1822,4464566955791106752548),(1823,55531444805705),(1824,572013783632502857),(1825,19647184611749197334495236),(1830,68726724976693),(1832,30829748429675369062522886),(1833,1819524072808636460),(1835,982955826473883111824445194263),(1836,563017029469773901),(1837,554003234286264358),(1838,125352446599209),(1839,240189082819664412155060797484),(1841,468430991934283783),(1842,468430992672546863),(1843,1148555359436857534),(1844,2398355985748178935849),(1845,954875284611965065),(1846,436884902143926289),(1847,74357129229057799958372487),(1848,14647178705423942434820),(1849,562985691240636452),(1851,5704687635),(1852,2072640),(1853,468412297619251205),(1854,1035942826683719814),(1855,2072696),(1856,14499388562457818710020),(1857,16712015944),(1858,4685936901221664596009),(1860,572025877991931983),(1861,68725181480980),(1862,3837377684225969987616),(1864,13429792690594187280428),(1865,123709890871453),(1866,8191178622027588354190),(1868,68726725025851),(1869,436900846203306001),(1870,8191322743263783526545),(1871,572024230267854903),(1873,140203101831270),(1875,69826370822199),(1880,454899300049461268),(1881,2072672),(1882,1843326),(1883,1032288),(1884,1819484489450373164),(1885,1099008066954502340),(1886,1843324),(1887,85768417058849),(1889,4685909879624235933725),(1890,1581180),(1892,74356059178275094828253334),(1893,31434395847454166983286789),(1894,9408695262138332397718),(1895,468400752277233669),(1896,1148544912062988454),(1897,8560262142083443499141),(1898,563009333827903561),(1899,126455112474729),(1900,7674750846158937096327),(1903,1022421581367271574),(1907,1121514519011033236),(1908,999917328870719671),(1909,17282053211673979174780475922614108164),(1913,12396648908482947579920),(1914,382836208453361669),(1915,9076811514592278274198),(1916,68724644683836),(1917,8449613206687674122437),(1919,563009331210412070),(1922,4686035980413466574877),(1923,563003285440143392),(1927,923334141616988300),(1929,38385719337267581029810204),(1930,8191340761509778399374),(1931,609138438975003871658649239729),(1932,210474894029341685010047090692),(1934,9335178535360335151292),(1935,626467786099326739774585774268),(1937,807168341448901064183173947460),(1938,69825498570825),(1939,968375087236694163),(1940,117108525670534),(1943,7563957791725995540620),(1944,8449599695888791535749),(1945,269898132273188613892830773280),(1946,4685909879623900274705),(1947,116561655931021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a743d580ab09b1 0xc6c3d68a710a66 0x199c3238649064e 0x23ac56589d7132a) (w 0xd6401488510b5a 0x1bb41ba88450572 0x2ae4d1802e8053 0x6344f589bf1505)) (q (w 0x199c3668b3d0ad2 0xc9c18d832b1722 0x1c3c4eb8acb062a 0xa442780ab10a2) (w 0xdd442286e506b2 0x246c42340298dda 0x21345a383d917c2 0x24ac2b582cd0a2a))) (q (q (w 0x23ac15886e3098e 0x1b3c16589db1096 0xc9c41e8283005a 0x1c3c3d88315065a) (w 0xdd4422835916a6 0xa442486ed0e36 0x4ce2ed81328157 0x2b2c33388310155)) (q (w 0xdd442283590bb6 0x1cac41f40ab8dda 0x2cec118838f1506 0x20f4701884b13b6) (w 0xc6c195802d0d9e 0x11c44d18315065a 0x1b944758acb132a 0x2144376871b108a)))) (q (q (q (w 0xb41dc884a838b 0x213c30988468597 0x7144d182ca859b 0xd6401488490156) (w 0xa638d8375108a 0x215a055cb3d107d 0x365a014c029070e 0x107420a80130076)) (q (w 0x71607a82dc8077 0xb2e1b3838b1c4d 0xe3e46184731199 0x2eb21dcc53d0261) (w 0x110407382191676 0x5645f78b0b0f82 0x7dc41f40e78dda 0x11ce37382ac83ef))) (q (q (w 0xac224ccd9518cd 0x20fa271c6a30d72 0x61c41f426f84de 0x14ce14382b2830f) (w 0x217a29cc92715b5 0x640ec453d8e4a 0x2b7c62f8afa8a87 0x183c003455b94ca)) (q (w 0x16f631f883e8af7 0x20fa2e2c5730c21 0x25ec41f41f383e6 0x172e33888008b8f) (w 0x3a7c238c4711c05 0x25da31fc6951432 0x19fe01e86438032 0x8c63546bd9206))))) (q (q (q (q (w 0x28440078afb00ea 0xb5420580f5133e 0x1b0c1718a91142e 0x1c061c386dd0506) (w 0x26c42486cf1055 0x2140d98237000e 0x2a9c03a8afb10ee 0x3d4205800f056e)) (q (w 0x248416a884b01f6 0xe1c36e8283152e 0x72238bc70110a6 0x3a740a682010106) (w 0x3cba391c3870b2e 0x15740718085046e 0x1c8c42580071092 0x2dc251844900f6))) (q (q (w 0xe1c36e828305ba 0x4ea071c8531dae 0xa3a09dc59912ba 0x4c41e5806d054a) (w 0x1c144ae84490a5a 0xd0c148806d80ea 0x102c00780071092 0x3fc07d80f51096)) (q (w 0x1c5c1708ed701c6 0x20e475f870110a6 0x5442cd815702b2 0x1b415840e3910a) (w 0x2e144cd83150522 0x3c41a1813b10aa 0x20e442480750d9e 0x213442c8159000e)))) (q (q (q (w 0x214c425800f0816 0xe1c06080f5127a 0xbc01881510506 0x45c39e80ff01c6) (w 0x4ee75f884c80db 0x4ea036c73d00da 0x1a84733428f8e7a 0x62c00382b51096)) (q (w 0x234c2ae800f1092 0x128c03c84650892 0x102c42c81591072 0x45c0188853109a) (w 0x27c457d8151016e 0x1cf41c380c11bba 0x2cb40178283051e 0x17ca036c0e300da))) (q (q (w 0xb2071c6c30dae 0xa3e425806d071a 0xb442542a58dc6 0x281409e8126805b) (w 0xbcc0ee412780ea 0x5a44b0821d15ba 0x1474479883f10e6 0x14343528ad7001e)) (q (w 0xadc4fb8da91dd2 0x66c5c8837d13e2 0x29f44bc82db142a 0xa9414780ff0b12) (w 0x213209ec1510506 0x9ac56e421d82b2 0xadc03c8283001e 0x3fc53e82db1722)))))) (q (q (q (q (q (w 0x87441c81510dc6 0x1b41c6802d027a 0x2b043e4890a827b 0x27c44fb807909e2) (w 0x28545c880df0816 0x1b5c50b80e305b2 0x45c0a8828310a6 0xa3e10e8839027a)) (q (w 0x27c40118c6b05a9 0xac415980751722 0x3c36186d71422 0x45c14188530816) (w 0x20e414780fb01ea 0xa3e09e8151043a 0x31bc04280751005 0x31bc06f8126854b))) (q (q (w 0x54414782a513e2 0x182c12b8af2824f 0x5a4427883f05aa 0x267c52488bd1722) (w 0x3d4205800f1422 0x1b0c36b885101f6 0xa0c42988390062 0x3d6093813d022e)) (q (w 0x95c427860b03b5 0x242c41f89f702d2 0x66c4f881b91722 0x214416c8a150816) (w 0xc436b8a1701c6 0x45c14188531072 0x272071c0f5027a 0x29dc6d388fb00f6)))) (q (q (q (w 0x12d40418a3f1722 0x305403d8448813b 0x1aa435681c90b06 0x2ac416981650d16) (w 0x49e04e84b505b6 0x27c415b80c3001d 0x27409383831722 0x54414780f501c6)) (q (w 0x3a43648a10813b 0xb40148a3110aa 0x4ec036838d0506 0x214a061c09d1722) (w 0x4ec06180e38e9a 0xb442940c3813a 0x30c16d8a170dc6 0x30e036838d01f6))) (q (q (w 0x213c42c8a6d108d 0x2cdc0b4818d0a3a 0x10f447981c9018a 0x1b2448086ab0a6a) (w 0x21245c8802910aa 0x28c44bc8a1505b6 0xb437180ff0b12 0x4ec036838d0506)) (q (w 0x4ea061c0c3013a 0x27406188530e9a 0x30e3a3813a813b 0x20f40618c9110a9) (w 0x3ba2061c06d10ae 0x4c43528557144a 0x23e40c5807d056a 0x8fc205800f13e2))))) (q (q (q (q (w 0x45c2c4814d0092 0x3fc1418cfd14fa 0x89404c803281eb 0x4c40c5845d08ae) (w 0x1e4205800f0892 0x124043810b069e 0x45c0a681491d3a 0x3fc1418cfd14fa)) (q (w 0x1c3c1c888ea8133 0x20e404c856b0dda 0x54401480f5043a 0xb8c429802d10ae) (w 0x30c1c6806d013a 0x13c57b865e8133 0x4240a1852f040e 0x3c09682a70956))) (q (q (w 0x25c422483cd00f6 0x3fc37182830b2a 0x26c41a986c914fa 0x49e135822481eb) (w 0xd4c09582a90cae 0x32f2095c0790402 0x28e404d8847085a 0x62c10b891f001e)) (q (w 0x2a0c427885902d2 0x21c0a381210172 0x3a7403c812b12e2 0xa0c10e883901ea) (w 0x29f407f82e102a2 0x30c1a986c9005a 0x26442a800b1092 0xb8c429838d00da)))) (q (q (q (w 0x26442a8747013a 0x145416786028017 0x1b8c2c2866f07f6 0x147c01e8a5e805b) (w 0x2dec5858bc080db 0x282418a85dc8133 0x276320883e8137 0x32f2061c7030225)) (q (w 0x87441c40f58b2a 0x4860b18aa48227 0x2c52095c0e10e09 0x1b341a3412d8d9e) (w 0x50e36783e0827b 0x19ea0b2ce591285 0x199c0d442178d8a 0x87615e89428353))) (q (q (w 0x2b3a112c22d09d1 0x1b642fb428f8c0e 0xa9e3568c46854b 0x11920f4c6c903d1) (w 0xf9418442a982ba 0xb3e30683ac857b 0x27a216ec6131401 0x99441f4309887e)) (q (w 0x99e133883e84cb 0x20fa134c269107d 0x5fc41f41818302 0x97612e883e82ff) (w 0x20fa136c26d107d 0x18d441f43478c72 0xeb6311883e86fb 0x20fa1f0c63b107d))))))) (q (q (q (q (q (q (w 0x18bc41f43e58c52 0xb96172883e87f7 0x20fa175c2eb107d 0x98441f427184e2) (w 0x97e12f883e84c3 0x20fa038c071107d 0x19441f406b80d6 0x1a6034883e80cb)) (q (w 0x20fa0c2c185107d 0x6cc41f42e185c2 0x6de0db883e8367 0x20fa0dec1bd107d) (w 0x60c41f41bb8376 0x6260c4883e8307 0x20fa037c06f107d 0x79441f41e383c6))) (q (q (w 0x7b60f6883e83cb 0x20fa0dcc1b9107d 0x7bc41f42ef85de 0x7d60fa883e83df) (w 0x71a0f8c1f1107d 0x7340e441c7839a 0x6560e681948393 0x65a0c9c1cd0325)) (q (w 0x73417c4197839a 0x1ce0e6807285f3 0xbda17dc1cd05f5 0x20744a141cd839a) (w 0xcc42738e2a85ef 0x10f632289fe885b 0x115e36681870ba9 0x17542e7821f0325)))) (q (q (q (w 0x87e0dd85fe8327 0x117604e807116ed 0x71a232cbe10de5 0x16c721423d847a) (w 0x12d61be84568957 0xcb406a8c690075 0x26845048173015a 0xebc48f8e3f13ba)) (q (w 0xa5c4ee4173986a 0x139e1d7891f1412 0x174a10fc6e1043d 0xb9416944e9901e) (w 0xcfa278c3750376 0xdd416983a50366 0x175a29ac2e501fe 0x8c431f45578d96))) (q (q (w 0x8c616182c704fa 0x169c2338ba70a55 0x2fec4eb8a508a57 0x173e29585a28b07) (w 0xd8474f8a7b0461 0x3c9c00742318dda 0xdca011c02303da 0xb940f98d1b0302)) (q (w 0x99c03580a483db 0x1b3c15a407780ee 0x1a8406f8136814b 0xd3c39841378d6a) (w 0x37c09c8381027e 0x1454210850e8273 0xdce0188850827f 0x81a210c26903ed))))) (q (q (q (q (w 0x24ea2eac26904c2 0x12ae30b89d30956 0x175e0dd82e51511 0x2152239c9db08e5) (w 0x640bd45f796c6 0xc7c13c8e390536 0xb4a2ffc7970f52 0x2f12301c1b90202)) (q (w 0x1b1432d89b70306 0x188e4ae8c968c2f 0x432314c09d12bd 0x164c3118c450a9a) (w 0x15741e484ea821b 0x15361928de88793 0x198c34c89b31669 0x18be0d28d731626))) (q (q (w 0xfe61fc81bd0bf9 0x296a2fec1891465 0x30042864635879e 0x18ee025814c8c73) (w 0x664103828903d9 0x7d40f9826504ba 0x61a0ccc3fb0376 0x30320f6c1690d82)) (q (w 0x31444cf43fb9c4a 0x94010463f81ca 0x7dc0e581f28043 0x5ac1288c748397) (w 0x61c56146418412 0x19be6b680d68cbf 0x19ee0dd83e503e9 0x251a345c6151275)))) (q (q (q (w 0x30a2355c01d0036 0x11ac27f46c1863e 0xaec28344ff8a02 0x141e0328c1a8577) (w 0x1c0616a823903dd 0x30ea1b1c3630a25 0x1c844888c111cca 0x144e37685ad14e2)) (q (w 0x170e32481750b85 0x774381c05704b5 0x177c0638c3d1276 0x374c242832f063a) (w 0x9dc6e18d5f02e2 0x5c4068875e863b 0x10145df8c64865f 0x2f1c48c8c78880b))) (q (q (w 0xfe22efc5ad155a 0x371a1fcc09d0cda 0x1f2a382cd590aba 0x27ea38bc3e5036e) (w 0x193c25f4723834a 0xdf40c385d2897f 0x19466ac86510e4b 0x2aec4888b2f051d)) (q (w 0x60c3298c308e63 0x1e060c185d08ecf 0x23ca3cdc6c50cba 0x61415947ab82fe) (w 0x120c02784048f6f 0x143c50d850d0d76 0x101636e8597070e 0xb840dc810112f1)))))) (q (q (q (q (q (w 0xb841a887aa8203 0x1e423f43518d92 0x22b426d88c680f3 0x223a241c0070c36) (w 0x22e2364c88d000e 0x186c2a244838906 0x136c30d88928a8b 0x112226dc88b112e)) (q (w 0x1c9205bc487016e 0x1012243c645074e 0x1b6c07f85971aaa 0x151442a44058dca) (w 0x120c42a47ab800e 0x14bc3d584db080a 0x101639980070dca 0x213a241c00b1085))) (q (q (w 0x38fc5e18bfb090e 0x119c783800714a2 0x121e42385a70b46 0x1ac41c086811669) (w 0x165c22b87250a4a 0x3141dc44db86fa 0x3cdc50484dd062a 0x640bc43b9874e)) (q (w 0x31ec4ee86491232 0x30d471f8ed50b5a 0xee426d884f075e 0x54409d884710a2) (w 0x212c38d8855090e 0x5e60038733080a 0x27fc04d8411092d 0x93c11482c104ea)))) (q (q (q (w 0x2fdc3d9835f073a 0x3c1c64185a708ce 0x5e2114cb530b46 0x2d743c14179910e) (w 0x2e9c1ad85f90b46 0xc9c687876f1766 0x39cc00c8277186e 0x28aa202c60d0cc2)) (q (w 0x5e44244487973e 0xe9c26d4179908a 0x5e60bc884c892f 0x5e22fcc0870891) (w 0x11820bcc73f0e7a 0x213a230c2771a66 0x2743c8861b05a2 0x1c9638d8b6c8d03))) (q (q (w 0x1a060bc86811089 0x21223d5c4b114b1 0x20bc31046818d02 0x1ee6003884a8c43) (w 0xdb23ddc5cf1285 0x6be360829b035e 0x4fa210c17f0841 0x115c1e3800f01fa)) (q (w 0xf8435c86bb050e 0x294424b8bc2827f 0x3c1c2d185a708ce 0x156a1e3c0070e36) (w 0x115e08984b300e2 0x213c1e381510276 0x1ecc3f58620878f 0x21442d68c251c1a))))) (q (q (q (q (w 0x168c2d38c8308ce 0x1c6c5a980070812 0x55c22b883c892f 0x1e441e3849702a2) (w 0xf1e3408179109a 0x136c09f83a70135 0x4fe36d81870d9a 0x1c42583c71089)) (q (w 0xe9c35c85dc878f 0x125e36685d30ba2 0x1cf41e345dd8c8a 0x1c040d989f0878f) (w 0xa0c1f081870156 0x165c09f462185c2 0x1ccc42a83c710ee 0xa8a09fc68102f2))) (q (q (w 0x231a151ca09074e 0x54422b47c98c0e 0x1b3442688430452 0x3b222bc5b5030e) (w 0x87471989050036 0x1f2c3e488c88f97 0x115c3e4c5a11b62 0x21da22bc1170812)) (q (w 0x215422b86dd0c42 0xf1c34081790e66 0x8a44214457827e 0x61c366813b109a) (w 0x173a114c8550b6a 0x1f242e7c32d02ae 0x215420482290b42 0x212c18a87ba8453)))) (q (q (q (w 0x188600580ab109a 0x14ac19688911599 0x2c31085a10b46 0x115c39988550452) (w 0x4fc1e3868102f2 0x4fe424873d108a 0x5e641e85cd10a9 0x8a6136807103ed)) (q (w 0x37b21e3c3150bb9 0x261c4a386c10662 0x4fe39f813e88af 0x14ae0dd88f71a11) (w 0x213a2d0c3e505a1 0x4fc3c885a10c36 0x27822d0c73f108a 0x17762d881870d9a))) (q (q (w 0x1a8c0c2870111e5 0x3c9c08085fb001e 0x210c14182e10376 0x4fc36c866d07ca) (w 0xa1415746218b42 0x1a4037800e855f 0x17761d685dc8d03 0x1b6438b86b10e59)) (q (w 0xcb4246803a8e5b 0x277450484bd07da 0x184c1d78ad11342 0x13d42ed8847109e) (w 0x3ac51343ed8bba 0x66c2cb8bb107ce 0x19b41f6880116e2 0x18842d088450f22)))))))) (q (q (q (q (q (q (q (w 0x6dc0fa43ed827e 0x2132130c3e504c2 0x6ec14043ed87da 0x3b2140c28305c2) (w 0x1eea076cd9f0d0e 0x18863e58157065a 0x168409f82811085 0x103463e85a68503)) (q (w 0x2452206c0070822 0x103445780ed0b76 0x1c719890513ea 0x212a076c5dd1096) (w 0xa0407684090c42 0x1e4409f83ed0b42 0x3b639f884d108a 0x6f403280fd00a5))) (q (q (w 0x1cf407640538802 0x1e6133807881db 0x35c35e86250ee5 0x99e23b813f8032) (w 0xa063d18c590eb9 0xfb61f2866d0a55 0x91a076c0ed1091 0x6dc1c4808504be)) (q (w 0x33b426e42478cf2 0xf64317429d853a 0x1b6c287850d0d66 0x7221c4cc8f01d6) (w 0x16343d64401847e 0x210a206ce770eba 0x1aec152441181fe 0x2fac07f86b5123a)))) (q (q (q (w 0x14ae6f084d8854b 0x168606f8ab90569 0x936366834f0499 0x284a1a7c2851351) (w 0x16ee1a9818d0cba 0x177613f84bd0d39 0x77a200c0490801 0xafc72b4621983a)) (q (w 0x8bc1898754857f 0xa54695836d103e 0x186c5a9868302d6 0x32c50384d7150a) (w 0xa561938a3b01a6 0xa5232ecd451125 0xa563c880ed0e36 0x1976445865d1129))) (q (q (w 0x18546b2802f109d 0x34e23ddc0ed0cf3 0x2f0c5fd80150826 0x8bc52881db03be) (w 0x3c1c2d1836d08ce 0x210c00585a71906 0x13d4076871b16a6 0x19723e4c791052a)) (q (w 0x183c30c86150f76 0x197614a80ed0f92 0x1b3450f83f10a11 0x1b64336874b0b62) (w 0x185444a888b1126 0x3b4364860f0c32 0xfc433c87b887e3 0xa5407683590cba))))) (q (q (q (q (w 0x351444d4295909a 0x103a1f8c73f1146 0x1cfc4524295852a 0x186430a83f10a13) (w 0x11442b4465d8c1e 0x186c3418a091c5a 0x366a33cc32704ee 0xcac69846838c4a)) (q (w 0x6940ed80150d06 0x3a4450446839bfa 0x168c21985a68d93 0x207c36483911e0e) (w 0xd7c1ad86250f66 0x1bac73388508867 0xd6434184331b42 0xd6c1af87910cf2))) (q (q (w 0xc0a341c0ed052a 0x16b455d8aa3148e 0xc0e0d28af91796 0x3540f0800500c5) (w 0x1c4c76781570b7e 0x1dac745839f1412 0x177406a40058ee6 0x1bbc64285b71cf6)) (q (w 0x119c3c185831786 0xcb41c885a30b4e 0xd6c3128773000a 0x165a8817306be) (w 0x19e427a868303ce 0xa541ad835f0f22 0x20044c2406381da 0x66c428866d170a)))) (q (q (q (w 0x1c6c06a80a9058a 0x11441dd87e50ef6 0x55c34a86eb0036 0x36847458a090e26) (w 0x1854219832b1906 0x19e4031860f0c32 0xd6c07683590f22 0x10ca031c29506be)) (q (w 0xd6c1af8679000a 0x66c48b4005800e 0x218c56f81db15f6 0x1c4c0ab883b0426) (w 0x8241958c830622 0x18c1ac8007000a 0xd6c1af87910cf2 0x231a002c0ed052a))) (q (q (w 0x13fc0cd88c91bea 0x1dec06a80a9058a 0x11444c683bb0fca 0x55c34a86930036) (w 0x3a2c5048ba70e26 0x10cc1958c831b42 0x1430786190c2a 0xd7c03187910cf2)) (q (w 0x1614a80ed06b6 0xdc4a040638e4a 0xd6e73b8ef503cf 0x18646a6829708c1) (w 0x28b41ad81df03b2 0x163473b8e2d187a 0x12121adcef504ee 0x34ac3b0879f0762)))))) (q (q (q (q (q (w 0x1a54378881f104a 0x1b243898a071d9e 0xe46745870f1412 0x3bca1d8cd1f13f9) (w 0x1d545fc8f0700ae 0xcdc1d880c9023a 0x1e643ff88250f8e 0x5f43ca879d0f3e)) (q (w 0xbfc6dc81db03be 0x3b3c26e43918722 0x121459244339cf6 0x1c4c34a86f10b7e) (w 0x27f2242c70f1412 0x2a4162462591aa 0x33a406a468384fe 0x16fc5e14693866e))) (q (q (w 0x169c233858314a2 0x1a0c349811d0b46 0xbfc6dc81db0c4a 0xd6c1c88b51090a) (w 0x56c2d343918866 0x324209c41300be 0xd2c3ac87930776 0x68c1b587d10fae)) (q (w 0x114410981db03c2 0x10cc7458a090e26 0x15fa0d1c1f903f6 0x84e1dd843b173a) (w 0xd2c3c988050826 0x23c41b587d10fae 0xcd410a81e117f6 0x7ec21981a30422)))) (q (q (q (w 0x192457341a383f2 0x68e1c881a302da 0x2824389801b1a55 0x24c6a741e19d16) (w 0xec419b811f023a 0x1e643ff88250f8e 0x75c0be879d0f3e 0x1372049c6150c32)) (q (w 0x27fa08ec9fd1a56 0x3c6416284d71a56 0x76408e868303ce 0x36e459282330126) (w 0x18540f082ff06b6 0xec2049c1a30c32 0x1d843b8881f019e 0x7400b81d8819f))) (q (q (w 0x13740098542802f 0x24c067819d002e 0x18641ad81e105fe 0xdaa00bc1a30c2a) (w 0x11441dd87dd0f9e 0x186438d8a090e26 0x84a00ec0ed0c2a 0x1f443eb834b100a)) (q (w 0x8545fd88f106d6 0x186427a871b003a 0x7e40fd80ed0c2a 0x3a2c00d8a08803b) (w 0x27f400d88f08127 0x5c00e8093042a 0x3b438d84f50346 0x760318005052a))))) (q (q (q (q (w 0x167c2b58b850a11 0x1bac58f8c5b173a 0x34ac6c9870b13fe 0xd6438d81e11b72) (w 0x1c30a86190c1e 0x3b44828e330036 0xfac34a8b1e819f 0xeec27f850102ca)) (q (w 0x1f4c1a587ed0386 0x7e41b587d10faa 0x185400d80cf03f6 0x2414719860f0c32) (w 0x7442580070972 0x3b438d800500c6 0x1639e884d052a 0x1e4400ec3270905))) (q (q (w 0x18e002839d072e 0x14aa08ec73f108a 0x37f40d2803717e2 0x1acc5db411f8866) (w 0x47c4288b851762 0x1b94219862d01d6 0x1e4419683270db6 0x47400280ed072e)) (q (w 0xf640758d5282cb 0x1c8c5a482c70cc6 0x5920d1c6db034a 0x39dc61e41658b2e) (w 0x26a0ebc9b90b1a 0x228c4e4891f02d2 0x226c3858645083e 0x2ec435086b50dd6)))) (q (q (q (w 0x2144336873f170a 0x10cc31680eb03ae 0x1c9407682b90346 0x26e002811d02ca) (w 0x26a08ecef503ad 0xe1c44b409b8b2e 0xe5a0b2c09b0e66 0x222200ec39d003a)) (q (w 0x7438d8b0f070e 0x7604d800502ca 0x5966fa8e150479 0x5944238173109d) (w 0x1b6c08f88511762 0x215419381570572 0x3b41ce83970e66 0x18b42cb80eb000a))) (q (q (w 0x14076809b0866 0x10aa0d1c84d003a 0x27fc6ca84d70b7e 0x2fc426c80c90d2a) (w 0x2d2408f82c103b6 0x2292064cdfd034a 0x3a043be411f86f6 0x2a434d8da30582)) (q (w 0x1cfc4e484dd09ae 0x32408f81651762 0x10cc15c86db000e 0x3ac07680050f22) (w 0x3241bd8b548193 0x1e4408e84330c5a 0x3b404d80050e36 0x1c42581a3003a))))))) (q (q (q (q (q (q (w 0xe5c1958790803b 0x76207801d000a 0x1c2a04dc2771c59 0x72064c70f042a) (w 0x3b46b2801d8e7a 0x47e32e80ec823b 0xbda0d1cd6501d9 0x15ac2b88b850dd6)) (q (w 0x38cc3a583d909fa 0x12e439f88a11146 0xe1c0b2889283b3 0x185430c821d03b2) (w 0x68c08f884b01da 0x18e00e8063023f 0x7664ff8d950ad1 0xb0411386950d36))) (q (q (w 0x37d470a819b038e 0x397407641e18572 0x360419581e083cf 0x37d4399819b10aa) (w 0x141cb81a303ce 0x18c076801d0c2a 0x228c432873683c3 0x74c6fa8989128e)) (q (w 0x185400289b90336 0x78403180ed003a 0x18641f841d3823a 0xb020f3c0ed0c2a) (w 0x1b340cd8ebb087a 0x1cfc45142139bea 0x250c71983a70426 0x4740e981e71096)))) (q (q (q (w 0x1854002806303c2 0x1639e80ed003a 0x169c779848d17ed 0x207c36483951e0e) (w 0x1ec43b087b30ffe 0x120c779401d96a6 0x30d40b98bab0ffe 0x95c00e8b530c36)) (q (w 0x2134031c2510496 0x103c00280ed0f22 0x19e4592411d8346 0x3bd42c681d70456) (w 0xc0c42841d3969e 0x92c00e8c3502e6 0x140e98b4f04ae 0x7620f0c71b01da))) (q (q (w 0x76634a869b04fa 0xb045928b271661 0x2d3c0d28d8303b2 0x291c25389a083b3) (w 0x76461a85ad0606 0x78442881a51b06 0x1c07680050e36 0x47608e8791109a)) (q (w 0x2d3c12b824b0039 0x6c6958efe803b 0x212c4828e33019e 0x4760d1811c819f) (w 0x143c88063081d 0x2a4316406381da 0xe54745809301aa 0x5cc779839302ae))))) (q (q (q (q (w 0x1ec461a87750ffe 0x92c00e8b530f5a 0x103c049cb4f04ae 0x3b438d806303a6) (w 0x18e4268791000a 0x1403186150039 0x18c08f879101da 0x740f380ce823f)) (q (w 0x4743c8811f169e 0x18c0ea86150c32 0x1cf442680ed000a 0x15c474d40059092) (w 0x1eb415f86870f82 0x2fbc18d835f0672 0x308412b83111cda 0x1af4739401d82b2))) (q (q (w 0x33e07e8cc880c7 0x288a031c0630cc1 0x41c00740ed9b06 0x1ec032806b0252) (w 0x4761388ce70aba 0x3f407b801f001d 0x112405b84a5010e 0xd0c1388359023a)) (q (w 0x55c09d811300c6 0x198420280c502a2 0x210c423885110aa 0x18e002873309aa) (w 0x14545a983d90e61 0x2d7c007864901fa 0x16b41d383cb0b82 0x19442ae884f14fe)))) (q (q (q (w 0x1c6c1a18a7d0892 0x2de00284c70db6 0x209a08ec32d0619 0x16b41478e370f2e) (w 0x3cc453f884f074e 0x4400289db0e36 0x136c398884e823f 0x47c2708b531906)) (q (w 0x14541ec83fd001e 0x131c36d871b120e 0x29f4002873310aa 0x3ccc386411f88c6) (w 0x1bac0528315174e 0x61409c872f0d6a 0x3f45638bbb001e 0x118c339811f01d6))) (q (q (w 0x20f44ed8a7d016e 0x215436d8bb3023a 0x141a05bc0050e66 0x1a7c224800f00f6) (w 0x12241fe800e823b 0x19cc25280870522 0x52c1a18271023a 0x2dc0a8813b0226)) (q (w 0x210c4238851110e 0x213400280630d9e 0x57408e4063908a 0x1ac03a847e816f) (w 0x11d44b28bf4823b 0x164c28c8623021a 0xe04342872e821b 0x72c5e681810dfe)))))) (q (q (q (q (q (w 0x11d41e2806f0872 0x32ec28580f705ea 0x18c04e8519168e 0x1426386db0dca) (w 0x99c330411f8e7e 0x4a64228e730b9e 0x176c26a87911086 0x81c10480050e7e)) (q (w 0x1cb433686db1496 0x2e5a08fc84d023e 0x43457182871316 0x142c2d9847512a6) (w 0x4360218aaf1976 0x1ccc26386db0a32 0x47c00280630d9e 0x1c5c4e640638e7e))) (q (q (w 0x4e63368b8507ce 0x2e1433b812f0891 0x3c05281370d72 0x20f453e834313e2) (w 0x330442289530b9e 0x215400286db098e 0x1b6c525820702fe 0xf9439f872d0cda)) (q (w 0x2134399811f00c6 0x14021887680c7 0x17f459c411f910e 0x6cc4a583e71ad6) (w 0x4de1be82050cea 0x17a20b9c0e11e61 0xa2433187290b56 0x4dc4e682070e5e)))) (q (q (q (w 0x1b2c26386db06fe 0x2e7c7264137800a 0x194c3c0418183f6 0x2364365837d026e) (w 0x23740f585ab0b5a 0x3ba41ec83870e66 0x4de00284c701fe 0x1dbc1b686f1138d)) (q (w 0xc9c1cf83990456 0x103c0a882b90e36 0x131c774804b029a 0x4dc07f8387000a) (w 0x18c0028c4900c6 0x47c09bc06307da 0x6ec6fa82cc823f 0x18c09b811f1686))) (q (q (w 0x254c2f9411f800a 0x3943db41378d9e 0x40409b80f9001e 0x47c367828305c2) (w 0x1cf436d800500c6 0x47e365863480c7 0x1a0c0cd81a51d45 0x173c6af813f109e)) (q (w 0x13541938e730cc2 0x210c207809b000a 0x18ea09bc79100c6 0x20e407f8ee902ba) (w 0xc9c2e78311107a 0x1e442638029108a 0x4fe002813700c6 0xbec09f83870549))))) (q (q (q (q (w 0x4de3728063026e 0x4da09fc92f1dd1 0x173c41e41378e7e 0x213a0e5c8450347) (w 0x215439f884507a2 0x1ccc03181370086 0x1a7a09bc84d000a 0x7560ae86cf0522)) (q (w 0x75400780fd1cdd 0x125441c815d0ab6 0x29f426386db0916 0x11240238ce683b3) (w 0x3c07e80cf0a2a 0x5440898adf03aa 0x29f41a181d90b4e 0x1b6c42285cf107a))) (q (q (w 0x1e4409b8005098e 0x4320eac8470e7e 0x131c36d85191686 0x4dc38381d50d9e) (w 0x4364268791000a 0x35bc42741378e6a 0x29a41e8866109a2 0x18c2638851108a)) (q (w 0x1d04002810d0a2e 0x145c09b88430712 0x18c30c8005021a 0x21441ab862e826f) (w 0x210c49586e505f2 0x32dc22483d914d2 0x254c36784ed0a8e 0x145c36d8b110b0e)))) (q (q (q (w 0x43430c8137098e 0x4343a0800500c6 0x14086800d108e 0x18e08680051462) (w 0x4363028243110d 0x30fa031c59700c5 0x6ec690413787ca 0x109c60383fe83ab)) (q (w 0x10bc026806f08aa 0x131c1fa8b87086a 0x2e7a026c3bf0a32 0x11220ecc9d71a5a) (w 0x18c42b41e18a62 0x7ae1b0806c83cf 0x3a746e88077001d 0x7ac0ae80351086))) (q (q (w 0x122c24a88390aca 0x15d42b584f50b4e 0x3b1203bcbb317c6 0x14d4421806d0596) (w 0x1dc422826f02be 0x1b942ba852f17c2 0x79c5d9859b09ea 0x2a46f340778b46)) (q (w 0x17e405141fb8eba 0x1de03b88488147 0x28e0ae8ce70145 0x20f203bc077108d) (w 0x36144c842139946 0x8ae06889dd0ebe 0x15d437684e703b1 0x8ac41e41d98ade))))))))) (q (q (q (q (q (q (q (q (w 0x2f8c3ce85650002 0x15bc2ba8bb30f82 0x21242d1807703ce 0x12942244077908e) (w 0x9c467380a30457 0x38841d38576847b 0xf940dd8419095e 0x315c1ec89710892)) (q (w 0x3c2678a6b1962 0x8f402a806500d6 0x7ac42184110dc6 0x44c42a89b11e4a) (w 0x13d437289a30a5e 0x1dc0f381510b36 0xea43f78f2284cf 0x76427382cb09a6))) (q (q (w 0x253a0ecc3671e4a 0x996132825d01fe 0x210c3718375074a 0xa2642281511246) (w 0xa3e18a834d004d 0x167403681d91d89 0x41429b406d9e4a 0x56c3c787870f7e)) (q (w 0x167c51784950922 0x3c94147828900da 0x79c13388451cee 0x1b608b807709ea) (w 0x1df426e86ab0eb1 0x9dc01e8da30a3e 0x1b442341d99cee 0x39e40bc406d9092)))) (q (q (q (w 0x1dc0368ebf02f3 0x185c224406d9092 0xb444e7885512e2 0x3fc05e85b1175e) (w 0x210c44382cd0dc6 0x18142cd86e50a5e 0x8c0f7407780da 0x180c13781bb0cf6)) (q (w 0x210c011c375110e 0x181403b8923108a 0x1c5c5e2407780da 0x85c362864f0f36) (w 0x216c4c08b64842f 0x99c011884484cf 0x84c30281e71246 0x2392011c06d00ee))) (q (q (w 0x151436f85b1042e 0x18c27a880b15aa 0x1de011806d0c0a 0x1dc10bc36103b1) (w 0x1de422802309ea 0xee459b81890ba5 0x184c155815f0ad6 0x1914423852f059a)) (q (w 0x221c762870713ae 0x166c37281e700ee 0x352a03bc06d0c0a 0x14f4433886b03da) (w 0x22d20f6cca51346 0x3442e6829d0c9e 0x34630284fb10ce 0x1d240b4888310b9))))) (q (q (q (q (w 0x34416688551a96 0x20f2068c1ed04ee 0x13d40f380d11302 0x2124036802300ee) (w 0x11ac11987828047 0xc5c191841b190a 0xbb45d98097052e 0x39b468c805f092a)) (q (w 0x1b60ac82570622 0x16540918f0f0891 0xe0c0428e9d028a 0x57407f834506aa) (w 0x165474a40779362 0x3fc2528087147e 0x144774408582ba 0xb642b583830392))) (q (q (w 0x1acc35a8b8d05ae 0x1a4457240518dc6 0x25e71d866507ba 0x34602d81a703b9) (w 0x21403b80510ab1 0x2154427864f0d8a 0x268c03682fb1072 0x48e07f86e5071a)) (q (w 0x90c0c7807319cd 0x5744d8826b0892 0x16c405e861d1a96 0x215442788390fb6) (w 0x1b417d80ff0246 0x1b6372838d1346 0x14341ec893719fd 0x48e436856b01fe)))) (q (q (q (w 0x1b409182ab19fd 0x79c421852f10da 0x211c011859b0dca 0x1b40bc821300db) (w 0x79c79281ea80db 0x1d24472412389ea 0x5c0eb41459156 0x13d40a2809b03a6)) (q (w 0x28b200bcef500c6 0x24dc2068711007e 0x33fc4ca838b0556 0x1be44368e771dea) (w 0x1b40118123002e 0x39a401e89a6802f 0x211a036c6f906c2 0x57411e4017802e))) (q (q (w 0x51635a86a68247 0x5e632d8d870519 0x1ed41388085016d 0x63e1168e02816f) (w 0x6ec10f86b916cd 0x74e1d685d0834f 0x3bea0ebcb9113d9 0x153c22441eb8b2a)) (q (w 0x3c7a0f6c64f0a7e 0x4fc74e42138c4e 0x4fe0ae84cd0b1e 0xb4c3cd81b303ad) (w 0x19400741d79dbe 0x8ce12f8b0c845b 0x52211ec33115dd 0x3dc0838a3713a2)))))) (q (q (q (q (q (w 0x57c29a40f782be 0x97e36f8cc0820f 0x99e2c085851139 0xb943718265020d) (w 0xc7c19887ac84cb 0x111c1f7896a8513 0x1be311806f078a 0x2de36389b1016d)) (q (w 0xfdc5fe8623001d 0x146426386e30f6a 0xa3e3828448851b 0x1c2c25d83a9173d) (w 0x33f214ac4d909ba 0x12c77486bb0802 0x32d2152c14d053b 0x75a15fc157064a))) (q (q (w 0xa92162c0ff1722 0x8940ef42a581fe 0x3d400742ed8342 0x1614211826685ef) (w 0x19644bf883c84cf 0xc3623d800e8607 0x7dc2e984591cd5 0x80413486530306)) (q (w 0xce668b885284d3 0x215a1a2c66706d1 0x9ac53b434b8d7e 0x1e0a09fc58f027e) (w 0xd2c19c426b8ade 0xce6429873910a6 0x6621a5c6a109e5 0x175c14582e50d02)))) (q (q (q (w 0x16c436581d28333 0xf94693821e83a7 0xd3637082e50376 0xcfe0af833f0749) (w 0x21fa1adc1bb0ead 0x17ec47b804f0d62 0xdee0dd8e2086d7 0x17ec35b8d8d0959)) (q (w 0x19b40dd8ed11752 0x81a1bfc09d0dba 0x190c4c442338466 0x54e0a98f048713) (w 0xe4642b8f051085 0x214a1c9c06b0459 0x154400743958e72 0x15b42b881d0875b))) (q (q (w 0x211c021884e8763 0xefe4d188448777 0xf2e2d18d990b3d 0x13c21eec91b17c1) (w 0x5c42443e781fe 0x1042f540178672 0x97c00740418bd2 0x23ac2388aca87d7)) (q (w 0x13e420c43ed86d2 0x1aac00a869d0f4a 0x9dc22b87f50002 0x261c14487a3128e) (w 0x11240978d6a87e3 0x3fc4d883551102 0x30c564412f8402 0x30e38b895d040e))))) (q (q (q (q (w 0xfde22984810e95 0x1bcc334856f0861 0xff63768bb316f6 0x1fcc262843f0f4d) (w 0x100623486f287ff 0x30a07bc0f7001d 0x1b7c05e85b10ece 0xcc43248e2a8187)) (q (w 0x20a45f186f2880b 0x7ac12f80f68827 0x1b2c4ae81730326 0x131c05e85b10c3a) (w 0x64e1b581d481ef 0xa920eac4c30a25 0x2f9c3e0436b8b12 0x108e5d98b0b17c2))) (q (q (w 0x107443783ab08c9 0xeae24a86ed1c52 0x1a742dc846d1e45 0x1643d2875d0162) (w 0x255c0ad84950756 0x1e4c417884f07fa 0x1ecc06187a30fd6 0x8d441e82890f62)) (q (w 0x33fc36086ed1996 0x215c4a3898704ee 0xf9c421833900c6 0x3474428884b108a) (w 0x8c68e4427908a 0x211420484270857 0x1e92213c3391096 0x5ec001800101e6)))) (q (q (q (w 0xa243bf87990f46 0x261c42a86ed046a 0x21444a381691a96 0xce4425806310ae) (w 0x184c217c84304ee 0xce42048427059a 0x2144425884507ce 0x261c1088946884f)) (q (w 0x5a46a588548423 0x210c10884268867 0x212c428884507ce 0xe743a381128423) (w 0x39440f789ad04e2 0xf418b819b02d2 0x14144a382f510aa 0xae44d18361130e))) (q (q (w 0xe3442883e50dca 0x109e19c806310ae 0x3a211c1570845 0x220407086b10486) (w 0x38610087b5025e 0x108c34a8b3b0f61 0x20f475f897d0542 0x3fc1bd865701c2)) (q (w 0x18c42b8409002e 0xf940dd861f0672 0x3860d68747109a 0xa6c100c27516cd) (w 0x90e19c83270052 0x6ec12180e110a9 0x38642884271086 0x81c00784cf1389))))))) (q (q (q (q (q (q (w 0x1b143cd818913ca 0x43412188551a96 0x184c1f2842f0376 0x38416685b10e2e) (w 0x1b7c19c84090422 0x213a070c8511096 0x3ac414f8dd90866 0x214410880e10646)) (q (w 0xce4425806310ae 0x35c728868281c3 0x56c1d5801300b2 0x1de43c9882f07fa) (w 0x213c2c687b10f66 0x3844c0883d0186 0x215c76286ed046a 0xf9c421833900c6))) (q (q (w 0x1354428884b108a 0x102421588451a3a 0x16619c884b108a 0x1fd434e80ad07fd) (w 0x81c17e87ad03fe 0x209c21584d50ece 0x38420482350bfe 0x1c5c1f3884304ee)) (q (w 0x215437686df0b62 0x18c42b88510e92 0xb3430983391096 0x2114204833900b2) (w 0x215c1c58ec480b3 0xce41f3884300c6 0x212c428884500b2 0xc544b78b7480b3)))) (q (q (q (w 0x2f744b880c30022 0x20f40e7816f0c3e 0x11dc15f803d0336 0xf9420483610a0a) (w 0x213436384d510a2 0x212c562806310ae 0xce402c80e1018a 0xc94211857c8023)) (q (w 0x195c097883d0187 0x6ec07f861f06f6 0x2b1442680111086 0x18c42b885107ca) (w 0x16407080c51096 0xd8428f40118672 0x8e0118eb281c3 0xce442584090022))) (q (q (w 0x212c03188570a52 0x32ba008c33900b2 0xdea086c323084a 0x43442183e501fe) (w 0x215c42880110412 0xce402c884b00c6 0x15e42b982928023 0xe409a803d05ba)) (q (w 0x5dc3d683090502 0x251c360898707e2 0xe619c86ed046a 0x380c0e786ab1b95) (w 0x355c6d78a2f19f2 0x9dc003857306e2 0x347419c86ed046a 0x445a588550072))))) (q (q (q (q (w 0xd346df88f68073 0x6ec1ba867b1a36 0x9bc1f288431246 0x100420b4059908a) (w 0x1a743d284f909ee 0x1fd400086ab002a 0x251c36087ad1a5e 0x1e8462c882704ee)) (q (w 0x4be37682350bfe 0x11a43558013082d 0x1bcc3d681c310de 0x1bb411a8a2f0176) (w 0x4d42b98d1c826b 0x8d42ff8827025e 0xf9437680390c26 0x1644228b4b10aa))) (q (q (w 0x44204885109ea 0x103c42b838b0672 0x13d4428840900b2 0xe60088b4b10aa) (w 0x4401c8b4b0a51 0x2154094888480b3 0x4401c838d1696 0x16442b800509aa)) (q (w 0xa40c9412f8672 0x19b436c83e50376 0xe041fb8138826b 0x4bc0ba8209109e) (w 0x1b6409a88431ce6 0x215401c805910ae 0x214400884f51696 0x31ca008c4090672)))) (q (q (q (w 0x107451685e70922 0x5401cc0f30832 0x183400180010d56 0x7543b140598672) (w 0x16b461c8c270d3a 0x1ec43be805908ae 0x9dc4a386c10f52 0xce430686ed1b9e)) (q (w 0x1aac009803880b3 0x4e19c860d0006 0x178c2f283dd1821 0x1bb434180ad0d3a) (w 0xe619c860d04ee 0xe406b80010025 0x373c0ff87b10eee 0x19fc16140019302))) (q (q (w 0x4e13b83651c72 0x4c3d4877d0001 0x5c4c084d500b2 0x18c42b8dcf0812) (w 0xce4008860d1096 0x4e67f88451a3a 0x215c4c081071079 0x210c422826f00c6)) (q (w 0x212c67f80130672 0x1a2434681ee8027 0x5a434e86eb0e32 0x7ec4a383150b5a) (w 0xc05480b1102e 0x1eb43be87991b46 0x338413b8c370f52 0xe3437282b905ea)))))) (q (q (q (q (q (w 0x14140cd8361007a 0xafc41e855f0d8e 0x212c03188570022 0x6b2001c0130672) (w 0xafc00183170712 0x215c1b0803d19c2 0xce4009884b00c6 0x8c3a3884d09aa)) (q (w 0xe19c884b0812 0x2dc01cc7e71071 0x215c42680c3107a 0x1d1c42a833900c6) (w 0xc421802310aa 0x4c425840910aa 0x38432140038672 0x32443308989007a))) (q (q (w 0xf6193836119c2 0x215c00989a30005 0xe19c884b00c6 0x1b8c07c828b1d91) (w 0x1662d685c28027 0x6240fb802509d1 0x3c02c884f06fa 0x248c1ba86030026)) (q (w 0x33fc198838b1086 0x44306884504de 0xce4425806310ae 0x17b2009c0030412) (w 0x38ec0cd87f71ce2 0x9d434a869916ce 0x31c066820b0532 0x310c1508bb31616)))) (q (q (q (w 0xce4306832302ae 0x3102012c2091722 0x20f405b88390226 0xc8c3a3884d004a) (w 0x44001810d1086 0xce403188570026 0x212c20480231096 0x4c19180270672)) (q (w 0x212c03188570006 0xb3c21840038672 0x39041ef891b057a 0x3472009c3390c1a) (w 0x8e421892313f2 0xc00385f70026 0x211419c80110c1a 0x8a009c8450f8a))) (q (q (w 0x17dc00988450716 0xce4008860d000e 0x4e42287c50006 0xe5c0b7875d04b1) (w 0x345415d8b051a1e 0x30dc3308e730032 0x183400382771cc6 0x2a4a011c3270672)) (q (w 0x190c5424025940e 0x28ec19c860d000e 0xdc5ed4027804a 0x11243398027054e) (w 0x28ec06283c910f2 0x1b2c19c860d07be 0x3be420a4027804a 0x9c42740ad8922))))) (q (q (q (q (w 0x8c42180291092 0xe340e589a310ae 0x1b942cd852d0b9e 0x4c19384f50812) (w 0x183400180070bee 0xa6a011c3390022 0x13045b98ce5024a 0xec447388f50d36)) (q (w 0xf7c2e780ad0046 0x17dc00989a3064e 0xc19c860d000e 0x268c42b88850022) (w 0x183400180070bee 0x8e00983390022 0x9e3768a2912e9 0x106c2ce8a0711cd))) (q (q (w 0x215c1a1812300aa 0x166c0e58113004e 0xc9c1c6884907be 0x1c2fb80230ede) (w 0x4c00180110c1a 0x268c75a40238672 0x17dc0098023109a 0x443068003000e)) (q (w 0x352c42740038672 0xc4c48d5f02d2 0x152c37d8c328023 0x18746a583070436) (w 0x12aa009c6570b62 0x9ec00d82d90336 0x204414f827504f2 0x4c42781711c62)))) (q (q (q (w 0x210c5cd80ff0fb6 0x1b7c18880111072 0x5c372838d05f6 0xce400186190812) (w 0x4e05e89ee8023 0x1bf40938c15040d 0x195425780bf00f6 0x1a7c0ae8449032e)) (q (w 0x5c468c88391736 0x20f44d88013109e 0x1b1c0088315064a 0xc30c8409002e) (w 0x1d1c42680118672 0x5a00dc85519fe 0x260441e840901ee 0xc30c88510036))) (q (q (w 0x8e19c806310ae 0xff40ad805f0755 0x1ea43d8878f104e 0x5c471c89810df2) (w 0x1a2a02ac3390c32 0x1bb419c8b3b0b5e 0x38e402a83ed0163 0x2114011884f02e2)) (q (w 0x6c001806310ae 0x6c4d1833910a2 0xce4031885710a2 0x214400d83bf1a3a) (w 0x6e19c806310ae 0x2954007838318a9 0x8e3da855f02e6 0x20e432280770e31)))))))) (q (q (q (q (q (q (w 0x213c0b88d1916b6 0x3fc2af80510046 0x5c06186c7107a 0x3a1442185db0812) (w 0x18c42b86190036 0xbec75980030672 0x1b9442a8ec5108a 0x8e42583390006)) (q (w 0x92413982f31bf9 0x44c38315074a 0xd94165876502be 0xae46fd81cd06b2) (w 0x20f400d84090dca 0x215c00180231302 0x619c884b00c6 0x15ac608834511d5))) (q (q (w 0x18c42b815f054a 0x211442183750bb6 0x260441e80010b1a 0x8c00d80030812) (w 0xce4425806310ae 0x211426a8d1d108a 0x400b8d1c8003 0xc30c8409108a)) (q (w 0x8c4d1884b0672 0xce4425806310ae 0x21340088e788003 0x4642a884b0e8e) (w 0xa641ac819b0401 0xc8c421839703b6 0x18c42b8e8504a2 0x5ac19c86191096)))) (q (q (q (w 0x214467f80030002 0xa45b340118022 0x83c42182750336 0x4008809b1c5a) (w 0x1864425806310ae 0x56a000c3390006 0x1ea41ed878f00be 0x355c2c685a31c06)) (q (w 0x186458489810ae6 0x1c2fb8d1d0672 0xc00083390c32 0x1747174011908a) (w 0x26c107827b00b6 0x440cf81f9085a 0x211439f88570dda 0x186400080070bee))) (q (q (w 0x28a008c3390006 0x292c369826300e6 0x18742cc847d010e 0x213c2298e150b62) (w 0xd0c41c83d102ba 0x13d420481cb0622 0x44193838d1092 0xc30c80070bee)) (q (w 0x19b436c80010672 0xc9c4cb888510a2 0x400385f70022 0x4619c80030c32) (w 0x5e584858d0f61 0x60402f82ed0f05 0xce430c891b0406 0x5c471c85128037))))) (q (q (q (q (w 0x246c3e080170036 0x18640038e41057a 0x314a00bc3df0672 0x1c2b483bd17f6) (w 0x1ecc3f283df0672 0x9c02f82028037 0x246c00b8059085a 0x18640038e41057a)) (q (w 0xe5a00bc3df0672 0x20b2011c24b1132 0x10ec417870f0cd6 0x18642c6801b0f66) (w 0x385a00dc0170672 0x26ec55e8e310766 0x1d6c549401b8036 0x34434d827b1d9e))) (q (q (w 0x8f404d8e2d04a2 0xc9c011801b02d6 0x5c42b873f108a 0x1c2fb801107be) (w 0xce400186190002 0xe03881228003 0x1bc46782f70891 0x464d88b190a32)) (q (w 0x16542c7804d0891 0x15ac5f440179686 0xd8428285910336 0x2574794837e8037) (w 0x8e0dd8a9d07f2 0x7b2013cb9116cd 0x358a026c6c5017a 0x354435b844917ea)))) (q (q (q (w 0x141c74051941a 0x1a040d981f480ab 0xb941ba87b5067e 0x16e590800e80b3) (w 0x199c0d08e5b0e3d 0x9cc090805a80bf 0x9bc02c405b82c6 0x1be00288c280b3)) (q (w 0x169202dc4b300b5 0x34b204dc57119b6 0x101c2fa40a38aa6 0x148c4a2849b0696) (w 0x255205bc1610aaa 0x38ec4dd8b5b12da 0x101471c83ed06d2 0x2fe37681710162))) (q (q (w 0x53429d805b0489 0x2f643318c110ad6 0x3fc1fa85b116de 0x16e319837502be) (w 0x34424854d1079 0x44238751108a 0x2fd4384850c801b 0x58466f87ab0a92)) (q (w 0x14742c48cd1001a 0x3600088470962 0x30e0008847013a 0x31e19c8063132d) (w 0x144c254849d03c1 0x198c32286470d1e 0x38ec3f58c2d0e16 0x21dc0d485ad0512)))))) (q (w 0x99400b884310a2 0x18c42b86ed013a 0xc7c19883391096 0x21141378333107a) (w 0x211c02183bb064e 0xbc84d0002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,598069),(1,981895230222639144),(2,17114497145),(3,66527433515093),(5,100609676443681),(6,1044958823037509685),(8,9335020892328396300328),(9,9335092958719668576469),(11,67707704774391870567915560),(13,574474001627490926632710365237),(14,309516445471715248288376889361),(15,7674638256168252850309),(16,9002984003701568512133),(17,77077544355571897531080744),(18,4612149937022662311958),(19,968374537145385126),(20,105015642398841),(22,571996610760657136103563141303),(23,127008962437172),(24,2040039),(25,59243416400315122732539956),(28,79171347357761),(29,257515709381282297887949234194),(30,4686035991959009943605),(32,2231322579063310783884993268908072),(33,15369674953),(37,126457260597391),(38,76473081517829874771263645),(39,9076694405056833142919),(40,626467786025530756279821590692),(41,1040449721154461736),(42,1139528367697019001),(44,70125556755953532657705000),(45,4685803659968707836797012159750269),(47,4685941425714630090793),(48,257522661221307970811783872528),(49,17114521721),(50,79723788034088),(52,110510113611816),(53,79723788017704),(54,38385793097221177853755396),(55,116556689252436),(56,110510650499112),(57,900795251014271017),(59,9335020879133048807569),(60,62568294459168825069862952),(63,67405731934249298007662740),(64,108313439338637),(66,968387731620339857),(70,38388006895679900590964765),(71,113260906021007),(73,2535558721304217527002089377898537),(74,32945590051500394952376348),(75,38387859348754407243718697),(76,2576168106353267232478300077391904),(77,3837386691425358962720),(78,15638011944),(80,7674638256168252833927),(81,8389042221),(82,7859159749997756579892),(85,1031427681042202664),(86,37782769222615993248432188),(88,4686036000204541780009),(89,15369674824),(90,38386973769909437672554528),(91,1013427027636887700),(92,9335083923479846879284),(93,70126220505419381507285014),(94,127008962699471),(95,314474552637028734227267887145),(96,1040435979809603719),(97,1013428122047389736),(99,118205889085493),(100,8389607469),(103,9076798001593970188423),(108,86321663205428),(110,117107988783156),(111,86321663090740),(113,1843320),(114,117107988668468),(115,4686035998007196393489),(116,116558702747783),(118,1000286987614219289175777484829),(119,30528586971505176942649382),(120,139102516093015),(122,118761685901447),(128,968374534258720808),(129,2039904),(135,118210050556051),(136,986406527840714899),(137,123154966519841),(140,37782400260717318534078493),(141,76473081477279882985767057),(142,62568405139633267327148072),(143,8449581681490282053765),(145,981871040161447976),(148,3894532159742129513322549462007848),(149,8043753310768690602117),(150,8117540287063797243956),(153,117106109390951),(155,9408902454111483854888),(157,123155771826209),(158,8449478081654073696308),(159,569518614692899599637344862353),(160,53332421566496),(161,8117540287062052216884),(162,1139540462862303411),(165,77077212075463598836686900),(169,4686035980413466550289),(170,85771571437601),(178,9408879935012694573097),(183,25389656068923176257732614),(188,626471412913719606954551746748),(191,95118829191208),(193,125905692565544),(194,90718635196456),(195,125905154768936),(197,95118829854772),(198,125905692565556),(199,4095636594410358448172),(200,125905155432500),(202,1026915284114505769),(204,631419243914247312285203079208),(209,85770296369217),(211,70126220901793330233794600),(212,4685941425715099918383),(215,20937876492335541792812127441509515284),(216,292758717542432797),(217,100617059360808),(218,1139527816062410804),(219,127005338427432),(220,100616522227752),(221,127005875298344),(222,127004801294376),(224,122106193690957169941643293),(226,9076653868811560468627),(227,819750800901324841),(228,1035923583015108649),(229,105563586273377),(232,311992023466418580665611681865),(233,8707903660213207859240),(235,5132058766349348026573252604379176),(236,387356301359243317),(241,101716034101288),(242,91820295004200),(243,14429438073),(244,5132058767558347808823805551616052),(245,1031446924644491461),(247,8560118009300832780328),(248,8560081975006121230376),(249,8560118003803140194344),(251,8560118009300698333224),(255,220455974060076),(256,968378385771577395),(265,76473081477297478796124348),(267,4685860351023786680373),(268,1842040971433844782),(270,544985588530061384),(271,8560329705973257527336),(272,127008962355252),(273,138554371768461),(274,572014334193311791),(276,70125113998062017532010536),(277,119860794851473),(278,657605269384101928),(280,38388006918205595376345110),(281,56221397012697277078241320),(282,572024226576769071),(284,12819341489),(285,1013427578131259513),(291,1148544910317723688),(294,8449410521610939695156),(297,1783457341564592145),(301,2361444477154332344336),(302,106114751782952),(303,1040453574143393927),(304,1040432680737505320),(306,968380035038945320),(307,8449622218285310992597),(308,5152306513027436895630176055304232),(309,314466089934844941142948429868),(310,106114751537192),(311,12953460776),(312,11879456808),(321,12282388532),(322,12550823988),(323,12013690932),(326,968391031363395741),(327,69219046921744689315160212),(328,77076658673141387415822388),(330,309521885748574978510699200532),(334,4665503919204469264050269549879337),(337,8560320664684242575420),(338,569519521387264314459261501481),(340,77077138351537698848776244),(341,4686035999657739141193),(342,846777896022474804),(343,9002857887516893413428),(344,9002857885867223187508),(345,9002839868169239298100),(346,9002857882567748780084),(347,828757449729155124),(350,572025879065714767),(354,5132058766349348139163243288821800),(356,1062977069368344687),(358,125357748330601),(359,2576175541247685173355517024067628),(360,8560320643241081315381),(361,855785096552431766),(365,9076653869361651695668),(367,106115153993780),(368,101717106917416),(369,136901614297140),(371,222852783929048801468572074013),(372,38387195238944507204976679),(373,106115287646248),(375,136901613223976),(376,4095636601008770613294),(378,1116998273120780341),(379,972895730904744068),(380,1116998273120780329),(381,1116998273119723561),(384,2576173048440578835925082298351638),(385,954848887272038453),(387,71335183677961896652873934),(389,628940642424331268322118254734),(390,9076798002144060948612),(391,563001636575420442),(392,436884902009708561),(393,4464440855001540378631),(398,31435797840543864150368285),(407,454910295165706269),(412,983093),(413,37478951172067865758367772),(414,123703179010133),(416,103916399468596),(417,140202431127709),(419,136904835899432),(420,1126006022265348148),(423,74357940935341591244529716),(424,1139511322648936488),(425,139100905775156),(427,77078282130749906077515828),(429,70126220757639103253241896),(433,572025879065534511),(437,569520428081629025431142531113),(438,4648863265240792809516),(439,58337459990946486665846878),(440,37782510923150869070675997),(441,2039910),(443,1148524020133584948),(444,12953575596),(446,15638241320),(450,1135012671898640540),(453,572025875844210733),(456,9371765713300472725533),(457,80274080735272),(458,2089080),(461,31435871794158843229233184),(464,1121523865061089332),(470,604183655912936424537983074436),(472,311992023466450110261653766217),(476,5111721881338268821699790271127637),(477,14295007304),(479,105561640116277),(480,1099004218328064201),(483,70126146885084519084826676),(484,8449581680390233628820),(485,101553347939360401355505729),(486,66497856775238581174181940),(488,563005483121025065),(491,574473094970082798742581878982),(496,128108474212392),(498,15638257704),(501,8523395679382683140228),(505,117662039375993),(508,1148544912062472232),(509,35893516918730857462395918892006711334),(513,1139536058171293783),(514,572025878931218477),(517,81922609283100),(518,37782068048165764304257028),(519,2089024),(520,14429642806),(521,119688342164338246664437836),(527,589330793846625478553500041268),(528,8560118007649551155240),(529,14942434710188626288669),(532,495452590638293065),(539,38388006891177951707627582),(544,224306412503116),(545,7084121750183130882103),(546,1139528367697559616),(553,9408879935014238273736),(558,905332389907144744),(559,4686036001857030864941),(560,4612068863981824417812),(564,69827377635407),(567,85768417296449),(568,4095636603756207259692),(569,7859182271294428389428),(570,968384434159108228),(577,35737752207393),(579,309515236287600690278607208492),(585,8191327264457543008388),(587,71335183677941002307018804),(588,2535603288052326241976796079046700),(591,7637857366808617689224),(593,9408771827179080302737),(602,1031448572635545640),(607,76473339781261803480842292),(612,35738289020960),(623,21103725755664602350500046195415957548),(625,1022420481855356980),(629,990910679573102740),(641,314469716380293918000402497556),(648,14363033724),(649,2576175536109455283082613892792364),(658,1044961020786090036),(665,9002839860471584153652),(668,2576175533993207837397064383651884),(671,1099005318041018569),(672,1121514519011074100),(683,8707894651364685938852),(685,77076695566629534834950196),(688,9371981942711529709673),(689,8449568153646620778548),(691,1099005318040232005),(692,4021840609816753848364),(701,544992185599828009),(709,8560320691626237272116),(710,8389091381),(713,1148536116775346377),(720,604181237028121879175312220212),(724,1000293937535716012892723871773),(733,76473007492139706985095220),(734,16712015912),(737,4612154448320548741165),(738,38387195238940657974698025),(739,7416460413525533196328),(740,1416229364620517914509950446743378447099592744),(741,1040449724912885926),(743,68725986828317),(746,12483698728),(748,3837359656632179826705),(750,549493036313665555),(751,2515276313514544994416929563811908),(761,74357940746170611323273268),(763,68177841807444),(768,8412688192242478899252),(776,3800452665382795665449),(784,468400752277372933),(788,7969916788280344510504),(789,110510717673609),(795,1121522215726686392),(796,8191327264457341583492),(799,9187446939737511731252),(800,455617248347758942659417579561),(805,55531041890309),(812,116558701961237),(815,8449437548705657290792),(823,5598247137599339362155264620011524),(830,4685909891720541708343),(832,110510717607976),(847,73752408055824055629127813),(855,139104865656919),(865,16712114228),(870,16443547700),(871,16443416628),(872,4949472509238775234883043886080148),(883,106115556941876),(891,28412966872730374338822148),(896,4990047223805073543605530114949160),(897,158473856260901196308523589639),(907,1108012517094187048),(915,85770430816321),(917,743151116342337574),(930,255033179546553311831286497284),(933,140203236565190),(940,216055242866692),(942,218254266122244),(944,213858904293420),(947,1040457422299570216),(948,468429892288651341),(950,70126220906301878401376392),(954,3252501),(957,3350805),(959,3252503),(961,3320765255823988736044),(962,3350807),(965,3318043),(968,2089084),(972,3252517),(981,1013430876867469472),(982,217707194990636),(983,563003834994483255),(984,222105241501740),(986,117110270566547),(990,77078282337941882249027756),(991,216060075294796),(992,222657145061452),(993,1843264),(994,1581182),(998,3350845),(1005,1040432681274671254),(1007,106115557081140),(1009,106115287662644),(1011,53331213426705),(1015,3318087),(1019,217709342736460),(1022,252568181091784311385539313736),(1023,3318097),(1024,1071983719337238694),(1027,1112492474402766900),(1030,8486529200182671515712),(1033,959377234770149510),(1034,1026930674324283433),(1037,38388006931717495716503634),(1048,563017027993190445),(1050,9408668240540568223894),(1051,702614872546328636),(1072,74357719596926305678991495),(1079,69827377619015),(1083,126459139006569),(1084,9002997515050206601364),(1086,9334881264242776244252),(1087,631424986976031819071848169606),(1090,2089056),(1091,126457259958377),(1100,468430990793498671),(1108,4501446956782230888501),(1112,139103053717710),(1115,101709120962600),(1122,1139528917520556215),(1128,70126220505421030774784055),(1141,69827377741886),(1143,572017631520391230),(1152,139100905914420),(1158,10256777044790457065478),(1161,119305065365576),(1165,4686036001855420047430),(1173,1013428127953821748),(1176,172883549220833401560516293576421726847017),(1177,999917878962102407),(1178,609138438975003871660595593416),(1180,314474552489441285133971152949),(1183,571992889958408224),(1184,387322213545590788),(1185,8322211925),(1187,30240126828564),(1192,959370087072161844),(1193,117107988676660),(1196,9335025395928627650708),(1198,121510330744989),(1206,69825498669118),(1208,139103053660317),(1209,46733271146501),(1212,7932928714642998607924),(1216,69827377405981),(1217,69825498636368),(1220,32989040255012),(1223,7969952819276588228756),(1224,46733271146516),(1225,2039934),(1226,8523849788),(1228,136901613240372),(1230,571992890495352870),(1232,55531042127945),(1233,69827377504309),(1237,8560262144832491298952),(1238,69822679752751),(1239,563005482785480745),(1240,139102919516317),(1245,463926291520200745),(1246,15905841277),(1249,15905824890),(1259,8523849836),(1260,73753035317191151377686650),(1261,117108525670452),(1263,609133602755144512689227243670),(1267,83017289097254),(1272,103915527053364),(1273,1099005318040944749),(1275,8449437548707335872564),(1281,4685968447310448222249),(1285,139103723774005),(1286,1139538264443338916),(1288,9002839868169843277876),(1290,9076626847213594787892),(1291,1121500773102043188),(1297,1819489987679600669),(1302,30240126844950),(1303,69825297080375),(1306,69825498636320),(1314,75566940623001156706558099),(1318,8080633274370245238932),(1319,9076811516241478590614),(1321,1022420481855488052),(1328,1121523864994226360),(1329,9187586568370605596856),(1331,9002853371271070253108),(1336,38387490413869084560539692),(1338,8560302678878136598664),(1339,8191178622027387027601),(1340,9335025395928627650612),(1341,563017030409134125),(1342,118208037281844),(1343,8117535783463230349364),(1347,4624934147632914851794180778467380),(1349,7859141735599918260276),(1350,9335020892328060756020),(1351,1035937873579024425),(1354,9076843046387410083975),(1356,3837197513300155637798),(1357,1040457422434017446),(1358,127007486189734),(1359,8117535783463565893684),(1360,4058752127208035786790),(1367,968391031362986036),(1369,828762946816958503),(1375,8523409190730717003911),(1380,1040457422635442382),(1381,69827377872958),(1385,100615448477828),(1388,1026935627428962436),(1391,1148515222295814196),(1393,66498779337646440899985460),(1396,222853690697250034379781521457),(1397,55615199856721261712932916),(1398,9076766473646993301527),(1400,31131979875570177766735876),(1401,752158315597078564),(1404,495452590638030889),(1405,1148513574035103796),(1408,73751411801016595033145396),(1412,572025878663061551),(1413,69825498669088),(1417,3837386691973973729321),(1419,1112492474402897972),(1420,1139528917520589001),(1421,55615199933282455378272308),(1422,122609976590540),(1423,391843407506776071),(1424,62871559003799854209179781),(1429,9335043411426850447508),(1433,8389091357),(1436,118209782145156),(1437,69827176046639),(1439,4575283472122610548780),(1440,3320778767723590647824),(1442,1139511871331786804),(1444,3837386676580274069545),(1449,8389140539),(1451,468430992672219143),(1452,454899300049502253),(1455,3837386691975785865248),(1459,968378385771675814),(1460,9076766462650938220722),(1461,69825297129531),(1463,1071983720276877513),(1466,9003002018100078477460),(1468,4612154448318535409705),(1469,572024229395554336),(1470,572025876515348512),(1476,122604070346814),(1480,12819292332),(1481,572024229395554366),(1483,5111771402567281864138860839272596),(1485,127008023109777),(1487,4021840617514677665836),(1491,8389353532),(1493,1819489987478298665),(1497,53331481927712),(1498,12684615805),(1500,14905261975772418277405),(1501,562985691509088288),(1504,314465183056012789434441646124),(1506,76473561164703735578198173),(1507,468430992873914404),(1508,563017030140936269),(1509,463926292258414633),(1510,14631444681),(1511,604183655912936430039030988932),(1512,454893802491289620),(1513,76170591772475986719899784),(1514,563017030677864517),(1515,572025878461554743),(1519,68727664549917),(1520,1824027674583752780),(1526,334868425006228203623285606944654391697481),(1527,53331481591825),(1530,981902929958609095),(1534,9076770979996205965513),(1535,2576106207235092483328596299292701),(1537,1787976332609732614),(1538,8560262142083443769477),(1541,3837386668332997222436),(1542,4503229787092090940668270696914985),(1544,69827377872990),(1551,3837359659931050475552),(1552,562985690569449504),(1553,38388006747047917942849564),(1554,3837386693622905561120),(1555,4612154448320548937801),(1557,68010268680581851062206621),(1562,68726255427661),(1566,17531453724441157293981700),(1573,8302021240249244057760),(1574,53332622712861),(1585,3837386676580475330592),(1590,100615448576132),(1591,12282159236),(1601,68723839180832),(1608,69827377504285),(1613,1108012517094449353),(1616,9335043405928150999180),(1617,46733606690845),(1619,1040450275608510599),(1622,9335178530960543547549),(1626,571992890830938144),(1628,292768063391268881),(1629,9076798002144061571207),(1631,1121518367436087431),(1635,4686035998007800373303),(1639,14026547294),(1640,123709488177287),(1644,572025874367619093),(1647,8302034751047790600349),(1651,7563957791726800871560),(1655,9150634525732254580777),(1657,436884902144081949),(1662,7932955736241568268438),(1667,1159778962943551258738346680586494669800939526),(1675,2039872),(1678,1581152),(1681,38386715538020300621275180),(1684,314470320990746151607964385324),(1696,828762948495523990),(1701,139103724937380),(1707,572025879535558743),(1708,1031444175731146949),(1713,968389382498730167),(1720,544994935452770340),(1722,4685968447862754230310),(1723,463926290647785513),(1728,33539064520742),(1729,468430989786751023),(1736,1112516666678870180),(1738,563017029335531597),(1742,53331213131793),(1744,68727664549933),(1747,855785096552194183),(1750,136903760986196),(1753,38388006841631756521906196),(1754,2039932),(1755,118210453495860),(1757,959372835784204340),(1764,117107988004892),(1776,1918587497101152796676),(1783,454910295165706260),(1784,572025878663061566),(1785,4649142491166938611741),(1790,4464575966839121977352),(1793,4095636594410358423596),(1795,463922444773285961),(1796,572008833883758630),(1799,38387232159450402621153321),(1802,140203236565127),(1804,38387232159441056772317225),(1806,3173087706696638316548),(1813,69827377856572),(1820,68723436593188),(1821,572024229798355023),(1822,4464566955791106752548),(1823,55531444805705),(1824,572013783632502857),(1833,1819524072808636460),(1838,125352446599209),(1839,240189082819664412155060797484),(1841,468430991934283783),(1844,2398355985748178935849),(1846,436884902143926289),(1849,562985691240636452),(1851,5704687635),(1852,2072640),(1854,1035942826683719814),(1855,2072696),(1857,16712015944),(1858,4685936901221664596009),(1860,572025877991931983),(1862,3837377684225969987616),(1865,123709890871453),(1868,68726725025851),(1869,436900846203306001),(1871,572024230267854903),(1875,69826370822199),(1881,2072672),(1882,1843326),(1883,1032288),(1884,1819484489450373164),(1885,1099008066954502340),(1886,1843324),(1887,85768417058849),(1889,4685909879624235933725),(1890,1581180),(1893,31434395847454166983286789),(1894,9408695262138332397718),(1895,468400752277233669),(1896,1148544912062988454),(1897,8560262142083443499141),(1898,563009333827903561),(1900,7674750846158937096327),(1907,1121514519011033236),(1908,999917328870719671),(1909,17282053211673979174780475922614108164),(1914,382836208453361669),(1915,9076811514592278274198),(1923,563003285440143392),(1929,38385719337267581029810204),(1930,8191340761509778399374),(1931,609138438975003871658649239729),(1934,9335178535360335151292),(1938,69825498570825),(1946,4685909879623900274705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c0ad848f1a51 0x2f842d1859f1822 0x3363b0878d0f62 0x2a6c0478f150891) (w 0xfc2f8408f817a 0x23c42887450356 0x56c2b5871d0122 0x3c1c5e4884f0d2e)) (q (w 0x3342258c351b2a 0xd643c68789020a 0x764206876103fe 0x118406980cb046a) (w 0x211c0af82651086 0x18c42b86ed0002 0xc9c422831f0662 0x5c4248333107a))) (q (q (w 0x212c061884d018e 0x32d442140178672 0x211c0318857118a 0x264201fc3390002) (w 0x4ec01f88490cb2 0x23e1fa81a6807f 0x16b4020871d0b45 0x106428884f10ee)) (q (w 0x5ec0f182010531 0x1042da805103ae 0xd743b08795011e 0xe6420886e306b2) (w 0xe7c4218255049e 0x20e40898973196a 0x444d888490006 0xce40318857007e)))) (q (q (q (w 0x21540008847013a 0x212c00b8ebd109a 0xfe00b88551cf2 0xfc41e83251cf1) (w 0x3c72020c01710aa 0x200435886a312e2 0xfd40dd821f153a 0x3a343c1408f813a)) (q (w 0x21dc2d68c2516be 0x214419c8849109e 0x277c2ca89708123 0x1ae435d81450782) (w 0x2e4416281e316ce 0x1b1432780510306 0x1044371808f0122 0x2c2c4d8809d1086))) (q (q (w 0x4419c806310ae 0x44c10b8001108e 0xfc18a8323062e 0x215c4d880031092) (w 0x2154020801100c6 0x3af44268001108e 0x39e419c884b002e 0x18e2008c01710aa)) (q (w 0xf145fa859501ea 0x2cac277854b1162 0x5e36384c70a32 0x1b144b881790891) (w 0x10614581c4807f 0x1a0453a8abf1025 0x102047c523013a 0x10637081bb0052))))) (q (q (q (q (w 0x1c43b689ab0891 0x54c0a888391896 0x12c438d809d0722 0x23c02088430a46) (w 0x442384f50476 0xce40088a0b10aa 0x20f406d80b68083 0x23c3a888450082)) (q (w 0x4427a83390476 0x1060008847109a 0x28bc70184691305 0x355c1ad88430716) (w 0x27402085731612 0x21542ed8001108e 0x72a020c0111416 0x10c42a81990046))) (q (q (w 0x282c002873d109a 0x4419c8001108e 0x21145ac81288047 0x8c421873f04ee) (w 0x13541dd873d109a 0x21540208857000a 0x4419c85db1416 0x1d441df40238002)) (q (w 0x213419c833d0bee 0x106008884d1d6a 0x20f44d180591089 0x27426a85f71302) (w 0x4419c8001108e 0x1c25c881a80b3 0x22a449c40719286 0x1bb415e85ad1086)))) (q (q (q (w 0x21242fb83bb00b2 0x2144000857300e2 0xce400880410046 0x1dd400c866e80b3) (w 0xdb43fb8e390de2 0x2e9c1cd8bef035e 0x20e4089809b0732 0x166c42383430006)) (q (w 0x41dd85ad0b86 0x72c01188510266 0x17dc42285cf064e 0x16442b800509aa) (w 0x1cfc19c80110082 0x6602c88570572 0x29c0cd868103e5 0x39cc0b780ef02d2))) (q (q (w 0x1b9442282f5064e 0x41dd8847013a 0x398c26a85f706e2 0x4402080191086) (w 0x16442b80050266 0x1cfc01188510672 0x17da008c05910ae 0x18cc00640199286)) (q (w 0x211c00883d1109e 0x1d444228ebd0002 0xf443e1400d909a 0x212c00c80110776) (w 0x211c19c800d0476 0x2fa006c84d0002 0x3415c80239346 0x44427806310ae)))))) (q (q (q (q (q (w 0x2ff422440418672 0x1464263898f149a 0x30d408280cc80b3 0x57c02c88490196) (w 0x31418a88450dbe 0x251c4c4803d10a2 0x1e2c02088431aee 0x10144c087b1107a)) (q (w 0x442380b11c72 0x444278171001a 0xce4425806310ae 0x44628846807b) (w 0x6c18e883c8083 0x3141fa862712b2 0x210c6bb894710a2 0x211c28c84c70082))) (q (q (w 0x4430a81710002 0x6e19c806310ae 0x31404289710235 0x44188829f1072) (w 0x37bc0084041801a 0x84c64d897080b3 0x1fc22440718d6e 0x1c46b1851512e2)) (q (w 0x1b8c1fa87db06aa 0x17c3b0407f9362 0x207c4118be116d6 0x26ec6b883b50c9a) (w 0x164062807f10a2 0x211417d80ff0c82 0x442386e50e92 0x18c42b861502e2)))) (q (q (q (w 0x6c424832f107a 0xce4008800d10aa 0x32c0368e7880b3 0x192c02c8843128e) (w 0xf442a801b1092 0x215c008884f02e2 0x6e19c884b00c6 0x76c0ee82250e05)) (q (w 0xa5c0698eeb15e2 0xb443078e3b1b66 0x1bb4387858d0c66 0x215c0088e770146) (w 0x2124006884b00c6 0x4423801b0086 0xd44a0403d8672 0x210c0e38a2d1dea))) (q (q (w 0x2a6c02d86710336 0x39dc01e885116de 0x2604168883d108a 0x6c02188490c66) (w 0x215c0088001108e 0xf619c884b00c6 0x5a402683150081 0x328c41e89b100a2)) (q (w 0x211c31980431092 0x21401f40418002 0x1664d8863300ee 0x95c7368ab303b5) (w 0x214430780591072 0x26c402881690082 0xbec65180ff107a 0x18cc3728749108a))))) (q (q (q (q (w 0x211c00d80431092 0x212c008800d0002 0x10601e88550672 0x39a442883150099) (w 0x10c18183611d0a 0x215c0088001108e 0x210c73c833900c6 0x6c01e88550082)) (q (w 0x8c006401b9096 0xce400d80190022 0xf4442282b90f8a 0xce400d80190022) (w 0x2ec76586f68047 0x1f1400385731be2 0x35dc5e888510c4e 0x8c4218277163e))) (q (q (w 0x26bc1e88333108a 0x6400088470c2a 0xce4008801b001a 0x3a246ca87fc8047) (w 0x12e42b986ed0c1e 0x212442b821d000e 0x6401183bb000a 0xce400880010036)) (q (w 0xf944684001801a 0x461748e08801b 0x29c200bcb19002d 0x303200dc4291c82) (w 0x6941fd40238ad6 0x288c5ff403d86c2 0x94431087588083 0x2bc07989310efa)))) (q (q (q (w 0x267416383e304fa 0x19940d28e190cce 0x1361b086191406 0x14600083531959) (w 0x1661038001069d 0x2f438b84b51ab2 0x1b3436f85b10442 0x4fc147405b8002)) (q (w 0x407f802f010a 0x1de299800e80db 0x108c76180ed0739 0x20f473c83610276) (w 0x221c42886b100a2 0xdf402d8a0d109a 0x215c0c387470c9e 0x212c021884700c6))) (q (q (w 0x14642a800101e2 0xb8408089530cbd 0x212c028884300b7 0x146000885501e2) (w 0x1c0202dc00100b5 0x61c1e183e11b22 0x405582e10506 0x4c0f48d4a80ff)) (q (w 0x4e000864f0dbe 0x131c1e781eb07d5 0x20404f8166810b 0x1cc0e48a7d046e) (w 0xa740278e7d001e 0xf3c0f58ee9054a 0x2e4407f86e3098e 0x13e0008283004e))))))) (q (q (q (q (q (q (w 0x16ac08a87151489 0x7242f6814f040a 0x165406783d90096 0x2dd42a588b11ac6) (w 0x9c0cd804f151a 0x131c36680b91722 0x3fc54782830dc6 0x7ac65d40278002)) (q (w 0x39400784c709ca 0x39e2025c00101ba 0x3c40098851009a 0x702009c06310ae) (w 0x13e41e84230362 0x2c49f802713b6 0x215c2048749108a 0xbc428859b00c6))) (q (q (w 0x215400080131086 0x215475980510166 0x44ed806c8027 0x4e00983f2804f) (w 0x39fa028c0e5023d 0x1492009c8550026 0x166c3a9406d89ca 0x1c6c00987070103)) (q (w 0x21344958726811f 0x442580130123 0x155a047c845011e 0x2c5c1568a530096) (w 0x275c4ca8645062a 0x23c17580010026 0x23e00081871096 0x89c4ed8a67040d)))) (q (q (q (w 0x3a641968e03107a 0x74c3b386451c56 0x23ac167857910a2 0x16d41dd8acb1062) (w 0x4c0c386ed0d9a 0x214c422800106c2 0x4046409b811e 0x11cc41e8d1d013f)) (q (w 0x23c04d838d05d6 0x23e0008013030e 0x76c13a81690149 0x63c701819d133a) (w 0x265441883150636 0xd843768acb1c1e 0x1a7c007409b8002 0x20e453e8b9b04be))) (q (q (w 0x134736883d10a2 0x212c26386ed17be 0x41b088eb0ad6 0x16d41dd80910147) (w 0x442580130d9a 0xcb46e4809a8123 0x186447589950af2 0xd8400985b50776)) (q (w 0x214c42280010122 0x2241034091811e 0x6441a4814d001e 0x93405286a906f2) (w 0xf6407582750a2a 0x2d2416382c10ad6 0x276c00984c711d6 0x69453e815f0dce))))) (q (q (q (q (w 0xd9c61140898002 0x29e00081170026 0x22442880bd1591 0x1b9c0af8a4d014e) (w 0xeec30c838d13b6 0x1eb2044c0010b6a 0x199c1f180af1806 0x2b2c5a482c70582)) (q (w 0x5f2053c1a50c32 0x37f40ed879900ba 0x29c1b3825b0f5a 0x1760008619034a) (w 0x21402582870221 0x2f430e8ebb060e 0x17442885b10dbe 0x275c0648b330c8a))) (q (q (w 0x2134044883d1b3a 0x212c1c686ed0d9a 0x400985b50776 0x2c24611404b8ea2) (w 0x1760008df1011a 0x12c1c680131a3a 0x12e047809110a6 0x7dc022895300ed)) (q (w 0xdf4137858b03de 0x1de00081870d9a 0x20bc3df82190159 0x2d241af866b104e) (w 0xf7c55085710ada 0x21630c81a50c22 0x1bac3de89c30d1d 0x1b64336847910fe)))) (q (q (q (w 0x114c3a58e1502ca 0x226000861d0442 0x2b43858df30129 0x1a4433588270f7e) (w 0x15b45a48b131132 0x18441ef8aa10ae2 0x23e0008619034a 0x52c252801f0459)) (q (w 0x20e4091815d010e 0xd0c42685d50fce 0x61c4ed86cd14ce 0xf2422480010b32) (w 0x173c41e89db0686 0x2cc204852d0026 0x12c42b8063109a 0x1da00fc00110a6))) (q (q (w 0x7c03bc845116e 0x7e0258eb50002 0x2142043c085011d 0x212c15c80870112) (w 0x2cc204885700c6 0x214c0258013109a 0x67475c401f803e 0x7a043c2c70586)) (q (w 0x7e02588570e7a 0x12e14380dd0565 0x22600082eb08e5 0x12a028c00100a1) (w 0x113c5cf404b8002 0x293c77b8266811f 0x16c42140918a2e 0x254c0dc807e80b7)))))) (q (q (q (q (q (w 0x210c170865f108e 0x6e44a9407f8002 0xb8432f802905a6 0x25600080131086) (w 0x3ac42883150049 0x210c04a802f0156 0x16c425807f0026 0x9c41c40258002)) (q (w 0x25c2e780e7107a 0x214442b884d108a 0x18c20480130fc6 0xbc42580b3004a) (w 0xb6a013c0011086 0x9c2b180291672 0x4c42182830dc6 0x242013c0011096))) (q (q (w 0x14442186e31672 0x7c42580270a2e 0x16e00f8842804f 0x30846318141090d) (w 0x112424184631766 0x276c1e48879108a 0x4c36685b51b76 0x9442883df0c32)) (q (w 0x1fe00080b3005e 0x158c41a837715a5 0x2343f1813d10ae 0x1fc41e85cf108a) (w 0x213405984090a5a 0x7c02d828309ea 0x1fe0008013004e 0x390448d8b7d0f05)))) (q (q (q (w 0x2361ef8c63057a 0x18640058c211d6a 0xbc42887c30002 0x16c03f80b30002) (w 0x9c00f80250026 0x7cc11c8da6803f 0x40dc82e103de 0x6fc07d8ecc804b)) (q (w 0x214a013c0010506 0x32fc186401f803e 0xd8436a88eb0ad6 0x16e0008a611332) (w 0x16a03fcd17003d 0x7c02880130c62 0x36b4425899300fe 0x2572028c01f09aa))) (q (q (w 0x131c0968a7d05ee 0x331c081405b8002 0x4e00f801300a2 0x210c0098993003d) (w 0x1de00080768027 0x171442b873b1089 0x144021884700ee 0x4e00f801306e6)) (q (w 0x210c0098103003d 0x17cc0368b908027 0x18c41d08c6f142e 0xa0c2b186d70d9a) (w 0x4009801f05c6 0x7e00084968027 0x7c18a8353106d 0x275a021c0010c9e))))) (q (q (q (q (w 0x2154028c2a3078e 0x1442b83610086 0x4c42988431092 0x1b6000837d030e) (w 0x14203bc00510a5 0x8c47540518002 0x183c605402386c2 0xee25e803a80ff)) (q (w 0x1bb46ca869b1339 0x2d4c6d0870b0ad2 0x16d40d28e9f0cce 0x1fc2048c8550dda) (w 0x2d5c1f480f30f0a 0xb1c33285e104fe 0x280c0268e19133a 0x102026c361034a))) (q (q (w 0x108c5d98b0b127e 0x27cc4eb404182ae 0x4c36688550772 0xc2a04ac0010b36) (w 0x20c033849f0b2a 0xd4c007803f01fa 0x45a289b102ba 0x24c422688ee807f)) (q (w 0xc642d3857517c2 0x24fc2d18bb90362 0xd8475f883d0732 0x10c0c8803e80cf) (w 0xd841c686330102 0x1442488571086 0xfe00088530026 0x193c25f86711789)))) (q (q (q (w 0x2f4110809512e2 0xfc297803d10a2 0x3cd441c806702ba 0x212c17c800510ae) (w 0x1b3442988431092 0xe34036859b0026 0x114580403d8002 0x26540fb81ef062a)) (q (w 0x1b3442a884504de 0x445b837d030e 0x4c00288571cf2 0x42c0458448807f) (w 0x2e7c0a4814d0896 0x2e4c4b680fd0ad6 0x29f4789800f11d6 0x854376811702be))) (q (q (w 0x3c1c2b440438002 0x1fc2818d8319b2 0xc844eb82151c76 0x162022c6ed0e1e) (w 0x2dbc29f84490ce2 0x1b342d886df017a 0x183c02240598002 0x10c41e805910a2)) (q (w 0x5a40c6819106f2 0x275c18a8645092e 0x1bb442488450e1e 0x1442b85b510aa) (w 0x39e400086330026 0x365466c803a8087 0x2e7c78383a90922 0x275c064856f052a)))))))) (q (q (q (q (q (q (q (w 0x211c30c82ab1e4a 0x16d442a86ed1092 0x10c73c80010026 0xfc009800510ae) (w 0x214c01e884b1086 0x215c66380188077 0xec00980051086 0x55451a403d90a6)) (q (w 0x7dc0348b010dce 0x61c45b826f0452 0xfe00088450d9a 0x135c4eb856710a1) (w 0x12e4366803f0c1e 0x211c00386050032 0x212400288570cfa 0x210c01d80010026))) (q (q (w 0x23a01dc853007a 0x2dec2d185a70ade 0xfe52989d8807b 0x10e000815d0ab5) (w 0xfe00086cd007d 0x2122022c10f001d 0x36d401d40598026 0x1fe07a8b1c80db)) (q (w 0x61c1778bb5007d 0x401d86310dda 0x210c3a788450122 0x1c1c01d803110a2) (w 0x264c03680131092 0xd04157403b8076 0xec759403f8002 0x22e000818a80db)))) (q (q (q (w 0xada047c0010565 0x415840918002 0x2b600082b4812b 0x276a057c0010559) (w 0x406e40b18002 0x2e600080e48167 0x35205dc001050d 0x419b40bd8002)) (q (w 0x30e00086c2817f 0x1b32063c0010d9d 0x414140cb8002 0x33e0008284819b) (w 0x22da068c00106a5 0x450b40d38002 0x35e00085f281ab 0x27c206dc0011331))) (q (q (w 0x43ef40dd8002 0x3960008a1081c3 0x2852075c0011201 0x453c40ed8002) (w 0x3ce0008a7c81df 0x29fa07bc00106ad 0x454340f98002 0x41600086008207)) (q (w 0x2a2a083c0010675 0x454f410d8002 0x4560008540821f 0x2aba08dc00113ed) (w 0x456f411f8002 0x4960008ae28243 0x2c6a093c0011bc1 0x420541298002))))) (q (q (q (q (w 0x4ce0008afa825f 0x21f209ac001100d 0x449541398002 0x4f60008f128277) (w 0xca09fc00112a1 0x44a940338002 0xbe000802e8283 0x25e20a2c001083d)) (q (w 0x4611414b8002 0x54600083a0829f 0x4b20a9c00105bd 0x40da412d8002) (w 0x36600080d882b7 0x36da0b2c00115d5 0x417141678002 0x50e000814282d7))) (q (q (w 0x37a0b7c0010dcd 0x414840df8002 0x5ce00083cc82e3 0x299a0bac0010551) (w 0x417741778002 0x5ee000818682f3 0x138a0bec00105d5 0x40c241818002)) (q (w 0x2e000800a8307 0x5fa0c2c00105c1 0x4055417f8002 0x61e000865e8157) (w 0x10820c4c00106a1 0x4052418b8002 0x4060008100814b 0x120a0c6c0010c7d)))) (q (q (q (w 0x42dd418f8002 0x64e00085a08323 0x2152000c0010125 0x14442b406d80da) (w 0x214c0bd8013000a 0xdf401d884d0e9a 0x1262028c05900da 0x21bc418869b04fa)) (q (w 0x38641b0899d06c6 0x1f0c30786ed034a 0x1d34429800510ae 0x16403680130b6a) (w 0x146028803b109a 0x11c201dc03b1099 0x23ac565831b0656 0x26f40a2406d932a))) (q (q (w 0x4c1b08acb0cc6 0xcf442b884b0f86 0x214401888530e7a 0xec02880591d7a) (w 0x14606f800e8077 0x3c2a48bf51809 0x147466887ab1856 0x3cc2c486330962)) (q (w 0xec421409382c2 0x37e06782068077 0x215a037c06f1181 0x1c020a2c853000a) (w 0x250c42586e306fa 0x215407581b300b2 0x2ac0c2817b019a 0x3fc06a40eb8076)))))) (q (q (q (q (q (w 0x65e1348207060a 0x214c0ccc02916d1 0xec3718185019a 0x1ce431b8196833f) (w 0xdf408b8385033e 0xbc0098101025e 0xec0c281870156 0x65e0758707071a)) (q (w 0xcf44268a350289 0x67e42580130dca 0x4bc39c8c9110ad 0x67c4298347004a) (w 0x2ac0bd8059032e 0xec0058185030e 0x6cc0f7402581d6 0x21140c2826f01c2))) (q (q (w 0xec055817b06fa 0xf44eb4025804a 0x198c2ba84de807b 0x20e4259868f0b46) (w 0xe742648e6d0492 0xec005893f09ea 0x193c20480250c1e 0xd41f440ab8c66)) (q (w 0x9042ba85ef0392 0x12cc34785a30cc6 0x95c5d588390fde 0xbc27a800b0492) (w 0x1024012860f0076 0x3ae0cd86330c9e 0x76c18a8169003d 0x2d9c0cd80eb073e)))) (q (q (q (w 0x2134055835906ba 0x164066864f0c66 0x9430788550016 0x15ac53b401f8076) (w 0x9245e088390322 0x24fc1ce84c91cda 0x2ae012803b0016 0x2eac0cd8a99073d)) (q (w 0xd641ae8e5316ce 0x1043e0883d0156 0x211c58580971766 0x183c00f80ff109a) (w 0x9401d800b019a 0xec017885110aa 0x4c0a2401f90a6 0x7e75e801f0083))) (q (q (w 0x16d442686ed0079 0x9401d800b1842 0x24c0b0836a807b 0xa4387832d107a) (w 0x1bb4012803b005e 0x214c00f8041007a 0x3a408d8b90803f 0x3b40e4803b0026)) (q (w 0x3fc06a80d70296 0x1b8c012802f0196 0x212c01d801f02d6 0x21442bd88528027) (w 0x164012803b005e 0x2132012c013003f 0x94005874d146a 0x92009c0130076))))) (q (q (q (q (w 0x2112009c0131326 0xec00f884b02ce 0x4c422401f8026 0x124a009c01f0e9e) (w 0x48a00fc11f0a32 0x20c03281470216 0x1a7a012c15d01fa 0x574012800f023a)) (q (w 0x15ac073883904e2 0x20f40798bd71726 0x1bb41b08bdf018e 0x7a017c2f910aa) (w 0x2c64059814100fe 0x33ca00bc0170a32 0x3afc01dc4230b52 0xe201ec361107a))) (q (q (w 0x157c068810302ba 0xbc00b8847007a 0x211a017c013098e 0x5e0ad8017007a) (w 0xf608f851900b5 0x1ac03a803f0465 0x9400781830122 0x15d4073883902ba)) (q (w 0x211c47580a30ad6 0x2f7c41e80f3007a 0xbc00b88550dda 0x5e42180c706c2) (w 0x961b081570075 0x212c42980171091 0x157c0814017908a 0x2132017c01301a2)))) (q (q (q (w 0x50406b4017802e 0x31c37181850202 0x5742ec88388077 0x157c07c802f074e) (w 0x211c0278847098e 0x213c30a893f118a 0x211a017c0130016 0x2df441e80b5051a)) (q (w 0x215437685cf14f6 0x213c01d893f005e 0x212400980ff0016 0x2e40c1808e805f) (w 0xbc429403b818e 0x2114426884b002e 0x41c1788ea6802f 0x15d43b48ae8805f))) (q (q (w 0xc6462685a7073a 0x26b42ef802e807f 0xe642648bb3183e 0x941b0896d073a) (w 0x9401f402f875e 0xd844b681571d86 0xedc05480bc804b 0x110426b82310ef6)) (q (w 0x2e4c281853914e2 0x1c2c5a98acb186a 0x25b442a86ed1b42 0x4c427802506c2) (w 0x35c41da8b3e807f 0x7c44288169178e 0x2e4c0cd86631002 0x41c37a8d811d4e))))))) (q (q (q (q (q (q (w 0xe642648249135a 0x1a040018113073a 0x3cc1b0896d013a 0x4c4278025107a) (w 0x44c1c981228083 0x26c40208847005e 0x20f4079803f0e0e 0x4c00b884f004a)) (q (w 0xdc09340259086 0x67476782c703be 0x40368b930a06 0x1bb42e78da10e16) (w 0xf52000c04d06c2 0x5cc650800f1db2 0x11244b884af00f6 0x3444d8815d1736))) (q (q (w 0x19c41c885101e6 0x3cd4026800110aa 0x4c012801709aa 0x1da41738bfe8003) (w 0x60008842804b 0x28ba017c71b0101 0x834083830115da 0x44c1ce8399135a)) (q (w 0x3444d880710246 0xd8441e80f30d02 0xfe38383f50dbe 0xca418c85750b91) (w 0x3b0c62685a7073a 0x184c017803f02ae 0x25b44278877059a 0x3974009800106c2)))) (q (q (q (w 0x642180130002 0xbe71f8c35086d 0x3a6a000c0011099 0x4429403f8aea) (w 0x66442a4001908a 0x61437180cd0272 0x6245c840418202 0x173c07f885505ae)) (q (w 0x61437180cd0082 0x33f40b68af28083 0x39b41888359020e 0x168a026c0cd04ae) (w 0xd74026404f8016 0x136005893f1cda 0x1c3a02cc013109d 0x2d0202dc6ed0432))) (q (q (w 0x1da4220805b009a 0x15d42d380590c2a 0x24fc07f8117009e 0x136204800b1616) (w 0x18540d880250b4d 0x11bc2ba884f107a 0x2c585893f009a 0x12dc4d040258026)) (q (w 0x213c29788470a1e 0x1b8c26a804f0ad6 0x104009802501fe 0x3c0488b90804b) (w 0x33407f80f305ae 0x10608081850dc6 0x21340008025002d 0x64258853108a))))) (q (q (q (q (w 0x5bc0af83790749 0x33c103825d002f 0x2240b7817f012a 0x96063817d0162) (w 0x2ba026c17d0b8d 0x4fc0a0800f0306 0x163c314844880b7 0x1a0423a801f01ea)) (q (w 0x7e08f813f00b6 0x3c5cb80bb0221 0x19626380c70282 0x7e28c8bb5003d) (w 0x2144323856f0a25 0x9b4029870b06de 0xc8441c805b02c6 0x26546ce8315066a))) (q (q (w 0x1bb400f82cd108e 0x213c012883d1d8a 0x4009817d1092 0x1464081401f909a) (w 0x56c077855f0746 0x96009816f098e 0x7f46c081a505e1 0x1c8422087cd017e)) (q (w 0x3c9409e864712da 0x211c4ca89d70192 0x9442a86ed007a 0x4c1c6884f107a) (w 0x16b402f8d06804b 0x329c2b588511796 0x146403280351266 0x18542638409023e)))) (q (q (q (w 0x2b6422d80a0806b 0x26009800907a6 0x198c38e8ccf0d1d 0x21446778af9014e) (w 0x1bb438586490c8a 0x380a01ec013108e 0x14e4758c1106ce 0x2cec16083131219)) (q (w 0x1e0c6918087033a 0x1dfc029856f17c2 0x9cc01e85db0826 0x211c6ce8f251072) (w 0x2ccc3248647006a 0x1d2442a86ed0e16 0x44278025022e 0x59c42140258026))) (q (q (w 0x44248025006b 0x5a00fc84d003e 0x1a04137809d0316 0x46200bc17d01e6) (w 0x2b2a012cb0b0ade 0x169c691848b0592 0x117441c8155007e 0x94289885107ea)) (q (w 0xe9c137809d0c8a 0xc8461a81650e16 0x213c0be8995066a 0x96009883d0dda) (w 0xf603481bd0099 0x60c38b8045040d 0x1b7c057818102fe 0x1160db85ca807f)))))) (q (q (q (q (q (w 0x1bb40628bd509b9 0x38401f8013109e 0x9443b803d008a 0x4c0be8855002e) (w 0x5e000801f0e92 0x5c42381291d89 0x40be801f109e 0x36402840178026)) (q (w 0x400b8034804b 0x15c3ae4017909a 0x7744d6825b04a6 0x17743d78c3d1c7a) (w 0x135c1db85bf0b6e 0x30d44eb80c90a72 0x213c30a88550dda 0xd43a48013071a))) (q (q (w 0x7c00b8001109a 0x592000c8531096 0x21544238609075e 0xc46d6884f10a2) (w 0x5e436a86e90a42 0x400980c30b7a 0x1c9c42240179096 0x1d0c00b401f90aa)) (q (w 0x2c45e740178002 0x4c06184c70a36 0x211c08a8000806b 0x44c65c8838807b) (w 0x21144218bd306c2 0x634010802b002e 0x4b401a8ee70da2 0x131c06180b101de)))) (q (q (q (w 0xf420480010a36 0x1d0c00f40218026 0x1d3c0008021003f 0x279c28740218002) (w 0x2f34769402b834a 0xac35d84cd015a 0x3cc4998025001e 0x1b5406183151712)) (q (w 0x21441b0863d0a42 0x26540008031002e 0x442a80db108a 0x148436a80c314c6) (w 0x7c00087430002 0x9aa00fc8470002 0x3b545a98bd70c8e 0x199c1d7885516f2))) (q (q (w 0x182c0d28d750cca 0xae0098361109e 0x214401587430001 0x5ac4218849108a) (w 0x8400b80010062 0x59442a402b803e 0x212442783af0c16 0x1d0c009803110a2)) (q (w 0x7c01580170002 0x2134000874f0042 0x331c42a40019096 0x4c46b88a30806) (w 0x11141b08010802f 0x1abc000857309ea 0x2008c00110aa 0x6a40a7401f998e))))) (q (q (q (q (w 0x229c40688eb013e 0x4c2ed80010ae6 0x400b8011003e 0x22fc1b0800c8023) (w 0x1abc00084f5088a 0x44a188550022 0x62c06f810c801b 0x32008c3e504c2)) (q (w 0x214a006c0010886 0x8600080178032 0x394c00d87ff0795 0xd74332845f1792) (w 0x181c2d688eb1822 0x4c42786ed0ae6 0x61401482d48037 0x210c0dd86e1019a))) (q (q (w 0x214c422801b10a2 0x3600680010042 0x6e0c281b31a81 0x2112006cdb50019) (w 0x2fb2006c00d003e 0x210a015c0cd0dae 0x211401ac573009e 0x210a006c00d0002)) (q (w 0x308404c403d998e 0x15cc3768bc91612 0xfc005803c807f 0x8400688450002) (w 0xf60728194801b 0x210a01fcdb50019 0x2f5c31e852702a2 0xfc00680010ae6)))) (q (q (q (w 0x210c0158846808b 0x7c06d884f10a2 0xc40008573008a 0x2114009803f001a) (w 0x7e27a8510801b 0x3400f8cc70069 0x172006c8450002 0x340108001071a)) (q (w 0x6426800d0e9e 0x1eac1eb83ef1d25 0x12c428e816119be 0x2c405b400d8026) (w 0x1ed4636801a803f 0x6e066803b021a 0x324441e813b1095 0x86000874710aa))) (q (q (w 0xae42a87470001 0x267400a80371c39 0x92c0ce81df03b6 0xd84011806d0462) (w 0x5602c86150056 0x211a006c09d0019 0x15ac0068023805e 0x42cd836117ae)) (q (w 0x16439388491096 0x210a006c0210056 0xac393800d0082 0x1474011400d9096) (w 0x42cd8361002a 0x84424884b0056 0x3a4a00ac059001a 0x4c435186a5005a))))))))) (q (q (q (q (q (q (w 0x3c045807d015a 0x81c06e81c9004a 0xb5c084823f0092 0x3cc0a48b67029a) (w 0xa407f858902c2 0x5442180cd0dc6 0xac425800d0e4e 0x1f0c00080e30002)) (q (w 0x1f0c000400d8002 0x3c5c250868e802b 0x1adc11183e5126a 0x40c09888510d5a) (w 0x26544238315059e 0x15540588161003e 0x21240c2884309ea 0x643838001067a))) (q (q (w 0x20c439380130cc6 0x61442183611596 0x3400c86ed01a6 0x4d40c08a948043) (w 0xc541f2801100b6 0x3a7c167899510a2 0x7c00d88471086 0xcf442486ed0162)) (q (w 0x29ec39380190002 0x16401080190dda 0x214c00087c3001a 0x6600c800c8037) (w 0x18545eb85790135 0x3a010c00d00b2 0x265406083150326 0x1ed4423808d10a2)))) (q (q (q (w 0x40b0801f0aaa 0x33406386ed14f6 0x3402c80290016 0x84421401f8e4e) (w 0x6400f87270162 0x212402c801b0c2a 0x540068001067a 0xf4047400d90a6)) (q (w 0x1d3400040158026 0x79c4254001801a 0x66429800d8002 0x2574087401b802e) (w 0x860008856803f 0x2fbc2d18c831cbd 0x16b45dd8c2516be 0x20e408980238c0e))) (q (q (w 0x842cd83430006 0x1c037801b1d6e 0x400c80590c0e 0x8e0ac80228007) (w 0x381a001c003108d 0x18424681d10762 0x181c2d68c270046 0x6c0018eb70002)) (q (w 0xe00080590032 0x3ada011c0011d69 0x400d80030346 0x152001c8531086) (w 0x215400684f501e2 0x3dc522401b8002 0x6e40868141001e 0x215c36e82d50366))))) (q (q (q (q (w 0x61401d80c70052 0x1a012c001019a 0x9403780050ac2 0x16cc1c6801b001a) (w 0x400980030bb6 0x18c425400390a6 0x2a744ae8124800f 0x374052401b9da2)) (q (w 0x132c00d81e3036e 0x961fc80b10176 0xcc2ea8223026d 0x60c1e28bcd02ee) (w 0xfe40128681001e 0xd0c00980b1018e 0x20f4428800501e2 0xc42840258006))) (q (q (w 0x12c0f2801a8057 0x441fc86810996 0x94002802b018e 0x173c4424011907a) (w 0x3c442a80110037 0x46010800d000a 0x5d4099807912b9 0xe4123839302ba)) (q (w 0x18c2cd852d020a 0x2c4423800310a2 0x20f44428013000a 0x215400d80110042) (w 0x84002800d01e2 0x164c00f400390a6 0xc39c8020800b 0x13ac004800e8007)))) (q (q (q (w 0x2600981050286 0x8439f80031089 0x3e3c880208007 0x1603180051165) (w 0x2c8431580bb0029 0x484259815d0086 0x212c30a801d1072 0x214c42282f9108e)) (q (w 0x140588059018e 0x3c0e580031092 0x8439f884d0042 0x1601087391086) (w 0xdb4056822f0e55 0x39b418882ff062a 0x3e000800304ae 0x20e4259862b0085))) (q (q (w 0x20f405887b5001e 0x21140c78c210b9e 0x213c00b81530c2a 0x213400c8853108e) (w 0x33415c8849018e 0x4c0018021000a 0x244c74186e88023 0x1b7400886e502d6)) (q (w 0x8442480c7000a 0x9c1d640058046 0xe1c4ae812b02ea 0x4c05880c710f2) (w 0x10c673822a8023 0x561a1815d0242 0xeb45e7804710c1 0x213200bc013018e)))))) (q (q (q (w 0x5c400b40198072 0x2436c866d12ba 0x5417c852d10a2 0x2c400c815d0242) (w 0x18c372838d0812 0x173c042883d0006 0x213400380f110aa 0x400180050042)) (q (w 0x601083951086 0x5c425180fb00e5 0x20e40ae80150022 0x14b40148c21001e) (w 0x31c39980b110aa 0x18c00580cd0572 0x1b944268409102a 0x17da001c0130006))) (q (q (w 0x2134001800d0346 0x840028001072a 0x420780208003 0x626a80231092) (w 0x1ce400080770041 0x42 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h46 h58 h59 h64 h76 h79 h120 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),Z1811,Z2645⟩,⟨⟨(R Z298 u69 69),Z4038,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1256 u17 17),(R u101 Z1995 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨Z558,(R u21 Z1452 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z921,(R u79 Z1595 79),Z2409,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),Z1846,Z2676⟩,⟨⟨Z403,Z4070,Z403,Z403⟩,Z1317,(R u120 Z2045 120),(R u121 Z2931 121)⟩,⟨Z704,Z1510,Z2257,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z943,(R u128 Z1650 128),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3923 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2080 57),(R u121 Z2975 121)⟩,⟨(R u79 Z763 79),Z1532,(R u101 Z2317 101),(R u128 Z3300 128)⟩,⟨Z980,Z1750,(R (R Z2562 u58 58) u178 178),Z3561⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3950,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u120 Z1215 120),Z1957,(R Z2804 u117 117)⟩,⟨⟨Z503,Z4165,Z503,Z503⟩,Z1422,Z2154,(R u121 Z3040 121)⟩,⟨(R u79 Z807 79),Z1560,Z2375,Z3323⟩,⟨(R (R Z1015 u28 28) u148 148),Z1774,Z2606,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z1818,Z2650⟩,⟨⟨(R u79 Z343 79),Z4050,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1274 121),Z2009,(R u128 (R u120 Z2896 120) 128)⟩,⟨(R u79 Z647 79),(R u85 Z1484 85),Z2213,Z3167⟩,⟨Z925,(R u79 Z1599 79),(R u79 Z2415 79),Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),Z1858,(R u120 Z2680 120)⟩,⟨⟨(R u1 Z408 1),Z4077,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1328,(R u120 Z2049 120),(R u121 Z2935 121)⟩,⟨Z719,Z1514,(R Z2271 u76 76),(R u128 Z3239 128)⟩,⟨Z954,Z1723,Z2483,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3929 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2771⟩,⟨⟨Z466,Z4126,Z466,Z466⟩,Z1369,(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨(R u79 Z773 79),Z1538,Z2359,(R u128 (R u120 Z3305 120) 128)⟩,⟨(R Z985 u81 81),Z1755,Z2574,Z3602⟩⟩,⟨⟨⟨Z177,Z3958,Z177,Z177⟩,(R u120 Z1221 120),(R u37 Z1961 37),(R (R Z2829 u53 53) u56 56)⟩,⟨(R Z507 u76 76),Z1429,Z2164,Z3102⟩,⟨Z883,(R Z1574 u15 15),Z2381,Z3328⟩,⟨Z1020,(R Z1787 u33 33),(R (R Z2615 u59 59) u179 179),Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3765,Z35,Z35⟩,(R u21 Z1081 21),Z1830,Z2657⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,Z1288,Z2022,(R u57 Z2923 57)⟩,⟨(R u79 Z657 79),(R u85 Z1493 85),Z2220,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z929,Z1609,(R u79 Z2424 79),Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),Z1866,(R u120 Z2684 120)⟩,⟨⟨(R u1 Z421 1),Z4107,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1337,(R u120 Z2054 120),(R u121 Z2939 121)⟩,⟨Z723,Z1518,Z2276,(R u128 Z3291 128)⟩,⟨(R Z962 u17 17),Z1727,(R u121 Z2516 121),Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3933 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1193,(R u37 Z1911 37),(R u120 Z2791 120)⟩,⟨⟨Z478,Z4134,Z478,Z478⟩,Z1377,(R u121 Z2109 121),(R u121 Z3026 121)⟩,⟨Z777,Z1544,Z2366,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z992,(R Z1760 u97 97),Z2589,Z3608⟩⟩,⟨⟨⟨Z186,Z4018,Z186,Z186⟩,(R u120 Z1227 120),(R u37 Z1972 37),(R u120 Z2839 120)⟩,⟨(R (R Z533 u12 12) u15 15),Z1438,Z2168,(R u57 Z3112 57)⟩,⟨Z898,(R u79 Z1582 79),Z2387,Z3357⟩,⟨Z1038,Z1797,(R (R Z2620 u59 59) u179 179),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R (R Z1842 u44 44) u164 164),Z2667⟩,⟨⟨Z385,Z4064,Z385,Z385⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2035 u56 56),(R u57 Z2927 57)⟩,⟨Z674,Z1503,Z2251,Z3209⟩,⟨(R Z934 u81 81),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2428 79),Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3895 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1157 85),Z1870,Z2688⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1341,(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨(R u79 Z756 79),Z1524,(R u101 Z2304 101),(R u128 (R u120 Z3295 120) 128)⟩,⟨Z970,(R Z1734 u33 33),Z2551,Z3547⟩⟩,⟨⟨⟨Z148,Z3943,Z148,Z148⟩,(R Z1205 u56 56),(R u101 Z1937 101),(R u120 Z2795 120)⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,Z1391,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z797,Z1553,Z2371,Z3319⟩,⟨(R (R Z1010 u28 28) u148 148),Z1765,Z2593,Z3612⟩⟩,⟨⟨⟨Z287,Z4026,Z287,Z287⟩,(R u57 Z1242 57),(R u101 Z1985 101),Z2850⟩,⟨Z554,(R Z1445 u76 76),Z2185,(R u121 Z3132 121)⟩,⟨(R Z904 u17 17),(R u79 Z1587 79),Z2399,Z3418⟩,⟨(R u21 Z1044 21),Z1801,Z2641,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),(R Z1813 u97 97),Z2646⟩,⟨⟨(R u79 Z331 79),Z4041,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1265 121),(R u101 Z1996 101),(R u128 (R u120 Z2890 120) 128)⟩,⟨Z618,(R u21 Z1462 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨Z922,(R u79 Z1596 79),(R u79 Z2412 79),Z3428⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),Z1848,Z2677⟩,⟨⟨Z404,Z4071,Z404,Z404⟩,Z1319,Z2046,(R u121 Z2932 121)⟩,⟨Z705,Z1511,Z2260,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z944,(R u128 Z1651 128),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3924 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R u101 Z1889 101),Z2697⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2083 57),(R u121 Z2976 121)⟩,⟨(R u79 Z766 79),Z1533,(R u101 Z2320 101),(R u128 (R u120 Z3301 120) 128)⟩,⟨Z981,Z1752,(R (R Z2563 u58 58) u178 178),Z3598⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3951,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u120 Z1218 120),Z1958,Z2806⟩,⟨⟨Z504,Z4166,Z504,Z504⟩,Z1424,Z2156,(R u121 Z3041 121)⟩,⟨(R u79 Z811 79),Z1562,Z2376,Z3325⟩,⟨Z1017,Z1775,Z2607,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3755,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z1819,Z2651⟩,⟨⟨(R u79 Z344 79),Z4053,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1277 121),Z2011,(R u128 (R u120 Z2899 120) 128)⟩,⟨(R u79 Z648 79),(R u85 Z1487 85),Z2217,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z926,Z1601,(R u79 Z2417 79),Z3447⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),Z1859,Z2681⟩,⟨⟨(R u1 Z414 1),Z4078,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1331,Z2050,(R u121 Z2936 121)⟩,⟨Z720,Z1515,(R Z2272 u76 76),(R u128 Z3240 128)⟩,⟨Z956,Z1724,Z2488,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3930 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1187,Z1905,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z469,Z4131,Z469,Z469⟩,Z1372,(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨(R u79 Z774 79),Z1540,Z2361,(R u128 Z3306 128)⟩,⟨(R Z988 u81 81),Z1756,Z2583,Z3603⟩⟩,⟨⟨⟨Z179,Z3959,Z179,Z179⟩,(R u120 Z1224 120),(R u37 Z1969 37),(R (R Z2830 u53 53) u56 56)⟩,⟨Z512,Z1431,Z2165,Z3105⟩,⟨Z894,(R Z1577 u15 15),Z2382,Z3351⟩,⟨Z1023,(R Z1788 u33 33),(R (R Z2616 u59 59) u179 179),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),Z1831,Z2661⟩,⟨⟨(R Z374 u136 136),Z4057,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1294,Z2026,(R u57 Z2924 57)⟩,⟨(R u79 Z660 79),Z1496,Z2221,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z930 u81 81),Z1614,Z2425,Z3473⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,(R u21 Z1143 21),Z1867,(R u120 Z2685 120)⟩,⟨⟨(R u65 Z434 65),Z4111,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1338,(R u120 Z2056 120),(R u121 Z2940 121)⟩,⟨(R u79 Z751 79),Z1519,(R u37 Z2287 37),(R u128 (R u120 Z3292 120) 128)⟩,⟨Z967,Z1728,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3525⟩⟩,⟨⟨⟨Z139,(R (R Z3937 u12 12) u76 76),Z139,Z139⟩,Z1194,(R u101 Z1932 101),(R u120 Z2792 120)⟩,⟨⟨Z479,Z4140,Z479,Z479⟩,Z1388,(R Z2112 u97 97),(R u121 Z3027 121)⟩,⟨Z791,Z1545,Z2367,(R u128 Z3313 128)⟩,⟨Z993,(R Z1761 u97 97),Z2590,Z3609⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4022,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u120 Z1228 120),(R u37 Z1973 37),(R u120 Z2840 120)⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1441 u76 76),Z2169,(R u57 Z3117 57)⟩,⟨Z899,Z1584,Z2388,Z3412⟩,⟨Z1039,Z1798,Z2630,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),(R (R Z1843 u44 44) u164 164),(R Z2670 u56 56)⟩,⟨⟨Z400,Z4067,Z400,Z400⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2042,(R u57 Z2928 57)⟩,⟨Z677,Z1504,Z2252,Z3211⟩,⟨Z936,(R (R Z1630 u64 64) u160 160),Z2435,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3908,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),(R u37 Z1873 37),Z2689⟩,⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1352,(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨(R u79 Z757 79),Z1525,(R u101 Z2310 101),(R u128 Z3297 128)⟩,⟨Z971,(R Z1735 u33 33),Z2553,Z3557⟩⟩,⟨⟨⟨Z151,Z3945,Z151,Z151⟩,(R Z1206 u56 56),(R u101 Z1938 101),Z2796⟩,⟨⟨Z492,Z4147,Z492,Z492⟩,Z1392,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R (R Z798 u12 12) u15 15),Z1554,Z2372,Z3320⟩,⟨(R (R Z1011 u28 28) u148 148),Z1770,Z2594,Z3613⟩⟩,⟨⟨⟨Z288,Z4027,Z288,Z288⟩,(R u57 Z1245 57),(R u101 Z1986 101),Z2851⟩,⟨(R u79 Z555 79),(R Z1446 u76 76),Z2188,(R u121 Z3137 121)⟩,⟨(R Z906 u17 17),(R u79 Z1589 79),(R Z2404 u15 15),Z3420⟩,⟨(R u21 Z1046 21),Z1808,Z2642,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R Z1814 u97 97),Z2647⟩,⟨⟨(R u79 Z334 79),Z4042,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1268 121),(R u101 Z1997 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨(R (R Z639 u5 5) u15 15),(R u85 Z1475 85),Z2198,(R Z3155 u117 117)⟩,⟨Z923,Z1597,Z2413,Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,Z1853,(R u120 Z2678 120)⟩,⟨⟨Z405,Z4072,Z405,Z405⟩,Z1325,(R u120 Z2047 120),(R u121 Z2933 121)⟩,⟨Z714,Z1512,Z2261,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z945,Z1653,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3925 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),(R u101 Z1891 101),Z2753⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2086 u33 33),(R u121 Z2977 121)⟩,⟨(R u79 Z771 79),Z1536,Z2325,(R u128 Z3303 128)⟩,⟨Z982,Z1753,(R (R Z2565 u58 58) u178 178),Z3599⟩⟩,⟨⟨⟨Z173,Z3953,Z173,Z173⟩,Z1219,(R u37 Z1959 37),Z2823⟩,⟨⟨Z505,Z4167,Z505,Z505⟩,Z1425,Z2158,Z3052⟩,⟨(R u79 Z812 79),Z1566,Z2378,Z3326⟩,⟨Z1018,Z1782,Z2610,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),Z1821,Z2655⟩,⟨⟨(R u79 Z346 79),Z4054,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1280 121),Z2016,(R u128 (R u120 Z2900 120) 128)⟩,⟨Z651,(R u85 Z1488 85),Z2218,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z927,Z1606,Z2420,Z3469⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),Z1862,Z2682⟩,⟨⟨(R u1 Z415 1),Z4104,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1335,Z2052,(R u121 Z2937 121)⟩,⟨Z721,Z1516,(R Z2274 u76 76),(R u128 Z3242 128)⟩,⟨(R Z957 u17 17),Z1725,(R u57 Z2490 57),Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3931 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1188,(R u37 Z1906 37),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z476,Z4132,Z476,Z476⟩,Z1373,(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨(R u79 Z775 79),Z1542,Z2362,(R u128 (R u120 Z3307 120) 128)⟩,⟨Z989,Z1757,Z2586,Z3604⟩⟩,⟨⟨⟨Z180,Z3960,Z180,Z180⟩,Z1225,(R u37 Z1970 37),(R u120 Z2837 120)⟩,⟨Z528,Z1433,Z2166,(R u57 Z3106 57)⟩,⟨Z896,(R Z1579 u15 15),Z2383,Z3352⟩,⟨Z1029,(R Z1791 u33 33),(R (R Z2618 u59 59) u179 179),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3769,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),(R (R Z1839 u44 44) u164 164),Z2662⟩,⟨⟨(R Z377 u136 136),Z4058,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1296,Z2029,(R u57 Z2925 57)⟩,⟨(R Z669 u69 69),Z1500,Z2222,(R u128 Z3187 128)⟩,⟨(R Z932 u81 81),Z1620,(R u79 Z2426 79),Z3488⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,(R u21 Z1144 21),Z1868,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1339,(R u120 Z2057 120),(R u121 Z2941 121)⟩,⟨(R u79 Z753 79),Z1520,(R u37 Z2290 37),(R u128 Z3293 128)⟩,⟨Z968,Z1729,Z2541,Z3545⟩⟩,⟨⟨⟨Z141,(R (R Z3938 u12 12) u76 76),Z141,Z141⟩,Z1196,(R u101 Z1933 101),(R u120 Z2793 120)⟩,⟨⟨(R Z480 u12 12),Z4141,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1389,Z2117,(R u121 Z3028 121)⟩,⟨Z792,Z1546,Z2368,Z3317⟩,⟨Z996,(R Z1762 u97 97),Z2591,Z3610⟩⟩,⟨⟨⟨Z284,Z4024,Z284,Z284⟩,Z1235,(R u37 Z1974 37),(R u120 Z2841 120)⟩,⟨(R u79 Z550 79),(R Z1443 u76 76),Z2170,(R u57 Z3118 57)⟩,⟨Z901,(R u79 Z1585 79),Z2390,Z3415⟩,⟨Z1040,Z1799,Z2636,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R (R Z1844 u44 44) u164 164),(R u120 Z2674 120)⟩,⟨⟨Z401,Z4068,Z401,Z401⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2043 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z683,Z1506,Z2254,Z3231⟩,⟨Z941,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2444,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3918 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),(R u37 Z1875 37),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1353,(R u57 Z2074 57),(R u121 Z2945 121)⟩,⟨(R u79 Z761 79),Z1527,(R u101 Z2311 101),(R u128 (R u120 Z3298 120) 128)⟩,⟨Z972,(R Z1737 u33 33),Z2557,Z3559⟩⟩,⟨⟨⟨Z157,Z3946,Z157,Z157⟩,Z1213,(R u101 Z1939 101),Z2797⟩,⟨⟨Z495,Z4152,Z495,Z495⟩,Z1393,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨(R u79 Z805 79),Z1557,Z2373,Z3321⟩,⟨(R (R Z1013 u28 28) u148 148),Z1771,Z2600,Z3632⟩⟩,⟨⟨⟨Z290,Z4033,Z290,Z290⟩,(R u57 Z1248 57),(R u101 Z1987 101),Z2852⟩,⟨(R u79 Z556 79),Z1447,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R Z908 u17 17),(R u79 Z1591 79),(R Z2406 u15 15),Z3424⟩,⟨(R u21 Z1050 21),Z1809,Z2643,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3752,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1817 u97 97),Z2649⟩,⟨⟨(R u79 Z335 79),Z4043,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1271 121),(R u101 Z2000 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨(R u79 Z645 79),(R u85 Z1482 85),Z2205,Z3158⟩,⟨Z924,(R u79 Z1598 79),Z2414,Z3443⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1129,Z1857,(R u120 Z2679 120)⟩,⟨⟨Z406,Z4076,Z406,Z406⟩,Z1326,Z2048,(R u121 Z2934 121)⟩,⟨Z718,Z1513,Z2263,(R (R Z3237 u59 59) u191 191)⟩,⟨Z946,Z1712,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3928 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,(R u101 Z1895 101),Z2770⟩,⟨⟨Z465,Z4125,Z465,Z465⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2093 121),(R u121 Z2978 121)⟩,⟨(R u79 Z772 79),Z1537,Z2356,(R u128 (R u120 Z3304 120) 128)⟩,⟨(R Z983 u81 81),Z1754,(R (R Z2567 u58 58) u178 178),Z3601⟩⟩,⟨⟨⟨Z174,Z3954,Z174,Z174⟩,Z1220,(R u37 Z1960 37),Z2824⟩,⟨(R Z506 u76 76),Z1427,Z2161,(R u128 Z3091 128)⟩,⟨(R Z829 u76 76),Z1571,Z2379,Z3327⟩,⟨Z1019,Z1785,Z2613,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3757,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1080 21),Z1822,Z2656⟩,⟨⟨(R Z349 u69 69),Z4055,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1282 u81 81),Z2020,(R u120 Z2908 120)⟩,⟨(R u79 Z656 79),(R u85 Z1490 85),Z2219,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z928,Z1608,(R u79 Z2421 79),Z3470⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),Z1865,Z2683⟩,⟨⟨(R u1 Z420 1),Z4106,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1336,(R u120 Z2053 120),(R u121 Z2938 121)⟩,⟨Z722,Z1517,(R Z2275 u76 76),Z3263⟩,⟨(R Z959 u17 17),Z1726,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3522⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3932 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1190,(R u37 Z1908 37),(R u120 Z2790 120)⟩,⟨⟨Z477,Z4133,Z477,Z477⟩,Z1375,(R u121 Z2106 121),(R u121 Z2982 121)⟩,⟨(R u79 Z776 79),Z1543,Z2365,(R u128 (R u120 Z3308 120) 128)⟩,⟨Z990,Z1758,Z2588,Z3606⟩⟩,⟨⟨⟨Z183,Z4017,Z183,Z183⟩,(R u120 Z1226 120),(R u37 Z1971 37),(R u120 Z2838 120)⟩,⟨Z532,Z1435,Z2167,(R u57 Z3111 57)⟩,⟨Z897,Z1580,Z2385,Z3353⟩,⟨Z1037,Z1796,(R (R Z2619 u59 59) u179 179),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R (R Z1840 u44 44) u164 164),Z2663⟩,⟨⟨(R Z378 u136 136),Z4063,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1305,(R Z2034 u56 56),(R u57 Z2926 57)⟩,⟨Z671,Z1501,Z2250,Z3194⟩,⟨(R Z933 u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2427 79),Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3872,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),Z1869,Z2687⟩,⟨⟨(R u65 Z440 65),Z4113,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1340,Z2064,(R u121 Z2942 121)⟩,⟨(R u79 Z754 79),Z1521,(R (R Z2299 u46 46) u173 173),(R u128 Z3294 128)⟩,⟨Z969,Z1732,Z2547,Z3546⟩⟩,⟨⟨⟨Z147,(R (R Z3939 u12 12) u76 76),Z147,Z147⟩,Z1199,(R u101 Z1936 101),(R u120 Z2794 120)⟩,⟨⟨(R Z481 u12 12),Z4145,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1390,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z3029 121)⟩,⟨Z793,Z1550,Z2370,Z3318⟩,⟨Z1005,(R Z1763 u97 97),Z2592,Z3611⟩⟩,⟨⟨⟨Z285,Z4025,Z285,Z285⟩,(R u57 Z1239 57),(R Z1983 u167 167),Z2849⟩,⟨(R u79 Z551 79),(R Z1444 u76 76),Z2183,(R Z3129 u53 53)⟩,⟨Z903,Z1586,Z2394,Z3417⟩,⟨Z1041,Z1800,Z2639,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),Z1845,Z2675⟩,⟨⟨Z402,Z4069,Z402,Z402⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2044,(R u121 Z2930 121)⟩,⟨Z688,Z1507,Z2255,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z942,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3496⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3922 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),(R u37 Z1879 37),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z447 65),Z4117,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1358,(R u57 Z2076 57),(R u121 Z2974 121)⟩,⟨(R u79 Z762 79),Z1529,(R u101 Z2316 101),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z979,Z1749,Z2560,Z3560⟩⟩,⟨⟨⟨Z160,Z3949,Z160,Z160⟩,Z1214,(R u101 Z1941 101),Z2799⟩,⟨⟨Z502,Z4153,Z502,Z502⟩,Z1421,Z2144,(R u121 Z3039 121)⟩,⟨(R u79 Z806 79),Z1558,Z2374,Z3322⟩,⟨(R (R Z1014 u28 28) u148 148),Z1773,Z2604,Z3633⟩⟩,⟨⟨⟨Z293,Z4034,Z293,Z293⟩,(R u57 Z1251 57),(R u101 Z1988 101),(R Z2858 u117 117)⟩,⟨(R u79 Z557 79),(R u21 Z1449 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z920,Z1592,(R Z2408 u15 15),Z3425⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1810,Z2644,Z3694⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
