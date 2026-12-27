import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2680955 : Store4 := (node (node (node (node (node (lf 57349) (lf 29140078370853) (lf 15906611405) (lf 2056371)) (node (lf 96216999387271) (lf 3288719399) (lf 51682885648454) (lf 3326245)) (node (lf 7822230220957683957892) (lf 12148170917) (lf 53332690034775) (lf 138548129792016)) (node (lf 981886983952629915) (lf 106115691405495) (lf 1108016365720617126) (lf 1572928))) (node (node (lf 10000343173) (lf 1368103) (lf 14966972615) (lf 16980598971)) (node (lf 3422740499) (lf 16040583343) (lf 119311374647448) (lf 3293509)) (node (lf 84023517438318590189256710) (lf 9076653868811560468630) (lf 123710025195679) (lf 100066027552796)) (node (lf 105014166282395) (lf 12953575601) (lf 139104396091621) (lf 123159530176596))) (node (node (lf 10134560903) (lf 127005875298439) (lf 132506252353741) (lf 7382745150)) (node (lf 15944596496389) (lf 132503030849705) (lf 53332555816989) (lf 3277149)) (node (lf 118209782210711) (lf 16980074677) (lf 9445746397716005191888) (lf 117658348077086)) (node (lf 53330676293663) (lf 125358017388676) (lf 7449731119) (lf 138553766936676))) (node (node (lf 84122371432583) (lf 483373) (lf 14295916691) (lf 3178761)) (node (lf 99516339626131) (lf 3557187603) (lf 123709890977949) (lf 3309935)) (node (lf 7969714099905612644488) (lf 1564735) (lf 129757741859012) (lf 100067638165556)) (node (lf 106113677910169) (lf 1794253) (lf 1085498367919390896) (lf 106113677910169)))) (node (node (node (lf 1106053) (lf 55528894275589) (lf 6376005711) (lf 1126035161941164210)) (node (lf 113811198828687) (lf 3154436111) (lf 122609976533143) (lf 3162411)) (node (lf 30238247673875) (lf 30239992635415) (lf 6510338135) (lf 105563317338136)) (node (lf 51129505521685) (lf 106115691307167) (lf 843817) (lf 125357211287616))) (node (node (lf 13221601413) (lf 56628540203047) (lf 16040714383) (lf 68727664902236)) (node (lf 12013707411) (lf 35737416622121) (lf 6376087635) (lf 3162443)) (node (lf 118207768879251) (lf 1564859) (lf 122610245099679) (lf 117658213859356)) (node (lf 7010483411371519295630) (lf 17248559281) (lf 139104396091565) (lf 138552693194836))) (node (node (lf 13355835527) (lf 26940786663461) (lf 1080987069898670284) (lf 141303419248833)) (node (lf 46730922074117) (lf 106114751766697) (lf 68725987057749) (lf 3318163)) (node (lf 1253401) (lf 16980123829) (lf 9445746397715736690848) (lf 131951999451166)) (node (lf 35736342732817) (lf 56630687883271) (lf 132507191861423) (lf 35736342732817))) (node (node (lf 92918464454789) (lf 12483674284) (lf 1744981) (lf 3326229)) (node (lf 99516339658901) (lf 12550840499) (lf 123709890928845) (lf 3219847)) (node (lf 972865490711117960) (lf 35738356211759) (lf 129757741613220) (lf 123157382692916)) (node (lf 123708011454623) (lf 6241787981) (lf 1007699) (lf 123708011454623)))) (node (node (node (lf 1089541) (lf 99517145063557) (lf 5302181903) (lf 135805122822326)) (node (lf 114909770817673) (lf 4058562945784431820814) (lf 9076770979996205891734) (lf 3309867)) (node (lf 47830836387863) (lf 34088551759894) (lf 6510338079) (lf 123155503644696)) (node (lf 10537361557) (lf 864796144299262110) (lf 1621357445350457384) (lf 1736788))) (node (node (lf 1105927) (lf 96218610196615) (lf 53331750412305) (lf 16980599021)) (node (lf 12013756563) (lf 35737416605713) (lf 14832853147) (lf 3293515)) (node (lf 100615582834823) (lf 12819325083) (lf 1843297) (lf 131951865233436)) (node (lf 1318945) (lf 46734412128261) (lf 1135039063399170220) (lf 131955757547606))) (node (node (lf 7305658333200028598407) (lf 92919941079177) (lf 5839167571) (lf 3187075)) (node (lf 46732801187861) (lf 132503030833297) (lf 68725987057693) (lf 3342691)) (node (lf 13745371906056) (lf 12148121757) (lf 15436906723) (lf 105564391079976)) (node (lf 53328528744465) (lf 127007486173319) (lf 7584211053) (lf 53328528744465))) (node (node (lf 756683911430455428) (lf 7315234853) (lf 46734747664404) (lf 3326231)) (node (lf 117110136316053) (lf 12550824083) (lf 123709890863261) (lf 92368640737296)) (node (lf 87421711769747) (lf 4362592303) (lf 6912794663) (lf 1490998)) (node (lf 106113677893777) (lf 7315628109) (lf 679987) (lf 106113677893777)))) (node (node (node (lf 2483200005) (lf 125906229436549) (lf 14027448519) (lf 8389615675)) (node (lf 7674638256168252850312) (lf 12819226791) (lf 119311441764505) (lf 3326271)) (node (lf 47832446984211) (lf 1107989974220161190) (lf 6376054815) (lf 138548666662936)) (node (lf 8117288054694580748428) (lf 4362584112) (lf 68727060930605) (lf 1884262))) (node (node (lf 2617434119) (lf 127004935774343) (lf 12396716465226540220432) (lf 7449862207)) (node (lf 29138736029715) (lf 62126769446929) (lf 9224371956933029675162) (lf 3162451)) (node (lf 118208171532435) (lf 12953542837) (lf 53332622934048) (lf 100066161770526)) (node (lf 18144022437905) (lf 117111747289221) (lf 7584211023) (lf 131956428636256))) (node (node (lf 13745036271621) (lf 792726454291169416) (lf 5839151123) (lf 3260675)) (node (lf 83418980840616371454885892) (lf 132504104607889) (lf 105180088500219139439820828) (lf 3342701)) (node (lf 88520954929289) (lf 864793395117523100) (lf 7315693637) (lf 123156577386536)) (node (lf 88521357631633) (lf 126457663250566) (lf 132507191877809) (lf 88521357631633))) (node (node (lf 112710479093893) (lf 15906218149) (lf 972894631594852500) (lf 3178789)) (node (lf 117110136283269) (lf 3557179428) (lf 139103053717661) (lf 116557896908816)) (node (lf 120407194820755) (lf 4228309039) (lf 1108016365720846534) (lf 125356540198966)) (node (lf 123708011454617) (lf 14027432077) (lf 2023635) (lf 123708011454617))))) (node (node (node (node (lf 155653) (lf 29139809902597) (lf 15906480269) (lf 1859795)) (node (lf 96217938927759) (lf 4228259887) (lf 51682885648406) (lf 3211559)) (node (lf 7822230220957885309060) (lf 12148056213) (lf 6510338139) (lf 85772107743256)) (node (lf 981886983818403986) (lf 106115691405471) (lf 9076870067985174806694) (lf 116561118134336))) (node (node (lf 11074084997) (lf 30239724216359) (lf 16040714439) (lf 16846119099)) (node (lf 3025491222364862709779) (lf 16040452239) (lf 123159866687640) (lf 3227975)) (node (lf 84023517546408279781031942) (lf 1531963) (lf 123710025162959) (lf 105563585773596)) (node (lf 122606352326807) (lf 12953575585) (lf 132507057823949) (lf 125358553464916))) (node (node (lf 11208302727) (lf 819750800968704134) (lf 123709085556881) (lf 141304224686305)) (node (lf 29139004497941) (lf 106114751783057) (lf 68725718605909) (lf 3293533)) (node (lf 118209782145159) (lf 16980074653) (lf 8302034753247350751392) (lf 123155906297886)) (node (lf 18143888220177) (lf 1630279) (lf 13503521126143398363182) (lf 131956831289446))) (node (node (lf 92918464454791) (lf 163831125229612) (lf 14698602707) (lf 3326217)) (node (lf 117108525670547) (lf 3959873587) (lf 139103053766869) (lf 3342703)) (node (lf 972865490711134356) (lf 35738356244535) (lf 129757741858980) (lf 105565196386356)) (node (lf 123705863954585) (lf 1794255) (lf 9445818464107209818288) (lf 123705863954585)))) (node (node (node (lf 1204357) (lf 10773348923201055662084) (lf 7449747535) (lf 16577781975)) (node (lf 783713206245908614) (lf 7449468967) (lf 9076798002144061571270) (lf 3195179)) (node (lf 47830433718291) (lf 34088551858214) (lf 53332690001951) (lf 1245208)) (node (lf 88521223397525) (lf 105015911309471) (lf 925797) (lf 126456722931776))) (node (node (lf 11074183301) (lf 56628540137479) (lf 8781650092566125265038) (lf 8389607532)) (node (lf 10403111059) (lf 35737416622097) (lf 4501428942933745877018) (lf 3195211)) (node (lf 87421443301511) (lf 1532083) (lf 122609976598687) (lf 123155772080156)) (node (lf 8191075032088930599054) (lf 1153027620231053472) (lf 139104127590605) (lf 123159664394326))) (node (node (lf 11208417415) (lf 22542605918217) (lf 1008921229322190992) (lf 141304157569248)) (node (lf 46732801155093) (lf 132503030833321) (lf 53332555767837) (lf 3162467)) (node (lf 18143619768341) (lf 12953428125) (lf 9445746396616225063072) (lf 138549069316126)) (node (lf 53328528777233) (lf 1468229558850871302) (lf 131407143362735) (lf 53328528777233))) (node (node (lf 92919001325701) (lf 1417261) (lf 51132995510293) (lf 3162391)) (node (lf 117108525703317) (lf 12148170899) (lf 139103322218709) (lf 83572547584016)) (node (lf 10404224882845128286226) (lf 35738356211743) (lf 1892455) (lf 126455917625396)) (node (lf 88521223381137) (lf 7315529805) (lf 1007667) (lf 88521223381137)))) (node (node (node (lf 1409359877) (lf 125906229469349) (lf 7449862223) (lf 2056315)) (node (lf 6493974569610265067656) (lf 11879702695) (lf 9076798002144061472918) (lf 3326251)) (node (lf 30238247673863) (lf 135802505322663) (lf 6376087639) (lf 125354526933016)) (node (lf 10537361549) (lf 860289795624386718) (lf 1941613) (lf 1753174))) (node (node (lf 1543577607) (lf 127005338443943) (lf 62128917192781) (lf 17249050845)) (node (lf 7748434236364146507923) (lf 62126769446957) (lf 16846151899) (lf 3342667)) (node (lf 118207768879239) (lf 16845889723) (lf 53332690051105) (lf 138548935098396)) (node (lf 18144022470681) (lf 55531042021381) (lf 1135037413527748780) (lf 138552827412566))) (node (node (lf 1122313) (lf 97318121808009) (lf 6107603027) (lf 3195139)) (node (lf 46732801122309) (lf 106114751733905) (lf 68725718556749) (lf 3342697)) (node (lf 17593863946248) (lf 16980025517) (lf 1876069) (lf 1376296)) (node (lf 53330676293657) (lf 127008023044231) (lf 62129856946225) (lf 53330676293657))) (node (node (lf 86321394720901) (lf 11879686309) (lf 50583239688212) (lf 3244315)) (node (lf 99516339626117) (lf 837769598330101906) (lf 139103322218653) (lf 100065222246416)) (node (lf 102815008792731) (lf 4362592287) (lf 56631493189671) (lf 116560447045686)) (node (lf 123708011454621) (lf 14027432133) (lf 67076786634802) (lf 123708011454621)))) (node (node (node (lf 4630683653) (lf 810742502202318980) (lf 14966989007) (lf 1007707)) (node (lf 7674638256168252833928) (lf 11745419407) (lf 123709622509721) (lf 3350935)) (node (lf 47832447049751) (lf 1107989974220161174) (lf 6375989279) (lf 86871887822876)) (node (lf 1302559) (lf 4362584096) (lf 68726792429645) (lf 1966192))) (node (node (lf 4764917767) (lf 100617059360903) (lf 132506252353743) (lf 8188182622)) (node (lf 46730922074131) (lf 91882494582086001678942224) (lf 1810525) (lf 3227987)) (node (lf 118209782145171) (lf 12953542813) (lf 53332622835744) (lf 105563719991326)) (node (lf 35736342749209) (lf 125907840311429) (lf 7584210991) (lf 138553498501216))) (node (node (lf 22541666164741) (lf 92919873962120) (lf 12470404365078758055954) (lf 3293443)) (node (lf 86321931657363) (lf 1466419) (lf 105181121517887267174711324) (lf 3211631)) (node (lf 119307280507017) (lf 1135012671697354924) (lf 6778560549) (lf 125355600674856)) (node (lf 106113677910173) (lf 745551) (lf 132507057660081) (lf 106113677910173))) (node (node (lf 918828891648401540) (lf 1417357) (lf 990909030104334484) (lf 3195173)) (node (lf 6641530511650192507012) (lf 3557179412) (lf 139103053652125) (lf 117657408552976)) (node (lf 120409073901723) (lf 4228309023) (lf 1108016365720846502) (lf 126456051843126)) (node (lf 123708011454609) (lf 14832738501) (lf 2023603) (lf 123708011454609))))) (node (node (node (node (lf 155655) (lf 55528894308389) (lf 1695823) (lf 1859763)) (node (lf 113810124972175) (lf 7449485359) (lf 47834259308566) (lf 3227943)) (node (lf 1237015) (lf 99517749035156) (lf 53332690034719) (lf 86871619387416)) (node (lf 981886983952621714) (lf 106115691372719) (lf 843877) (lf 117660629778496))) (node (node (lf 13221568645) (lf 30239321546759) (lf 13893165199) (lf 138555311210682)) (node (lf 10134659219) (lf 8781505959783715618958) (lf 6376104027) (lf 3293511)) (node (lf 87421443301523) (lf 4228341787) (lf 123710025162911) (lf 1277980)) (node (lf 87421577519247) (lf 141300197744817) (lf 132507057823917) (lf 126458065109076))) (node (node (lf 13355786375) (lf 1035927981531652230) (lf 132505178579089) (lf 141304224686273)) (node (lf 46731190542357) (lf 132504104607919) (lf 68725718605853) (lf 3342685)) (node (lf 7895918115861830975622) (lf 12953493677) (lf 9445746397716005191840) (lf 125354929586206)) (node (lf 35736342732825) (lf 56630687948871) (lf 132507192058063) (lf 138553901154406))) (node (node (lf 92919001325703) (lf 1433773) (lf 14430134419) (lf 3178773)) (node (lf 117110136283283) (lf 3691405331) (lf 121510733455517) (lf 3252619)) (node (lf 972861642219094152) (lf 35738356244511) (lf 125909249589412) (lf 1474612)) (node (lf 106113677910161) (lf 14631420108) (lf 1153054011731607728) (lf 106113677910161)))) (node (node (node (lf 1204359) (lf 99517413531813) (lf 6375989319) (lf 16577781943)) (node (lf 927837190414786694) (lf 4228243471) (lf 8191327264458147414166) (lf 3244331)) (node (lf 17044108140551) (lf 34088551858198) (lf 6510338127) (lf 116558433779736)) (node (lf 10805813403) (lf 105015642808479) (lf 827433) (lf 131954281152576))) (node (node (lf 13221666949) (lf 10847144907794660253702) (lf 1712209) (lf 8389607516)) (node (lf 12013723795) (lf 62126769446959) (lf 14967087323) (lf 3244363)) (node (lf 100615985504407) (lf 1532059) (lf 1008928926708973774) (lf 125354795368476)) (node (lf 8191210140627843104918) (lf 1613893) (lf 139104127590573) (lf 125358687682646))) (node (node (lf 13355901063) (lf 26940786647049) (lf 1080978823360118928) (lf 141303352131776)) (node (lf 29139004465157) (lf 106114751766673) (lf 68725987057741) (lf 3228003)) (node (lf 13745439023113) (lf 16980123821) (lf 194620404039779) (lf 98967321215016)) (node (lf 53330676293661) (lf 127008023109831) (lf 131957436039342) (lf 53330676293661))) (node (node (lf 92919001391241) (lf 3288703013) (lf 50583239802948) (lf 3211543)) (node (lf 99516071190661) (lf 12550856883) (lf 123709890928797) (lf 85771570872336)) (node (lf 10404368998033204142098) (lf 4362592311) (lf 7449927751) (lf 131953475846196)) (node (lf 106113677893785) (lf 6241755205) (lf 811091) (lf 106113677893785)))) (node (node (node (lf 2483101701) (lf 125905424130181) (lf 7449731087) (lf 1024123)) (node (lf 7674566190327676371080) (lf 12819243183) (lf 9076798001593970114710) (lf 3178801)) (node (lf 47830433718279) (lf 135801968320663) (lf 52232909938719) (lf 126454038577176)) (node (lf 10805813397) (lf 1581121) (lf 68727060930661) (lf 1835104))) (node (node (lf 2617319431) (lf 100616656707719) (lf 53331750395921) (lf 16980484317)) (node (lf 1220629) (lf 35737416572945) (lf 14967070875) (lf 3178833)) (node (lf 118209782161559) (lf 12550824091) (lf 53332555735073) (lf 92369580261406)) (node (lf 35736342749213) (lf 1459221259950268420) (lf 1957999) (lf 125359358771296))) (node (node (lf 13745036271623) (lf 792726454291169416) (lf 5704933395) (lf 3227907)) (node (lf 83417800140907063963435012) (lf 132504104607913) (lf 68725718556701) (lf 3178861)) (node (lf 17593863929864) (lf 16980025501) (lf 6778806341) (lf 116559507521576)) (node (lf 53330676293649) (lf 126458200178887) (lf 132507192107217) (lf 53330676293649))) (node (node (lf 95118293082253) (lf 1450157) (lf 990910679573217476) (lf 3293467)) (node (lf 117108525670533) (lf 1482805) (lf 139103053717709) (lf 105562780467216)) (node (lf 120407194837147) (lf 4228341815) (lf 61029808136231) (lf 117659958689846)) (node (lf 106113677861009) (lf 14832771277) (lf 2056439) (lf 106113677861009)))) (node (node (node (lf 4630814725) (lf 1026915284316102788) (lf 16040730831) (lf 1007675)) (node (lf 1543675923) (lf 16040452263) (lf 123709622493337) (lf 3178821)) (node (lf 47832446984199) (lf 1107986125593821334) (lf 105784551419033653416149022) (lf 92369446043676)) (node (lf 88521357615255) (lf 35738289045536) (lf 68726792429613) (lf 2064508))) (node (node (lf 4765048839) (lf 127005875364007) (lf 123709085573265) (lf 8188182590)) (node (lf 29139004465171) (lf 106114751783081) (lf 53332555817045) (lf 3277139)) (node (lf 100615985488007) (lf 16980123835) (lf 53332488618016) (lf 1294366)) (node (lf 53328528793625) (lf 125908377182341) (lf 7449927759) (lf 126459138850916))) (node (node (lf 22541666230281) (lf 96768366002312) (lf 14430150867) (lf 3326211)) (node (lf 99516071190675) (lf 3691421747) (lf 123709890978005) (lf 3244399)) (node (lf 119307817394313) (lf 1135012671697289372) (lf 59930162274341) (lf 126455112319016)) (node (lf 123705863954589) (lf 181425459019852) (lf 1153054011731837136) (lf 123705863954589))) (node (node (lf 918828892453707908) (lf 1941677) (lf 990910679573102740) (lf 3227941)) (node (lf 7822122132367603810436) (lf 29140413874196) (lf 9298167940976811278492) (lf 123154966773776)) (node (lf 120409073868947) (lf 4228243487) (lf 1071983720075411622) (lf 131953610063926)) (node (lf 7084274890716363292816) (lf 15906480325) (lf 2056419) (lf 7084274890716363292816))))) (node (node (node (node (lf 141838207991812) (lf 55528894341157) (lf 5436465223) (lf 1728691)) (node (lf 113810124955783) (lf 4228243495) (lf 51682885550102) (lf 3309863)) (node (lf 17044108140563) (lf 1499191) (lf 53332690001999) (lf 100065759117336)) (node (lf 1286173) (lf 106115691372703) (lf 925799) (lf 123158187999296))) (node (node (lf 11074117765) (lf 30239724199943) (lf 16040845519) (lf 2072701)) (node (lf 10403094675) (lf 1450033) (lf 6241869907) (lf 3342663)) (node (lf 100615582834835) (lf 549473243359494170) (lf 123710025097375) (lf 116558702215196)) (node (lf 122606218076311) (lf 12953460897) (lf 139104396091597) (lf 131955623329876))) (node (node (lf 11208351879) (lf 1384489) (lf 132506252353681) (lf 141304224555201)) (node (lf 29138736029701) (lf 132503030849681) (lf 53332555767885) (lf 3211615)) (node (lf 7896026205551422750854) (lf 12953493661) (lf 9445746397716005126304) (lf 126454441230366)) (node (lf 53328528777241) (lf 47834057990151) (lf 132507192058031) (lf 138554572243056))) (node (node (lf 84122371432581) (lf 1532079) (lf 14698569875) (lf 3277077)) (node (lf 86321931657349) (lf 12282405043) (lf 139103053766813) (lf 3187075)) (node (lf 972865490711134344) (lf 4362592315) (lf 1062975421309026468) (lf 117659824472116)) (node (lf 123705863954577) (lf 5436448837) (lf 1153054011597390000) (lf 123705863954577)))) (node (node (node (lf 9798992004) (lf 125905692598437) (lf 7449731143) (lf 16577650871)) (node (lf 927837191354310790) (lf 7449600047) (lf 9076798002144061571222) (lf 3260715)) (node (lf 30238650343447) (lf 30239925518358) (lf 53332689936415) (lf 117657945423896)) (node (lf 86322065875085) (lf 864796144299327662) (lf 925737) (lf 138551351017536))) (node (node (lf 13221798021) (lf 100617059377319) (lf 62128917192783) (lf 8389492828)) (node (lf 14161207443) (lf 35737416605737) (lf 16846135515) (lf 3260747)) (node (lf 118208171548823) (lf 2056379) (lf 1004422578034032798) (lf 126454307012636)) (node (lf 8191210140627843072142) (lf 55531042086981) (lf 1080994217999302828) (lf 126458199326806))) (node (node (lf 13356032135) (lf 216195324652584968) (lf 1728595) (lf 3162371)) (node (lf 46731190509573) (lf 132504104607917) (lf 53332555702301) (lf 3309923)) (node (lf 17593863946260) (lf 16980123805) (lf 15504023779) (lf 100066832859176)) (node (lf 35736342700049) (lf 118211393151111) (lf 1974385) (lf 35736342700049))) (node (node (lf 684626317392527492) (lf 7315267629) (lf 50583239802900) (lf 3277079)) (node (lf 117108257235077) (lf 12282388627) (lf 139103322218701) (lf 86871082516496)) (node (lf 10404369013426501156891) (lf 35738356146207) (lf 7449927719) (lf 105565330604086)) (node (lf 123705863938201) (lf 7315497029) (lf 811059) (lf 123705863938201)))) (node (node (node (lf 4630585349) (lf 125906229502117) (lf 4058707078566841466894) (lf 8389615707)) (node (lf 7674638256168252850316) (lf 16040468655) (lf 123709622509781) (lf 3211583)) (node (lf 47832447000599) (lf 855784546461073558) (lf 6376054863) (lf 131951596797976)) (node (lf 14832378013) (lf 35738289045536) (lf 68727060930637) (lf 1867876))) (node (node (lf 4764803079) (lf 127005875314855) (lf 62128917192721) (lf 1153060609606910172)) (node (lf 15944596496403) (lf 62126769446953) (lf 16846119067) (lf 3293521)) (node (lf 100615985488019) (lf 16845856923) (lf 53332622934096) (lf 98966650126366)) (node (lf 53328528793629) (lf 125908377247941) (lf 7584211047) (lf 126458870415456))) (node (node (lf 22541666164743) (lf 96768366002340) (lf 6107619411) (lf 3252619)) (node (lf 83418980732527781374738436) (lf 132503030800529) (lf 68725718491165) (lf 3309933)) (node (lf 84122774184073) (lf 16979959965) (lf 59930162520101) (lf 117659019165736)) (node (lf 88521357631641) (lf 117661570228358) (lf 141303419363537) (lf 88521357631641))) (node (node (lf 112710479126669) (lf 1417381) (lf 990910679573217428) (lf 3326235)) (node (lf 117110136348821) (lf 29140480991253) (lf 121510330736797) (lf 1179664)) (node (lf 102814874558611) (lf 4228341791) (lf 131407143297191) (lf 123157516910646)) (node (lf 123705863905425) (lf 15906513101) (lf 2023651) (lf 123705863905425)))) (node (node (node (lf 9463472261) (lf 1026919682631049348) (lf 14027448463) (lf 16980599003)) (node (lf 5570207763) (lf 12819226767) (lf 123159866687700) (lf 3227973)) (node (lf 84022336846697872777953286) (lf 1107989974220062870) (lf 123710025195735) (lf 98966515908636)) (node (lf 88521357615247) (lf 4362469408) (lf 13429734148748914294828) (lf 117661971955796))) (node (node (lf 9597689991) (lf 127005338427527) (lf 132505178595473) (lf 8188051518)) (node (lf 46732801122323) (lf 97318524493969) (lf 68725987057755) (lf 3178845)) (node (lf 118208171532423) (lf 12550840477) (lf 123710025179297) (lf 116558836432926)) (node (lf 35736342749201) (lf 116561924366468) (lf 7449927727) (lf 131956697071716))) (node (node (lf 9740061023700435124228) (lf 96768365985928) (lf 14698586323) (lf 3350935)) (node (lf 117108257235091) (lf 3959857203) (lf 139103322218715) (lf 3285391)) (node (lf 720660063086346376) (lf 1135009372759752860) (lf 130307497435301) (lf 131952670539816)) (node (lf 88521357598865) (lf 1695949) (lf 1153054011731837104) (lf 88521357598865))) (node (node (lf 87420906365063) (lf 1433647) (lf 1761367) (lf 3309861)) (node (lf 7822230220957885309074) (lf 3557064724) (lf 1826911) (lf 126453501706256)) (node (lf 837756402579759250) (lf 96111964126363120197550110) (lf 1108012517094375590) (lf 138550679928886)) (node (lf 1351717) (lf 13758931085) (lf 2056403) (lf 1351717))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f260da836b0735 0x1f2e3bd85870ef9 0xc5e18b85fb063d 0x18fa18fc2e70635) (w 0x1f3e1bd87cd8c2a 0x11b23e8c4510905 0x18fa3e9c6290bd2 0xffc03d47d58bd2)) (q (w 0x1f5e285848680f7 0xb743ecc0cb05f5 0x1f76065814e8fb7 0xc2a3efc5110f9d) (w 0x82c13183790446 0x194432b86790d1a 0x1f86003864f0caa 0x15ea3f1c2a30119))) (q (q (w 0x53a3f2c5fb0c0a 0xb41e047e7822e 0x18dc23a84770b42 0x5fa3f4c45f0c3e) (w 0x612053c18b014e 0xc320c2c199065a 0x14841f2418b8bd6 0x120a3f6c5270fd7)) (q (w 0x38c00747ef8be2 0x18dc2ff84768fe3 0x1fd616e830c8fe7 0xbbc1c747f78236) (w 0x114423747f985e2 0x374076800e8ff7 0x1ffe30a862c8ffb 0x2006092812b001d)))) (q (q (q (w 0x46c401c5190905 0x17e4249480588a2 0x30c17d448d891a 0x1f5e08887d68927) (w 0x59a403c5f50c6d 0xe24134480983c6 0x7840b343838706 0x202e07884768713)) (q (w 0x1d0a355c6e90d55 0x20360b381f903c2 0x203e3ca849d0f21 0x20463ca849b0f25) (w 0x1cea406c80d0f0d 0x59c40681f903c6 0x204e307831a901b 0x18ea40ac6150c75))) (q (q (w 0x206624088178bd2 0x18fa40dc6150c79 0x207e30a881d86da 0x1c6a410c5850f69) (w 0x19b408f482383da 0x209616482688cdb 0xc2a413c2dd05f9 0xe72144c28d0512)) (q (w 0x75c0d5428d86da 0x20ae2f5863a9053 0x1e44416c0f10ec9 0x1a4436486b0905f) (w 0x3a418c26307ba 0x105440c483381ca 0xd8418d44118822 0x98c32f8692882b))))) (q (q (q (q (w 0x20d622e84768d27 0x14241bc235062d 0x13e423b4839846a 0x139427b83e49077) (w 0x19c632f8670907b 0x1c4a139c27304d1 0xc5a41fc7170b16 0x83412f4841845e)) (q (w 0x132438c42c98592 0x7bc0eb87429087 0x211e2288470908b 0x1232424c1ef02c1) (w 0x186c31f484b8a4a 0x213e2f5863e909b 0x1502428c61f0971 0x17c4238485389de))) (q (q (w 0x1a46348826290ab 0x215e19482990725 0x179242cc5870e2d 0xb2c2f3485b85aa) (w 0x1f54241485d8b52 0x2186094800e90bf 0x20043a048638266 0x183c18e486590c6)) (q (w 0x4c4093800e90cf 0x21ae16a825c90d3 0xe6a419c0f91065 0xb7417d486d86da) (w 0x21c6268862c90df 0x164c439c6150c55 0x21de15a86ee90eb 0x3a43cc36d0615)))) (q (q (q (w 0x5a243dc0e701b6 0xff42d8487d81ce 0x108425a852c90ff 0x182225ac1af0352) (w 0x142424046238c46 0x220e2f882fa9103 0x1b6a442c1c10e09 0x221e2e183dd0d56)) (q (w 0xdcc1ce488986e2 0x1952446c1c11117 0xd4c134488f8dca 0x223c35648918682) (w 0xbe2447c3dd000e 0x1b94356489385ba 0x225e1738304912b 0x139e0ba84e70971))) (q (q (w 0x9a244cc2dd0615 0xe3a44dc34306ae 0xe3e0d781ab0662 0x2ca32ec65f0cb9) (w 0xcbc304465f85d6 0xe2c13b8268913b 0x227e173831f060a 0x18a2450c2ed04d1)) (q (w 0xdb444c48a38c2a 0x229e30f8608914b 0x22a626580d108dd 0x18aa455c4510901) (w 0xd2c1c148ad8b32 0x22c60ed83ab115f 0x14ea459c10502a5 0x31438f4437886e)))))) (q (q (q (q (q (w 0x22de2f4846e916b 0x195c346c68d04c5 0x1a45cc0070caa 0x16ca32ac6570caa) (w 0x16ce2ef85e507ee 0x1d020b9c1730359 0xefa32bc5090a22 0x118c31148bb87e6)) (q (w 0x22fe34986e2917b 0x18a2460c5930bc1 0x228418d48c387de 0x8dc3a948c5847a) (w 0x1d92464c771118f 0x8cc13448cb8196 0x233e1b0863c919b 0x1e5a468c0cb104d))) (q (q (w 0xff41df48d38766 0x235e2f582fa91ab 0x9a2356c6ad07b9 0xcfc13448d98672) (w 0x17a431648db86a2 0x132c23948dd88da 0x2386062872491bf 0x1f72471c0cb05f9)) (q (w 0x32c45a48e5821e 0xbce05882f2916b 0x158a473c5eb1039 0xeb423848e98b5a) (w 0x23b6087831091d7 0x23be0e981c70e45 0x193e328864f000d 0x11ba328c37b11d9)))) (q (q (q (w 0x132c29c48ed8996 0x23ce0e3853891e3 0x121a47ac5090c7d 0x5d41f248f7820a) (w 0x23ee088873891f3 0xa3c2e18367117d 0xf5a47ec63b0c7e 0xb7418748ff8832)) (q (w 0x240e28487929203 0xf92482c4bb08ed 0x3a483c4f509c6 0x11840074909804a) (w 0x24361de85649217 0x14e2487c5f10909 0x31c0aa49118a12 0x245602783d69227))) (q (q (w 0x1c9248bc075012d 0xb6c18d491989a2 0x247616880969237 0x2ca48fc3bd08f9) (w 0x248e071892182e2 0x24c04c80770891 0x5dc1c8492583d6 0x4140af417782e2)) (q (w 0x24a606882fa924f 0x1ade36486b70871 0xf5a495c1b70a71 0x22fc2e1492d8842) (w 0x24c622e848e925f 0xcde19b83350c11 0x1b1a244c4891259 0x24a355c3dd0d56))))) (q (q (q (q (w 0xcb41ad46c78536 0x23614d808c925b 0x2362499c5e90901 0x9dc1ae48d9868a) (w 0x6b421288f8926b 0x158a3f6c7ed035e 0x117423c48f987fa 0x14641b9863e926f)) (q (w 0x17941fb85de9273 0x24f614d808e9277 0x24fe1d582c311b1 0x11ba4a0c0c50e41) (w 0x20c04c494389aa 0x251e2db863a928b 0x51600580090289 0x12424a4c5230915))) (q (q (w 0x252e307813b08ca 0x12424a6c13b001d 0x1bda29fc4950a7e 0xd2c134494f80ba) (w 0x13c18e49518676 0x108c2e64953809a 0x16f42df883092ab 0x25662a7857a92af)) (q (w 0xc124adc04302cd 0x257607681690046 0x25424afc5190f9d 0x25424b0c3ab070a) (w 0x25964b08963858a 0x15224b3c5250a91 0x15124b4c43b0a46 0x18aa4b5c51f09c2)))) (q (q (q (w 0xf0c2c1496d8b2a 0xc724b8c5b512df 0x840b14973820a 0xca449a497582ce) (w 0xa4c1d54935860a 0xd1446c838312ef 0x25ee04182a492f3 0x23644bc83830586)) (q (w 0xf0c2bf4979868a 0x25fe11e831892fb 0x15e24c0c4971261 0x16243cc49838b6a) (w 0x9ce14a8272930b 0x11e24c3c0450afd 0x1814182498981e2 0x263614b83aa9317))) (q (q (w 0x1a4c7c45d1311 0x13543ff465d8cba 0x264e28f848c9323 0xb141d582a10bc5) (w 0x265e16288d8932b 0x26662c7858d0f7d 0x23624cdc2410639 0x6ba4cec3ab070a)) (q (w 0xca41c8499f8106 0x268e133835c9343 0xc724d2c2190609 0x269e173831f0532) (w 0x26824d4c60d063d 0xc124d0c31f134e 0xd8418c49ab84ee 0x26be1498316935b))))))) (q (q (q (q (q (q (w 0x227e4d3889f1341 0x3144d0c4511285 0x7a41c183aa9363 0x26d627584769367) (w 0x26de1a6833d04d1 0xd7a4c1c3c31305 0x15e24dcc26504ce 0x26bc1d549bb8a9e)) (q (w 0x9423c49af870a 0x17e40778169137b 0x27061c38316937f 0x1a7a49cc6151271) (w 0x1a7e1da83dd112a 0x267244ac58f0f35 0x17f42b3499d932e 0xbac0a349c38c6e))) (q (q (w 0x14643e649c585ce 0x1f8e21487e2938f 0x24f203dc02900f5 0x11c046493d808e) (w 0xbce19a82f2811b 0x231219ac499131d 0x7743f648c58c1a 0x104628b84108fdb)) (q (w 0x25e24c7c4d11255 0x196c003497983ca 0x194e32980068cb7 0x98a003c659000d) (w 0x1a2c13146598d12 0x98e34782628d13 0xf72345c6a907b9 0x1ac41ee468f8d5e)))) (q (q (q (w 0xf7635983dc8d53 0x116a357c6bb08b5 0x1ae422d46b18d7a 0x1ace366854c88b7) (w 0x153235cc6d10a99 0x1b2c2a646bb8d9e 0x19ae373866a8a9b 0x1a2a32cc6e70cb1)) (q (w 0x1b9c22d468b8dce 0x1536373854c88b7 0x194a33dc6e90cf5 0x1ba434446538dd2) (w 0x19f6372867c8d13 0x1a8a342c6e50d09 0x1b9435746a38dca 0x1ace37286b28d5f))) (q (q (w 0x98a003c6df000d 0x1b7c34742638dbe 0x19d636486748d1f 0x1a92350c6c90d41) (w 0x1b2436146a58d92 0x196e364865a8d7b 0x1a62354c6c90d51 0x1a6c34046998d36)) (q (w 0x19de34d86768d03 0x19a2331c69b0cc5 0x231418b46698d36 0x1b0e1f087e88d37) (w 0x180c31785930acd 0x159e23e84790976 0x22e2364c58d0f2d 0x80c365c2e105be))))) (q (q (q (q (w 0x872366c2ff05f6 0x1b3e18289ab0046 0x1b461b5811b0619 0x8dc36fc60d0afd) (w 0x188416583588dcb 0x1b9e2d086370bce 0xff42d7c27d0b5d 0x1fda374c7f308fa)) (q (w 0xbac18247e986f6 0xdcc1cd47f38426 0x1b4616e86d08fef 0xb9c45cc2110609) (w 0x27262c58796918b 0x272e2c2858b0f85 0x15022d7c5af0c6d 0x8dc2bd49cd8876))) (q (q (w 0x27461c283aa939f 0x24a4e9c9b70586 0x223a4eac295053e 0xbea4ebc45508a6) (w 0x235c31649d990aa 0xb34161826893b7 0x27760848654859b 0xf72426c5031099)) (q (w 0x14e24efc42f0866 0x118c27345058a0a 0x2ca273c61f0a52 0x5c417584650272) (w 0x1c33749e181c2 0xc324f1c1230cdf 0x279e08489e585ca 0xb9c0a083870635)))) (q (q (q (w 0x140c29c49e98c1e 0x2ec083814e93d7 0x27be2f8830c93db 0x27aa003c0070ccd) (w 0x43c0a946678982 0x27c62f5830a93d7 0x14f24f9c225061d 0xddc31f49f58866)) (q (w 0x277608989dc93ef 0x25b24fcc10f0619 0x1864316496d8c2a 0x16562ca88a293f7) (w 0x27f609c813f001d 0x18f24a6c1431299 0x19024ffc283050a 0x27fa500c283050a))) (q (q (w 0xa06141828113e2 0x10e621c868b0d69 0x36235ac38d12f5 0xd1c3994007800e) (w 0x19143be40d98692 0x18fa4bdc77f0ede 0x280e1b389f18c3a 0x18ea502c45d08f5)) (q (w 0x281e286853b0816 0x3a504c3670735 0xd941cd4a0b805e 0x283e11e8320941b) (w 0x18ba508c5110a71 0x183c18f4a1384de 0x117407b847a942b 0x28661b0863e942f)))))) (q (q (q (q (q (w 0x18f250dc36f0739 0x10fc04b4a1d8c3a 0x16d44674a1f810a 0x17141e6842a919f) (w 0x28862958085087e 0x1c0637684f90e01 0x288e35486d70b3d 0x1a42512c3eb1061)) (q (w 0x15ea513c2a9055e 0x123a514c5c7047a 0x20c2515c60f129a 0x239c1864a2d9406) (w 0x28be2da863a91cf 0x11dc23c83fb0781 0x28ce00580e51463 0x1aa251ac5c70b01))) (q (q (w 0x1ab251bc50d0a06 0x112251cc50d0a06 0xa8446c4a3b8832 0x25e60f28979127e) (w 0x14f251ec4c90a71 0x134429c4435886a 0xb3c1628268947f 0x290e264877e9483)) (q (w 0x239a522c1d30f01 0x119400748e786da 0xb1c0418096948f 0x25fe1c6897e9493) (w 0x1d02525c07f0125 0x10742e64a4d821e 0xaae1558a1a949f 0x167c1da86a10dad)))) (q (q (q (w 0x166c1d787d28d43 0x1f4e0298258875f 0x196c4ee822b061d 0x25a115c6910d1a) (w 0xe7a50dc099003e 0x143c29d4a518562 0x2956117831894a7 0x295e27484dd07c9)) (q (w 0x167a244c04d0911 0x4741164a598daa 0x26400f807c94b7 0x734478401f812e) (w 0x297e321863694bb 0x18da530c4eb08f9 0x340384a638b42 0x25d40b181670202))) (q (q (w 0x26dc52089d094cb 0x18344cd4a67867a 0x148c02283d89337 0x15a2534c48f0922) (w 0x10c4c34a6b8b26 0x29b62d18568930f 0x2432537c5a30bcd 0x10c0b24a718046)) (q (w 0x162c3af4a73863a 0x14444c74a758eb6 0x29de11d8316931f 0x299a53cc4d10ffd) (w 0x19c0b44a678c8a 0x29f604181a894f7 0x59a53fc42107b1 0x2a0603081df0256))))) (q (q (q (q (w 0x2a0e0b1804102d1 0xed2542c98b0ac9 0x158a1dac64f0d3a 0x14ea34ec5a5042e) (w 0x158a543c1c10a16 0x153c2b04a898a9e 0x2a3609e800e9517 0x11742484a8f826e)) (q (w 0x2a4e2dc863a9523 0x20d2208c411082d 0x7ec4e94417892e 0x2a5607989a493a7) (w 0x662548c1431521 0x14e20d1c1a3034e 0xe7a0d3c4bf0a02 0x12a42374a139426))) (q (q (w 0x45c2424a97894a 0x2a6e2a786089533 0x11da54ec36d0619 0x14f254fc475005a) (w 0x30c0a74aa1838e 0x2a960e9814e9547 0x2972553c0c511bd 0xa8c0d74a5d8a12)) (q (w 0x202e24e880a9553 0x612555c1cd10d9 0x107c0d7407980f2 0x2abe3058490955b) (w 0x11ea558c1e102c5 0x19f4105455f8abe 0x29ae535862e9567 0x2ad624784210921)))) (q (q (q (w 0x57a4fcc2dd13f1 0x11e255bc1df00da 0x14e255cc47707f6 0xb742f94abb8382) (w 0x27e61bd89f8957b 0x11f255fc1f30a8d 0x1342474ac189d2 0xf3c2464ac38916)) (q (w 0x2b1e09f8494958b 0x1512564c5a10ac5 0x142440f4acb83ba 0x7fc05a8566959b) (w 0xbea2b3c2f905f6 0x19412e4acf816a 0xf3e1e7849495a3 0x117424c80eb1075))) (q (q (w 0x2b561bd830c95a7 0x151256bc1bd0a71 0xe6a56cc64703f2 0x6ec1cd4adb838a) (w 0x179a1b5c36b15bb 0x11940594adf85aa 0x2b8609480dd05d6 0x2b12571c46108ed)) (q (w 0x153c2b24ac58266 0x214628f885095cb 0x18da573c36d0731 0xfdc23a8ae98bfe) (w 0x7e42a44aeb87e6 0x2a7616e8a9c95db 0x9f42d84aef822e 0x2bce2318ac295e3)))))))) (q (q (q (q (q (q (q (w 0x2bd622280770135 0x177a57bc1ff0ad1 0x126441a4af98b92 0x118c247483581e2) (w 0x29ce0988a7295f7 0x11d257ec60f0641 0x8dc18e4aff89d6 0x2c0e07883049603)) (q (w 0x2c16012802d02c9 0xbea498c60f1261 0x13fc2a14b0785b6 0x2c2e0da87f69613) (w 0x2c3610980dd0609 0x225a587c1ef02bd 0x1fbc1874b118426 0x123c1e98a469627))) (q (q (w 0x1732523c60b091a 0xaf44124b15852e 0x171c16085de904b 0xb0412e4b179136) (w 0x183418c4b198466 0x2c7622884849637 0x9dc58fc02f0435 0x1b92590c5630ac2)) (q (w 0x7043774b238a9e 0x74c4424b2583aa 0x2fc069865c910b 0x2ca626488dc964f) (w 0x197e23080e50cbd 0x214626f846310a1 0xc320c1c3310305 0x9a2198c1170fde)))) (q (q (q (w 0x18dc13e8b2b8652 0x2a8e0d98aa2965b 0x86015802104a9 0x6aa365c6cb05f5) (w 0x9c431741838306 0x99c1ad41ab85f2 0xf4242435b84ca 0xf2a597c11d061e)) (q (w 0x142442f4b31880e 0x1b6c2e14b3386da 0x14641b9885e966b 0x2ce6020825c966f) (w 0x295259dc0ed1349 0x3e445c4a55870a 0x2cf61c288409173 0x256259fc111166d))) (q (q (w 0x1a8c36e4959847a 0x111c0fb80989683 0x205e40b84829687 0xc125a2c05d02a9) (w 0x83412b4b478c0e 0x2d2e0fc83aa9693 0x2d3630a85090c75 0x1fea5a7c59f0c55)) (q (w 0x8cc51a47fb8992 0x2d460e18154946b 0x2d4e2bd842307ad 0x2d56098806502bd) (w 0x1b925abc14b090d 0xbb418c4b5396a6 0x2d6e15f894496b3 0x136a5aec41b0a95))))) (q (q (q (q (w 0x74c29c4b5f87d2 0x18344dd4b618a12 0x101c2f4888096c7 0x18344ac4b65940e) (w 0x121c4b8881692b3 0xc5c18c81050c0a 0x5a24b8c5090c1a 0xbc1df4b6780d6)) (q (w 0x2dae22085e696d3 0x111c2a44b6d8b4e 0x125c4da4b6f83ee 0x13b423b4b7188ba) (w 0x25fe306897e96e7 0x2a42575c3f515d5 0x138c3614a918c1e 0xebe26983ae8d87))) (q (q (w 0x274a155c1bf0555 0x2c08149d38c8e 0x17dc2c040ff81fe 0xbac58641038afa) (w 0x16062308a328afb 0x28ce2c4858d0f79 0x2c3625e84c707b9 0x1c2a5bac9850ea5)) (q (w 0x82417e4b77929e 0x15462a8860896f3 0x15125bdc3fb16d1 0x1940074b7d8942) (w 0x2e0608b815096ff 0x120a527c297149d 0x240804b838216 0x130c2364b85801a)))) (q (q (q (w 0x2e1e32e83b507ba 0x2e2608c82e5061d 0x230e26988c308d9 0x2e2e327866501a9) (w 0x5a253dc0ed14f5 0x97a5c6c49d03f2 0x8440358b8f874e 0x2e4e41283aa9723)) (q (w 0x8445c983a904bd 0xe861d0825e8753 0x22e41d082e90751 0xe860358b910422) (w 0x96a1d4c4fd08f5 0xc14175800f0096 0x2e561e0847a9723 0xd2431283e1095e))) (q (q (w 0xce44124b978672 0x1e6a5ccc04b15a2 0x18442a84b9b9392 0x2e6c5cb88d91632) (w 0x12645cc800f024e 0xe840ad8b910602 0x2e64007455181e2 0x15461d0855108c2)) (q (w 0x3c025882504a9 0x56c2a8857d0426 0x57a2a8c3390742 0x84c0078065171e) (w 0x15441d080f10afa 0x3c1188ad08c23 0xce41d0882511b2 0xf842588b94971f)))))) (q (q (q (q (q (w 0x2e46230865f0302 0x3c40af81e1171e 0x15441a383390742 0xf041d44b8f8c22) (w 0x2e561a4864a8753 0x14b62f0852d1551 0xeac20083f5172a 0x14b4325440187be)) (q (w 0x100423d83fd07e6 0xe0c1d583a907be 0x118432f8b9102f2 0x2e3c0ae8065001e) (w 0x154430888d9104a 0xd141a48339068e 0x5e624c83a101e2 0x217a1d4cad1001d))) (q (q (w 0x100608d851906f6 0x3a296c23104a9 0xe841d44551824a 0xe9c12981688753) (w 0x84c2c083a884a7 0x94e078817904a6 0x194412852d04d1 0xd1419c82eb001e)) (q (w 0xea61d080f1060a 0x84c1d08581001d 0xea412881650096 0xea4129817901e2) (w 0x9465ae854482f3 0x94e22084f10a8d 0xe8625384a90a6d 0x1ac21d4c5e91525)))) (q (q (q (w 0x73c52844a98952 0xa7c13d8b2a8a5b 0x18460d688290332 0xc3418580390241) (w 0x3943f985808243 0x104022848c8cbf 0x186c289863a8d63 0x44428c88168fe7)) (q (w 0x44428a84829053 0x29460c5863c8a2b 0x20c2549c6a70795 0x1f62568c5130a2e) (w 0x10f41f247d985be 0x180c23d4b2b8886 0x14ec1f4853896bb 0x2b761b98adc87d3))) (q (q (w 0x2e3e32d86870459 0x2e463bc85850ef5 0x2d7c347c68f0d81 0xdcc0e0839a8d83) (w 0x10e4158883096bf 0x2e5629d83e90563 0x273a5cbc7e50639 0x8bc13449cf8a9e)) (q (w 0x17d43008621063a 0x17c32786609733 0x82c32d867e8cc3 0x2e7628486408cff) (w 0x22625cfc1cd147d 0x2e8e1148ba186f2 0x1194307813b091d 0x9740118256974b))))) (q (q (q (q (w 0x2ea63008636974f 0x1c943c881b311c9 0x2eae3b887650e7a 0x2eb60fc849b0a95) (w 0x24c25d7c8cd0205 0x1afc26c4931826a 0xf6424646bf8d16 0x6433f4bb1948e)) (q (w 0x19b25d9c2f905f6 0x99c1ac466d8ca6 0x2745c54bb584ca 0x141c28086ac9717) (w 0x2ee614285c2976f 0xc32580c60d1601 0x120a5ddc2dd022e 0x273a5dec5190222))) (q (q (w 0x1141eb4bbf8c1a 0x2f0e29785469783 0x15e25e2c3c30205 0xf2a5e3c57b009e) (w 0x2b1a5e4c6ad0d46 0x4d418e4ac787a6 0x59c05281689797 0x2ddc0dc8154979b)) (q (w 0x2f460dc8152979f 0xc422ccc5991061 0x3bc5c646398c72 0x2f56077816897a7) (w 0x2c4a5ebc1fb0a95 0x45c2434bd9822e 0x2a4e32e8a9297b7 0x23de19083c311ed)))) (q (q (q (w 0x2a625eec60d0b06 0x15825efc30f0be2 0x17ca5f0c563163e 0x39c0af4be388b2) (w 0x2f9e08c848297cb 0x5924adc04b12b5 0x59a5f4c12901be 0x1241c74beb826a)) (q (w 0x5dc0594bed809a 0x2fbe204888e82ef 0xc2a5f8c4ed0a8d 0x27bc54c4bf3909e) (w 0x117454f49ef822e 0x4b44044bf589d6 0x2fe6096831697ef 0xc5a5fdc2e70631))) (q (q (w 0x84412d4bfd8282 0x19743534bff80d6 0xd8408283209803 0x301633e868c9807) (w 0x301e30b84c30c51 0xbfa604c04f07b1 0xf0423a4c0b83fe 0x2ff61c38bfc981b)) (q (w 0x291a607c0eb02c5 0x30460f1812f12ea 0x8aa609c20505f1 0x1a3260ac0c70172) (w 0x14245ed4c1793ba 0x306616f82f897b7 0x306e28685bd0c75 0x13b429284970a85))))))) (q (q (q (q (q (q (w 0x307e32c86d4983b 0x118417781371245 0x1a3411286549247 0x42c08a865c844b) (w 0x308e30c862a9843 0x251a612c04d07ad 0xeb442349478c2a 0x23ce26888f2984f)) (q (w 0x45c01b803517bd 0x5be192816e97bf 0xe6a192c6890d05 0xc941164c2986c2) (w 0xdc41b38690864b 0x30b61c383aa9857 0x247a617c4511185 0x884188491f81ea))) (q (q (w 0x2f960358be49863 0xbe221ac4cd0869 0x30ce1cc88990492 0x303a090c66f0241) (w 0xbbc490466f83da 0x24a42f888a89243 0x30d610f8258981f 0x30de02b811502a1)) (q (w 0x2052600cc011661 0x145c2408c39881e 0x30e62068c389877 0x18b261ecb310901) (w 0x18aa61fc4c30c2e 0x13c41f24c418b3a 0x5bc0514c4389c2 0x279c17281c30372)))) (q (q (q (w 0x19dc331865d00be 0xfb41d98bdf07ba 0x11c43f38b81152e 0x114454c840d08de) (w 0x2d3a02fc1170fa2 0x18f2051c6d50c32 0x5c1da416f86da 0x103400b869e8387)) (q (w 0x2a5c30cc48502a2 0x11bc23883ed0fa2 0x15d4188466388a2 0x81c17f467794a2) (w 0x19c4001811e952f 0x12f41f68b0d0d3e 0x47e2078bc88007 0xc6a338c2410afd))) (q (q (w 0x2c362fa86131432 0x2d3e1c0838504d1 0x80417f4c458636 0x27de30e89f6988f) (w 0x103c624c61b07b9 0x27c2625c6410c7e 0x8043f04c4d86ea 0x142627c20505ba)) (q (w 0x1aa435d405180fe 0x1c841a7876e98a3 0x134c26186ac98a7 0x1e54279872498ab) (w 0x31662d0856898af 0x316e1b2836f0d19 0x11bc23883ed0769 0x168460589c298bb))))) (q (q (q (q (w 0x31860f1871a98bf 0x318e32186450f0d 0x1582632c131001d 0x4644f24c678bfa) (w 0x16b62d6821a93cb 0x1a42634c09d0cd9 0x171c35a4c6b86d2 0x31b611e82c70d6b)) (q (w 0x2cba637c2d51859 0x31ce5938c7185ba 0x192416a83451365 0x2a161098a8498eb) (w 0x31de10785a50ac5 0x208a63cc33d1049 0x20944e8482383c2 0x6ba4e8c33d136e))) (q (q (w 0x21e09580870306 0xbe20c1c45118e5 0x9b41cc4c738bd6 0x1da263dc2f91766) (w 0x18b263ec7110196 0x32c3b64c7f98e6 0x31843954c818e2e 0x84c5724845908a)) (q (w 0x320e041809298c3 0x20da642c05502a5 0xb2c13448378262 0x45c3314c878582) (w 0xe2c134405f80be 0x31e4616438b871a 0x31a60698c68985b 0x31e63b48b110f69)))) (q (q (q (w 0x18424a0c9410e0d 0x3cc007461182e2 0x3172644c70301c2 0x2c8c3da4c8b803a) (w 0x81c17c4c8d8f6e 0x323e1778b00840f 0x226a648c0830129 0x18143724c9384fe)) (q (w 0xa1c1164c959602 0x325e11b8b1a850f 0x30b632381e91859 0x3266032812b02bd) (w 0x26ca308c1250c21 0x191c1a6833d104a 0x327630689a69937 0x327e05d80c90cb9))) (q (q (w 0x2fe22ddc5bb0c79 0xe344204ca18716 0x31e663c87769947 0x18345918955139d) (w 0x329629383e4939f 0x40a653c2331135 0x9c417c4ca98baa 0x18f42e983989957)) (q (w 0x185431588ad1856 0x32be615881a995b 0x32c6321843b0a8d 0x9a24b2c64912c9) (w 0xe620b9c38b02e6 0xb544584cb393fe 0xe345544cb58c92 0x2aa6372857b12aa)))))) (q (q (q (q (q (w 0x319e53185a118cd 0x32de5d3821f04ad 0x1e7465cc34f0e49 0xaf44a84cbb8f02) (w 0x78c0b1496192c2 0x25542bd4cbd825a 0x1cac0628710997f 0xc5c15089549983)) (q (w 0x8dc64a8b010fca 0x295652a88d89987 0x294004813101f9 0x331e4488934998b) (w 0x97252ac2e714a9 0x83c4744cc99782 0x33362e3857a9997 0x32c2667c44307c9))) (q (q (w 0x17242f14cd18a4e 0x334e44886350582 0x335608b85090fa1 0x224266bc64314c5) (w 0x336612d825f0526 0x158a66dc06b16fd 0x23542b1487f90fe 0x18f42da857a99bb)) (q (w 0x33661098cd899bf 0x15942b1802d11a9 0x17dc2fd830511ab 0x338e13f826899c3) (w 0x87a2ccc5970b31 0xa2c31e4ce58012 0x33a601e831099cf 0x2582565c4f31595)))) (q (q (q (w 0x10ec669496183e6 0x15f466d8cd899a7 0x137c27783e499b7 0x108c6438cc899d7) (w 0x2c0464a82ed0fca 0xdc5e44b01846e 0x32ce1b88cb2992b 0x2762664c5b50205)) (q (w 0x142c55d4ced803a 0x33be14982449577 0x2542678c25f04b6 0x167a679c3871082) (w 0xe945ac4cf5983e 0x10ec1f243a5904a 0x30f661e853696b3 0x273c67bc38d0641))) (q (q (w 0x10ec5e04cf9846e 0x33f6220854a99f7 0x66267fc1bb029d 0xf144474d0182ea) (w 0xf0c664488f8792 0x317400e84709993 0x30141054d0385fa 0x33e63068cf8980b)) (q (w 0x2e4a635c36318d5 0x7841a6833d0706 0x335c2fe8ac89727 0x34141078b989a0b) (w 0x9a252fc5a114be 0xc8430282ed199a 0xf925ccc60d0716 0x187c21d8d078882))))) (q (q (q (q (w 0xbfa373ccd70dce 0xbfa645c9d91916 0x75421b4d09802a 0x343651a889a9a17) (w 0x313a67fc11119fd 0x1241eb4c4f8406 0x4440de814e9a1f 0x2d160e88b449a23)) (q (w 0x15842b1834d163d 0x311c3664b1f8b42 0xb6c4d6884e9a27 0x34561a48764935b) (w 0x256258fc54f163d 0xd344db8b4f131a 0x15842d68564931b 0x345e22888a88b5b))) (q (q (w 0x1a9a68cc04b0afd 0x11442378c3d164e 0x1d4c58f86c8987b 0x1d642c687b49a37) (w 0x347e17a8d1a9a3b 0x1d4a4ccc99914e9 0x347e68f8a75912a 0x34861d68c0b0ac9)) (q (w 0x8dc12e81591601 0x177c2d0821e82b3 0x23342e38257174e 0xb541a6833d136e) (w 0xbb458d4d2385ea 0x349e412825c9a4b 0x7e4402898d0ee1 0x2e4c68b87950e7a)))) (q (q (q (w 0x348c1a78b9b0e4a 0x26363cc870b1a3e 0x347e3dc858b0f69 0x1d32691c1f90f29) (w 0x95a694c76d0b1e 0x84c6658825119a 0x3452695c54f0672 0xec600498d931a)) (q (w 0x1f4429b809d019e 0x1424228846f1102 0x191453a40cf8996 0x1d742c787c29803) (w 0x1d9468b87249a5b 0x191c1a783490f2a 0x2d4475498d931a 0x78409689ae91d7))) (q (q (w 0x32ee3138cba9a5f 0x7e440289d10ee1 0x1d4c5c987950e7a 0x16243858cbb1a2e) (w 0x345e1a48765131a 0x1cc43b688a90f71 0x161c68b86450c8e 0x2634228834f0692)) (q (w 0x263614b89589153 0x2df265fccbf0afd 0x25f42404d178976 0x34c6082814e92fb) (w 0x34ce4e888410362 0xec425e811f0c75 0x317423785eb1102 0x47e22888471a06))))))))) (q (q (q (q (q (q (q (q (w 0x91c3cc8d1b1129 0x45c3e843b18b12 0x2c363008b0c98bb 0x1ba1d8c3490761) (w 0xed268dcba70082 0xfb408a810b0022 0xeb423787d10b5a 0x34b4065854f108e)) (q (w 0xed6228874d0eb6 0x16b6413855b108d 0x33a45494d2d8eca 0x32de1178cb699d3) (w 0x209465b8d2d0ee1 0x34b645a85530ea6 0x34d6423854f1a41 0x1ba69bccb70ef1))) (q (q (w 0x9745d380410122 0x2d3c1178a671082 0x34dc2d087710bce 0x24645a814900be) (w 0x34ca69ccd350f95 0x34e43b04d33969e 0x34ce62e8d371a66 0x34e41178c0b04ad)) (q (w 0x1d8461687369a73 0x17c69b8d3918f2 0x24469985190a12 0x26dc6968753104a) (w 0x52407f833d069a 0xd241a788b508d2 0x47a048c8a90762 0x14243e88c370216)))) (q (q (q (w 0x162469487b91902 0x524123858d0b1e 0x161c28483b481ff 0x26643af87590aa6) (w 0x8dc4b843b181fe 0x1d244bd8387076b 0x1ee46408d1100be 0x22d60a4858b1396)) (q (w 0x17c62e850918f9 0x32343bb497b8292 0x17ac31d856d023e 0x45408583c31a06) (w 0x47e22887d10902 0x161c0828cc30f6d 0x144c3bb87b90c32 0x11bc1f6811f0a12))) (q (q (w 0x232c3b28451108e 0x22d407f897b0762 0x22a431380ff0762 0x24604886470c8a) (w 0x3fe3df85870f79 0x344a048c3490121 0x171c4db411f84fe 0x2c8230cc5df0763)) (q (w 0x22d62d088a98a9e 0x16243c4878d0f16 0x232e123858d0b1e 0x2c6a048c0910f01) (w 0xcae643832b0652 0x177a4bdc1051639 0xf5a590c5a904ea 0x33440818b99027a))))) (q (q (q (q (w 0x30b644d81dd047a 0x177a5cbc60d172d 0x31f66668c798526 0x31e2640c5c90bb9) (w 0x8846644c79853a 0xd5c2e38c2c991b 0xe2c0d74c2d9136 0x344609681609a07)) (q (w 0x322a689c5fd17c1 0xe2c34d4c8b8216 0x10c6218853a9a5b 0x13ee2d584fb0c6d) (w 0xbe2689cd130c6d 0x313c17c482b9056 0x34de02b81529a67 0xd6269cc3f70b5d))) (q (q (w 0x34e431b4d3b8652 0x33de11e8cf69a73 0x24a2474c27711d1 0x80417c4d3d85ba) (w 0x153c4748d2c9a7f 0x33de3068cf69a83 0x22e21e8c3d10afd 0x126449848b985ce)) (q (w 0x2cee1738b3a9263 0x2db25fac49717e9 0x12645f44b6d8c86 0x30760ee8c1c97d3) (w 0x1452514c60d1451 0x7cc4b2451588ae 0x31a60658c6892cb 0x21a608c5251821)))) (q (q (q (w 0x190c6694087801a 0x275e4eb8b8699a7 0x30420e1c0370385 0xf8c0434b878936) (w 0x184606d8610810f 0x30463db8a5d0e5d 0x1bda6a1c2651135 0x18345544d45887a)) (q (w 0x108c6124aa9846e 0x2efc5918b01184b 0xe2c4cf81729a8f 0x2d065a085c2933f) (w 0x11042ee85c71121 0x2a242b08219077e 0x35262d086430a9e 0xbf26a5c1c5029d))) (q (q (w 0x260c3204d4d8406 0x353e03381609307 0x1d92470c8e10e15 0x2a626a8c72501a2) (w 0x1144064811719d2 0x2e3c4524ce993ca 0x355636487529aa7 0x355e39a858d0e89)) (q (w 0x28cc3ad85850eb9 0x1d642c487b68eb7 0x1d642c787b88ebb 0x18ec63488d69467) (w 0xec203840f150e 0x114428484831102 0x131c25e8bc891af 0x1144241803b187a)))))) (q (q (q (q (q (w 0x142444088d7097b 0x323432044c788a2 0x2a1e284888117e6 0x3460688d21108d) (w 0x1de261ec58f0ef9 0x2a1a690c74f0b1a 0x28a44484d5986da 0x17d46664d5b8a9e)) (q (w 0x12ec63c8a631abb 0x15841d6846d1122 0x2a226afc5a10a9e 0x35866aa85a104ee) (w 0x356406783550e41 0x356c04884510ad6 0x35845f087951aaa 0x33e6aa85a10a9e))) (q (q (w 0x103c2b684bd0ed5 0x17dc302831a897b 0x33e0678b749ab7 0x35862d088a916e9) (w 0x190c6b08d5f16e9 0x33e2288d55019e 0x131e2288d59098d 0xa841e1897b0d35)) (q (w 0x183411e89590afe 0x260c240497b8a9e 0x33a24c1c3730a32 0x317408b86630a2e) (w 0x33e0678a748cc7 0x1b9408283c31639 0x1e626afc2371732 0x20843db4d618b0a)))) (q (q (q (w 0x15ac26387949043 0xc841b086409ac7 0x15fc08186050b6a 0x220424183c3020a) (w 0x1da26b2c5090c1a 0x1d926b3c7611ab2 0xbfa6b1c0911ac6 0x32822adc8470ab6)) (q (w 0x35443858b170b52 0x8dc321855b0196 0x156e6b18765019e 0x34c6a88c93171d) (w 0x22942d68c7113ca 0x91c228877106da 0x2442ad856b019e 0x34322adc7970eca))) (q (q (w 0x146439284810786 0x33c228873d1616 0x16b62ad860d0122 0x16b43b888050e79) (w 0x156e3cb8d610ab6 0x131c36981830eed 0x19b2263c56b0b22 0x356444084830076)) (q (w 0x9fc6a945918a12 0x1ddc44d8c710b5b 0x34c06585910e56 0x211c0688d5f017e) (w 0x15ac123809108a2 0x16842b083ad1996 0x346067854f0336 0x11440688d5f1acd))))) (q (q (q (q (w 0x33c2a78ccb0122 0x260c3a140d18ab6 0x131c30682371aca 0x131e1238451108e) (w 0x3442638d471acd 0x154c048845108fe 0x15841d680cf0b9e 0x3462ad85a10a9e)) (q (w 0x131e32185a1162d 0x131c37384ef077d 0x158410a80d10c86 0xe54234854f1512) (w 0x156c2d080cf0122 0x53c0198c8a81a3 0x114406581d302aa 0x11c22c8c0910aa6))) (q (q (w 0xec634846f0006 0xdcc25e86408007 0x220446b84830006 0x154c22885090b22) (w 0x7fc62c40038122 0x114423883ad05fe 0x16462b68480897b 0x19b618380030f29)) (q (w 0x19042b8828b171d 0x239c01d836d114a 0x114428488810006 0xe04880cf048e) (w 0xdb416e8c7118f5 0x19b400187770da7 0x114425e80bf01a6 0x156c2a980cf048e)))) (q (q (q (w 0xe3b2809101a2 0x319c5aa81271415 0x13cc0f78d0514be 0x2d43858d510c86) (w 0x344369877081a3 0x114425e80bf0196 0x154c06782470122 0xe3b280030ab6)) (q (w 0x33c11b84511ac9 0x35643b840d18f2a 0x3443ca809108a2 0x30442c2872c81a3) (w 0x20840488a5d06aa 0x269a068c0d10006 0x224401680fd014a 0x1c0a07ecb1106aa))) (q (q (w 0x25046608cd514ba 0xeb407e8355108e 0x84c5648c590bee 0x24423480d119b6) (w 0x1e5a068c003019e 0x33ec2f240fd9ac2 0xb042e38b19175e 0xd4e1a9889104ce)) (q (w 0xc068864308fe 0xf9225ec0fd019e 0x341426f84ef19a6 0xc06884bd0426) (w 0x272c07f4003819e 0x3fe28b8a9281a3 0x2a64206836d19d1 0xc5cd44bd98ba))))))) (q (q (q (q (q (q (w 0x19b615089ce8ab7 0x1b4e3b685870ed5 0x153c665897b139d 0x1b9e067855b0006) (w 0x1e6246bc0030f35 0x235e46b88e78b0e 0x239c3cd46e78dce 0x25ee69a855a9283)) (q (w 0x31c46a885ad1135 0x15ac12384510ee2 0x2fc04886e7019e 0x16b63b2897b01a6) (w 0x2502373c5870f35 0x3182001c0030b5a 0x33c2ad8003184e 0x25ee58887708b5b))) (q (q (w 0x114425e4983816a 0xc04889830ad6 0x1c2c2d680cf0ab6 0xc2ad80cf19b6) (w 0x281c444400391ae 0x226a048c7d50c76 0x1d0c37e872b18da 0x12f6085814e819f)) (q (w 0x1b2a2adc115029d 0x82654b82ff0412 0x1aa459884a70901 0x45424145ad8d4a) (w 0x1aa42d684a71113 0x16b6615839a894f 0x235e44d860712fd 0x20ea4c1c43d0a85)))) (q (q (q (w 0xe724e5c0e308c2 0x14245018a271856 0x93417f4a5d8cb6 0x1424586424d873e) (w 0x16c0858a5c94bf 0x30dc0aa814f188e 0x9f431b4a978eca 0x34b45b084bb14be)) (q (w 0x33fc0a78735020a 0x26da52fca970e9e 0x1bdc16c81e5128a 0x14ec216879b0e7a) (w 0x2d140aa80530a12 0x115c32e89de928b 0x14ec2178a931102 0x163c4a24a978a12))) (q (q (w 0x2c36088814e928b 0x2c3452f89451195 0x47c4db49458ea6 0x232a52fcc37023f) (w 0x8f435a4b1983a6 0x1cc235ac2d9136e 0x1ad43764b31869e 0x1ad62c78b31069e)) (q (w 0x2c6435a834f0e35 0x1ad60e381d1037a 0x1ad43a8834f0e39 0x71c62981c703a6) (w 0x16b235ac94503a6 0x251617d87630cb6 0x9ac306831b05b6 0x25142f588f49633))))) (q (q (q (q (w 0x34b41358b1906c2 0x42c0aa805b186e 0x1cda47ac14f020a 0x55447a873b049a) (w 0x350c69648f5961a 0xbec1b0891a928b 0x1d440a781050736 0x23d630688f50e9a)) (q (w 0x246e2b58a970f35 0x246a58ccb650a75 0x5540a7805b0216 0x2a5a085c645186e) (w 0x5540a780331a12 0x42c3a6875f097a 0x1ad42b588f50c8a 0x163c3d3410b8ee2))) (q (q (w 0x246e16d832091eb 0x42c52286451129 0x30043a84a458d6a 0x42c0e986b5148a) (w 0x2d3c11e891a8217 0x18341a689b705f6 0x42e085870a8d6b 0x246e0aa824d1195)) (q (w 0x9f41cd8ba90829 0x1cd43ac8d2d09d6 0xc48d87550ea2 0x105630681050222) (w 0x1e32126c24d18c5 0x93444a491b8b1e 0x42c3a9841502aa 0x9360a787710eca)))) (q (q (q (w 0xd841cc82a90d95 0xbfc16d82030636 0x232c3068c4705f6 0x1c7a20ac105186e) (w 0x1cdc0e28d2d06ae 0x41408884150ec6 0xc3c84415849a 0x1fbc07f8484948b)) (q (w 0x3fe17d85f105c2 0x54402d8c370ad6 0x25220ac765082a 0x6640ba81a51656) (w 0x1cc07a8053034b 0x25140828a8f02a2 0x13ac39a86f10e3a 0x1d6467f81cf038a))) (q (q (w 0x42c20a87550ea2 0x1dc412681b10006 0x149c04281ae8217 0x1056250854a849b) (w 0x3fa54bc1050d69 0x15ac54b815100b6 0x2a4a07fc765186e 0x12142068b31806e)) (q (w 0xbec2f882e10fde 0x42c07f8752968b 0x1d3c52f876081ff 0x3fe385810b01fe) (w 0x95c5d38279043d 0x297e58a82588217 0x2d4a14ac29504d1 0x35925a9c2370c1a)))))) (q (q (q (q (q (w 0x300c1cd48839106 0x1f4a600c1c51a96 0x1f4e1cf8155054e 0x1f4c0e981cf019d) (w 0xbfc16d81ff1802 0x300e11b860d05f6 0x10b442e8d311731 0x1da40e985090a76)) (q (w 0x21760cd82371806 0x220e3b188830f0d 0x2c32601ccff1805 0x300c3b4873703a6) (w 0x217611b888310ba 0x33dc12c8069151d 0x1d0c37e889b057e 0x1f4c0e981cf0e56))) (q (q (w 0xbfc16d81ff1802 0x8dc3068cff05f6 0x314e1598c2a9823 0x10bc1cf839b094e) (w 0x2d8429d84a787d2 0x74c2b5850918b3 0x217460887690eda 0x1f4a3b6c2371106)) (q (w 0x2c1c60047d39816 0x17a422b809090bb 0x74c28483e91aca 0x15ac2e78c030ed2) (w 0x8544864091846e 0x24432648838a9e 0x23da048c0ff0eda 0xd842da81030fca)))) (q (q (q (w 0x35942f487d50c76 0x1e1c3b6c60d0a12 0x24607f82370122 0x23de27584f30e4d) (w 0x1b940ff842314bd 0xb6c30287e505fa 0x8dc3e94a5f846e 0x337c2fe8b2c8fa7)) (q (w 0x18341908cf706c2 0x17645274c01846e 0xf0c12c85470206 0x1fbc242805309fe) (w 0x1d122ecc5f102a2 0x27fc1508209177e 0xd8419483910732 0x41408a83211802))) (q (q (w 0xb6c2f581ff0bb2 0x23dc67f82fb05fe 0xc306823710ba 0xe4667c8b9a8413) (w 0x181452f898716a5 0x11fc1c88a4f8c1a 0x3c0088b448723 0x41409e813702a2)) (q (w 0x2efa1c8c56b0722 0x162c3a2466d8cda 0x19b667f87490cda 0x2efa52fc2bf1869) (w 0x226a5a2cb23184a 0x14c5a2835714be 0xc84082814502a2 0xe4438d86ef0cda))))) (q (q (q (q (w 0x73c1048643149e 0x33fc23f87d30362 0x516306823710ba 0x6a41fe819108f5) (w 0x2ea437282a30fda 0x33dc30286070fca 0x7741ab889b0716 0x1d920c8c4eb046e)) (q (w 0x233c5904145828a 0x8263068b990642 0x4140a781b10bb1 0xb6c2f581ff0412) (w 0x8dc32182fb05fe 0xe462c587888413 0x824527878d19f2 0x11fc001878309d6))) (q (q (w 0x3c44183908bb3 0x1e342ec813d026e 0xc3c184eb0412 0x16d45e284868413) (w 0x1cec08888290a32 0x8dc0a287630412 0xe7a048c09101fe 0x12aa0a2c39b18a6)) (q (w 0x82628984570c36 0x27440d88a97029d 0xe4458687368723 0x191c4e881b11936) (w 0x293c4b981508957 0x19141d2825d00a6 0xe4611b860d0722 0x11fc1c8876d0ed1)))) (q (q (q (w 0x3fc04884ab046e 0x3fe32d81448123 0x1db2048c0910ee1 0xb7c17d4391846e) (w 0x160c3028b1a874b 0x1f541e185b506c2 0x18342418487102e 0x16d44b784808957)) (q (w 0x1c2a2ecc6410faa 0x2f144f740918122 0x30c408b8a510b6a 0x1d8c30dc36d022e) (w 0x1b9622c8b8e8cdb 0x2f6c5898c8d102d 0x24443787648fa7 0x120c1bc86e48123))) (q (q (w 0xcc608b83311626 0xe7a372ccc9102d 0x1f4a42ec2ff04da 0x35623e9c509022e) (w 0x233e1b685090faa 0x25be28487d5150d 0xc3c4b9c03d090d 0x296c4524a4f823a)) (q (w 0xb642f24a5b953a 0x1064595844c94bf 0x172c2c14a8787e6 0x8cc44d8720952f) (w 0x2f040814b0d846e 0x32c42ed85d504b2 0x321c5b64b218a8e 0x187c2bd85c507ca)))))))) (q (q (q (q (q (q (q (w 0x2d162fa85fd0c42 0xf945e2c41d0b05 0xd5c1f98a87119a 0x33941eb4a878a8e) (w 0x151c6548cb11642 0x187c543847a9643 0x34e41a185fd0bfe 0x18340ee84eb0a8e)) (q (w 0x2a1e3b887250e7a 0x1dc43928c2d0e79 0x2d423f8553150e 0x13ac28c84ff0186) (w 0x1c845da89ce9803 0x2d4c0268aa89807 0xf92554c54f1646 0xedc2bf857b0846))) (q (q (w 0x188430f847b119a 0x302e2a785f50bfe 0x1de43968c2d0e89 0x1cf40ee8aa89823) (w 0x2a1e54387710e4a 0x2a1c60884c70e49 0x2d423f84eb1802 0x146427f80910186)) (q (w 0x128c27c86e89803 0x4f447f46e988fe 0xb042e38b990bca 0x1834686889b06ae) (w 0x2a3c6a048ff846e 0x1d0c47f86e91106 0x146460087770e56 0x24406180b508fe)))) (q (q (q (w 0x184c5178bdc8dd3 0x2f72300c5fd0c02 0xd642e68b5d05da 0x9f45da83df07fa) (w 0x28be30086370b5e 0xe3431f86131659 0x2cfc38d8a2f06c2 0x28be3908723046e)) (q (w 0x18063098a190c01 0x11ec0d186070641 0xe2c31b83fd0806 0x14841f283570c02) (w 0x1cf4464860d0a4e 0x30c23f8a870ee2 0x100e05a84eb048e 0x28bc2018b3f0f01))) (q (q (w 0x13ac06180b50aa6 0x1cb459f84029433 0x2062201c0c30f12 0x2c8c5df83c30b6a) (w 0x28be2758c0a9033 0x1cf459184890321 0x30c6018a870ee2 0x2d450c840308fe)) (q (w 0x117c2af41918122 0xa5c4c383e504b2 0x2efc4e78b530846 0x9662a7860d1646) (w 0x64412c8b3f0edd 0x18dc27d8343119a 0x153c4748c03145e 0x2d423f8a190806))))) (q (q (q (q (w 0x64627580910186 0x41412cc6e5090d 0x180431b85a91732 0x1c843918b3f0e36) (w 0x33443f58b20852f 0x18dc2d3835703ba 0x11fc39e84eb168a 0x16d41e18bae8807)) (q (w 0x100c0888829090e 0xa5c26383570686 0x30c2758191161a 0x113c4be41918122) (w 0x16bc1fe847b16ba 0x23fc40c84f90c6e 0x8dc59f87430c02 0x1ddc39587870c1a))) (q (q (w 0x30c05a847f0322 0x1d3a0c8c6e90122 0x13ac608858d185a 0x1c9414bc8b51aae) (w 0x30c23f851914ea 0xedc1f244038122 0x30c23f8296898f 0x8f444d42978122)) (q (w 0x2cfc3b784ab09f7 0x29d439282970222 0xa5e04880c30806 0x1740e788b31a59) (w 0x28cc44d80cf04ca 0x1cac3c38b3f0e86 0x64414b87770eb2 0x2b2a067c0910186)))) (q (q (q (w 0x68c67b41918942 0x10541fb83f91752 0x149c29083e51136 0x1cfc0ee847f0322) (w 0x1c9c47b8003167e 0x33c3b987a10f06 0x24406180b50006 0x23bc62c8730819f)) (q (w 0x31620c8c5090e46 0x68e3b7877d03a6 0xa5e284856b0722 0x2c342d082c10215) (w 0xe443908b171136 0x33c04880c3052e 0x14240e984a6852f 0x25c41c6889a87f3))) (q (q (w 0x128c46b883a8807 0x105629880b508fe 0x14ec20a83f90e91 0x15ac59f81d316c2) (w 0x13ec20143f98a12 0xfa42078c948807 0x1f5c28a882902a6 0x100c39d8111037a)) (q (w 0x15ac061819107f2 0x14242b581a30a12 0x68e27d876c8323 0x10b42ee85a11a41) (w 0x226c0e9853b0b8e 0x142439281a30ede 0x24406182970322 0x68c3934191819e)))))) (q (q (q (q (q (w 0xc06781910ee6 0x3fa067c0910186 0x2e406381150296 0x646061872481ff) (w 0x77423f8aa91735 0x9620c8c4ff0322 0x121a0d1c2370296 0x3fc32d8153006e)) (q (w 0x1e6c0a280b9018e 0x3fe0c887810346 0x3fc3c08b3f0e79 0x244067864d0ee2) (w 0x190c3ca40ff94ea 0x2cc2067c0cf01fe 0x5342438817081e 0x3fe28480b9018e))) (q (q (w 0x312a0a6c3910ee1 0x308418d83e906c2 0x220424181050296 0x1c9441d8607089e) (w 0x30c05a847f0946 0x18342848531018e 0x9ac52e41918ee2 0x54c08281151a5a)) (q (w 0x74c59f873f01fe 0x6443b987830eaa 0x15ac00180cf029a 0x33e04880b9018e) (w 0x24407fc0c31971 0x5c400740cf819e 0x33e0678764829b 0x1e020c8c1151a6d)))) (q (q (q (w 0x33c3368117153a 0xcc2048c09101fe 0x33e08b8b1312e6 0x289a048c0910ec9) (w 0x68e1cf839b06ce 0x2e3a12cc11711f5 0x229408e82b7055a 0x11ea14bca9d15ce)) (q (w 0xab61f983f715d2 0x144c15bc4570905 0x1a343428a5a8663 0x100e048870a87f3) (w 0xbe414082490459 0xb7432986830732 0x35a116c8a506da 0x1aa206bc64f0cca))) (q (q (w 0xfa429d8667085e 0x2f9a0a2c1cd028a 0x3324440424988b2 0x21e43ea86410442) (w 0x226220ac36d0a12 0x612250c3790446 0x61601480251a22 0x1cf2253c127191d)) (q (w 0x13ee082812d166e 0x100c27d8cc314e9 0x1ad448d875089f7 0x3bc43480b51986) (w 0x29ca2afc40309f6 0x2c1400745a78c1a 0x11843038a610b4e 0x1cea2d3c49d136a))))) (q (q (q (q (w 0x16be27f8ad90a32 0x41409685dd8906 0x157c4da844f0b4e 0x13ec20184eb093a) (w 0x1d0c28c85d88abf 0xc5c3028361070e 0x28ca2d3c60d063a 0x169e2d38601846e)) (q (w 0x1d0c28c86010955 0x1e1c2d38105025a 0x13ee20184fb0abe 0x157e27d8cc31a51) (w 0x2a7c39b844f1005 0x157c0828869025a 0x13ec3b484eb093a 0x1fc04a44fb8806))) (q (q (w 0x157e4378738812b 0x169e2008b0b0e41 0x2024300c06514e9 0x181e00785a70abe) (w 0x2d406f80ef01d6 0x2f41164653893a 0x1c6c39c8031019a 0x15ac30385a7001e)) (q (w 0x118458281e303de 0x194c4da8a6102c6 0x8b6201849d09f6 0x1cea300c60102cd) (w 0x7e40f1876f0fd2 0x127427d800f0c02 0x100c07780df045a 0x298448481608c03)))) (q (q (q (w 0x181e24e89b508c2 0x194e3b784010e75 0x181a332c1f903c6 0x180c2fc8161130e) (w 0x1804332849d136a 0x1d9427d8403045a 0x4ac2d3855e845b 0x37c07780eb001e)) (q (w 0x10742bc455f816a 0x150c1f983e50c03 0x120c24284ff0786 0x13ac23f814703c6) (w 0x113c2fc8a61020a 0x26d422f84610c06 0x181e201849d0abe 0x180c303804d1a31))) (q (q (w 0x13ec2af89b50bf2 0x157e1168403093a 0x4ac2d787ef05f5 0x2d406f80ef001e) (w 0x16be082849d09d6 0xc3c1f282211789 0x150c3b783f305ba 0x121427f83c315b2)) (q (w 0x51c0f181050906 0x17e453084eb08fe 0x117c2308603089e 0x1772303c49d136a) (w 0x26d422786070256 0x13ac27d855f0b5e 0x8b40828403093a 0x6414b422d8eca))))))) (q (q (q (q (q (q (w 0x46416e886f05f2 0x4744f94119953a 0x8b61168794852f 0x152c12886c31a0d) (w 0x113e321849d09d6 0x56427dc2a7073d 0x1cd22afc44f0362 0xe7a2d7c71d1616)) (q (w 0x6c42d787f710ee 0x113c0fb81e303de 0x8b4201847f0abe 0x113c19581588abf) (w 0x232c3a84159846e 0x7e4533415982b2 0x11fc2af81590657 0x19920acc22d0806))) (q (q (w 0x78c0f787390b4e 0x21b4332455f889e 0x113c0d881590abe 0x1a6a0acc403045a) (w 0x5643ca422d969e 0xf061e08afe82b3 0x2b3a0acc1591489 0x183411b8ab7135a)) (q (w 0x1bb438d8721025a 0x4145f2455f8e3a 0x129c5aa84ab001e 0x4b469645a7919a) (w 0xd5c1a185a70e6a 0x17d42fe8a968b5f 0xab469c8a3b124a 0x226c5ad82bf0106)))) (q (q (q (w 0x1ce437988cd00da 0xd0c1ab85af0e9e 0x5142af80eb09f2 0x19342b581191a16) (w 0x14245af8531072a 0xb7410383f88b5f 0x226c2d3827f0efa 0x15ac075834306ae)) (q (w 0x81e3df875f1406 0xd841b683b50ef9 0x81c39881cd0736 0x81e28485af0ebe) (w 0x169c39a812d1a81 0x3ac284834306ae 0x28ec2e581028687 0x226c5ad82ad0892))) (q (q (w 0x1ce43798ca700da 0x3ac27c83430e9e 0x46468581450abe 0x14245af85310ad6) (w 0xe44467877c8233 0x193410381190ebe 0x26da08cc531072a 0x3a0a2c3ab0532)) (q (w 0x444551420781be 0xd0e0f08a66855b 0x23342ef85a10215 0x16a413a85e28217) (w 0xfe62d583e4876b 0x298c633861f098d 0x157e1a487808893 0x317a2d3c1f9089d))))) (q (q (q (q (w 0x9a22d4c47b016a 0x18846658c8715f2 0x21ba2d5c5a10bfa 0xb5465b45af8186) (w 0x2a7c1e045dd84ca 0x16ac22443c189d6 0x12740fc82508b57 0x193605280fa8c0f)) (q (w 0x131c1fc8ae915fd 0x352458f466589d6 0xb1616289b68cdb 0x7a341c1f514cd) (w 0x14f2342c265058e 0xaa41ce44cf899e 0x10e402c865c8553 0x55425e855b07ba))) (q (q (w 0x14ec1f486670186 0x21400f44bd8a12 0xdec08d885e8ab7 0x103c5a083ca8237) (w 0xc2c44085750516 0x4743ea8641109e 0x199e2848b3306da 0x344a154c3710551)) (q (w 0x1ad62d0834d0692 0x1bc416c843f0bcd 0x12ec48385390396 0xd3c38e85090d6a) (w 0x1b966aa85a10ea2 0xa5c12483751a65 0x27c462746e985ba 0x92437482f9052e)))) (q (q (q (w 0x26544db429785ba 0x7a374c5a10362 0x6a200fc09704f6 0xd6469d827b865a) (w 0x1dbc096801f05a2 0x1cec04282f5052e 0x72c0db87090dea 0x1ba439183e511de)) (q (w 0x13d427184f90a12 0x14e429b842d0362 0x1daa271c4bb0a12 0x138c2d083491152) (w 0x1b942c487810d6a 0xa9c2f144e39aaa 0x1b9629d839f085a 0x1bbc3758801035d))) (q (q (w 0x106e20f841b087e 0x1bac37988010641 0x226c14982c70dde 0x106c1da85e306b2) (w 0x1b940d881d303aa 0x18ec40e83610b6a 0x131c284863f16be 0xe5417a85a9077a)) (q (w 0x17fc2fa85a11752 0x298c30f86210c26 0x270c181847a876b 0x172463e8b748607) (w 0xc0e4488303098e 0x17f42fa85a10e9a 0xed4531861f0bfe 0x22d42c4876a8837)))))) (q (q (q (q (q (w 0x187c181841b076a 0x298c2fa85fd0bfe 0x4b413d43038b42 0xb4439083591a76) (w 0x21417a801f052e 0x241c38d87030e02 0x6c40e681d50e3a 0x2d8429b8539085a)) (q (w 0xe543138abb0a12 0xc0c27a84f90976 0x22421f868484f7 0x241c38d87011122) (w 0x7040e681d50e3e 0x12ec31389110362 0xc0c13d84f509f2 0x9a2044cd5509c6))) (q (q (w 0x2243ca427b858e 0xa5e0e387e68113 0x2702163c24901ad 0x22453a4303825a) (w 0x30ac5b286b68113 0xad41cd853b07d2 0xd66284839f055e 0xe7c1cd82b318d5)) (q (w 0xed621984ce8567 0x244a20dc68f09b5 0x20c342405b80b6 0xd660e68358883f) (w 0x170a219c5091631 0x1f54267c63b051e 0xec5e444db8bd2 0x1e0201dc4810906)))) (q (q (q (w 0x14c40448a750c8a 0x138e05085f28113 0x16a628084c10a71 0x173c04483590e49) (w 0xd5445a40898ea6 0x29d46aa808916ea 0x10b41d885e48113 0x277a1acc6450a76)) (q (w 0xec629d85390982 0x26da260c37d0c81 0x7d404c83ab053e 0x81a2e1c2d300da) (w 0x2804158420781de 0x27dc1b9888d109a 0x1c940758ab68563 0x17263b8812d0dee))) (q (q (w 0x26da2f1c64515bd 0x1e022ffc25d0466 0x199a309c5a10bc6 0x22430986218b9e) (w 0x173c58c82b08c27 0x226a158c3e90a76 0xac439e812d1946 0x1b416985fe8563)) (q (w 0x1d940bc87808bff 0x7542e4873c8d0b 0x19722e4c1c1039a 0x21ba347c0c70172) (w 0x103c2ba8a93018e 0x121c1248817007a 0x1a943434249822e 0x1ade08d873c8d0f))))) (q (q (q (q (w 0x19140448b930ee2 0x142437387810e16 0x1ba620187148dcb 0xd643bd811b0e8d) (w 0xb543228b930cae 0x46e04486e908fe 0x1bda1acc6e50f36 0x250404485ff086e)) (q (w 0x1b9408d86e906b2 0x2c4a08dc7810a12 0x1fca124c1170492 0x10b420d85e50b6a) (w 0x14ec29c83e9097a 0x19143b285091632 0x224001862705aa 0x142412443598b0e))) (q (q (w 0xd6436987cb0493 0xd6608d81490122 0x1dac21bc0ff10dd 0x52404883590ef6) (w 0x9243b740918236 0x24608d80910ec6 0x46e1fb83f30ac1 0x161c2b586671721)) (q (w 0x10b430987708493 0x24412485090a76 0xb7420a42498dce 0xfce333877a86b3) (w 0xfcc1acc3590ee1 0x10562e782490122 0x10543b088cf0ed5 0x242124c2490122)))) (q (q (q (w 0x1d94124894106b2 0x1fcc2b688808123 0x45c599424988ae 0x3f466d870a86b3) (w 0x1ada20ac56b0112 0xd642af44bd8a12 0xd663b88091082a 0x22429886850e15)) (q (w 0x1e2a20ac09105ea 0x1dba2f2c7d30692 0x24420a85e50692 0x173c1f9441586b2) (w 0x1dc420a8359119e 0x2504695878086b3 0x105642c871487e7 0x1c2c2be8b7f19b1))) (q (q (w 0x250444187d30bcb 0xd643b880891736 0x16143c440918122 0x19145c984bc86b3) (w 0x12f604487810e16 0x24425e81c71975 0x184e31084bd8ee2 0x184c0e985c90e0d)) (q (w 0x12f604884bd0112 0x12f45cd46139282 0x72c2ff86f68c43 0xfcc20187811972) (w 0x24404486130c42 0x4643b243f3897a 0x91c5cd88830bca 0xfcc0e989410362)))))))))) (q (q (q (q (q (w 0x46604484bd0122 0x100c41f88830bc9 0xfcc0e989410232 0x2460448091097a) (w 0x107422484f50895 0x19142f186830bbe 0x3f43c085a105aa 0x46604880890a62)) (q (w 0x1b0c575841d07c9 0xb5432285e30bbe 0xfce25187810b42 0x112e22b85910fe5) (w 0x11fc08c83f301f9 0x1e0208cc0890a62 0x4c40078ba705aa 0xfce25382371602))) (q (q (w 0x11fc1f9855f0805 0x46604480910232 0x2804501844b1729 0x7342198799073e) (w 0xac21f9c5090b9e 0xc1c1f987250b92 0x22404881190a12 0x9b42da882a8563)) (q (w 0x10b41538c2b0bc2 0xfa41cf839b0d52 0x7342d484330a76 0x112c3cc43f38a12) (w 0x14e429d83e90d82 0x1c2a225c5090866 0xac41f9844b03a6 0x46400186270eca)))) (q (q (q (w 0x95a08cc0fd0b42 0xd044488c87045e 0x22407e81190426 0x22404883910122) (w 0xb8408a867e8233 0xbec0a7885d05fe 0x34240aa42b18186 0xac606182b107e7)) (q (w 0x349208cc1191281 0x222225cd270702 0x22608c80910722 0x27ba048c1e70a8d) (w 0xf2424341198cee 0x11645c14391822a 0xac60e282b0897b 0x190c27585ab19ad))) (q (q (w 0x2dd404489410f2a 0x25ec3b2455f81fa 0x16ae2938bf08b53 0x17262bc89150af5) (w 0x56604481590abd 0xd4a044c0890f29 0x18345fd43538c86 0xd4c0ac45e5846e)) (q (w 0x2e6c044855f08fe 0x27406b43539aaa 0x168463c8d5c813b 0x29d4321854f19ae) (w 0x13ac1a9855f1122 0xf4206bc08902b2 0x117c00784c70472 0x26d453085f908c2))))) (q (q (q (q (w 0x127407888830a9e 0x1c2c30d85a887a3 0xd2417a878107a2 0xd4c06b81590112) (w 0x13ec12b45a98abe 0x8e407b8725038a 0x1e042d480e5001e 0x84c1a483d10e16)) (q (w 0x22406b888302b2 0x1a52044c55f06a6 0x1bb206bc2bb0cb2 0x9520acc1cd03aa) (w 0x84446d82bf0d8e 0x7ae03681eb00e6 0x122a15dc0f91349 0x29a21a9c45d092e))) (q (q (w 0x17144dd43d188ca 0x157e3248abe89f7 0x18aa111c2230449 0x13742a142258b26) (w 0x149c4c145a98a42 0x149c55685428bff 0x18863248c6e8c27 0x31c11189dd061d)) (q (w 0x90a111c2dd0172 0x90e2bd8579009e 0x199e1a289971365 0x5fa14cc29912ed) (w 0x674055832d031a 0x19fe04487908cef 0xa9413446838006 0x2bec246860b1812)))) (q (q (w 0x176c2ea879307c6 0x6740d0819f089a 0x1a0c1f083e302f6 0x9f42a0854503ce) (w 0x5ee30f84df0c6e 0x1a0c0bd88510f25 0x6762c587b082f7 0x5fc246800d07b1)) (q (w 0x21420cfc32d0cee 0x63626f8545031a 0x2bea0d0c0030f25 0xf8c0cf860b0cee) (w 0x21440bd84df0a8a 0x6360018793031a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(3,25389360799403214108672004),(15,62871669684264296399380622),(16,792726454291046533),(29,30831076793430702073430092),(40,59847953106111429574983815),(45,238713322386694149),(47,3210116305033042796564),(60,4462669916623847844076646281920645),(61,108313439240333),(67,67103020661321796974485639),(68,16980287575),(70,113260906021007),(72,77379554490089513994674321),(74,62870046294216368882516103),(78,25388475337674377253666820),(81,117270416693095596282044460),(83,837758051981418645),(103,30831076779902308186267652),(104,16108011748),(107,33852062992223840661471248),(108,106115019800604),(126,1884388),(127,1139516812153790485),(129,130857387475110),(133,42540427911506070350592978073182109865),(140,3800421126440300519446),(141,125909249695949),(143,9334921725164925386758),(144,1744440747103489872843257378029572),(162,9445872482559699771552),(166,716158662817661060),(172,702640713217089569),(183,67077591801911),(185,549700692219197856098387468438),(187,4259781443474712086255924619149459),(188,8265100717857529208985),(189,77380587521269540861968543),(193,15089828512194930057237),(194,299484708734799264883805447305401067520133),(197,67624126308374),(198,77380587521269540861968469),(200,391835709717291015),(206,131955757457494),(208,16980295765),(209,222105711222816),(210,37388999907752435458521975505206476936),(211,563003285842878496),(213,563000534513369133),(225,3689691127350883926025),(245,6678482549341814923397),(259,117108257235078),(260,50583642497050),(273,982941922646356913473246666773),(274,15905824890),(277,2089231806845254059076751080964100),(278,1040437629076996246),(289,74357719596934550942761128),(292,56631359135831),(294,68009715161141307633746065),(296,9445746396616225054880),(297,77380144799411770892746909),(300,819741999438700567),(305,220455974060076),(313,105015844151461),(317,1085469776657350801),(320,3691388975),(323,10847144917140509089798),(324,30239925592079),(326,35737819283488),(330,105015844151468),(331,3579060193705750372372),(332,1153027619224346784),(340,35737282355232),(341,35737282273297),(342,391842306719981593),(344,30226355516597670351446041),(345,1819516376227176480),(347,51683154124822),(349,1031441424804364421),(354,139104395731121),(355,1906761929699564155888179903250436),(356,869294245496037512),(358,106115355779217),(377,100067639189659),(385,869295344537821337),(395,104465886920854),(399,1107989974220185750),(402,30829748429675369062522886),(405,9335137992515241042073),(408,6107619350),(410,968391031027835033),(411,1108009767241474203),(417,9335137974922383712409),(425,9076811516241478590662),(428,125357211312192),(429,138551351476399),(437,35737819144217),(449,106115691282591),(452,7969862721992052097160),(453,105015642783903),(455,549703412597448901392638066830),(456,463922444504342535),(464,53332421533776),(466,3959857172),(468,62128715882575),(471,68726255427661),(472,15053052124237509427229),(474,508960089374457885),(480,76472970819351584565772492),(487,74357129229057803783684231),(488,609136020865042665324292497545),(494,224306412503116),(500,53332622811168),(505,238708374114566149),(508,1139541013222342862),(512,5838921759),(513,1139537711398584407),(520,4058707082415199346758),(522,131956831617048),(523,1013430876867567764),(525,37480131907821365579317276),(527,596749970605233053198351302801),(536,436900846203306001),(537,53332153065504),(538,563003284902903825),(539,1139516812288237593),(540,4132476041012858945552),(548,77380587593330983257678030),(549,8523265057398552051848),(551,9335137992516583030937),(557,14351972260597132320786),(580,14966907031),(582,999917878962077846),(585,29140413816857),(592,30240126918697),(595,1040432130579177619),(596,14757823148216879308818),(597,8523220012051395698710),(602,554661822473859659052858130574),(606,51682885181459),(608,60479448145951),(611,1031444175731146949),(615,110621214004751794283593791),(621,13503521121195059208270),(625,549493036112076819),(627,1139531116677685405),(637,9076883578784258318534),(642,436899747496984607),(650,50033617788953),(662,35737148006417),(671,74357239909522245437104278),(678,213861857525859),(680,716156463525970052),(685,4219253766397522424581977686638737),(687,72846082666534654589804701),(691,69218973125751843936706610),(702,1031423831812808851),(704,1026939476591943827),(712,499956189795901522),(714,68727060865116),(716,37783101318059662709833774),(723,9335137992516583301273),(724,68010158000121807321170079),(725,633893310050717861572383072413),(726,222105711247392),(727,30240126771225),(729,77380550699847784177467564),(733,67077793103919),(737,77380587444692400922108049),(740,9076870067985174937806),(748,74357461319966529617059902),(750,72846193216374364809060521),(753,9335137998563561709737),(754,1040435979809628329),(767,68010194893606652984156305),(768,9076838540037863366854),(771,77379554481078466382405785),(776,67103500276667713489936531),(777,557139516568425717738950090902),(780,77380587593334832286408880),(781,1040379347040919577),(784,72846082535909921813430431),(785,9076816018191502762162),(796,499951789131743254),(806,6641530511650326749316),(807,213856219611140),(808,30239120154649),(809,864791194617176128),(810,218254266122244),(811,117658348167263),(812,213858904293420),(813,222652312633348),(814,224851335888900),(815,972894629648474259),(816,1475820599486753849348),(817,30831298140847686851944473),(818,633901773121827541580049457358),(819,9445818456957498335391),(820,3350805),(821,3186967),(822,626470506182461410584500379816),(823,7969952812676565639318),(824,9076838540037124972679),(826,3318043),(829,3219749),(830,3252517),(831,16979255380),(832,3350821),(833,2072663),(835,2679079),(836,216057927548972),(837,213861052039244),(838,217707194990636),(839,1842001386330562566),(840,222105241501740),(841,224854020571180),(844,3350847),(845,1040435979809554582),(846,1085493419445756077),(847,3689754181594427990020),(848,33853944789819434383802372),(849,3252551),(850,3318087),(852,222657145061452),(853,192970331111500),(854,217709342736460),(855,14647120165776485146642),(856,999917878961578119),(857,218259904036963),(858,77380587593330983257514152),(860,224307217989731),(861,222108194734179),(862,3318109),(863,29017651170518961356374044),(868,1867817),(869,1955562061586669551620),(870,1955562061588078952454),(871,8412530547011919970441),(872,391848905400557599),(879,1040455772025577638),(941,15436906664),(942,126458870956128),(950,1040432130377392215),(996,35737819144221),(998,8389378110),(999,68725785419807),(1000,51682885672982),(1002,6308913214),(1003,436896997308620825),(1004,46733204037657),(1005,46732935602201),(1006,382835107532316694),(1007,68725986746399),(1008,2028384578034299038793861311807492),(1009,131401304367238),(1010,130857387319462),(1012,47832447229983),(1014,68009604521225754697244822),(1015,51682885394454),(1016,959353042293014660),(1018,34088551882774),(1020,864796143829500051),(1021,563003285574426644),(1022,99516071190662),(1023,1024092),(1024,87421443301508),(1026,47834460512287),(1027,1153060609405583580),(1029,8302025742199402438809),(1030,65287639638491247896166430),(1031,119307280056404),(1032,119307280056406),(1033,968378385771675798),(1034,8389509214),(1035,60479448473622),(1037,8389509182),(1039,68725785501751),(1040,126459139850336),(1041,869283249036443676),(1042,106115355779241),(1043,30240126828564),(1044,60478978252825),(1046,117108257234996),(1047,84122639433780),(1048,3320765255823988736044),(1049,117110136283270),(1050,990910129817165977),(1051,855784545856987271),(1052,59848580340445931772117127),(1054,121510330744989),(1055,131956697399320),(1056,855784546259771542),(1057,9297843613625530097688),(1058,725163659088871452),(1059,47834460618772),(1060,68010047053911997807755400),(1061,8302007728899599098006),(1063,6308741171),(1064,1139534415481462938),(1065,77380587521269540660576461),(1066,46733808001044),(1067,105015575634078),(1069,9445818464105330647209),(1070,292763115857379348),(1072,968358042658717828),(1073,118207768879236),(1074,689133764974657566),(1075,968374537145335958),(1076,100615582834820),(1077,1085473624411127944),(1078,4362526752),(1079,3691421716),(1080,68727664812061),(1081,1024108),(1082,1941629),(1084,35737819299878),(1085,86321931657350),(1086,7969714102104837128325),(1087,76171182104325591294902436),(1088,53332153090118),(1090,711652310518341665),(1091,33854018585810625662386222),(1092,423386199231766535),(1093,35737349390367),(1095,31133160660864922755940356),(1096,16980025518),(1097,3691421732),(1098,1966121),(1099,100617461989524),(1100,34088551882790),(1102,1108009767241474226),(1103,9076662876011016405140),(1104,100617327853740),(1105,8389492828),(1106,35737819324454),(1107,9335160511064878760114),(1109,51682885673030),(1110,68727664943149),(1111,106115691176093),(1112,1153027619291390109),(1115,67626139820052),(1116,959367338091946117),(1117,116562259910788),(1118,9076816018191838306482),(1119,201764276387884),(1120,1085498366040080493),(1121,563017029335531597),(1122,824258248953725061),(1123,127005875298344),(1124,127004800630824),(1126,1040433780048076967),(1127,1040384846075535415),(1128,382836208453320729),(1129,125350030385157),(1130,1031448573710205077),(1132,12953493678),(1133,12148129949),(1134,68725651447876),(1135,436895897662758932),(1136,85772108210197),(1137,382835108740366361),(1138,3136194219649335025689),(1139,1884273),(1140,139103590695085),(1141,108311895253074),(1142,436895898602283028),(1143,864776896871931929),(1144,436900846605959197),(1145,563003286043729945),(1146,131955623100457),(1148,1031448573240713380),(1150,36876370028337545041420332),(1152,30240126844950),(1153,14362091615),(1154,972894631594459229),(1155,139103053717710),(1157,117112149426308),(1158,1031448573777313925),(1159,47833453846550),(1161,238708374114467845),(1163,62870636653085369849487502),(1164,85770296369245),(1166,72845455256526777146785932),(1167,8449599696438547423365),(1168,63475357754257671850197139),(1169,959367336615452819),(1171,720660062952030231),(1172,46732801359901),(1173,436900847075713053),(1174,1135012671294636187),(1175,33854018585804027250196524),(1176,999917329071923353),(1177,67626274054214),(1178,76169411045732989051043988),(1179,972895731307806868),(1180,68725315739679),(1181,1153054011731583152),(1182,113260906135695),(1183,9445602264933125587089),(1184,1966310),(1185,562996688168656916),(1186,9335092933426941239446),(1187,68727060881502),(1188,74357239914028594649227462),(1189,972895730301067411),(1190,118209782145156),(1191,79167588868105),(1192,12953436317),(1193,1107994922022486151),(1194,131957435981998),(1195,4095641104608263618604),(1196,1071983720276615343),(1197,972869339471618183),(1198,7969808689242353901701),(1199,68725315657759),(1200,9445746381770603176093),(1201,132504104607901),(1202,1085491218207924381),(1203,77379554463065167451390111),(1204,77380144799408473029337248),(1205,77379554476576516559077533),(1206,8389533797),(1207,1040384846075510839),(1210,972865490711134341),(1212,1153027619626934417),(1215,1040432131183337631),(1216,9076811516241478590614),(1218,1884201),(1219,1108012517093875847),(1220,7969952822025031950489),(1221,124806717800596),(1222,1040457420286337199),(1223,68725986549789),(1224,8389304349),(1225,8302021240249378193558),(1228,16107995304),(1229,1040432131183132807),(1230,9445818439364641202336),(1231,549700692145356836058130727057),(1232,562997787881611284),(1233,1135012670959091868),(1234,1031423832416747653),(1235,1107986125795221654),(1236,1040435979809628310),(1237,99517749108884),(1239,9445602261084432236694),(1240,562997787881611289),(1242,9335065929974743187604),(1243,16980123822),(1244,138550546129052),(1246,7969952822021810364549),(1247,9113664467040757555333),(1250,7896021713497137275014),(1251,68725315715103),(1252,1867889),(1253,1139529467276009619),(1254,77380144799411771899838671),(1256,9445872482560169549984),(1257,1139534413736370321),(1258,7047444454062500708488),(1259,309515236103133249538357248004),(1260,46733808017428),(1261,68725651185684),(1262,1787959290313760772),(1264,968373436358566035),(1265,25993897505195122300600324),(1266,47832917008403),(1267,34088551653395),(1268,968380035039142047),(1269,247715573772001288),(1270,382823562593116179),(1271,391851654649405465),(1274,508960090381459488),(1275,6308716575),(1276,30240126787609),(1277,8389361723),(1278,118208171532420),(1279,8187682863),(1282,990910129817288852),(1283,67076719501344),(1284,4362559520),(1285,108312969494662),(1286,35738087587871),(1287,74357461157846294518423702),(1288,53332488224799),(1289,563000535318634528),(1290,968378385771700374),(1291,8117535783463230546077),(1293,7674638256168252850309),(1294,7382483003),(1295,72845418376549429549342860),(1296,8892371093253319286929),(1297,33853944789827131569438764),(1298,32946549363266367393218604),(1299,1819489987478298665),(1300,1085494518957400239),(1301,8191327264458147291268),(1302,28413077526199610064093228),(1304,8412688192243149996164),(1306,9076883578782177681577),(1307,222657614962764),(1308,217709812637772),(1310,563003286044188704),(1311,563003286043754525),(1312,132504104681649),(1313,9297978721614351212598),(1314,16980279383),(1315,8523395679932774531204),(1316,72845455265533977341075596),(1317,53198639737299335484866695),(1318,7895918079571503816727),(1319,423386197420032007),(1320,60477300727830),(1321,436893149621911583),(1322,1107991623487627433),(1323,123709890928846),(1324,14315177864286972772396),(1327,9445818464105330647185),(1329,9445872513900143747292),(1330,4381525415373278522137955332702352),(1331,1139543209829392544),(1332,609136020865042665328319053961),(1333,1031432077814243420),(1334,1085493418036592804),(1335,9445818459157528420528),(1336,1031448573777092741),(1338,1966248),(1339,855784546259615879),(1340,8389402653),(1341,7969808679346279424133),(1342,57430433512784046031290513),(1343,126458804101254),(1344,972864940955279495),(1345,972865490711117959),(1346,1031432078955454612),(1348,129757876101284),(1349,129757876101316),(1350,824246153117843588),(1351,100615985488004),(1352,7969961830873688367239),(1353,3763487110841554223108),(1354,1031423832416821381),(1356,391858252256043033),(1357,9224480049372071608498),(1358,35737819324438),(1359,990910679573217413),(1360,436899746758762521),(1362,436884899660742676),(1363,436895897662758937),(1365,53330676473885),(1367,8523368657784919343254),(1368,7969862721992052097172),(1369,14647165178680061501444),(1370,9076770979996205965462),(1372,972894631594926228),(1374,549493036112338997),(1376,8302007727800557535380),(1377,9076798002144061571207),(1378,8191327264457945718919),(1379,74357461301979076927676551),(1380,1139543212245663908),(1382,563003285574262839),(1384,3505273228957730586668),(1385,1139528917520195737),(1386,30239925461014),(1387,436900847075713049),(1389,35738288889881),(1390,4362330137),(1392,968373436022988947),(1393,990910679572709523),(1394,127008962543780),(1395,4362526768),(1397,9445872495206566863053),(1398,77379554490087314971697305),(1399,391848905400557593),(1400,138554573168844),(1401,9076798003793396162695),(1402,72845344589573134576918664),(1403,129757741613093),(1405,9076798003793396162710),(1406,7932955736241568268438),(1408,8892371092701952942230),(1409,959366238378950809),(1410,972885831676248197),(1411,12012920852),(1412,8302025743848535490655),(1413,4362330141),(1415,8301741982433502462088),(1416,1031424932129874068),(1417,423386197419933718),(1418,131957436039345),(1421,1040435979809603750),(1422,47834460635158),(1426,711647912471830561),(1427,1842018980395655174),(1428,68725986992196),(1429,123709689569425),(1431,391858251249369095),(1434,14462751817976295047214),(1436,792726454291062919),(1437,1031424932129742981),(1438,869295345141883030),(1439,47833118138393),(1441,72846082459332233862955144),(1443,116010624778388),(1444,815248301188522150),(1445,9445746381771072995481),(1446,68726859505751),(1447,106115691372716),(1448,130618134431408136),(1449,8523413693229625057414),(1451,3468379737510098706453),(1452,1085491219885859020),(1454,1022438075987951764),(1455,6510092319),(1456,436899747228819481),(1457,1071983720276738231),(1459,7969754636150751002757),(1460,116561924366501),(1461,9445818463006959968432),(1462,1139543211977056432),(1463,77380144799411771630887057),(1464,1139534415213011092),(1465,8302007727800892760212),(1466,1884328),(1467,83572547723273),(1468,454892702778163205),(1469,121510263562405),(1470,633893310382813301946463813784),(1471,761192459464155268),(1472,391843405828882440),(1474,954862087519248519),(1475,1040455223410417817),(1476,47832447107091),(1477,15717068780757343856017412),(1478,8301994206003069091976),(1483,1071983717189468310),(1484,72846303851796762539057302),(1485,1966308),(1486,60479649800254),(1487,563003286044024861),(1488,30240126918694),(1489,56628540252207),(1490,999917878961954963),(1491,96768366002309),(1493,7822239241351682293785),(1494,77379554481079565961142425),(1496,67103352950438941372235908),(1497,30225101070441715888963590),(1499,1783478785128718412),(1500,13503521126143398363185),(1501,391847256133115929),(1502,47834258989081),(1504,117661570228361),(1505,5192853998051469872759626200776862),(1507,1108016365720846471),(1508,3763541157889266212870),(1509,9076766458802244731033),(1510,972865490711109768),(1511,45944493992313765820006417),(1512,139625333820366856),(1513,8301994206003068993669),(1514,7969952794534355206277),(1515,77379554481080115716956305),(1516,423386197419933721),(1517,436896997308817433),(1519,391843405828792327),(1520,8707894651362471149736),(1521,549493036447842323),(1524,968391028141875336),(1525,7969961814378463568008),(1526,549705528586604144961552375943),(1527,28715308994614063085436932),(1529,51681207705638),(1530,1139534415213011077),(1531,8302007711304795758728),(1532,855784545655709849),(1534,968380035039019167),(1535,815244452427931781),(1538,30225285519868054475153412),(1539,68726725238869),(1540,126457663250599),(1542,68916889258320926755881092),(1543,53332018634781),(1545,55528894382121),(1546,2089231806845364757556692634509333),(1547,17531453733450004876681220),(1548,3959857188),(1549,67077122302031),(1550,8302003224201131188381),(1551,200664764760108),(1552,1842020078028251140),(1553,8389492795),(1555,108307734503444),(1556,12818325536),(1557,222105711403052),(1559,563017029469773901),(1561,2398355982999265624105),(1563,391835709247488007),(1564,8389255239),(1565,68725315878991),(1566,131953609588777),(1567,8389353557),(1568,68727664844845),(1569,123709890871453),(1570,9076667379610442629270),(1571,29140078370836),(1572,224308627095628),(1574,6308716599),(1576,3763586205431351590988),(1578,1783494178157273166),(1579,139103052759068),(1581,1783461190794838047),(1582,423386199433338905),(1584,1040457421158785193),(1586,824242854582960260),(1593,8254824484),(1594,8892344059559182409887),(1595,1085493419445690537),(1597,247607655189279776114624053254),(1599,68725651185700),(1600,9445818463005819134127),(1601,53199193144132843315757192),(1602,144128933447737351),(1604,6678405983748827086872),(1608,62870599701049876713406600),(1611,1040435979809603753),(1612,6235720160275651002503),(1613,1139534413736255647),(1614,1040432131384664214),(1615,1842018978516606982),(1617,824254950418931862),(1618,1013432526336262303),(1621,59926940893229),(1622,222109738344513),(1623,1819522976316923948),(1624,76473450434700800018735264),(1625,8187813935),(1626,8892344059558377021597),(1628,16980123676),(1630,8302007711304795758740),(1631,9076879075184429351078),(1634,7822243731756700311687),(1635,58035486812987758201766036),(1636,127004733988935),(1638,9076883578784056729766),(1639,1013429776953229457),(1646,8449626715836214706308),(1648,1112515016270454948),(1649,12483657775),(1651,67074370428967),(1653,139103322218702),(1654,382835107867820037),(1655,1035927981732978822),(1656,8486322021958314688646),(1657,7121267464103099867286),(1658,33853944789819433645621292),(1660,594281042772498319145079922838),(1662,77380144799410672119685280),(1664,66499000473372251483439244),(1665,67102135271650004401569934),(1666,9335137994716412084388),(1671,117661570228367),(1674,16980123700),(1675,633893310382786279245698236509),(1677,53198971810221708677349513),(1678,125359359328352),(1679,131956697989216),(1681,106113677860960),(1687,9445602261084432228505),(1688,83015275585556),(1694,46732935602205),(1695,29140413947945),(1698,123709085573136),(1699,8892371100950370640041),(1702,238718270792957957),(1703,65287897906426778783719557),(1704,98966516178965),(1706,1867944),(1707,125355601149982),(1709,124807321936022),(1712,1884261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2680955,get4 s2680955 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2680955 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d425c832d014d 0x1e4426f861f08be 0x6340bd84df0a8a 0x5ee196817e814f) (w 0xd345a78a0f04d1 0x5f4058849507b2 0x2ae0bd800d0156 0x21441f181e903e6)) (q (w 0x2c628f84630c1e 0x118c30783e30155 0x26da055c51f10a2 0x1f9457e417b8106) (w 0xf640bd808d0fc6 0x5040d784950092 0x118c30783e3070e 0x1241a780aa8093))) (q (q (w 0x1a0c3c980b10a3e 0x1d5419588f48093 0xd242ee89b6811b 0x4ec1a68c448157) (w 0x1eb2058c2ef0c1e 0x2c40bdc7570b1a 0x16343d140b18cfe 0x3ec4da417d8eaa)) (q (w 0x3ee22e849717ea 0x2c40be834f02f6 0x1992058c3490cfe 0x125c5fa8a2b0a46) (w 0x1ad43d8417b88ba 0x1240bd87570b1e 0x2c43c8864709d6 0x5ec3c940b18cfe)))) (q (q (q (w 0x5ee33f80490c8e 0x1eb405880ab0339 0xc6a055c17b0cfe 0x3ec177813b0746) (w 0x183c1a4896113a2 0x1e4405886470156 0xe8c42089b68157 0x3ee32380b193a2)) (q (w 0x5ee5d3806f04b9 0x50c1d389b7045e 0x191c4e889d301f6 0x3ec0d080aa81f7) (w 0x1d4a0becd5501f7 0xdf42dd417f96ee 0x29d43368b74831b 0x3ec234817d033b))) (q (q (w 0x1745e840ab8156 0x23604680aa81f7 0x1d5c2c7832b0f61 0x4d4297417d8156) (w 0x9444db8d2f135e 0x7e402486470a8a 0xc40840498156 0x14c44e88049011a)) (q (w 0x23605581f90c8e 0x2ac046849d0091 0x2744001817c8093 0x1e7c05581f90c8e) (w 0x23602484eb148a 0x23424d813514c9 0x13cc4e889d30692 0x2ac0fc804909d6))))) (q (q (q (q (w 0x180c2c140498c8e 0xf92046c60b0916 0x6746aa40ab8832 0x5f20cec46902fb) (w 0x2bac226417d89d6 0x147c6678791089e 0x5f45d6854504a2 0x126c0fc8647033a)) (q (w 0x110c010807c82fb 0x26dc2e1814513aa 0xeac1a78169069a 0x7e432382d300da) (w 0xf644c983e480fb 0x9740858b8502ae 0x9941a4849b0b4e 0xa841a7829904ce))) (q (q (w 0x5f432382bd0756 0x137c1f2410b83f2 0x1f4085844d175a 0x1f6323817d0936) (w 0xa8414c85fd0af5 0x7e432382bd0756 0x11944038a690c6e 0xfdc0808129179a)) (q (w 0x1f42778bad15d6 0x191c1a7849b0692 0x218203ec1f902fa 0x126c03e81631506) (w 0x845b3407d83f2 0x191c15e829900fa 0x860be849b03f2 0x26da03ec51f014d)))) (q (q (q (w 0xa6412a40218042 0x1ac5b3802b057a 0x4cc094800f136e 0x148c2a48419091a) (w 0x126c0fc817d0042 0x41456a40218c8e 0x29e0978ab08057 0x2ac2080c7931022)) (q (w 0x42e64c8b670aa2 0x162c0c186b91579 0x1dc40a2c6150b0e 0x354465a8cf30f36) (w 0x1cf464d879d05ea 0x31d45cd415788a2 0x4940ab87650afa 0xce446641578e7a))) (q (q (w 0xb2463a8bff1282 0x5143cd417d80d6 0x5f43b28d51196a 0x1ac0af812d0ee2) (w 0x203c2288157001e 0x3264080879d0216 0x1cf40f180b51936 0x1202080c70b0f2a)) (q (w 0x53a085c8151992 0x2620a2c1530026 0xd341c1409983f6 0x131c274847482af) (w 0x262c486417d87ca 0x3dc20b419d8432 0x6be0e9839c833f 0x99e3ba80030ee5)))))) (q (q (q (q (q (w 0x8f434d82a1172d 0xbb4520429984ca 0x7a431042c98756 0x17ac112856885a7) (w 0x89617f82fb03fe 0xcae00180890f41 0x1afa196c5a11511 0x1aac28e43a787e2)) (q (w 0x24c453f849087b3 0x126422e860f026a 0x2fc069812087c7 0xb5412b40bf85ba) (w 0xfde1ba8a1c8243 0x151220bc4ed08f9 0x13742a243f587ea 0x67a227c51f089b))) (q (q (w 0x144c444419f89da 0x2e426c865b08ae 0x1af406380cb0186 0x122e0a0899e88fb) (w 0x137e24d812f1095 0x15fc2bc829d0b99 0x13be2f5862c853b 0x21a20bc49d082d)) (q (w 0x2b0a043c52703c6 0x147c561451d8a46 0x19242238bd68a5f 0x160e0748b0e8afb) (w 0x158227dc3cd09f5 0xb0c4a845a78b46 0x16ee2948afa8587 0x131a2e1c8a11889)))) (q (q (q (w 0x291c24884ad0842 0x25222eac60b08ba 0x12422eec60b079a 0x182c1e982391672) (w 0x18de2748cfc8c43 0x1b7a332c26f073d 0x30c17f466d8a9e 0x18460eb86108cef)) (q (w 0x2bea341c92d0331 0x14a426346858a3e 0x1a560128cf08a53 0x105a355c4e508ed) (w 0xd24578441781d6 0x1ade2928bb08d6b 0x5a423b80251215 0x7bc27684171506))) (q (q (w 0x124609484908d73 0x1e235fc3b71581 0x23a03cc3e109e2 0xca41c942a38546) (w 0x1b064fe8a468727 0x2602361c1b313d5 0x2a42363c60f0282 0x11141f246d387a6)) (q (w 0x1b964b188b0888b 0x1892373c5090f99 0xcde19b8609096e 0x2a424784b30c11) (w 0x2b430440a5814a 0x11dc23c84af0baa 0x153c305845d014a 0x2a630584fa814b))))) (q (q (q (q (w 0x131c056c5a31515 0x29600580a4891f 0x228a151c4290545 0x18fa214c46d0ab2) (w 0x12be1bd810f0316 0x14ea00dc01b0d3d 0x5ba259c511037a 0x1444257418b8316)) (q (w 0x12de267863e895f 0x2aba245c1d90915 0x4ec18e44cf87a6 0x26f227dc60f05de) (w 0x3ac42445d581de 0x1ba627483e48c4b 0x18da378c51115ad 0x139468046f38c92))) (q (q (w 0x1c061de8a048deb 0x7bc00580e700f1 0xa41ff83be80f3 0x1c94074870a87ff) (w 0x16143d147038eca 0xca413a82948e2b 0x31c00a8826852b 0x5fc0a8471d9226)) (q (w 0x1c3c061872882ff 0x41c08686548e3f 0xdbc1b28658820f 0xdbe233862286cb) (w 0x8f44ac82a10641 0x2bc4d442a18c1a 0x4ec1eb44678652 0x1834233889c8277)))) (q (q (q (w 0x158a233c2e70a9e 0x9a410bc21704fa 0x188e233854f047a 0x85c134813b0541) (w 0x188c36f857b0846 0x153c306800d08ce 0x23544d2413b85ce 0x153c10b44678432)) (q (w 0x9044a986de842f 0x3c173854f0c1a 0xb9c2a784670276 0x131c2d383e488cf) (w 0xc84199860908be 0xb9c2bb83d7009a 0x153c514869d04d2 0xc862e2860d08ce))) (q (q (w 0x904199c219001d 0x169e486800e8aef 0x15fc2bbc2410aee 0x119c2a7813b0642) (w 0x8642d343218c1a 0x15dc2bd45a7801e 0x1834233813b0a9e 0x13415089548aef)) (q (w 0x153c2d382410dbe 0x15dc233813b05ce 0x19c2150c5770642 0x16c2190c60d07a6) (w 0x158c1f283410b8a 0x153c0078a0b0776 0x119c199856488cf 0x8f410b8269117a))))))) (q (q (q (q (q (q (w 0xb9c306857f0af2 0x153c15083210276 0x333431885b08667 0x118c1348609047a) (w 0x158c1dd83e5117a 0x85c00782190aca 0xc8409d82e70c1a 0xa8419983cd0a9e)) (q (w 0x85e23188a68277 0x266a150c1311335 0x6fc3a143338286 0x24a439444678dfa) (w 0x221a2bbc79f0ece 0xa142e98413094a 0xfc41cc863f0c7a 0x169e3ff86150c56))) (q (q (w 0x2892139c2ed04e5 0xe7c1cd862f0506 0xa1a2d8ca1313f6 0x1cfa143c3cb0d0e) (w 0x30c5a845d38802 0x2a2c5bd832c8c13 0x45c08c46238b42 0x2ee414088be8233)) (q (w 0xe64137862a8cb3 0x1f3414788148733 0x1a1e29286c68ce3 0x672126c1e70499) (w 0x118c297419d81f2 0x124623284908a5f 0xa1a312c49d0c49 0x1924333403d807a)))) (q (q (q (w 0x5fe0a4817e850f 0x2d220c2c02d0309 0x17941c08b4f104a 0x70c58e4381846e) (w 0x114423783ed02a2 0x309c11241c3908e 0x2bda1f6c0cb044b 0x11ac3178c7f0b26)) (q (w 0x6c237446b875a 0xa4c121401b88da 0x6a121c5e10af6 0x198a2f0cc2f1876) (w 0x230a08cc36d0232 0x13842af45e58bd6 0x1a2c05189568abf 0x15a2051c6a9195e))) (q (q (w 0x21d41098b1111d6 0x16462c888148c5f 0x2ec18785e5111d 0x2c7402f85710192) (w 0x17e08b8451187e 0x169c315859d1855 0x10a400d40bb8c2a 0x327c1d988468853)) (q (w 0x236a2b8c1151842 0x10aa2f2c60d146a 0x236c3b2442b8876 0x822333c2dd0cc7) (w 0x19d43548c5502d6 0x17cc1ba86bb0d66 0x8cc5c486670616 0x15ac2a984510442))))) (q (q (q (q (w 0x1dc44af87250c2a 0x153c53a847f16a6 0xc3ce89411736 0x82662885f282d7) (w 0x994630821310fd 0x82416e86670eca 0x1dc40b5810b0a26 0x154c53a847f16a6)) (q (w 0x25042b58b9b0a9e 0x185461789910e4a 0x1144001879d1876 0x31841098cdc82d7) (w 0x4f467c46678a9e 0x82416d82dd0ee2 0x144c39e86670eca 0x2411c810b0a32))) (q (q (w 0x18546178c3b02d6 0x25043ce85530ad6 0xc2348a751736 0x11fc6a3416b88a2) (w 0x1b1e28986a88ceb 0x19d60b586750ee1 0x1aec0858c3b0d8d 0x114430a8c2f0be6)) (q (w 0xc3ce46bb8ad6 0x8e42a986bb0d8f 0x199c3b2867505ba 0x1cd2004c00908d2) (w 0x640098bed049e 0xa2c1ce86550362 0x196408186ad04fe 0x5bc1cc85b5125e)))) (q (q (q (w 0xc1c018856b06da 0x144c10482e30c2a 0x42c61d8c2f09fe 0x20142b584510c2a) (w 0x173c3c0836d13ca 0x40e001879d02d6 0x5ac3b282870e79 0x82416e81030ccf)) (q (w 0x154c2b5810b0a26 0x114461d8615185e 0xc004879d12be 0x275c06986668207) (w 0x30ec30a8c2f0062 0xc3ce895f08a2 0x93c1c787348ceb 0xe7400c80130362))) (q (q (w 0xb8c35686590caa 0xe6443c84ff0a26 0x1e041b6881f02de 0x11c11f8b890cea) (w 0x173c08182210096 0x154c018856b02d6 0x114461d8615185e 0x243ce895f060e)) (q (w 0xc2412740138006 0x2c7400e8017144e 0x2f244eb87810d52 0xb8c17287530cce) (w 0x11bc261820905ba 0x15ac4af8013108e 0x185461785530062 0xc004879d1876)))))) (q (q (q (q (q (w 0x4ec3b2400988a2 0x1e7200ec7710027 0x11e00e8003044a 0x1b8c25b851307b9) (w 0x740238b270207 0x18546178c3b0012 0x15ac0b585cf08a2 0x26001879d0062)) (q (w 0x11e6aa80b51931 0x234c2aa84e30ca9 0x1c2c0ee8047108e 0x2c7426a85710e4a) (w 0x2f2421486ad07ba 0x1464289873d0f2e 0x1854617810b1876 0x246aa879d0472))) (q (q (w 0x15ac22880030062 0x19540508b1c8013 0x1dc2023c6ad1792 0x11fc082811d1602) (w 0x1564439410b9aaa 0xc3ce8797108e 0x40405d8780823b 0x1e0430d87708177)) (q (w 0x2df43b286490bca 0xf0c05d81490196 0x11a423f810b163a 0x12ec35487971aaa) (w 0x135439281dd023a 0x13fc28c873d0852 0x1854617856b0076 0xc3ce8c3b187e)))) (q (q (q (w 0x2ee298816b08a2 0x463088011001d 0x327c58e870b1716 0x47405d8bc9164e) (w 0x13fc28c87250e7a 0xec1ee84bb09aa 0x242b58c3f0852 0x1e7461d8615185e)) (q (w 0x5ca05dc4510006 0x4b4514810184d6 0x2af443987710b3e 0x1c9406a88450e7a) (w 0x146442385ef0daa 0x1a2c33484d509fe 0x6c01d869f0412 0x185461d8c2f0206))) (q (q (w 0x11442988c3f0e16 0x154c2b5816b0b9e 0x400280bb0a9e 0x10a43248d168037) (w 0x46427f8c2f0f02 0x743e881b10c2a 0xf1c0658153187e 0x45458e81c3006e)) (q (w 0x11fc002801b0292 0x154c0b5845108d2 0x89400e40058176 0x2f241ee8a99193e) (w 0x30fc30a8c3b185e 0x1405d856b08a2 0x1c94008873c8037 0x135427f8519008e))))) (q (q (q (q (w 0x10a401d82090976 0x1c2c30a8c3b185e 0x1144002801b187e 0x2ec2a980090ad6) (w 0x266248102800b 0x1600180050f39 0x1dc431783ed0ec9 0x3f44c28b7500be)) (q (w 0xc3ce84510f32 0x4040514011800a 0xb4c09687811946 0x1cf40ee84ff16ea) (w 0x1c943cc85910a32 0x1854617842909aa 0x173c6b08c3f1876 0xc3ce845102d6))) (q (q (w 0x6e008870b000a 0x7616e818305f5 0x2a1464c8695001d 0x743b287030426) (w 0x1c2c308801b0ee2 0x1c9439e81dd0022 0x12ec26a84ff0a32 0x30fc214859107ba)) (q (w 0x18546178c3b0f32 0x145ba80fd0f3a 0x224a002c00308a2 0x3552008c87304e2) (w 0x18b200dcb9b05aa 0x9944d1401d8992 0x185c252862c808f 0x28e00187a280bf)))) (q (q (q (w 0x2d3c18c40bb8f5a 0x1e0c002878481ab 0x40e099800e8203 0x90a085c0e315c5) (w 0x182c10c82131176 0x4665458a890a9e 0x47629283f512cd 0x25d40b380450d6d)) (q (w 0x4bc26f849b03c6 0xc04487a4808b 0x102c20488148277 0xef45ae856482e7) (w 0x31dc1344183842a 0xe6a0e1cd5b1082 0x241c2244209837e 0x178c32285df083a))) (q (q (w 0x2dd416a80fd0b42 0x148422642259282 0x73c15c828c847f 0x5d427084b88487) (w 0xce44128256849f 0x15d440b42e58426 0xe3e16a83aa8613 0x195432e8bb70761)) (q (w 0x137440543c7800e 0x8c5a343ed88be 0x219a078c0f10baa 0x8dc22543f585ce) (w 0x107628486708817 0x9ea214c90f0619 0x704508427b85a2 0x1126400816285a3)))))))) (q (q (q (q (q (q (q (w 0x2472225c66510e5 0x1344550444d80ea 0x12e62d8853c894b 0x18a2270c145111d) (w 0xfae266853707d6 0x1f5c08884bd09c1 0x121a270c50b037a 0x30e444344e38222)) (q (w 0x156602182448aab 0x2f622aac4570aa9 0x1d922b8c1170c72 0xce43b2459191b2) (w 0x137626e8b588673 0xf922d8c0890f39 0x1a7228ec52f0a3a 0x125c227452f8a9e))) (q (q (w 0x178e3218852889f 0x28a2f7c5f9113d 0xb0c64140a38112 0x2b343e042c392a2) (w 0x29f44a846118146 0x1e4a0c9c1d90326 0x123c1f2462f8112 0x1966267800e8c73)) (q (w 0x133a333c1290d09 0xb9c58146698266 0x142461d803a8ceb 0x1a2e2ba8bda8077) (w 0x1dc234ac0f50fe1 0x142451e469d90de 0x93e290824e8d3f 0x16fc11482810521)))) (q (q (q (w 0x1e9a114c3790512 0x1512144c0890006 0x1a82148c1f309da 0x228c2ae83ef87de) (w 0x34c23681ab18fe 0x132400e89db0bd2 0x89c5d0446d85ba 0xf9c0898bee844f)) (q (w 0x55422a8453002e 0x2a9c478814f0a7a 0x71c26580c511da 0x3461c080d0818b) (w 0xf9e24984d109dd 0x101c01b84e11525 0x69c3eb853b07d2 0x6f40a281530a16))) (q (q (w 0x69e28888f0806f 0x2962068c0d11331 0x21cc102864f07e2 0x19dc61b87ff188e) (w 0xb8410187650186 0x2f8a229c4930cee 0x26e42e1445585c2 0x132e5a7860f142a)) (q (w 0x138639480050e4d 0x1060218041062d 0x13be3d780050f49 0x3f204cc2d90131) (w 0x19245ba82d514de 0x19245e1464f8882 0x13a422083e107be 0x1d4c5bb81528cef))))) (q (q (q (q (w 0x8dc68d46a18e16 0xb54580840b8816 0x7ec38581110d42 0x193c33b81b103f2) (w 0x297a327c7930e7a 0x259439246778c92 0x19dc37b8b770c12 0x13fc38588150b6a)) (q (w 0x26742a3849d0eca 0xb4c0f487530c6e 0x1243ce86490c9e 0x13a63cd84e90882) (w 0x7ec0d88b010d41 0x1c2c0f4873d0222 0x1d92327c79303f2 0xab42c84677855a))) (q (q (w 0xb9407e46b7967a 0x1adc33b8a55062a 0x102a172c70b16ea 0xb94350864f05aa) (w 0x1c2c392873d0222 0x7e40f981e903f6 0x2d3a172c7930362 0x8dc1d5812104ee)) (q (w 0xab439e412185aa 0xb2458d42ad870e 0x1d944b28725055a 0x1e4c3858649133a) (w 0xe1c4e3873c855b 0x30e449742c986c2 0x102e2298724862b 0x8f4090875312a2)))) (q (q (q (w 0x26743b2870b055a 0x1243ce87930c92 0x662090c79b05ca 0x3c05a847b0052) (w 0x6b4082813d02fe 0x1824392892302ea 0x151c22386f716ee 0x1d9416985210ea6)) (q (w 0x117c3858649133a 0x20a42b684868053 0x16aa0bac1110a32 0x13b401483e50876) (w 0xb4c3a9840b0c92 0x4843cc81750e7a 0x1243ce870b0592 0xb944ce87650f26))) (q (q (w 0xa63cd864909d2 0x17dc4df8be11819 0x124164879c8243 0x170c54f886882eb) (w 0xf942ed845f0242 0x11a440786070a96 0x1244b289b90a62 0xeac167838f133a)) (q (w 0x2d8c36441218c92 0x1524213842116ea 0x1d4c0908a570876 0xa44078175071e) (w 0x14c43c984e905ca 0xa6234879b0c92 0x25a431b844f07c9 0x2a7c0074121892e)))))) (q (q (q (q (q (w 0x295c1f2851f174a 0x117424b860f0a3a 0x108c42d8b7482eb 0x10ec29185dd06a6) (w 0x117424b860f02ea 0x8dc0bd41758c92 0x355416a80fd0c42 0x5d41ef83e102fa)) (q (w 0x117409081f903f6 0x1e6c3248029092e 0x5d625d87fe8053 0x1e7421d85230a8e) (w 0x1e4400287930092 0x5ee3cd86490052 0x6e424a87ed0e79 0x2ddc0bf8155020a))) (q (q (w 0x118c2af84470dee 0x1c2c324825307ca 0x1bda0bfc75303e6 0x24ea11bc70b179e) (w 0x1cf42da823705b2 0x147c292881507ca 0x1d4c324817f09fe 0x111c2af83e482ff)) (q (w 0x1cf427f823704a6 0x5fc1b083870f9a 0x1d4c3b280cb02f6 0x19240f98961133a) (w 0x183c024879d0f36 0x1e4438580050f26 0x26443ce417b8052 0x5ec39287910092)))) (q (q (q (w 0x9f45b5417b8052 0x1a1426583e5059e 0x259409a849b12d2 0x1e4c307817b03f2) (w 0x19240148791000a 0x1c92014c79b0092 0x69c39e417b9322 0x1e7453383430362)) (q (w 0x1ffa0bfc72502f6 0x8de3ce81a78992 0x1e540bf81ed14ce 0x120a0bfc79b0052) (w 0x2d3424383eb0aaa 0x4b43c98657083a 0xd2c1168105026a 0x1e542b58a790e4a))) (q (q (w 0x299c3ce86150052 0xe8c18b422d8f36 0x8f6434800f0482 0x117409a85d502c9) (w 0x906077862f0932 0x90413ec98f0f39 0x78439e823d0483 0x1e7211ec1ed0e4a)) (q (w 0x1c45f4862f14f2 0x8f4005800d094e 0x8b40f681f50e4a 0x5fc3c880290f2a) (w 0x29e44db879c801b 0x7b43928795070a 0x3c41b8b7483eb 0x904434831b05de))))) (q (q (q (q (w 0x7b439281e10e7a 0x183c317827c845b 0x1c940f0873d045a 0x1e443ca81f503da) (w 0x8b60068b7483eb 0xcec0c188690385 0x12ec268872501d6 0x1e7430a80fd0c5a)) (q (w 0xd2c39241c394ce 0x70c11ecb4f14f2 0x7d4533879d045a 0x1e6c0bf8791001a) (w 0x1d92006c0290f2a 0xd343ce417f868e 0x32e20e1cb4f047a 0x47c3a941f5838e))) (q (q (w 0x55408280330162 0x3fc0fa8645029e 0x1e5438583490eca 0x1ab428784308163) (w 0x1bdc5bb8153020e 0x6c40ed81f10e7a 0x1c9425f84cd0e16 0xa9207fc75309a2)) (q (w 0x307a040c23b0102 0x21cc17d859f05be 0x14342e08814823f 0x21cc13882fe83e3) (w 0x47c0f88a2283eb 0x325c6b041f183ea 0x7c41028753045b 0x21cc17d82ff05b6)))) (q (q (q (w 0x1e7425f84cd0386 0xa43ca879b0162 0x8bc15241f1801a 0x20544a880830b6a) (w 0x744299873d0dee 0x8ee2688725037a 0x1abc2c2850909b5 0x2e42ab82f70be6)) (q (w 0xbe416d822c847b 0x2534409422d847a 0xb6c007810b0946 0x1e5c13882f90306) (w 0x12ec439822d1446 0x134439284c90f22 0x1aa437086ad016a 0x281c1ee865d0062))) (q (q (w 0x18540e182d50476 0x1e743ca84cd097e 0x31c3cd80290162 0x3438581f10172) (w 0x3c3808d548307 0x1e4c086873d1246 0xc402b819102a6 0x1d4c50383dd0cba)) (q (w 0x1bd450f844480af 0xb6403989511492 0x3c0408950845b 0x248c16c85b5045a) (w 0x14cc39e86f7102a 0x3fc02b81bd03a2 0x2d406380b90306 0x1e44392861503e2))))))) (q (q (q (q (q (q (w 0x133426484d1097e 0x2c43ce81c30976 0x1c2c01487950f36 0x1ffc3ce4057801a) (w 0xa43cd80b10103 0x23ca02bc057001a 0x1bc439e89e91206 0x1d941a3872509a2)) (q (w 0x1c2c058879d00ae 0xa43cd8795001a 0x13242688726801b 0x2c61f4841a80af) (w 0x1eaa07fc13b0f5d 0x1a5c1bf41838656 0xdbc1f241c38d12 0xbec05c8bb283e3))) (q (q (w 0x8ee2018792845b 0x18aa11ec3bb07c9 0x1962120c2fb0bd6 0x72c51f4271929a) (w 0x9f65cf87208397 0x1e7211dc23b0f39 0xada152c0030ff6 0x15440b142ad8a02)) (q (w 0xc2c01c80be856f 0x30ca05fc2dd061a 0x40c52342c985ba 0x40c0948a468207) (w 0xb3e288892a8207 0x1aaa169c4c90b29 0xdb416442d988be 0xbde47c8ae485cb)))) (q (q (q (w 0x77c5408a7b056d 0xc2e2648790856f 0x187c22f83011535 0xcae0d0879c8603) (w 0x180219dc1171499 0x153c17b43438832 0x1e0c001878485ef 0xbdc5788562868f)) (q (w 0xc9413f8cbe85ef 0x7c21a4c56b0442 0x2e40a741f185e2 0xd4e655862a85e3) (w 0x34fc43782230d19 0x6843c8422385ba 0x42e276810a86df 0x1ab21c2c4c708e9))) (q (q (w 0x2cbc32a8bb30b36 0x17a430b80bd019a 0x6ac316886f1146 0x101c49940bd85ba) (w 0xda066c0bd0c5a 0x58a01bc4bd0222 0xeaa0d5c0eb0932 0x112c615438f858a)) (q (w 0xee437a83e48747 0x76441e8073140a 0xde28580368777 0x1d920c5c36d0315) (w 0x3dc3b2419f833e 0xf8622085e281ef 0x100e2d084c71515 0x1d92203c46b1651))))) (q (q (q (q (w 0x77c6a740e981d2 0xbae175876483bf 0x8b2205c5f106a5 0x185445682df12da) (w 0x1f542ba8880845b 0x30c42e441b973a 0x9b46394427838a 0x10c6332839f0c56)) (q (w 0x1d921a8c3510ec9 0xc143b2420d841a 0xc7e18f8764860b 0x1d921a2c3450ec9) (w 0x3843b240f381e6 0x37606e876481c3 0x1d92072c0e50ec9 0x3e43b240ed81da))) (q (q (w 0x846108876481f3 0xd7a173c2e70ec9 0xba43b2435f85ea 0xcfe19f876485d3) (w 0x1d921a0c3410ec9 0x8643b242138426 0x86e17a821a8433 0x1d9210fc2f5043d)) (q (w 0x225c3b2435586aa 0xbce17a82f2888b 0x1d92225c9890ec9 0x26ac3b24335866a) (w 0x114e49a8764889f 0x1d92231c8910ec9 0x269c3b2446b913e 0x121e4ae876488eb)))) (q (q (q (w 0x1d92251c9a50ec9 0x262c3b244a7927e 0x13a64f087648997 0x1d92280c9c50ec9) (w 0x285c3b2450b8d9e 0x14762c087648a1f 0x1d9206cc0d90ec9 0x25e43b245499066)) (q (w 0x155640587648aa3 0x1d922abcae10ec9 0x1ff43b2455f952a 0x160658187648adb) (w 0x1d921adc2f506b5 0x20d43b2459b9622 0x5e60bc87648b57 0x1d922e0ca7b0ec9))) (q (q (w 0x22e43b245db8cbe 0x17a617a8baa8bc7 0x1d9230bcb3b0ec9 0x32743b2461f9912) (w 0x193e66387648c43 0x1d9232bcce10ec9 0x6743b241eb83d6 0xa1e1438764833b)) (q (w 0x1d92326c2f50c99 0xbd434145838b06 0x197635a87648cb3 0x1d922f2c5e50ec9) (w 0xbd42bb43818702 0xaee15d87648aef 0x1d921f6c3ed0ec9 0xfd43b241198232)))))) (q (q (q (q (q (w 0x197e5a3876487eb 0x1d92332c8c50ec9 0x19d43b240f181e2 0x34606887648ceb) (w 0x8ea2f7c5ef0ec9 0x14bc3b2423b85ea 0xade15b876485eb 0x2de2180c3010ec9)) (q (w 0x238a1d9c3b310aa 0x54238c4710be2 0x104c1ec4017802e 0x14be30a863d0f9a) (w 0x209a31ec9dd02a1 0xbfa33bc0d30406 0x305a341c0d319da 0x1a5e16e830f0942))) (q (q (w 0x1a5a350c0c71a99 0x80c100889906ea 0x224001873e8403 0x2f626880bc8407) (w 0x2f428380cd0a6d 0xc3a040bd89a2 0x12c40c040cd8e7e 0x125c22e83848303)) (q (w 0x12c624e86b8870b 0x1e8a129c1dd04a5 0xfa435645078b16 0xfa6063814b0caa) (w 0x170229bc58f0019 0x17ec18245c183ee 0x1a5e28d892e8cab 0x18ac355c3f10b3d)))) (q (q (q (w 0x281c418462d8c5a 0x19140ab838e8d6b 0xe3e16d830482af 0x101e264840713b5) (w 0x1aaa35bc0e902d1 0x98460c8c23040a 0x96419d877484c3 0x117e22f83e48677)) (q (w 0x2f645ed8309019d 0xc260638509022e 0x118a355c5931145 0x205a319c6331902) (w 0x205a2dbc5090b6e 0x15ac5ba46b98a12 0xe8e1d1839a8d77 0x1a64241811706fd))) (q (q (w 0x26443800908ae 0x12fc1378a090d69 0x74c659839f099a 0x9be30a87ff0c56) (w 0xdfe28184bf0a71 0x355234cc51113ed 0x111c04846b5877a 0x9b613688928123)) (q (w 0x158c1d681ff08e1 0x2fa238c0cb0ac2 0x26c436340bf8196 0x226401c87f48d9f) (w 0xae16e802a8073 0x53a069c0d30765 0xc1c19d83b38362 0x94429186df83d2))))) (q (q (q (q (w 0x1232370c64709d6 0x1b7c5fa848d8c9a 0x181c37085410832 0x191c275825103e6) (w 0x22438f464d816a 0x11dc22e833b0766 0x9440f981e90c9a 0x191c2758607060e)) (q (w 0x94424b862e84a3 0x11dc20c848c84a3 0x117424b82910a82 0x224387852317ea) (w 0x191c275860704a2 0x944010836e84a3 0x326c53a42918e16 0x151a19dc1e902ae))) (q (q (w 0x13cc0f981b91a8a 0xcec39e85e911ca 0xa443c881a10a46 0x686323830704a2) (w 0x6e619d89f90e79 0xf945cd801b16d9 0x117424b807d02fa 0x6e32380890f26)) (q (w 0x1e4c01081b90e15 0x68400d87910006 0x214417982168007 0xe0018d148037) (w 0x5f61bc8ce71131 0x16e02d865b0345 0x3a0d0cca30cc5 0x6e63a9806900c6)))) (q (q (q (w 0x20fa128c0f50775 0x1042148c4150026 0xbce0b985bd0a2e 0x1dca19dc36d0b4d) (w 0x143ba436f9486 0x29b21bcc7770ee6 0xeaa1d9c3e5047a 0x1dd21d5c2cd03ca)) (q (w 0xe8a1ddc0030092 0x75421a837f0d52 0x17545c687948747 0x117424c882d1462) (w 0x6042ab44118f26 0x16ac007817f0672 0x6064168499014e 0x1ac42568d1509f9))) (q (q (w 0x2a0c0b2866f03f2 0xfec24c882d0266 0x10421fdc5ab066a 0xcd41fd8181077a) (w 0x97c3a944118f26 0x1e440bf817a84bf 0x10462088d150f3a 0xc12109c2130ea5)) (q (w 0x60220ac0dd05d6 0x1e4419a83fb0d6a 0x6062088793034e 0xfee39e82cf0e49) (w 0x6060c08d150f39 0x1e72040cd150101 0x5e40408d150616 0x20620885310302))))))))) (q (q (q (q (q (q (q (q (w 0x1e420bcc5d30ee5 0x10f400f4181800a 0x87423c8ab9098e 0x7e2e083ed0b02) (w 0x5e600281790101 0xb34253829f003e 0x51c28080af0b22 0xd140bf808108fe)) (q (w 0x7e40b18a830672 0x15440bc401f856e 0x7e040801f093a 0x12740788a8300e1) (w 0x202057c1f9171a 0x7e00f80af02f2 0x7e00f828714e9 0x7e00f864914e9))) (q (q (w 0x12742ed80f116fd 0x7c0408181171a 0x2be48c87fe803f 0x1e5468a879d02fe) (w 0xe0407e401f803e 0x1d4a0a3c01f0b36 0x7e00f81470a6e 0x250c3954147905e)) (q (w 0x7c07480b5054a 0x20400284510d8e 0x1960328752803f 0x51a040c2e70541) (w 0x11045d6401f803e 0x3ac258414789e2 0x87612d875282f3 0x19a411280af0f39)))) (q (q (q (w 0x59a057c1330cde 0x2be05781331a46 0x24ba12dc86b0ea5 0xa860b7829f8826) (w 0x1b2a152c5eb109e 0xcc1cd84270506 0x30c0aa814f073e 0x27600c809c8507)) (q (w 0xb9c18c822f0cc5 0x1c6c0f5800e856f 0x7240da86ee83d7 0x1d04002873e859b) (w 0x1d0c0dd87108617 0x70438d4339910a 0x6d41854381839a 0xc2e24e849b09c2))) (q (q (w 0x3c0e480670ddd 0x19c376439b8e36 0xe6c0da81bf001e 0x58c5418169024e) (w 0xb3427040678362 0x256c0b383f500c2 0x19c416856d198a 0x1be2033c1b10616)) (q (w 0x7240dac6fb000a 0xe34327882d09c2 0x11417380610082 0x1860338087072a) (w 0x6d403f883916e9 0x57c41684e10392 0x266c02283d500c2 0x4b40d882e7010e))))) (q (q (q (q (w 0x14408406180ce 0x32f424e87910a62 0x18603380610ada 0xb9c020844f0715) (w 0xe2c32a831e80cf 0x19c00783510046 0x4b42c185ef1242 0x19e03080e9072a)) (q (w 0x1cf2166c0e908d5 0x19c03681b5037e 0x3a40b1849b093a 0x18345ba81b100c2) (w 0x19e0308395059a 0x56c1738487001d 0x6c40338131024e 0xb360c0879280cf))) (q (q (w 0x5a424e815f026a 0x18407481b100ce 0x19e592846680c3 0x3b40e086651a39) (w 0x4c4093800f0c2e 0x7ac6ab40ed80c2 0x19c0768743039a 0x4c4093800f0c2e)) (q (w 0x1e52033c061025a 0x524381406180c2 0x73439240ed839a 0x1b45ba41c180c2) (w 0x6c40af81d50dee 0x19c0e086630c42 0x1c2c030c06101da 0xadc5ba40678376)))) (q (q (q (w 0x19e033873c81db 0xe34505813d14ed 0x198c491847b0caa 0x3de2fc84ed01ee) (w 0x2cac03980231921 0x140e7800f0df2 0x4f403081b10e16 0x6940da41c1826e)) (q (w 0x3c0e78023004e 0x4f409b81c10e1e 0x1aea013c0610362 0x5d4013413d9082) (w 0x1e74331838b027a 0xb9c1aa8655089e 0x13bc2fc85f5049e 0x183c03380f70c1a))) (q (q (w 0x63c2218094804f 0x10c12681a907ca 0x17e42fa824f0626 0xd441c5409580fe) (w 0x6d404a8317027b 0x2a3c007870b039e 0x3dc01380f301c2 0x19c03081b10c1e)) (q (w 0x25623a8662804f 0x198c4bf838d01d9 0x9e013806705ce 0x19e0a0813d063d) (w 0x3b637581d30df9 0x3de0e781d50e21 0x9c19c860f00cd 0xf0c2f2406780c2)))))) (q (q (q (q (q (w 0x2c7468f88211a3a 0xa4c2858092827b 0x1e8433185e30106 0x1cc1c58319027a) (w 0x2a3c07984a306a2 0x24e1738095020a 0x3cc25186650eb5 0x25630682e7151e)) (q (w 0x183404a81a10eb9 0x1c2c0e987ab0126 0xce407b80ed00ce 0x9e03081b1004e) (w 0x1c2c01381c50e49 0x2fd43ca402780c2 0x18622e8ac3001e 0x19e3ba808904cd))) (q (q (w 0x28b2049cb5f0e7d 0x248204aca0706fe 0x1a7c36340ed826e 0x266223809881e7) (w 0x17fa07bc3df091d 0x28f4363413783ce 0x35617380d4827b 0x1b1a0c7c2d30d8d)) (q (w 0x22bc0c941a1987e 0x2e00581848327 0xb0a0c2c6151965 0x1fe40bb41a583ca) (w 0x6a631a863282ef 0x5a0e0c3c505e5 0xb2c3a940178192 0x75610687528193)))) (q (q (q (w 0x1d4a0f5c2bd0ea5 0xb5c3a9420d85aa 0x93e1608752849b 0x1d4a133c2bf0ea5) (w 0x1ac3a9406d80da 0x1a6034875280d7 0x1d4a031c0630ea5 0x8bc3a942118422)) (q (w 0x8c61188752845f 0x1d4a119c2330ea5 0x83c3a942398472 0x85610a8752841f) (w 0x1d4a11ac2350ea5 0x9543a9425784ae 0x97612e875284ab 0x1c210dc2470435))) (q (q (w 0x4241784071848e 0x91e25f85048213 0x86a149c2130ac9 0x9e62b2856104f2) (w 0x15fa15bc37b1035 0xca41af42bd918e 0xaf630682bc857f 0xb0618b822f12a1)) (q (w 0x16b2161c141070e 0x70a165c1cf0a5a 0x64402d42d383ea 0x35e4ff80d680b7) (w 0xc44171828b0549 0x17c25c4191861a 0x2202fc53d0812 0x2f6c1f58c4d081e))))) (q (q (q (q (w 0x2b34373841d169a 0xa9620086150a12 0xdb40b78c410321 0x5417e41918c2a) (w 0x95216ac0c702a2 0x3a16bc24d118e 0x8e01182e389f6 0x2f2a171c06b05c5)) (q (w 0xfcc14142f18c1e 0x9a2141c1c50186 0xbea064c0c9049e 0x11ea05fc2dd017e) (w 0xbce22e83b901ea 0xbf62d183b70ad1 0xc2e10686490bcd 0x2d3c1eb804d0d35))) (q (q (w 0x168c185404d857a 0xfc04b430b8882 0x15cc480403f8136 0x26e2f681171532) (w 0x2f4a186c0df02c5 0x31940b3431380d6 0x49c186431f979a 0x1c64044870c861b)) (q (w 0xd8430285d88653 0x12ac0828317063a 0x3a19cc60d118e 0xce21a8c31f00ca) (w 0x10043b88519112a 0xd7e473873d0b9e 0xdfe17d80190415 0x19ec34482df1832)))) (q (q (q (w 0xe6e10a825685bf 0xc5a057c065015d 0x59a1dcc2350286 0x18042a143c580da) (w 0xf7e46382f087ab 0x24321f9c2110ce9 0x24da204c54f042a 0x194406440f877a)) (q (w 0x2be22e80ae8823 0xbc412e82ed0191 0xbc61de833485db 0x302218fcbd5063d) (w 0x231c17144198842 0xbac10983048843 0x33bc10e44278a3a 0x9cc12e443584be))) (q (q (w 0x1112139c317063a 0xcdc05943178426 0x1b40af433788c2 0x110e463825c887b) (w 0x1036242840d0905 0x292a222c8c70cd9 0x9cc10e444f80c6 0xc6414a825684e7)) (q (w 0xdc42df881a88cf 0xe46284839088eb 0xd142c8822f01a9 0x9a40ea825e81ab) (w 0x87a021c2310086 0x168430c41d584ee 0x252c20c8ba4843f 0x1ac0ae82e3001e))))))) (q (q (q (q (q (q (w 0xb1410f415d80ca 0x9de1198ccc843f 0x15845648b6d16d1 0x298c19785fd0192) (w 0x148c4e642c58b42 0x23414d808a85c7 0x126c5b78ac509be 0x22e29183cd0856)) (q (w 0x23600180490ee1 0x1e0c00180490ee5 0x23a4017821a8093 0x16840098118805f) (w 0xa6e10985688437 0x95a197c23100dd 0x127457640438086 0x18dc26e85448833))) (q (q (w 0x106624e81f90832 0x47411f896907c9 0xd420f4c49703d2 0x12740fc830d0626) (w 0xd4611f8ca4861b 0x25a44b5814707c9 0x215c5a5414783f2 0xd44106830d04ae)) (q (w 0x7e424e84190c6e 0x83c2d28a888857 0x120e035800e88f3 0x121e177848580ca) (w 0x123609380dd08d5 0x50e11a814307e9 0x93c021848304bd 0x84c20a8663067e)))) (q (q (q (w 0x123e0f6887c8907 0x1a32217c42f14a5 0x43408386610556 0x7bc35b410793da) (w 0x128e029825e8557 0x129e46e83ad14d5 0x10d2255c24f04bd 0x1e4a027c21d009e)) (q (w 0x7ac4a844b1800a 0xed60e383b483d7 0x15ec2bf83d30545 0x108413942a3927a) (w 0x153c19088c7026a 0x5a409284848973 0xf7e17383de824b 0x158c2b283fd15e1))) (q (q (w 0xc1226ec54f0426 0x9dc46a826905d2 0x13f62a782f50426 0x158c2b283fd0cb9) (w 0x142280c54f0426 0xf4c11c8063027e 0x240443d892680a3 0x209a11cc2210472)) (q (w 0xba445e43d38496 0x77e09781de8a0b 0x1c4a285c4cd13e9 0x1a3228ec789003e) (w 0xabc1cf453d8c7a 0xda41b18222855f 0x4fe09f83ce86c7 0x18c034814d0331))))) (q (q (q (q (w 0x93457a84f700ee 0x2e7c268805e80c7 0x3c03b844e80bf 0x5360ec825107ca) (w 0x40a02fc1cd00bd 0x2b743a141038932 0x1dc41b5873c839b 0xda64ee890084a3)) (q (w 0xb2207ac0f50e01 0x4341f442c986c6 0x6f40aa81530172 0x12644168ab8821b) (w 0x3dc364436388ba 0x6dc39d40f7930a 0x12120dbc3810e46 0xbb646382ed09f6))) (q (q (w 0x35a1b5c13502bd 0x3b206bca090746 0x55a076c46501b6 0x39c1b5415783c2) (w 0xc6c1778485001e 0x97a1c0c60f0772 0x8d443d420f841e 0xdae307827306d6)) (q (w 0x121443d846502ed 0xe041b5838d00ca 0x1cf40eb812f0ee2 0x5de3858b5f072a) (w 0x14443e6834f0f39 0xe041b083870e7a 0x1dc409a878103da 0xbea0bbc1770e16)))) (q (q (q (w 0x5c050c9e30142 0x5545af80178066 0x32c23f81d3029e 0x834107436b82ee) (w 0x8bc07e89410b86 0x14c3c08273118e 0x32c0a78155020a 0xe064638bfc841f)) (q (w 0x6f43c082c30e79 0xdac3b8860f041e 0x303c392417782ee 0x16842a78470841f) (w 0x5de0bb820e86d7 0x11fc1b68b5f017d 0x8da05fc78102ee 0x1c9205fc0bf069e))) (q (q (w 0x1e440bb80bf1a7a 0x11342958d02817f 0x7640a0843f010a 0x255c260883082ef) (w 0x34fc6098cf483b3 0x9340bb814c841f 0x14ac294414d9246 0xe3610a825482ef)) (q (w 0x2dc432181950241 0x94c65883e4832b 0x776321852503ba 0xf92129c98700e1) (w 0x190c1f0807d05c6 0xee60fb83c485c7 0x1c32133c2671905 0x1c0400743c59086)))))) (q (q (q (q (q (w 0x22bc0d643cf8d2a 0xc841e741ad82e2 0x4e40d643cf8a9e 0x1024007413983b6) (w 0x6b622e860b158e 0x1a603980690349 0x38c0b881930331 0x182c563407383b6)) (q (w 0x147c291838481c7 0x3c58a839a8327 0xc8427d857b079a 0x183c2a788c7057a) (w 0x58c0358862834b 0x126c3248146857b 0x27f4039800e828f 0x1a61f284e500d2))) (q (q (w 0xfe2039c4e70299 0x1a841f7414d879a 0x11bc23986290be2 0xe1606588b70196) (w 0x122a1cdc6490dc9 0x64c17143e18a4a 0xb121f4c49709d6 0xfbe27981950c86)) (q (w 0x29c06fc0df0909 0x103a053c12f0712 0x8542b2438981de 0x2e940078603160a) (w 0x183c2918ac5156a 0x22a1fcc49b026a 0x36c242408b8b8a 0x123a06dc16702c6)))) (q (q (q (w 0x36c0948863090a 0xf3429183d48253 0x1ba40c943d58c16 0x4cc55a440f8a46) (w 0x474055444d801e 0x2ae0f184df12ce 0x47612b855904bd 0x15ec13285cb0099)) (q (w 0x153c30688c7197e 0x1f3433881c2809b 0x15ea132c5130a2a 0x8aa227c54f118e) (w 0x744642422b88aa 0x1ffc1d3862a83a3 0x231c5cc43a78c2a 0x12d42128d0e88ab))) (q (q (w 0x7ae0f588b0884b 0x11ec0cc834b00f5 0x57a03dc17108c2 0x121c1394199890a) (w 0xd2e30688c7063a 0x66203fc07f040d 0x3ac09681d71246 0x10fe21f855a8333)) (q (w 0x1046208820702c5 0x1b45a1807f02c5 0x1fe0f1849d049a 0x78c65e80df063d) (w 0x49c2424465893a 0x245c01f808e824f 0x19641ad827500ea 0x1d622f8476807f))))) (q (q (q (q (w 0x124a047c1c910d9 0x1b418f42db85b6 0x49406d41f783ee 0x2c429c435b83ae) (w 0x1e4c36387908163 0x11be25f89fa88bf 0x2f6c16a82ad111d 0x142425e82dd022e)) (q (w 0x1ae43458b1288e7 0x614366447b8a12 0xc26184886e890f 0xda6346832506d1) (w 0xa3414080390649 0xa060e9836d114a 0x1fd40b689dd0ce5 0x31341ba83270a06))) (q (q (w 0x224c00c84af0c3a 0xb7417d80b90186 0x17cc1d0845a82db 0xc9610586790a9a) (w 0xc9e2dc850d0c75 0x1321d0c60d089d 0xe0c1d5404d834a 0x88a0d2c33d069a)) (q (w 0x3fc3e2422382da 0x46c1a183e481ff 0x11c200dc54f0036 0x46e2a78445029a) (w 0x1c6a0a6c3bb0f09 0xcf639787210702 0x1ea21a6c3a50a79 0x301417f40498092)))) (q (q (q (w 0x5343d943818fb2 0x99408a822c829b 0x8b630a88ad0662 0x11745fa89cb04e1) (w 0x38c0074265892e 0xfc423e86d684e3 0x692130cc2304c2 0x2fc3cf41a58c8a)) (q (w 0x139c0ee43838f42 0xc84302833283bb 0x83412d82570046 0xe463d4023918e) (w 0xcce16e836d13ce 0xb1632186230589 0xc921d5c8c70ed9 0x1ffc06380b90a6a))) (q (q (w 0xb7430a886f1126 0xf6c26d40b98022 0x3a192c6af0952 0xa3c44341398272) (w 0x20543e684bf02e6 0x144437884b307d6 0x1674439428f8c2a 0x1b7451c84b68777)) (q (w 0x5dc0718138889f 0x153c41e80f504f2 0x1f32071c45d0152 0xe940e1881b053e) (w 0xb6c58d40f583ea 0x25443db872b118e 0x4e61c3827f083a 0x2a3a14fc26f0eed)))))))) (q (q (q (q (q (q (q (w 0x31045cc87b50812 0x1e8461588c704d6 0x9bc23e87b70e86 0x18ac3ff83f10b4e) (w 0xa7e577829f0c2a 0xfa0dcc1b905ad 0x13ac171403f80ee 0xb7460a42d7892e)) (q (w 0x19240f9812085b7 0xb8e033877e83e7 0x87a1c3c27f136d 0x27c192421f8c8a) (w 0x1a3413186b30be6 0x11a423c82690646 0x9b4573409f8b9e 0x1854205888084c7))) (q (q (w 0xc8e054840284db 0xcb42d0802f1515 0x6cc091402f8a9e 0x400a815502a2) (w 0xbfc17d820b05c2 0x28dc1d840018186 0xed41d286930d22 0x1eaa00ac0c3038e)) (q (w 0xe843cb4123829a 0x9943ca414d8ee2 0x54639287910ee2 0x8e3c080230ee1) (w 0x1cf40a0835708a9 0x6ce3ce87710e4a 0x1c7408482270fc1 0x71c00a83a5104e)))) (q (q (q (w 0x1dc465c82dd0186 0x173c3c089c9009a 0xda200ac79d0b16 0x16402a80c3074a) (w 0xd3c37b87250c12 0x27e439e8387034a 0x1e6c3c0879d0046 0xf3a00ac799002a)) (q (w 0x21b44e487711246 0x6960b682808213 0x6cc27c81090f35 0x1e7405f87250e7a) (w 0x5c0aa410983a6 0x5e0e980cb0fba 0xa0c5af81a50211 0x85a00ac799002a))) (q (q (w 0x544065811b160e 0x27242a783330ee2 0x1e04141860b0b16 0x552084c795011a) (w 0x1f64069814f020e 0x1e443cb81bb0196 0x7740ca83ef0e7a 0x315c39281090f36)) (q (w 0x1e5404687810506 0x563cc80150f3a 0x2db4292824d03f9 0x190c16b81950242) (w 0x34e22e8b9b0782 0x3fa00ac0150f25 0x5423f81078476 0x98c1a78780802b))))) (q (q (q (q (w 0x42643780c30e4a 0x8c08dc04d1735 0x3a0cac7710f02 0xbbc05f84f505e6) (w 0x14ac57e879507ca 0x5041c583e109ce 0x1bdc39e80510916 0xa0c2968add0e4a)) (q (w 0x23243b8826b032a 0x5600a87990212 0x1e72028c33d0e45 0x1e0200ac107002a) (w 0x42600a82e5086e 0x4243b885370029 0x5462348150832b 0x2d7c39e81411289))) (q (q (w 0xa0c392877102a2 0x1b241b5889482a3 0x6543c081510f22 0x1e743cc8109002a) (w 0xf4c5c04015820e 0x16a083c1171202 0x16e28481d3097a 0x1e4c3c08225017d)) (q (w 0x161c00a41098ad6 0x426084801482a3 0x162408486c70cfd 0x74c4364109802a) (w 0x5dc09f800e832b 0x4fe22e84c70e02 0x1cc37b80590141 0x1dc43cd87250e7a)))) (q (q (q (w 0x53c0aa803308fe 0x2d409f8a048067 0x13e427389230066 0x1c9439e80fd0c1e) (w 0x15ac1418b5f0ee2 0x4240a8819503a6 0x1e7a019c0bf002a 0x9240584017802e)) (q (w 0x5c36385090866 0x74c317828316be 0xcc00a8109032a 0x5c2c48014802f) (w 0x1e040468794802f 0x1404480488067 0x34a024c1830246 0x1e6a02cc49707d2))) (q (q (w 0x1e54392879707de 0x5c019828300e7 0x5e00a85870b0a 0x5c3c9808908bd) (w 0x23633f8792802f 0x1e7400a8589002d 0x1cf4161869c802b 0xf9c3c987810e4a)) (q (w 0x1460288728802f 0x2e200bc0170029 0x288403440a192da 0x54c050879b00c6) (w 0x74448086f7006a 0xda40ed80310226 0x1e0405f87250e7a 0x441f387930f32)))))) (q (q (q (q (q (w 0x5430a817d02da 0x5c06380cb016a 0x1cf41618770802f 0x144018c7930f02) (w 0x541f38017006b 0x142c1238830802f 0x1a64217818d115a 0x185400b828f037a)) (q (w 0xe941694017802a 0x25b45598c1880a3 0xc9c11681c30d5a 0x31c30a83eb115a) (w 0x107428487cd00a2 0x30e45ab843280c7 0x11bc00440698a12 0x1440318069110e))) (q (q (w 0x10745a687cd07d6 0x5c01b83090a12 0x5413780150c2a 0x8a416d886e8013) (w 0x5e0b6801105ba 0x10e40fa80550d1d 0x251c0ec810d07ba 0x12cc34c8247099a)) (q (w 0xc40de86f10a22 0x306c00b83e70e4a 0x9bc00a80090c2a 0x12fc3ff4017802a) (w 0x11cc028868f07ba 0x9bc01b87cd07d6 0xe4460d841d0a12 0x1fbc16a40378c2a)))) (q (q (q (w 0x2401b801680ab 0x21bc01a4009802a 0x1ebc34387a4802f 0x5343b887b70e8e) (w 0xf6413f84050b9a 0x131440d881500a2 0x21cc3ff85d10b2e 0x173c4c8858b0b5e)) (q (w 0x5e0048015002e 0x1b6433586810001 0x1e62000c59f0daa 0x21bc011c7930046) (w 0x2dca00bc0170f36 0x1e5401ac45d092e 0x243c987910e4a 0x5c05a80cb0186))) (q (q (w 0x135c2c28000802f 0x7d443787ff10e6 0x1e440f987248003 0x1f6c031c7950f02) (w 0x161c3cd87930002 0x28401887248143 0x7a2000c5870002 0x1e043c8873d0c92)) (q (w 0x2862c380168063 0x2843cd80630f25 0x5c00080cb0186 0x1e5a000c009002a) (w 0x1e043b8804d12da 0x21bc00bc5cf0f32 0x1d0c09c877680c7 0xa43b840a18f0e))))) (q (q (q (q (w 0x3d405080b18f02 0x21ca031c06310de 0x33c19885170b32 0x2eec08b817d06ea) (w 0x18c06380170c2a 0x5e00a80090002 0x1e0439e839b0e49 0x18e03180c30f2a)) (q (w 0x1e6a050c0b10f29 0x2400a801700c6 0xb5411540178002 0x26c5d1801106ea) (w 0x185416e8bbb022e 0x400b85870142 0x2722000c009002a 0x1e643c08771009a))) (q (q (w 0x5e00089f90b9e 0x5c3cd89f90045 0x27e405840178002 0x5c2c387950047) (w 0x12da00bc0010012 0x1b8c32d83c906be 0xd4c34986911872 0xddc1be84e300aa)) (q (w 0x271c28c85f108b2 0x4440cd8615177a 0x600a8001002e 0xcc424081150795) (w 0x5e1ed851308ae 0x136406586830701 0x165c35286bd002e 0x21cc65688ad0562)))) (q (q (q (w 0x18540c287ff12da 0x854546404d8b0e 0xeec0dc84550f2e 0xb2c61586f704d6) (w 0x1e442d3847d1246 0x1cf43cd87250ee2 0x2bbc49c804d0f32 0x143ff887307e2)) (q (w 0x1b1400b84d880ab 0xe940fa86930d4e 0xfc40c2800500aa 0xa7a02ac7ff10e6) (w 0x23f2031c9390196 0xbec56885f11876 0x169c1b3806303ea 0xfc40c286150f72))) (q (q (w 0x152031c7ff10e6 0x402680630506 0x30aa02ac0150012 0xcc43e6814b0862) (w 0x30c1d3847d0a26 0x1ffc43983f10382 0x161467a4063800a 0xfc423a83a503ea)) (q (w 0x1e5204dc7ff10e6 0x154026809b00c6 0x13600a80010012 0x1e4c39280350f21) (w 0x13406580c3016a 0xe0201ac0090f2a 0x276417f855d030a 0x15634181f50482))))))) (q (q (q (q (q (w 0x1cf43c886870d39 0x13402a8add0f26 0x1e5400a8001006a 0x2b7439e40018012) (w 0xb243b886870013 0xc444a40358f26 0x163c011404d88d2 0x401a8793009a)) (q (w 0x8142c7811e8047 0x134c0fa82ff030a 0x80201ac0cb13b6 0x282026c34d0496) (w 0x13446840558b1e 0x32c0fa86770942 0x8c3c8803500aa 0x8e00a80010a62))) (q (q (w 0xd621c805d0219 0x32c26481f50709 0x12fc0b98034809b 0x1444259858f099a) (w 0x38c4c240358de2 0x1e043cd858d0f2e 0x1c943c9858f0e7a 0x1563ca826f07ce)) (q (w 0x13202ec4a10445 0x1543c8858d0b1e 0x540118795006a 0x7d408f40238002) (w 0x30dc0fa8486809b 0xcc461d83a680ab 0x68c107814b0be2 0x145c1d48c3a80c7)))) (q (q (q (w 0x41c02a80b08137 0xfc423e806280ab 0x1ffc315818504c2 0x1e02031c0c30c2a) (w 0x30c39280630736 0x14298879b00aa 0x163c00a80010046 0x28202ac0010e7a)) (q (w 0x66c59f840106be 0x156011853100aa 0x113c44386a3002d 0x142401b806907d6) (w 0x163c30a841d169a 0x17401a87cd00a2 0x1e5420e850900b6 0x400a802300aa))) (q (q (w 0x1b1c19440018e16 0x2e6c1768792802b 0xf5a00bc0fd0002 0x12e4211834b0262) (w 0x430683a1088a 0x1d1c1b982088047 0xf941858781008a 0x183c1dc86850dfe)) (q (w 0x1f0c09a849b07f2 0x5c01187b70f5e 0x12e43c940178002 0x27244a080010c1a) (w 0x2d0a00bc0170b9e 0x295c23b4023849a 0x117433482070bba 0x1e4c00080358936))))) (q (q (q (q (w 0x51c19d8780806f 0x2e6c0008d3d0e4a 0x6c41cb40458ee2 0x11045b6854b054e) (w 0xdb40458ceb07ca 0x84321878100fa 0xdc3c880450f3a 0x1dc45cd80010936)) (q (w 0x3f43ca8793002e 0x5e415f8b4a806f 0x116000820d0c92 0x81c00786bf03e1) (w 0x11e422e82690cd2 0x9dc054849b0812 0x1cf2028c60b0a9e 0x42d38373170e))) (q (q (w 0x19241c98b4a80ab 0x1dbc02dcb87041a 0x2cd202ac00100aa 0x1f3c40d82df0a36) (w 0x2e1c39d817d06f6 0x16c30a833b0022 0x154000860b04ee 0x182c2a7855304ee)) (q (w 0x40c28f840e80ab 0xac39e405d8812 0x1c940f78b8701b6 0x1df402e87a71322) (w 0xae000849b00aa 0x153c13b809f10dd 0xb7c36d82dd0c16 0x442a9861502fa)))) (q (q (w 0x26444a8872a80ab 0xcec3c380550706 0xac3dc877704ee 0x1e4c30580370a9e) (w 0x1104584402b802e 0x310c2da83e50c82 0x1ccc2bd868503de 0x2a744948221020a)) (w 0x1ea41b682dd114a 0x16c162878f0efe 0x153c054827700a2 0x146000849b0c16)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1245237),(1,139103321989175),(2,15100207189),(3,25389360799403214108672004),(4,10603733017),(5,4462669919949759019669971574923397),(6,12953510000),(8,68723168157741),(9,127008962437172),(10,83571205922840),(11,6751967750922017611816),(13,5132058766047116729312626443993141),(14,68727664812117),(15,12953264180),(16,1139534415212847257),(17,72846082355745044185546792),(19,100609676443681),(20,123708011634800),(21,571966081214238736620366241832),(23,9335137995816190779433),(24,8892344071647299895326),(25,16979329088),(26,1040455223410860185),(27,8412174717555877257256),(28,34088551882759),(29,37782695435646846175428684),(30,3763487110844574400551),(31,2810193378061855516080963661631723765637455925),(32,104465886683271),(33,6862981519123384008744),(34,623994625882457645961278038056),(35,138551351435420),(36,1139528361791193152),(38,37783064384031420385181716),(39,8486398590298805567528),(40,4888632711997507594002964270194728),(43,954848891298914397),(44,626470505961037424706790293544),(46,69823915704958721767710760),(47,68725986828317),(48,626472017007635983251549601888),(50,84121834545192),(51,139102583701558),(53,84121834528808),(54,84122371432488),(56,648593671881523241),(57,76472490695035130697023516),(58,8117540287063529193620),(60,8301958157964865118341),(61,4462657533596677535933609393938576),(62,9445872500154771898583),(63,596755108871935747256183037992),(64,1040432129505288244),(67,8301967165713808564359),(68,16980287575),(69,77380144826435018595885209),(70,16980295764),(71,35737819127825),(72,77380144799411771899371665),(73,954849988931387457),(74,2535603287145963891630405574819872),(76,8892344059556766269576),(77,68727060750415),(78,25388807397082652425232390),(80,61579094130742),(81,139103522553943),(82,69823915677937673894011027),(83,65289927318514504714887208),(84,1085494519158989007),(85,77379554472072916931698841),(86,1085494519158907076),(87,65289927318514504312086568),(88,123702574841910),(93,1139536064413335652),(94,37782510923150869070675997),(95,968390474627194920),(98,436895896790343705),(100,132503634845736),(102,1139528367697281054),(104,1080989267847995444),(106,1107991623486570536),(107,20771662165438844146949379631884861472),(108,106111194005532),(109,7969714102104837242920),(110,84122639949876),(111,959350843269783592),(112,86321663205428),(114,117107988783156),(116,86321931657268),(118,7932924197848627749011),(120,7969952790684990742580),(121,53332153114656),(123,1085487371259584553),(124,117107988668468),(125,184664628830322705),(126,1884388),(127,126458199507046),(128,1013427578131185728),(133,1013428677709635731),(140,4888650045273899197649841059971124),(141,1080990917115437096),(142,8486322025807276703784),(144,9445818456958974992544),(146,65287897933450026016735272),(147,824242854582886440),(148,65289927228424370091401256),(155,8302025743848468373649),(157,139103656788055),(158,436900846740611104),(161,968374534258720808),(162,17593863946245),(163,8892344071654615523481),(171,1139543209829195929),(172,702640713217089569),(174,69521167552040125416415272),(181,16106840149),(183,67077591801911),(186,1810557),(187,8449613206687674048671),(188,123709353599129),(189,10470006869),(190,67073900716079),(191,12953296948),(192,15101231191),(197,60477502054422),(199,508962289740341333),(200,37783064393052364340650006),(201,8449622218285445210325),(202,53330676473881),(204,7859137221553789542440),(206,125908376657972),(207,1013428127953821748),(208,6107619413),(211,8389402709),(212,9335137990317224615988),(213,7933059306387204677782),(214,571997517344341384279232757800),(215,436884902143983641),(218,1013427578130792464),(219,864778000343506977),(229,563003286043729937),(230,1008893184392568857),(234,125355399610421),(238,76473450434699700171169949),(239,65289927075298133866061957),(245,1153027618150522920),(251,68010047306130069816221736),(257,139098824826910),(259,117108257235078),(260,35738288906257),(262,132504104607784),(264,90718635196456),(265,125905154768936),(266,125905155432488),(268,125905155432500),(269,626470506440724837014913581108),(270,91270472073256),(271,1139543212379906241),(274,139103657697473),(279,100617059360808),(280,96218475716648),(281,127005338427432),(282,100616522227752),(283,16912228437),(284,4685650138779482936293456611811368),(286,1031444175261311109),(287,77379554476576516424859807),(289,508942495711961105),(294,132503030603816),(295,132503030849576),(296,100066161860633),(297,74357461319954437875204137),(298,792724804889280552),(299,96768164659240),(300,819741999438700567),(301,1085473624209555496),(302,96768164429864),(303,96768030212136),(305,35737819324461),(307,52896408282395678191190056),(310,4612122915424696705069),(312,69823657405502941157277828),(313,9076622334266440745000),(315,9076883578784056729640),(316,8449626707035758698537),(317,132503634845841),(318,55011880739619910873260086),(323,1085491218207727668),(324,139104327958615),(326,35737819283488),(328,1080964526083833880),(329,1031448572635545640),(330,1564849),(331,3579060193705750372372),(332,127005875363990),(333,1062975419294580776),(334,9076879075184429613254),(336,2474731301045417291216056138186796),(337,74357461319993475168714895),(338,37783064393050166793789465),(340,35737282355232),(341,8302007697010741805108),(342,53332421566486),(343,35737148137504),(345,1819516376227176480),(347,68726859161631),(349,1031441424602669108),(350,65289927079801733493366824),(352,7121298996996938580008),(355,1906761929699564155888179903250436),(358,15101247700),(359,53332488216605),(360,53332488495135),(364,986407079945412756),(369,117659959001142),(370,35737819324457),(371,12282388532),(372,12550823988),(373,12013690932),(376,8449577176787116400692),(378,1085494519158644788),(379,9298240004069145723044),(382,1085493418573537444),(384,626472017339735925572500758580),(385,869295344537821337),(386,97867541938228),(390,8301994206005082398760),(393,8301994206003068969000),(394,309518863839930868903740555308),(395,1031424929914322984),(399,7969952807179208827016),(400,1040455773166428295),(401,76473450461726245939503317),(405,14362312789),(406,1139543212379906212),(407,52896666505286962776145960),(410,968391031027605556),(411,623996137076625644147352699027),(412,1040432125545472040),(413,68726322372663),(415,12550643764),(416,16980074548),(417,1108012517094465743),(418,12953428020),(419,1139528367697559616),(420,4990067043540972179122097280573446),(421,1040432129505411112),(424,633893310419688775145080750239),(426,16979828788),(428,125357211312192),(429,7969709598505209856040),(431,10604126295),(433,968391031631585332),(434,1751935993403244575),(439,9298113876332685008950),(444,963886880704430134),(447,88255274419400942658322469),(452,8449581681490282094725),(454,8449401510561984847912),(455,90169886015539),(460,563017027993190445),(464,1071983720276615208),(465,563003284970283025),(469,1040432125746798632),(471,68726255427661),(473,8892362087703264919685),(474,508960089374433305),(482,9298113859840010592280),(483,153823748502490710006208730177713314250756),(488,609136020865042665324292497545),(490,571996610760679657400771928224),(495,8523364136589279526952),(497,8486470664936548933766),(500,9335137994716412043477),(501,563017030140936269),(502,1013430326977044532),(505,7859137218253643218984),(506,968374536339898420),(507,7382458423),(509,86871888371804),(511,14228693133),(512,5838921759),(515,1031393040654835765),(516,1040457422299242536),(518,47834259382294),(520,4381527885208174547434160374743070),(522,90170222338100),(523,1013427027301343385),(524,77380144799411771429888153),(525,3800466180030908055591),(526,68725987008559),(527,596749970605233053198351302801),(528,69823399006939383589814312),(530,67707742001203571661725846),(531,7969952787936882098216),(532,391851654649405462),(533,633898146196740688159934980136),(536,562985691106353184),(538,8486322019207656554536),(540,4132476041012858945552),(542,5903647236803349585960),(543,4888573283318027548572236979077265),(545,1040432131048800296),(546,1040457421293019176),(548,7969714103204348854404),(549,7969952822025031721012),(550,609131789255712106652380577924),(553,76169411045731338307141684),(559,14363033724),(561,16979968052),(562,8301994200505913647144),(563,9076622340864584482856),(565,9076662876008936013876),(566,4612190474917672050741),(572,1085494519158644776),(573,3800466176180469571606),(577,8892362054164602585128),(578,84122438541352),(580,14966907031),(582,9076662876009137332276),(584,9076770979995400216723),(593,96768029425673),(594,563003285104205849),(595,1031414483010682965),(597,1085463728470687784),(599,53330005188633),(600,15101247573),(611,1031444175731146949),(613,124805576818740),(615,8523368657784918950023),(622,9298240004069144297512),(624,1013427578130890780),(627,1139531116677685405),(628,968361341596360756),(631,1035951623716372582),(638,74357830277400644479778856),(640,8855477612801541177384),(642,9076816018191838306356),(643,125358553571412),(645,563012082338471968),(647,8117535783463230349364),(654,1026875694917255192),(663,37782474043190564507598878),(671,74357239909522245437104278),(676,117107988676660),(682,8302025742199402209332),(687,1031422181739896884),(691,69218973125751843936706610),(694,84122639843380),(696,499947391085232153),(699,7896161312436369399858),(702,8892344074404938391697),(712,12953436212),(714,68727060865116),(723,68726322372670),(724,68010158000121807321170079),(725,990910129816936500),(728,14295203927),(729,77380550699847784177467564),(731,508963389251969046),(733,9076784491345179041942),(740,9076870067985174937806),(752,309521885748606510306100420690),(776,8412165710906445537335),(777,557139516568425717738950090902),(779,1031424930250530868),(781,1040379347040919577),(783,5608481308422950846488),(786,8301994186211859808392),(790,13429792702691701194796),(791,16980295893),(796,8892371100950639321294),(808,30239120154649),(809,864791194617176128),(810,135800693096500),(811,1112515016270315572),(815,116009483796532),(817,11678228532),(819,74357239927539943622254739),(820,8523368657784918974599),(830,3252517),(834,9076811514592278274198),(843,277332120254983152427275223071),(852,222657145061452),(853,15905824860),(863,8449622214436684669076),(864,8523395679932774604932),(865,247715023881969672),(867,8322211925),(868,1867817),(871,47834460299289),(872,391848905400557599),(873,8523368657785120546951),(883,68725987008574),(889,72846082639509208333557920),(897,81917106159640),(906,125358553489492),(996,35737819144221),(998,8389378110),(1007,68725986746399),(1012,47832447229983),(1018,34088551882774),(1021,563003285574426644),(1023,1024092),(1024,87421443301508),(1031,119307280056404),(1032,119307280056406),(1037,8389509182),(1039,68725785501751),(1041,869283249036443676),(1044,60478978252825),(1046,117108257234996),(1048,3320765255823988736044),(1054,121510330744989),(1074,689133764974657566),(1076,100615582834820),(1078,4362526752),(1079,3691421716),(1080,68727664812061),(1082,1941629),(1085,86321931657350),(1086,7969714102104837128325),(1091,33854018585810625662386222),(1093,35737349390367),(1097,3691421732),(1098,1966121),(1105,8389492828),(1106,35737819324454),(1109,51682885673030),(1120,1085498366040080493),(1121,563017029335531597),(1123,127005875298344),(1127,1040384846075535415),(1130,1031448573710205077),(1135,436895897662758932),(1136,85772108210197),(1139,1884273),(1143,864776896871931929),(1154,972894631594459229),(1155,139103053717710),(1167,8449599696438547423365),(1175,33854018585804027250196524),(1180,68725315739679),(1184,1966310),(1185,562996688168656916),(1190,118209782145156),(1191,79167588868105),(1197,972869339471618183),(1199,68725315657759),(1207,1040384846075510839),(1215,1040432131183337631),(1218,1884201),(1219,1108012517093875847),(1222,1040457420286337199),(1223,68725986549789),(1224,8389304349),(1232,562997787881611284),(1251,68725315715103),(1252,1867889),(1266,47832917008403),(1271,391851654649405465),(1275,6308716575),(1283,67076719501344),(1284,4362559520),(1285,108312969494662),(1286,35738087587871),(1293,7674638256168252850309),(1304,8412688192243149996164),(1310,563003286044188704),(1315,8523395679932774531204),(1319,423386197420032007),(1320,60477300727830),(1323,123709890928846),(1336,1031448573777092741),(1340,8389402653),(1348,129757876101284),(1349,129757876101316),(1357,9224480049372071608498),(1362,436884899660742676),(1365,53330676473885),(1370,9076770979996205965462),(1380,1139543212245663908),(1382,563003285574262839),(1385,1139528917520195737),(1389,35738288889881),(1390,4362330137),(1395,4362526768),(1400,138554573168844),(1401,9076798003793396162695),(1410,972885831676248197),(1413,4362330141),(1421,1040435979809603750),(1439,47833118138393),(1441,72846082459332233862955144),(1446,68726859505751),(1455,6510092319),(1456,436899747228819481),(1462,1139543211977056432),(1464,1139534415213011092),(1472,391843405828882440),(1485,1966308),(1487,563003286044024861),(1504,117661570228361),(1507,1108016365720846471),(1516,423386197419933721),(1517,436896997308817433),(1519,391843405828792327),(1525,7969961814378463568008),(1529,51681207705638),(1531,8302007711304795758728),(1532,855784545655709849),(1539,68726725238869),(1543,53332018634781),(1549,67077122302031),(1550,8302003224201131188381),(1553,8389492795),(1556,12818325536),(1566,131953609588777),(1567,8389353557),(1574,6308716599),(1579,139103052759068),(1581,1783461190794838047),(1582,423386199433338905),(1597,247607655189279776114624053254),(1631,9076879075184429351078),(1649,12483657775),(1653,139103322218702),(1666,9335137994716412084388),(1674,16980123700),(1688,83015275585556),(1694,46732935602205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2680955 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xd242bd85b507ed 0x98c45280390442 0x1f1c010878d06da 0x153c00080510efa) (w 0x7fc44940218c16 0x1ee43bb87bb065a 0x5c3c9802b0042 0x36a010c799006e)) (q (w 0x150c1ea829d0912 0xcec3ce801b18ae 0x153c69e872503de 0x1743c887710c16) (w 0x6e00085cf0f2a 0x7e469e81290e49 0x1743c8801b0f02 0x27243c987710f2a))) (q (q (w 0x40108811002e 0x5e01085cf1282 0x192418981d50855 0x21a4035887c8037) (w 0x1d02010c00101b6 0xd841b988c717f2 0x419d85a70eea 0x4a4000402b8f5e)) (q (w 0x4434834a806f 0x15649c873c80a3 0x1e74000877108ca 0x16e00b87950112) (w 0x9340da81bf0739 0x1cfc2218373054e 0xd2c434812d00d6 0x11fc02d87a706f2)))) (q (q (q (w 0x5c0008795000a 0x1e54186878080b7 0x6c3b7405d8002 0x176000879500ba) (w 0x1743be830d0f19 0x96a02ec0010f2a 0x404463834b024e 0x16c02e87a706f2)) (q (w 0x43ca800508fe 0xcec3ce405b802e 0x18e00b808900bb 0x192437983510831) (w 0x12743c0873d03f2 0x204fc00100d3 0x257c04f401b8036 0x1e54031801b0f1e))) (q (q (w 0x1e6c00b808900b6 0x5c3ca80050f22 0x16e40084108037 0x14200dc9c90035) (w 0x2d403a40518812 0x2a2c0268613076e 0x164c1f881e31002 0xdc41b9862b0e72)) (q (w 0x1ffc2d384bb06c2 0x154c23f82e30c2a 0x1362e78001093a 0xdb401c89e518f5) (w 0x1e54028804d05ba 0x6c20480170aa6 0x2f044c6825c809b 0xe842228cbf0846))))) (q (q (q (q (w 0x1462a7860d118e 0x134028805d0ee1 0x5c00d808908fe 0x11e40228780809b) (w 0x5c3ca801b0112 0x78c02d4045809a 0x1143cd835f0336 0x127400d8409009a)) (q (w 0x6e00080170f2a 0x11615c81bf073d 0x40b180df02cd 0x1400d8790809b) (w 0x3f400dc0170f2a 0x17ac1bf82f880a3 0xd9433e86d50c5a 0x114104843118b6))) (q (q (w 0x119437f8747037e 0x154c07f849d03ee 0x1e5423f84ef00a2 0x11600b801b0002) (w 0x2d41de81e30891 0x1b4443785670e8e 0x144022877b05ba 0x6c277849d01fe)) (q (w 0x400b879508fe 0x20044af8746808b 0xc4c186804d0ef6 0x1274022878b03f2) (w 0x1e5400d84ef01fe 0x6e000801708fe 0x2d7c3a0812d0695 0x592022c0010eea)))) (q (q (q (w 0x1dc4028c1350842 0x1174334805b840e 0x11600080450932 0x1264369820700a1) (w 0x15ac022801a80a3 0x6c1d58770808b 0x1dc2022c0450ad6 0x27417d405d8672)) (q (w 0xe4000814905f2 0x15ac00d87f51556 0x1141b682dd08d2 0x11624c80368073) (w 0x40a48a4f058d 0xb7417d82f90032 0x18e28480bd0033 0x15ac00d84690f3a))) (q (q (w 0xe43c040758112 0x27e03a8770813b 0x27c1a581270885 0x27e04e8001041a) (w 0x1c843be81eb06bd 0x14c404f864b0236 0x1d42b5801b0112 0x15ac00d8a79013a)) (q (w 0x230203ac0890f3a 0x20f445185c50686 0x17ec302807b0976 0x6ac3a081710166) (w 0x1214036886508c2 0x3ac106807500d6 0x8e412e407b8002 0x274106800100f6)))))) (q (q (q (q (q (w 0x1c6c24c80a680f7 0x208c03d809f8e52 0x1d42b5801b0fbe 0xda03dc001013a) (w 0x1143a0403783da 0x208c04f800103d6 0x14c403d864b0fbe 0x189c03a856b0036)) (q (w 0x6c4388001013a 0x1cea03dc6150ad6 0x241c55a812f059e 0x19a410384770976) (w 0x126422e860b0e46 0x43c7878515a6 0x1d401c856b0036 0x1d43c9407b80f6))) (q (q (w 0x40f68045013b 0x221a022c72500f6 0x24141fd409f8516 0x2bc0538207030e) (w 0x6c04e849908ba 0x114000807b0ad6 0x1e14028876e808b 0x1264057805a80a3)) (q (w 0x1d40228051013a 0x1e0201cc0010072 0xac3c24045959a 0x117c2b5801b008a) (w 0x15ac00d80bf0072 0xc54455402b8072 0x14245a68063189a 0x18540be80110036)))) (q (q (q (w 0xd6c07388648023 0x442bb874101b6 0xb7453c87df1046 0x14c424f80010056) (w 0x4601c856b0036 0x55c06687e90f25 0x42e780110f3a 0x18a008c0390056)) (q (w 0x1462b5801b02d6 0x1442bb81eb0e81 0xb7431387df0c96 0x15ac00d85310056) (w 0xe422f80110072 0xe42b5801b017e 0x15ac00d850900ba 0x6c01c80bf0f26))) (q (q (w 0x49c02640118ad6 0x1e6200dc001063e 0x2b343b8402b8022 0x582028c7810073) (w 0x42c48f84851002 0x78c24e80eb09da 0x9141c6405b8002 0x934400812b0106)) (q (w 0x1bdc036807f0046 0x1cf402d8725011e 0x44af80fd1282 0x1e543b887810022) (w 0x8e044879d00a2 0x1cf2028c0630ee1 0x134400877112be 0x1e540fc849d0626))))) (q (q (q (q (w 0x4011846900a2 0x1c92011c0890f3a 0x2d7c02f873d0332 0x1e02028c0010f02) (w 0x1443ca846500aa 0x1bda028c0010046 0x8d40e58207087a 0x66418181e10e4a)) (q (w 0x271a02dc001025a 0x6c0ad82c106c2 0x1cf44c7872503da 0x6e000850900b6) (w 0x57c12f821510d1 0x1c9407581ed0036 0x3f402d873d131e 0xac2c3879b041a))) (q (q (w 0x1e5428480010022 0x40118051061a 0x6e3c980890f3a 0x1e2a011c1810f29) (w 0x2fca015c77b0676 0x69c3c840518836 0x117c00d80230036 0x2aa00dc7930036)) (q (w 0x2b4c3ce402380fa 0x6c00080bf0e4a 0x1cc3ce405b9556 0x16c00b85870b0a) (w 0x176585801b08fe 0x1e5439e86430045 0x204402e879d1282 0x11fc008800100b6)))) (q (q (q (w 0x8e3c087710036 0xac1b6856f1035 0x8e0118011114a 0xae26984c30a5d) (w 0x8e3c080230ee1 0xde00d80370001 0x4405f82250f39 0x1c6a02dc0230036)) (q (w 0x2fc24c80a7006e 0x400d8a790fbe 0x1e4202dc02300b6 0x7e43248d3d0242) (w 0x161c3cd87950e4a 0x11fc00b8811006e 0x8c02d80010036 0x8d413940178ee2))) (q (q (w 0x126402683e302ba 0x4d43078011017e 0x8e00d8001002e 0x183c00883d10909) (w 0x6c0008017026a 0x1e540f780208023 0x11fc00080231022 0x1e52010c0170036)) (q (w 0x2fdc39e40238046 0x1e0439280111616 0x8400080170046 0x424d80228043) (w 0x2faa010c0210036 0x6c00081f90022 0x8c24d8021002e 0x1c4008c0010036))))))) (q (q (q (q (q (q (w 0x409a849b02c2 0x11742678984802f 0x6e00081330022 0x1dc2010cb5f0e79) (w 0x5a011c01105ca 0x1e4278887b007e 0x1104585872503de 0x1e54342802f07ca)) (q (w 0x4d4307873d16be 0xc8444a80a90002 0x444c286c90a9e 0x3b439240178046) (w 0xcb40568c0f1416 0x225400084070f3a 0x2614364854f0642 0x2b2017c0110f22))) (q (q (w 0x1e542928a47047a 0x16ec1f280f7005e 0x261436480a9002e 0x4d43078011112a) (w 0x1c9200bc0010046 0x1e741f28c0f09ce 0x2a439e8407005e 0x22544c286c916be)) (q (w 0x5c24c88110f22 0x4423f80010046 0x29426340178f02 0x6c1c4800f04f2) (w 0x2a42a780010932 0x444c288950d92 0x51c23687948037 0x1e742c78d3d0e4a)))) (q (q (q (w 0x22544c286c9043e 0x6c3c88001002e 0x7405040238022 0x185400d87910046) (w 0x2614364821f0f3a 0x5c1ca858f112a 0xb6426340178022 0x11a400b808c8037)) (q (w 0xbe00b87928047 0xf0c202826d125d 0x1dc430685790b92 0x163c00b87df13ee) (w 0x14244c2854f0b12 0xbc5a685b5083a 0xde00880230f3a 0x142423480190ee1))) (q (q (w 0x8c3ce802f14f2 0x4b421285788033 0x1cf40eb80190c1a 0x16d43928361006e) (w 0x14245a68a790f9a 0x1e740178531002e 0x44c2854f0046 0x6600886c90022)) (q (w 0x2254172895f00d1 0xbc00880230f3a 0xde00080190f2a 0xa43c08939005d) (w 0x1e742c780370ee2 0x4400c87950046 0x2c09b8252805f 0x13b431282d90036))))) (q (q (q (q (w 0x11a440780eb082e 0x4b44c2860d0a9e 0x1cf40f180370ee2 0x643ca8011005e) (w 0xbbc19b400b8002 0x5844c38a71001e 0x153c234880f0046 0x1dc409689850c1a)) (q (w 0xbc39e81e3006e 0x400c87950022 0x16a42eb823e8037 0x9e40438bc7098e) (w 0x2c00d80ef040e 0x1834017873d03c6 0x1e5444a89850a9e 0x1dc42348019101e))) (q (q (w 0x1b240088001006e 0xec3ca40018022 0x140d086151186 0x117c3c9879108a2) (w 0x5c00080110b12 0x109c32a844c8003 0x117424c882d0426 0x3a005c00105e2)) (q (w 0x182c33483cd0922 0x444c2800a8023 0xbc43ce85ab120e 0x5e000849908ba) (w 0x1e7200cc00106a9 0x5e00b801b8c5e 0x9a4011c0010a09 0x2a413b8293098e)))) (q (q (q (w 0x4305854f05ea 0xde00084dc805f 0x1c2a01dc00102fd 0x34543c04017802e) (w 0x1e5400c87251556 0xfe000879d07d2 0x6b417586311535 0x153c544856502ee)) (q (w 0x12bc39e89410c16 0x422e82130f2a 0x1843058940809b 0x13ac24b80e50326) (w 0x4026853116e2 0x5e00b879d007e 0xc5c15d80e5001d 0x1dc400082e70286))) (q (q (w 0x5e3ce862f002e 0x182c19183010659 0x9c201fc9850002 0x13622e83bd02ee) (w 0x5c3ce803f1129 0x468a40178036 0xfe274804c8037 0x13600082131a09)) (q (w 0x2bca02dc0010681 0x10541f2800f095a 0x12642d582f10caa 0x4109882d0016) (w 0x1c2c005c00106c6 0x7ec197405d8f26 0x67412b811d04be 0xbc10686490242)))))) (q (q (q (q (q (w 0x2e000800b0426 0x174030c045002d 0x954025816480bb 0xef413a800f00ca) (w 0x105422582e906ba 0x127432f830502f2 0x84c00b8627105a 0x1743ca870b0002)) (q (w 0x18e00f870a80bb 0x131a02ec00100ba 0x19a400780a50022 0xbc419a849908ba) (w 0x1743c989850002 0x15542fc8bc68023 0x42c276891f001e 0x44c2854f093a))) (q (q (w 0xa9c21f86f680d3 0x78c4368ae70392 0x1a439289390e7a 0xf944c285c505ea) (w 0x127441686bf07da 0x1e5444a8001002e 0x174008878100c2 0x403140118e16)) (q (w 0x149c290863880bb 0x4602e801080c3 0x84c00b862705ed 0x79420f40638002) (w 0x8c4252806f085a 0x95c08e825f0e4a 0x5c106817f033a 0x410982fd0292)))) (q (q (q (w 0x74c1cc80d680d3 0x1a43c0836d035e 0x1f7c3cc873d1836 0x1e4c3ca802f0c2a) (w 0xbe3cd8017060e 0x161c3cc854f00c5 0xbe01780638b9e 0x1a617580e50609)) (q (w 0xa92017c02f0021 0x1e54036c11708f6 0x2d41c7406f802e 0x14c1108b81061e) (w 0x84c106825f04ae 0x42038c001022e 0x2f62037c02f00de 0x16dc3738bdb007a))) (q (q (w 0xf608b809b0a12 0x116420686a90565 0x54c0a28bdf000e 0x74c02f8aa50a16) (w 0x1e040008117055a 0x1c92003c469002e 0x2f7c1e3405f8076 0xa5c0608153016e)) (q (w 0x408b81c7076a 0x1cc02f800680e7 0x1bc008802f08d2 0x71443640078f2a) (w 0x1e4c0cf8725005f 0x2c3c0406f8002 0xc1c3cd806f0f26 0x1e62003c011000e))))) (q (q (q (q (w 0x186c21483110aea 0x45c30a836d02de 0x5c03887810017 0x18c00880070f36) (w 0x18e0008068800f 0xaa450482a1103d 0x15ac15780698c2a 0x3072037c017130a)) (q (w 0x1bdc3ca8725088e 0x74c0e7879304a2 0x1cc2038c307038a 0x1c43d887b9033e) (w 0x403781d3038a 0x67c3c9406f8b1e 0x1c600087250f2a 0x1be008806f000d))) (q (q (w 0x44037800b002d 0x1cf401f850e8017 0x1c439284af107a 0x1bda01fc0010f26) (w 0x295c08780fb0afa 0x29e43ca8031092e 0x11a44c280a9007e 0x5c3cd87930f02)) (q (w 0x44003800b0b1e 0x2440428a568063 0x1924029894f0132 0x54c0c487fe807f) (w 0xec392803f1702 0x1cf4152879500c2 0x45c3cd87810f32 0x163c2008589002e)))) (q (q (q (w 0x44018800b000e 0x40098984800f 0x1e00387708017 0x95c10e82950081) (w 0xaec0078011846a 0x4173821300c6 0x40038013130a 0x1c3446f861e800f)) (q (w 0x93c021800f01ba 0x118c1a080b5005a 0x2b2414d84cb075a 0x410980070b42) (w 0x1c2538790802f 0x125427f8538805b 0xba418288d50c06 0x13c12680c902b2))) (q (q (w 0x15c032813304be 0x120c109865709fa 0x10d2018c001000e 0xc401fc00f00d6) (w 0x1c20a865709fa 0x129a018c0010426 0x1c018870d078a 0x1e4c00b879d0426)) (q (w 0x8c423140178002 0xc60008065043a 0x1ac10e823308c5 0x1054018800f007e) (w 0x84c3ce80318002 0x15c01640418002 0x19410e82310cc6 0x13741098415007e)))))))) (q (q (q (q (q (q (q (w 0x10400080070c4e 0x1aaa00bc70b002e 0x16d403481190a66 0xdb440f816f0732) (w 0x15ac2e780070c2a 0xb63ce89850002 0x261410d85c708c5 0x1dc40008007005a)) (q (w 0x5a016c793002e 0x1e0a00bc02d112a 0x7630a8007003a 0xb6000801f0f01) (w 0x118a00bc70b002e 0xcb401f80650956 0x10e0008213082a 0x1e742848acd04f9))) (q (q (w 0x400b84830086 0x16244b7813a80af 0x186566879d06da 0x114430a81a10bc1) (w 0x1dcc171806706de 0x11fc003855300c2 0x10202bc01700ae 0x163c14440398072)) (q (w 0xe461e8acd0f3a 0x5201cc01700ae 0x5c01c8707159a 0x1e0c00e86c68073) (w 0x1c2c0008007003e 0x1e4200bc039002e 0x6543b8401d800e 0x1e3a020c0170073)))) (q (q (q (w 0x15e062800101b2 0x345400c80c50e45 0x10400e81a700ae 0x5e3b88001002e) (w 0x9a42e3821b08bd 0xbd4003879d00b6 0x10ec0d440418002 0x10c388804d19d6)) (q (w 0xc12021c001002e 0x41a240578002 0x18600080e480b7 0xb9a031c00101f1) (w 0x417440678002 0x1ae000833e80d3 0x198a037c0010431 0x42c840738002))) (q (q (w 0x1e6000833480eb 0x118a03dc00108a5 0x42af407f8002 0x21600085aa8107) (w 0x187a043c0010c2d 0x432b408d8002 0x246000819e811f 0x11aa04cc0010e05)) (q (w 0x42a4409b8002 0x4e0008012813b 0xfd2050c0010231 0x407840a58002) (w 0x2ae00080d0814f 0x382056c00105e9 0x42b640af8002 0x2de00080e88167))))) (q (q (q (q (w 0xa1a05cc0011059 0x40d440bd8002 0x3060008292817f 0x7a061c0010425) (w 0x4148401f8002 0x2060008080818b 0x9a063c0010421 0x420a40278002)) (q (w 0x33600084828197 0xc5a067c0010435 0x415540d18002 0x35e000848c81a7) (w 0x50a06ac00101a9 0x41f940d98002 0x376000850081b7 0x13f206fc0010a39))) (q (q (w 0x41ef40e18002 0x15ac02189408003 0x14fa071c5890f3a 0x256c04788d50c06) (w 0x12c02780070936 0x32c01f8065043a 0x2684270404b8186 0x2d43ca804b0f26)) (q (w 0x97c064806900ae 0x334065803f00ca 0x30c2b58017000e 0xfe00e80e30e16) (w 0xfa025c0170f29 0x1fa01fc79b0b12 0x13e00380cf0b8e 0x2612011c02319c5)))) (q (q (q (w 0x1063ce80430082 0x11c08e82a715cd 0x30c066808f01c2 0x10e00f8627000e) (w 0x1dc007866707c9 0x2d0c04b8a1b130e 0x111c0f7860b0936 0x14940ef86c0808f)) (q (w 0xad437b80470546 0x2dc305849b054e 0x11c035827a80cb 0xa8c39e81bf0dee) (w 0x11e30580a90a9e 0x16ec360806f0765 0x2a424d812f0a4a 0x11c14640698c16))) (q (q (w 0x1a4054854f00ca 0x104021898502f6 0x7c3c0801d0096 0x7402580050f26) (w 0x134c01188308083 0x228c6038c2307ca 0x207c2c985a30826 0x206c2da80a10732)) (q (w 0x2b42a7800706da 0x8e30580a90c2a 0xc2020c0410e15 0x1c5c44a80318186) (w 0x225401b40438082 0xfc02087c30086 0x33ac21d80be807f 0x12c3ce8041809a)))))) (q (q (q (q (q (w 0x2b7401584a68087 0xdb400b80070f22 0xfc23f80c30086 0x2614027879c802f) (w 0x1e4401189848057 0x5e00b802b000e 0x12c011c0070599 0x14c3614017802e)) (q (w 0x97c393873f0057 0x1e0c106803b017a 0x1d2a021c0c3000e 0x2f412f87330056) (w 0x30c3c7820d0076 0x83443a85de8057 0x206c2da87810c92 0x11c1bd873c808f))) (q (q (w 0xee01d8780808f 0x11c01d80bd0e45 0xac02187ff09aa 0xfc02580170082) (w 0x104c04f86508057 0x185431f881b0a5e 0x1e04001879c8077 0x28201fc0170096)) (q (w 0x1d2020c00710ea 0x261402080438b8e 0xac01f80170f02 0x1dc43cd804b0046) (w 0x5a011c58f002f 0xc4385402b91ce 0xdc01540318f3a 0x5c2e780310c4e)))) (q (q (q (w 0x79c133807e8063 0x90c56e86f70e7a 0x12c00b87810f3a 0xff41df802507fe) (w 0x1c06080c30ac6 0x5c2e780dd0062 0x2bc2012c02b0a9e 0x3041fe80250c4e)) (q (w 0x30c015854f0ac6 0x5e01180170b9e 0x34a011c0330f39 0x1dc2012c1ef057a) (w 0x440594017802e 0x34406180070e1a 0x183c233402b802e 0x8bc01586c70f26))) (q (q (w 0x30c033879d00fe 0x8bc2334031802e 0x1ea4564807f0bee 0x30c03380070f4e) (w 0x30a418d4033802e 0x19c0a78105006f 0x5c01380d1016a 0xc400b860f007f)) (q (w 0xce01980318656 0x30c04380cb001d 0x3643858041802e 0x250c0464047802e) (w 0x1e4c22880110082 0x2d4061802b008e 0xae019801701a2 0xe7c15384a302a9))))) (q (q (q (q (w 0x9c06880b50186 0x3a015c02b002e 0x3440338083015e 0x8bc12b4033802e) (w 0x1e0c023c20d00ea 0x5c06180070f4e 0x3543c0404b8056 0xac026c0170c1e)) (q (w 0x1c2447780f2809f 0xcc02387850f0e 0x5c06180110082 0x1e6c027804b0056) (w 0x1c023810080cb 0x13c01580170186 0x143d8402b80ca 0x12c02780650056))) (q (q (w 0x173c01f80c48057 0x364020860f0056 0xc400e403f802e 0x1e4c4d0808c8063) (w 0x7401f80d1016a 0x30c00880410062 0x1b3c3924031802e 0x4401980310f26)) (q (w 0x5c061803f003a 0xd1a018c04d0023 0xc400880070036 0x462c387ae800f) (w 0x442c387fb0f6d 0x5c06880b50026 0xc4003879d0056 0x7401884b1003a)))) (q (q (q (w 0x1c12003c0170016 0x5a2005c70916be 0x117451880a7032e 0x1c04284990172) (w 0x21425d82d08023 0x4c43687388027 0xb3c3914013836e 0x12ec00880130e76)) (q (w 0x2e3c9800b010a 0x1caa008c1750109 0x443ce8ad30f92 0x1eac3c387110e86) (w 0x1e82005c00b0eee 0x2e00587830126 0x843b784af0e75 0x7343c340118016))) (q (q (w 0x28c2005c00b0022 0x1e424c812f160a 0x46003845d0172 0xe43c987910e16) (w 0x2e3ca87810016 0x1b2406c809d0135 0x1e4400381410c1e 0x31c02b40138042)) (q (w 0x18404d401780c6 0x36400b894d001e 0x1e4c009800a802f 0x183c03380168027) (w 0x4e0098794802f 0x1e0c3c286c9002d 0x2e003800b0026 0x1c92009c0070f2d))))))) (q (q (q (q (q (q (w 0x8dc005401d8032 0x2c555801c8017 0x2e3c087950ee2 0x1c385800101f9) (w 0x7600386c88003 0x50401b40018002 0x183c03380010012 0x1e4c3c0800b004e)) (q (w 0x2e00d879c8003 0x29e402f401b8002 0x63ca80010036 0x1e2200dc0ab0ef1) (w 0x2010c0070c22 0xdb4028402b8112 0x4284847f068e 0x2018c79d0056))) (q (q (w 0x1c1ac4033959a 0x1e92018c0310066 0x423f8347119e 0x1b1c3ce80310056) (w 0x11400040318002 0x161405140318062 0x31c4344033800e 0x1834059831d00ae)) (q (w 0xcc07f8081118e 0x11fc00a82e300ce 0x5601880010f3a 0x3a019c5850025) (w 0x20430680db01ae 0x3e00387bd0ef2 0x1cc43482990f31 0x2c6a01bc77101b6)))) (q (q (q (w 0x1cbc03388c700f6 0x189c05c80370e42 0x1e9201bc509173e 0x9c19c8509027a) (w 0x1c2c01b87710a12 0x400a87810066 0x16c438a40158062 0x3fa019c0070d8e)) (q (w 0x11fc17180330672 0xce00080310a12 0x14ec1d184bf0871 0x74c1f58a0716c2) (w 0x1e0430a80010a12 0x1e7200ac033002a 0x163405d402b8056 0x5423f802b0f3a))) (q (q (w 0x252019c0070002 0x18541f5841d055e 0x9c3b840378a12 0xde0008acd006e) (w 0x5401b858d0f11 0x2c00ac0070066 0x4036805c8017 0x52005c0150016)) (q (w 0x2e0058771001a 0x1b1c005802b0a0d 0x3a006c0070002 0x162c00387130b0e) (w 0x1ef2007c0310016 0x1d14396807312fe 0x2cfc5cf80670b0e 0x1c28487890ef2))))) (q (q (q (q (w 0x4018800f0b16 0x2c2c7800d0016 0x565668782801f 0x5600a818f0041) (w 0x1e8c3bc80271479 0x1c00a85090f12 0x4006800f0b16 0x162c06f400f8016)) (q (w 0xac01e8007072a 0x163c000800b001e 0x1c00d40158016 0x173c00a801b8b16) (w 0x165200ac00f0016 0x7c1ca80df078a 0x1e8a010c0070c4e 0x1e42015c00718ba))) (q (q (w 0x6c284802b031e 0x5400680210b9e 0x1e54000800b001e 0x2e09281628003) (w 0x3604881790e1d 0x1f2439780350e51 0x400685850e16 0x4401a8746801b)) (q (w 0x3438580010f26 0x1e4a006c0130b0a 0x16341ca8771002e 0xf92006c013001a) (w 0x93c5b680fd0116 0x126c321807d00fe 0x1c2c0038b9b000e 0x772007c79d0002)))) (q (q (q (w 0x1634007401189e6 0x1c92007c7930026 0x1e444c88099004a 0x3c00680010936) (w 0x1c2c009858d0f26 0x24006c70b005a 0x1e7400887248013 0x34000802f0012)) (q (w 0xebc61f803a8013 0x4c00680010a62 0x2b6c038400f86da 0x242c2800f0f22) (w 0x4c000853106da 0x23846984009801a 0x9c4638019014a 0x1643b880fd0f22))) (q (q (w 0x4c000858d0f3a 0x241ca800d0292 0x1a5c3e6400f800e 0x206c1428a0d0732) (w 0x18540dd83731116 0x440a0873c8023 0x1dc407e88c7014a 0x2400785850b1a)) (q (w 0x26003800d0026 0x1cf2006c5310045 0x16cc2da800d056e 0xc05e820d00b6) (w 0x1c00087810c92 0x2c400480130b1a 0xe3c980010012 0xe7402982a70885)))))) (q (q (q (q (w 0xc74082802702a6 0x1834463831906c2 0xc5cd400980ce 0x24e41714003800e) (w 0x2a006c47f0e72 0x2e0f1849d0172 0x1e4404480550f39 0x1e42007c001000a)) (q (w 0x4002800f0016 0xc385801f0f02 0x6442ba89ee800b 0x2e0c5836d0ae2) (w 0xc12c8013001a 0x34101874a801b 0x360018653167e 0x27bc2ba861b01fd))) (q (q (w 0x45c1b68a510622 0x2a007c47f05c6 0x1dc40098003022e 0x3f2005c003001e) (w 0x26003800b0012 0x11fc29880490f39 0x20a402187468017 0x16c2c285b30b6a)) (q (w 0x40068649041a 0x1c31380130006 0x1d1c30680d4801b 0xce43c5400f8e76) (w 0x161400780290a32 0x4c0018001001a 0x2f43c0400d8012 0x2c0048001001a)))) (w 0x1400180010012 0x1c4e4879b003a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h36 h44 h52 h58 h59 h60 h63 h64 h92 h94 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2680955 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z894,(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨Z332,(R u21 Z1130 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3496⟩,⟨Z510,(R u94 Z1319 94),Z2383,Z3916⟩,⟨(R Z668 u69 69),Z1580,(R Z2645 u116 116),(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z63 65),Z936,(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨(R u1 Z420 1),(R u85 Z1170 85),(R (R Z2273 u100 100) u124 124),Z3639⟩,⟨Z534,Z1393,Z2412,Z3945⟩,⟨Z753,(R u94 Z1634 94),Z2790,Z4115⟩⟩,⟨⟨(R u65 Z116 65),Z982,Z2051,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z470,Z1215,Z2333,Z3746⟩,⟨Z557,(R u94 Z1533 94),Z2482,Z3971⟩,⟨Z787,(R (R Z1761 u97 97) u100 100),(R u63 Z2826 63),Z4146⟩⟩,⟨⟨Z172,(R u21 Z1046 21),(R u121 Z2100 121),Z3351⟩,⟨Z491,(R u57 Z1245 57),Z2359,Z3824⟩,⟨Z613,Z1553,(R (R Z2588 u116 116) u122 122),Z4034⟩,⟨Z809,(R u101 Z1891 101),(R Z2908 u116 116),Z809⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z903,(R u37 Z1960 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z346,(R u21 Z1141 21),Z2214,Z3517⟩,⟨Z515,Z1355,(R u63 Z2388 63),Z3925⟩,⟨Z684,Z1587,(R u60 (R u52 Z2656 52) 60),Z4071⟩⟩,⟨⟨(R u65 Z68 65),Z954,(R u101 Z2000 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z440 65),Z1187,(R u37 Z2287 37),Z3661⟩,⟨Z542,(R u94 (R u85 Z1475 85) 94),Z2421,Z3951⟩,⟨Z771,(R u94 Z1647 94),Z2794,Z4122⟩⟩,⟨⟨(R u65 Z127 65),Z990,(R Z2058 u100 100),Z3310⟩,⟨Z474,Z1219,Z2341,Z3756⟩,⟨Z565,(R u94 Z1539 94),Z2486,Z3977⟩,⟨Z791,Z1785,Z2842,Z791⟩⟩,⟨⟨Z179,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2117,Z3420⟩,⟨Z497,(R u121 Z1268 121),Z2366,Z3868⟩,⟨(R Z617 u92 92),Z1558,(R (R Z2593 u116 116) u122 122),Z4041⟩,⟨Z813,(R u37 Z1907 37),(R u57 Z2924 57),Z813⟩⟩⟩,⟨⟨⟨Z35,Z923,(R u37 Z1971 37),(R (R Z3050 u124 124) u127 127)⟩,⟨Z397,(R Z1154 u151 151),Z2220,Z3524⟩,⟨Z519,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 Z2392 63),Z3931⟩,⟨(R u94 Z703 94),(R Z1603 u127 127),(R u52 (R Z2670 u36 36) 52),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨Z88,Z968,Z2020,(R u94 Z3193 94)⟩,⟨(R u65 Z449 65),Z1196,(R u101 Z2311 101),Z3668⟩,⟨Z546,(R u85 Z1487 85),Z2435,Z3957⟩,⟨Z777,Z1730,(R Z2803 u117 117),Z4129⟩⟩,⟨⟨Z139,Z1018,(R u57 Z2067 57),Z3318⟩,⟨Z478,Z1224,Z2345,Z3774⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u94 Z1543 94),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4019⟩,⟨Z795,Z1810,(R u52 Z2860 52),Z795⟩⟩,⟨⟨(R Z190 u100 100),(R u21 Z1083 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3430⟩,⟨Z501,(R u121 Z1280 121),Z2370,Z3900⟩,⟨Z645,(R u63 Z1562 63),(R u52 Z2604 52),(R (R Z4053 u36 36) u100 100)⟩,⟨Z817,(R u37 Z1913 37),(R u57 Z2928 57),Z817⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z929,(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨Z404,(R u85 Z1166 85),Z2253,Z3612⟩,⟨Z528,(R Z1389 u92 92),(R u63 Z2401 63),Z3938⟩,⟨Z719,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2768,(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z102 1),Z972,(R Z2034 u36 36),(R u63 Z3231 63)⟩,⟨Z462,Z1202,Z2325,Z3697⟩,⟨Z551,(R u94 Z1527 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3965⟩,⟨Z782,Z1756,(R u63 Z2814 63),Z4137⟩⟩,⟨⟨Z152,(R Z1038 u116 116),(R u57 Z2080 57),Z3323⟩,⟨Z484,Z1228,Z2351,Z3817⟩,⟨Z596,(R u94 Z1547 94),(R u52 Z2553 52),Z4025⟩,⟨Z805,(R (R Z1814 u97 97) u100 100),Z2895,Z805⟩⟩,⟨⟨Z291,(R u85 Z1109 85),(R Z2167 u122 122),Z3488⟩,⟨Z505,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2374,Z3907⟩,⟨Z657,(R u63 Z1571 63),(R Z2641 u116 116),Z4057⟩,⟨Z822,(R u101 Z1935 101),(R u121 Z2937 121),Z822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z897,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨Z334,(R u21 Z1131 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3500⟩,⟨Z511,(R u94 Z1331 94),(R u63 Z2385 63),Z3918⟩,⟨(R Z669 u69 69),Z1582,Z2646,Z4068⟩⟩,⟨⟨(R u65 Z64 65),Z941,(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨(R Z429 u137 137),(R u85 Z1171 85),(R (R Z2274 u100 100) u124 124),Z3645⟩,⟨Z538,Z1447,Z2413,Z3946⟩,⟨Z757,(R u94 Z1635 94),Z2791,Z4116⟩⟩,⟨⟨(R u65 Z117 65),(R Z983 u81 81),Z2052,Z3304⟩,⟨Z471,Z1216,Z2335,Z3747⟩,⟨Z558,(R u94 Z1536 94),Z2483,Z3972⟩,⟨Z788,Z1765,(R Z2829 u53 53),Z4150⟩⟩,⟨⟨Z173,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2102 121),Z3359⟩,⟨Z492,(R u57 Z1248 57),Z2361,Z3825⟩,⟨(R Z614 u92 92),Z1554,(R (R Z2589 u116 116) u122 122),Z4035⟩,⟨Z810,(R u101 Z1895 101),Z2909,Z810⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z906 u17 17),(R u37 Z1961 37),(R u121 Z3039 121)⟩,⟨(R Z347 u69 69),(R u21 Z1142 21),Z2217,Z3519⟩,⟨Z516,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2389,(R (R Z3928 u36 36) u100 100)⟩,⟨Z698,Z1591,(R u60 (R u52 Z2658 52) 60),Z4072⟩⟩,⟨⟨(R u65 Z69 65),Z956,Z2009,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),Z1190,(R Z2299 u173 173),Z3663⟩,⟨Z543,(R u94 (R u85 Z1478 85) 94),Z2426,Z3952⟩,⟨Z772,(R Z1657 u92 92),Z2796,Z4124⟩⟩,⟨⟨(R u65 Z128 65),Z992,(R Z2059 u100 100),(R (R Z3311 u124 124) u127 127)⟩,⟨Z475,Z1221,Z2342,Z3765⟩,⟨Z566,(R u94 Z1540 94),Z2487,Z3979⟩,⟨Z792,(R (R Z1788 u33 33) u36 36),Z2851,Z792⟩⟩,⟨⟨Z181,Z1076,Z2135,Z3422⟩,⟨Z498,(R u121 Z1271 121),Z2367,Z3895⟩,⟨(R Z639 u5 5),Z1559,Z2594,Z4043⟩,⟨Z814,(R u37 Z1908 37),(R u57 Z2925 57),Z814⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z924,(R u37 Z1972 37),Z3105⟩,⟨Z400,(R u85 Z1156 85),Z2221,Z3525⟩,⟨Z520,Z1385,(R u63 Z2394 63),Z3932⟩,⟨(R u94 Z705 94),(R Z1605 u127 127),Z2753,(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z90 1),Z969,Z2025,(R u94 Z3200 94)⟩,⟨Z455,Z1197,(R u101 Z2316 101),Z3670⟩,⟨Z547,(R u85 Z1488 85),Z2439,Z3959⟩,⟨Z778,Z1732,(R Z2804 u117 117),Z4131⟩⟩,⟨⟨Z141,Z1027,(R u57 Z2070 57),Z3319⟩,⟨Z479,Z1225,Z2346,Z3800⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u94 Z1544 94),Z2541,(R (R Z4022 u36 36) u100 100)⟩,⟨Z796,Z1811,Z2863,Z796⟩⟩,⟨⟨Z284,(R u85 Z1103 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3445⟩,⟨Z502,(R Z1282 u81 81),Z2371,Z3902⟩,⟨Z647,(R u63 Z1563 63),Z2610,Z4054⟩,⟨Z819,(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z819⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z930 u81 81),(R u101 Z1986 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z405,(R u85 Z1167 85),Z2256,Z3613⟩,⟨Z531,(R Z1390 u92 92),(R u63 Z2402 63),Z3940⟩,⟨Z724,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2770,(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z103 1),Z979,Z2045,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z463,Z1205,Z2329,Z3701⟩,⟨Z554,(R u94 Z1529 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3966⟩,⟨Z783,Z1757,(R u63 Z2815 63),Z4139⟩⟩,⟨⟨Z155,(R (R Z1039 u92 92) u116 116),(R Z2086 u33 33),Z3325⟩,⟨Z486,Z1235,Z2354,Z3820⟩,⟨Z600,(R u94 Z1548 94),(R u52 Z2557 52),Z4026⟩,⟨Z806,(R u37 Z1879 37),Z2901,Z806⟩⟩,⟨⟨(R Z296 u69 69),(R u94 (R u85 Z1110 85) 94),(R Z2168 u122 122),Z3489⟩,⟨Z506,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2375,Z3908⟩,⟨Z660,(R u63 Z1572 63),(R Z2642 u116 116),Z4058⟩,⟨Z823,(R u101 Z1936 101),(R u121 Z2938 121),Z823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z898,Z1958,(R u121 Z2943 121)⟩,⟨Z335,(R u21 Z1133 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3501⟩,⟨Z512,(R (R Z1338 u92 92) u122 122),Z2386,Z3919⟩,⟨(R Z670 u69 69),Z1584,(R u60 (R u52 Z2649 52) 60),Z4069⟩⟩,⟨⟨(R u65 Z65 65),Z944,(R u101 Z1997 101),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u65 Z434 65),Z1180,(R u37 Z2278 37),Z3649⟩,⟨Z539,(R u21 Z1461 21),Z2415,(R (R Z3949 u36 36) u100 100)⟩,⟨Z761,Z1641,Z2792,Z4117⟩⟩,⟨⟨(R u65 Z118 65),(R Z988 u81 81),Z2053,Z3305⟩,⟨Z472,Z1217,Z2339,Z3749⟩,⟨Z560,(R u94 Z1537 94),Z2484,Z3973⟩,⟨Z789,Z1782,Z2838,Z4152⟩⟩,⟨⟨Z175,(R u85 Z1060 85),(R u121 Z2106 121),Z3412⟩,⟨Z495,(R u57 Z1251 57),Z2362,Z3854⟩,⟨(R Z615 u92 92),Z1556,(R (R Z2591 u116 116) u122 122),(R (R Z4038 u36 36) u100 100)⟩,⟨Z811,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2910 u116 116),Z811⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z920,(R u37 Z1969 37),(R u121 Z3040 121)⟩,⟨(R Z349 u69 69),(R u21 Z1143 21),Z2218,Z3521⟩,⟨Z517,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u63 Z2390 63),Z3929⟩,⟨(R u94 Z700 94),Z1596,(R u60 (R u52 Z2662 52) 60),Z4075⟩⟩,⟨⟨(R u65 Z70 65),(R Z959 u17 17),Z2011,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),Z1191,(R u101 Z2304 101),Z3665⟩,⟨Z544,(R u94 (R u85 Z1481 85) 94),(R Z2429 u127 127),Z3953⟩,⟨Z773,Z1712,Z2797,Z4125⟩⟩,⟨⟨(R u65 Z129 65),Z1001,(R Z2060 u100 100),(R (R Z3315 u124 124) u127 127)⟩,⟨Z476,Z1222,Z2343,Z3769⟩,⟨Z567,(R u94 Z1541 94),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4017⟩,⟨Z793,Z1808,(R (R Z2856 u117 117) u127 127),Z793⟩⟩,⟨⟨Z184,(R u21 Z1077 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3424⟩,⟨Z499,(R u121 Z1274 121),Z2368,Z3896⟩,⟨(R Z640 u5 5),(R u63 Z1560 63),(R u52 Z2600 52),Z4046⟩,⟨Z815,(R u37 Z1910 37),(R u57 Z2926 57),Z815⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z925,(R u37 Z1974 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z401,(R u85 Z1157 85),Z2222,Z3545⟩,⟨Z521,Z1387,Z2395,Z3933⟩,⟨(R u94 Z709 94),Z1606,Z2764,(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z91 1),Z970,Z2026,(R u94 Z3204 94)⟩,⟨Z459,Z1199,(R u101 Z2317 101),Z3689⟩,⟨Z548,(R u85 Z1490 85),Z2450,Z3963⟩,⟨Z780,(R (R Z1735 u33 33) u36 36),Z2806,Z4133⟩⟩,⟨⟨Z146,(R Z1036 u92 92),(R u57 Z2074 57),Z3321⟩,⟨Z480,Z1226,Z2348,Z3810⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u94 Z1545 94),(R u52 Z2544 52),Z4023⟩,⟨Z797,(R (R Z1812 u97 97) u100 100),Z2888,Z797⟩⟩,⟨⟨Z287,(R u94 (R u85 Z1104 85) 94),(R Z2164 u122 122),Z3447⟩,⟨Z503,Z1288,Z2372,Z3903⟩,⟨Z648,(R u63 Z1566 63),Z2613,Z4055⟩,⟨Z820,(R u101 Z1933 101),(R u121 Z2935 121),Z820⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z932 u81 81),(R u101 Z1987 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z408 1),(R u85 Z1168 85),Z2262,Z3632⟩,⟨Z532,(R Z1391 u92 92),Z2404,Z3943⟩,⟨Z751,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2771,(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z104 1),Z980,Z2046,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z465,Z1213,Z2330,Z3703⟩,⟨Z555,(R u94 Z1530 94),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3969 u36 36) u100 100)⟩,⟨Z784,Z1758,(R u63 Z2823 63),Z4141⟩⟩,⟨⟨Z158,(R (R Z1040 u92 92) u116 116),(R u121 Z2093 121),Z3327⟩,⟨Z488,(R u57 Z1239 57),Z2356,Z3821⟩,⟨Z609,(R u94 Z1550 94),Z2560,Z4027⟩,⟨Z807,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2906 u116 116),Z807⟩⟩,⟨⟨(R Z298 u69 69),(R u94 (R u85 Z1111 85) 94),(R Z2169 u122 122),Z3491⟩,⟨Z507,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2379,Z3909⟩,⟨Z663,(R u63 Z1573 63),(R Z2643 u116 116),Z4061⟩,⟨Z824,(R u101 Z1937 101),(R u121 Z2939 121),Z824⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z901,(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨Z344,(R u21 Z1140 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3505⟩,⟨Z513,Z1341,Z2387,Z3924⟩,⟨Z671,Z1585,(R u60 (R u52 Z2652 52) 60),Z4070⟩⟩,⟨⟨(R u65 Z67 65),Z953,(R u101 Z1998 101),Z3158⟩,⟨(R u65 Z437 65),Z1182,(R u37 Z2281 37),Z3651⟩,⟨Z541,(R (R Z1470 u30 30) u157 157),Z2417,Z3950⟩,⟨Z763,(R u94 Z1646 94),Z2793,Z4120⟩⟩,⟨⟨(R u65 Z126 65),Z989,Z2057,Z3306⟩,⟨Z473,Z1218,Z2340,Z3752⟩,⟨Z564,(R u94 Z1538 94),Z2485,Z3974⟩,⟨Z790,Z1783,Z2839,Z4163⟩⟩,⟨⟨Z178,(R u85 Z1066 85),(R u121 Z2109 121),Z3417⟩,⟨Z496,(R u121 Z1265 121),Z2365,Z3866⟩,⟨(R Z616 u92 92),(R u63 Z1557 63),(R Z2592 u122 122),Z4040⟩,⟨Z812,(R u37 Z1906 37),(R Z2911 u116 116),Z812⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z922,(R u37 Z1970 37),(R u121 Z3041 121)⟩,⟨(R Z352 u69 69),(R u21 Z1144 21),Z2219,Z3522⟩,⟨Z518,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2391,Z3930⟩,⟨Z702,(R Z1601 u127 127),(R u60 (R u52 Z2665 52) 60),Z4077⟩⟩,⟨⟨(R u65 Z71 65),Z967,Z2019,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),Z1193,(R u101 Z2310 101),Z3666⟩,⟨Z545,(R u94 (R u85 Z1482 85) 94),(R Z2434 u127 127),Z3954⟩,⟨Z775,Z1729,(R Z2802 u117 117),Z4126⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1010 u28 28) u148 148),Z2064,Z3317⟩,⟨Z477,Z1223,Z2344,Z3773⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u94 Z1542 94),(R u121 Z2516 121),Z4018⟩,⟨Z794,Z1809,Z2859,Z794⟩⟩,⟨⟨(R Z189 u100 100),(R u21 Z1080 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3427⟩,⟨Z500,(R u121 Z1277 121),Z2369,Z3897⟩,⟨(R Z642 u5 5),Z1561,(R u52 Z2601 52),Z4050⟩,⟨Z816,(R u37 Z1911 37),(R u57 Z2927 57),Z816⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z927,(R Z1983 u167 167),(R u57 Z3111 57)⟩,⟨Z403,(R u85 Z1159 85),Z2250,Z3608⟩,⟨Z522,(R Z1388 u92 92),(R u63 Z2399 63),Z3936⟩,⟨(R u94 Z713 94),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2767,(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z92 1),Z971,Z2031,(R Z3205 u122 122)⟩,⟨Z460,Z1200,(R u101 Z2322 101),Z3694⟩,⟨Z550,(R u85 Z1493 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3964⟩,⟨Z781,Z1755,(R u63 Z2811 63),Z4134⟩⟩,⟨⟨Z149,(R (R Z1037 u92 92) u116 116),(R u57 Z2076 57),Z3322⟩,⟨Z481,Z1227,Z2349,Z3816⟩,⟨Z593,(R u94 Z1546 94),Z2548,Z4024⟩,⟨Z804,(R (R Z1813 u97 97) u100 100),Z2893,Z804⟩⟩,⟨⟨Z288,(R u94 (R u85 Z1107 85) 94),(R Z2166 u122 122),Z3449⟩,⟨Z504,Z1296,Z2373,(R (R Z3906 u36 36) u100 100)⟩,⟨Z650,(R u63 Z1569 63),Z2639,Z4056⟩,⟨Z821,(R u101 Z1934 101),(R u121 Z2936 121),Z821⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z934 u81 81),(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨(R u1 Z415 1),(R u85 Z1169 85),(R (R Z2270 u100 100) u124 124),Z3635⟩,⟨Z533,(R Z1392 u92 92),Z2409,Z3944⟩,⟨Z752,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2776 u53 53),Z4114⟩⟩,⟨⟨(R u65 Z115 65),Z981,Z2047,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z469,Z1214,Z2332,Z3742⟩,⟨Z556,(R u94 Z1532 94),Z2468,Z3970⟩,⟨Z785,(R (R Z1760 u97 97) u100 100),(R u63 Z2824 63),Z4144⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1041 u92 92) u116 116),(R u121 Z2096 121),Z3328⟩,⟨Z489,(R u57 Z1242 57),Z2358,Z3823⟩,⟨(R Z612 u92 92),(R u94 Z1551 94),Z2586,Z4030⟩,⟨Z808,(R u101 Z1889 101),(R Z2907 u116 116),Z808⟩⟩,⟨⟨Z331,Z1129,Z2170,Z3495⟩,⟨Z508,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2382,Z3911⟩,⟨(R Z665 u69 69),Z1574,(R Z2644 u116 116),Z4063⟩,⟨Z883,(R u101 Z1938 101),(R u121 Z2940 121),Z883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
