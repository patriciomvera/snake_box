import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2506315 : Store4 := (node (node (node (node (node (lf 155655) (lf 1450033) (lf 9076798002144061571222) (lf 17114816731)) (node (lf 2951695242168969052172) (lf 4362575901) (lf 9298154428528259072156) (lf 3293467)) (node (lf 6241394717) (lf 1459221259950268420) (lf 128108608413863) (lf 3309923)) (node (lf 1035923583082487942) (lf 7449731143) (lf 15906709681) (lf 116559507521576))) (node (node (lf 882795696314450053) (lf 12953460909) (lf 15101272217) (lf 1139548161054703836)) (node (lf 204805) (lf 864795044787617948) (lf 140202699579599) (lf 3260715)) (node (lf 10625756967207516209176) (lf 15503843527) (lf 16712016103) (lf 3187075)) (node (lf 128104984289447) (lf 53331750395921) (lf 2056437) (lf 123158187999296))) (node (node (lf 13356032135) (lf 4026941476) (lf 53332555817045) (lf 1148555360443678942)) (node (lf 10256777027746147745798) (lf 11732696719620923899950) (lf 1013431976446263456) (lf 3178821)) (node (lf 3020234789) (lf 1044949476048404616) (lf 68726792429645) (lf 105563317338136)) (node (lf 3288703013) (lf 6107603027) (lf 16712114405) (lf 138552827412566))) (node (node (lf 92919001325701) (lf 8254890043) (lf 123709890977949) (lf 3350935)) (node (lf 1677910025) (lf 35738289045536) (lf 9003074085041039229124) (lf 3211601)) (node (lf 56628540153895) (lf 6241755205) (lf 69826438094895) (lf 125354795368476)) (node (lf 3288719399) (lf 9003002018649834406084) (lf 1121531563521933528) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 26941055115281) (lf 123709622509781) (lf 68727732019293)) (node (lf 1204243) (lf 4094009373) (lf 53332690001999) (lf 3326241)) (node (lf 1318945) (lf 15369674949) (lf 9076843046387410583718) (lf 3228009)) (node (lf 22542605918217) (lf 7449731087) (lf 1071986469257216176) (lf 126455112319016))) (node (node (lf 4764803079) (lf 1466419) (lf 6241869907) (lf 9335178535360133824700)) (node (lf 696349) (lf 1564735) (lf 1843297) (lf 3211569)) (node (lf 123705863938201) (lf 15503777927) (lf 136904835915945) (lf 83572547584016)) (node (lf 1044928033423917192) (lf 1712335) (lf 2056439) (lf 139650862661696))) (node (node (lf 22541666164743) (lf 34088551858198) (lf 53332555767885) (lf 1148553160883421374)) (node (lf 100615582834823) (lf 106115691372719) (lf 194620404039779) (lf 3342661)) (node (lf 55528088969221) (lf 647245) (lf 16980484325) (lf 125354526933016)) (node (lf 7315234853) (lf 12470404365078758055954) (lf 16443547861) (lf 136354475212896))) (node (node (lf 10268844169) (lf 12685107379) (lf 123709890928845) (lf 3244301)) (node (lf 972865490711134344) (lf 106115691323553) (lf 9003074083391570215076) (lf 3227987)) (node (lf 10846928735012546469894) (lf 6241755149) (lf 16040911055) (lf 1376296)) (node (lf 3154436111) (lf 1098999269653364932) (lf 136905708339416) (lf 3154436111)))) (node (node (node (lf 2483101701) (lf 11215841098488869093392) (lf 123709622509721) (lf 68727664902236)) (node (lf 945853788618670227) (lf 95509714830349899919622172) (lf 69825364418639) (lf 3211559)) (node (lf 53328528777233) (lf 125908377182341) (lf 66527500755045) (lf 3309933)) (node (lf 26940786647049) (lf 16040730831) (lf 1007715) (lf 117659958689846))) (node (node (lf 4765048839) (lf 3959873587) (lf 4501428942933745877018) (lf 69827243532351)) (node (lf 30238247673875) (lf 69823350956087) (lf 53332622934048) (lf 3244349)) (node (lf 106113677861009) (lf 1035945575865442438) (lf 15638241449) (lf 116557896908816)) (node (lf 483373) (lf 1712333) (lf 2056419) (lf 126458065109076))) (node (node (lf 9740061023700435124228) (lf 855784546461073558) (lf 68725987057693) (lf 3195139)) (node (lf 118209782145159) (lf 140200551833775) (lf 59930162520101) (lf 3293511)) (node (lf 125905692598437) (lf 1695949) (lf 16980484269) (lf 139648178307096)) (node (lf 12685025453) (lf 14698602707) (lf 16712130743) (lf 139653278580836))) (node (node (lf 86321394720901) (lf 9224227824150620029082) (lf 123709890863261) (lf 3178773)) (node (lf 118757994471560) (lf 106115624304800) (lf 57731273252903) (lf 3277149)) (node (lf 127005338443943) (lf 15906611405) (lf 16040714415) (lf 1753174)) (node (lf 4058562945784431820814) (lf 47834326425623) (lf 8389615707) (lf 4058562945784431820814)))) (node (node (node (lf 11074084997) (lf 12953460911) (lf 123709622493337) (lf 68726725247036)) (node (lf 237587) (lf 106115557073053) (lf 123710025162959) (lf 3326247)) (node (lf 53330676293657) (lf 56630687883271) (lf 1621353597059760168) (lf 3285391)) (node (lf 468400752277372936) (lf 16040845519) (lf 811059) (lf 138550679928886))) (node (node (lf 10134610055) (lf 12550824083) (lf 14967070931) (lf 69827176415294)) (node (lf 47832447000599) (lf 11732417495893935570990) (lf 1013431976714764496) (lf 3277119)) (node (lf 864779649611399312) (lf 15637995657) (lf 16712016041) (lf 85772107743256)) (node (lf 1532077) (lf 1712273) (lf 1859763) (lf 123159664394326))) (node (node (lf 10268778631) (lf 1107989974220062870) (lf 105181121531399715726917660) (lf 3260675)) (node (lf 963870386017198214) (lf 35738356162593) (lf 486445941139456036) (lf 3244363)) (node (lf 1368103) (lf 1679437) (lf 1135037413527748780) (lf 105563585773596)) (node (lf 15906218149) (lf 5704933445) (lf 16577781975) (lf 139654620758136))) (node (node (lf 113259362508934) (lf 4094124061) (lf 139103053717661) (lf 3277079)) (node (lf 120407060603027) (lf 1613893) (lf 495453140528414790) (lf 3318163)) (node (lf 100617059360903) (lf 5436465223) (lf 1144045712428351662) (lf 2031736)) (node (lf 12819226791) (lf 47834259308566) (lf 13946306041455445753914) (lf 12819226791))))) (node (node (node (node (lf 141838207991812) (lf 35737416622121) (lf 9076770979996205891734) (lf 17114816699)) (node (lf 7674566190327676371080) (lf 8389140541) (lf 1826911) (lf 3178785)) (node (lf 6241624093) (lf 14295867589) (lf 9076870068535266394310) (lf 3342691)) (node (lf 1035927981531652230) (lf 5302181903) (lf 15906513073) (lf 117659019165736))) (node (node (lf 1105927) (lf 12953460905) (lf 16711884953) (lf 1139548161054703804)) (node (lf 5704458245) (lf 1135012671898730652) (lf 1008928926708973774) (lf 3309867)) (node (lf 10625756967207516209168) (lf 13893165191) (lf 1908967) (lf 3219847)) (node (lf 97318121808009) (lf 1513262256791076940) (lf 2007267) (lf 125357211287616))) (node (node (lf 1122313) (lf 1499191) (lf 68725987057755) (lf 1148555360443678910)) (node (lf 10256777044238822162438) (lf 11732696719070832541742) (lf 1013430876934635680) (lf 3195205)) (node (lf 55528357437477) (lf 1044953874094915720) (lf 68726792429613) (lf 116558433779736)) (node (lf 4094042157) (lf 5704933395) (lf 16712114389) (lf 139652339056726))) (node (node (lf 10268778629) (lf 8254906427) (lf 139103053766869) (lf 3178761)) (node (lf 17593863946248) (lf 35738154827808) (lf 9003074085041039229092) (lf 3260753)) (node (lf 56627600613383) (lf 7315497029) (lf 1648378493358686254) (lf 126454307012636)) (node (lf 4228259887) (lf 990910679573217476) (lf 136905708437736) (lf 4228259887)))) (node (node (node (lf 9798992004) (lf 35737416605713) (lf 14564384981) (lf 68727732019261)) (node (lf 188435) (lf 8389107757) (lf 69825498701911) (lf 3178789)) (node (lf 35736342732825) (lf 14295801989) (lf 9076870068535266164902) (lf 3342697)) (node (lf 57727112241189) (lf 4058707078566841466894) (lf 130857723101360) (lf 139649252048936))) (node (node (lf 2617368583) (lf 450611) (lf 8255152219) (lf 1139544861982818492)) (node (lf 696325) (lf 35738356244535) (lf 53332690051105) (lf 3244337)) (node (lf 106113677893777) (lf 127008023109831) (lf 15638257833) (lf 85771570872336)) (node (lf 1044931881915957384) (lf 14027448465) (lf 2023651) (lf 117661971955796))) (node (node (lf 22541666164741) (lf 30239925518358) (lf 68725987057749) (lf 9408965512754617893054)) (node (lf 118207768879239) (lf 140200686117047) (lf 15504023779) (lf 3211591)) (node (lf 6778363941) (lf 745549) (lf 15906676941) (lf 126454038577176)) (node (lf 4094009357) (lf 14430150867) (lf 1135043461982748884) (lf 139653010145376))) (node (node (lf 11342585993) (lf 12685107355) (lf 139103322218709) (lf 3260685)) (node (lf 118757994471574) (lf 106115557105825) (lf 9003074085041038983332) (lf 3277139)) (node (lf 10847144907794660253702) (lf 14027432133) (lf 16040911023) (lf 1490998)) (node (lf 7449468967) (lf 1098999269854716100) (lf 136905574121688) (lf 7449468967)))) (node (node (node (lf 4630585349) (lf 11215908654132681342992) (lf 16711885015) (lf 68727664902204)) (node (lf 1946361875) (lf 106115557187741) (lf 12913288357932669026382) (lf 3227943)) (node (lf 53330676293661) (lf 1026937276964839556) (lf 57731273498665) (lf 3342701)) (node (lf 216195324652584968) (lf 14966972615) (lf 1007699) (lf 123157516910646))) (node (node (lf 10134560903) (lf 3691405331) (lf 14967087323) (lf 69826438225983)) (node (lf 47830433718291) (lf 69823350956079) (lf 436900847076114464) (lf 3277117)) (node (lf 123705863905425) (lf 14564253893) (lf 16712016101) (lf 125353990062096)) (node (lf 483375) (lf 14027432081) (lf 2056403) (lf 136353669906516))) (node (node (lf 9740061028098481635332) (lf 1107989974220161190) (lf 68725718556749) (lf 3219847)) (node (lf 819738705199775878) (lf 864796144299327662) (lf 59930430971973) (lf 3342663)) (node (lf 125905424130181) (lf 1794253) (lf 15906480301) (lf 1277980)) (node (lf 15906250925) (lf 14430134419) (lf 17114783975) (lf 136354877866086))) (node (node (lf 1216014783430647814) (lf 1548349) (lf 139103322218653) (lf 3227925)) (node (lf 1270046982634954770) (lf 869299194305052832) (lf 61029808365639) (lf 3293533)) (node (lf 100616656707719) (lf 15906480269) (lf 140203773452495) (lf 1835104)) (node (lf 11879702695) (lf 52232641372183) (lf 8389615675) (lf 11879702695)))) (node (node (node (lf 13221568645) (lf 11879702673) (lf 16711885013) (lf 139105067180221)) (node (lf 696339) (lf 139101174472877) (lf 140202833862871) (lf 3162411)) (node (lf 53330676293649) (lf 1468220762757849094) (lf 15638257893) (lf 3309935)) (node (lf 468400752277356552) (lf 8781650092566125265038) (lf 679987) (lf 139650191573046))) (node (node (lf 13355835527) (lf 499763) (lf 14967070875) (lf 69826371108926)) (node (lf 47832446984211) (lf 96114251527134608856891438) (lf 8302034753247350751392) (lf 3309887)) (node (lf 1008894837687255184) (lf 14564335813) (lf 1908905) (lf 1245208)) (node (lf 1532079) (lf 15101206673) (lf 1728691) (lf 125358687682646))) (node (node (lf 11342520455) (lf 9076653868811560468630) (lf 105181121517887267174711324) (lf 3293443)) (node (lf 963870385950048390) (lf 35738221944865) (lf 468429893160960036) (lf 3260747)) (node (lf 30239724216359) (lf 5436448837) (lf 1957999) (lf 116558702215196)) (node (lf 15906349229) (lf 6241820741) (lf 16577781943) (lf 139654889193596))) (node (node (lf 1187857) (lf 8389107771) (lf 139103053652125) (lf 3293463)) (node (lf 120409073885339) (lf 55531042086981) (lf 495453140528414758) (lf 3342687)) (node (lf 127005875364007) (lf 6376005711) (lf 16040960233) (lf 2064508)) (node (lf 16040452263) (lf 51682885550102) (lf 17114833147) (lf 16040452263))))) (node (node (node (node (lf 1106053) (lf 26941189333009) (lf 9076798002144061472918) (lf 1144052860663316666)) (node (lf 7674638256168252850312) (lf 68723839311917) (lf 53332690034775) (lf 3244321)) (node (lf 121506840682651) (lf 15369609413) (lf 9076870068535266394278) (lf 3178857)) (node (lf 1384489) (lf 7449862223) (lf 130857723298000) (lf 123156577386536))) (node (node (lf 1543577607) (lf 11879653521) (lf 1794139) (lf 1139548161054572732)) (node (lf 696345) (lf 1135011022429847708) (lf 1144037465621479630) (lf 3326251)) (node (lf 88521223381137) (lf 15503909063) (lf 15638257833) (lf 3309947)) (node (lf 1044931881915957412) (lf 1513254010252525584) (lf 2007251) (lf 126456722931776))) (node (node (lf 13745036271623) (lf 34638307581975) (lf 53332555816989) (lf 1148555360443547838)) (node (lf 100615582834835) (lf 106115691405495) (lf 1859683) (lf 3227973)) (node (lf 2751766533) (lf 1044953874766020744) (lf 1639370194458083372) (lf 117657945423896)) (node (lf 7315267629) (lf 6107619411) (lf 16980549861) (lf 125359358771296))) (node (node (lf 11342520453) (lf 4501284810151336230938) (lf 121510733455517) (lf 3211529)) (node (lf 119307817394327) (lf 106115691421873) (lf 8707908163813707907236) (lf 3293521)) (node (lf 56628540203047) (lf 5167947789) (lf 1648386740299874350) (lf 138548935098396)) (node (lf 7449485359) (lf 1098999269854716114) (lf 136905708437720) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 35737416572945) (lf 119311441764505) (lf 68727731888189)) (node (lf 679955) (lf 8389107741) (lf 69825498701903) (lf 3227941)) (node (lf 53328528777241) (lf 15369543813) (lf 9076870067985174806694) (lf 3178861)) (node (lf 26940786663433) (lf 14027448519) (lf 130857454665904) (lf 105565330604086))) (node (node (lf 2617434119) (lf 483379) (lf 6376087635) (lf 2089087)) (node (lf 10182981046451145162756) (lf 69823350956091) (lf 53332622934096) (lf 3260721)) (node (lf 123705863938193) (lf 118211393151111) (lf 16712016101) (lf 1179664)) (node (lf 1044931881915941000) (lf 15101206735) (lf 2023635) (lf 123159530176596))) (node (node (lf 22541666230281) (lf 34088551759894) (lf 53332555767837) (lf 3162371)) (node (lf 118209782161559) (lf 140200686117039) (lf 15436906723) (lf 3227975)) (node (lf 10773348923201055662084) (lf 745551) (lf 15906676909) (lf 136349643374616)) (node (lf 7315365933) (lf 14698586323) (lf 17114800375) (lf 126459138850916))) (node (node (lf 11342651529) (lf 12819325083) (lf 123709890928797) (lf 3211535)) (node (lf 118757524684936) (lf 869299194305052832) (lf 1892455) (lf 3342675)) (node (lf 10847144912193109417990) (lf 14832771277) (lf 17114718415) (lf 1572928)) (node (lf 4228243471) (lf 1761367) (lf 2056315) (lf 4228243471)))) (node (node (node (lf 303109) (lf 106114751783081) (lf 14564384921) (lf 68727664771132)) (node (lf 204819) (lf 139101174472891) (lf 123710025195735) (lf 3260711)) (node (lf 35736342700049) (lf 1630279) (lf 66527500754985) (lf 3211631)) (node (lf 468400752277372964) (lf 16040714439) (lf 1007667) (lf 125356540198966))) (node (node (lf 11208302727) (lf 12550856883) (lf 16846135515) (lf 69827176546398)) (node (lf 30238247673863) (lf 69823216705591) (lf 53332622835744) (lf 3211583)) (node (lf 123708011454617) (lf 15637995717) (lf 15638241449) (lf 126453501706256)) (node (lf 163831125229612) (lf 15101206733) (lf 2056371) (lf 138552693194836))) (node (node (lf 9731907719) (lf 1107989974220161174) (lf 68725718556701) (lf 3227907)) (node (lf 963853893275631750) (lf 1144019321196298414) (lf 59930162274341) (lf 3162443)) (node (lf 94569275629700) (lf 1794255) (lf 139104127590605) (lf 92369446043676)) (node (lf 12684992677) (lf 14698569875) (lf 17114783959) (lf 138553901154406))) (node (node (lf 96216999387271) (lf 4362575931) (lf 139103053717709) (lf 3293461)) (node (lf 1270064574820999186) (lf 106115624206496) (lf 56631493189671) (lf 3342685)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 140203773452463) (lf 1867876)) (node (lf 12819243183) (lf 51682885648454) (lf 8523833435) (lf 12819243183)))) (node (node (node (lf 11074117765) (lf 106114751766697) (lf 14564368537) (lf 139104664527037)) (node (lf 237593) (lf 139101174472861) (lf 140202833862863) (lf 3195179)) (node (lf 10625612834976674545680) (lf 1468229558850871302) (lf 15638257893) (lf 3342703)) (node (lf 97318121824421) (lf 1712209) (lf 67076786634802) (lf 116561118134336))) (node (node (lf 11208417415) (lf 417829) (lf 9224371956933029675162) (lf 572024230268092478)) (node (lf 47832446984199) (lf 11732696719620923932726) (lf 1013431976714764448) (lf 3326271)) (node (lf 1008911880453062800) (lf 1044953874766020804) (lf 16712016041) (lf 92369177608216)) (node (lf 12483674284) (lf 1728595) (lf 9224480056518695862450) (lf 126458199326806))) (node (node (lf 84122371432581) (lf 4228358203) (lf 123709890978005) (lf 3318163)) (node (lf 1253401) (lf 35738289143856) (lf 486445941139210276) (lf 3293515)) (node (lf 56628003282983) (lf 6241787981) (lf 69826438291535) (lf 117658213859356)) (node (lf 15906218125) (lf 50583239802948) (lf 16577650871) (lf 15906218125))) (node (node (lf 2951623176328392572936) (lf 68723570860061) (lf 8265136760400524181660) (lf 3244315)) (node (lf 119857237680274) (lf 55531042021381) (lf 468430992672604198) (lf 3195235)) (node (lf 127005875298439) (lf 7449747535) (lf 16040960177) (lf 2080894)) (node (lf 16040583343) (lf 9076798002144061571270) (lf 16980599003) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 35737416605737) (lf 9076798001593970114710) (lf 2072701)) (node (lf 7674638256168252833928) (lf 68723839311901) (lf 69825498701915) (lf 3293473)) (node (lf 990895282853224602) (lf 13758931077) (lf 8781695141208057757862) (lf 3211625)) (node (lf 26940786663461) (lf 6375989263) (lf 130857723297968) (lf 125355600674856))) (node (node (lf 2617319431) (lf 12953460881) (lf 6376104027) (lf 1139548160517701820)) (node (lf 237573) (lf 1135012671898615964) (lf 1144036915530088654) (lf 3178801)) (node (lf 106113677893785) (lf 14430036103) (lf 16712016103) (lf 3342715)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 2007219) (lf 138551351017536))) (node (node (lf 22541129293831) (lf 34088551858214) (lf 68725718605909) (lf 1148555359906676926)) (node (lf 118207768879251) (lf 140200686117051) (lf 6913040483) (lf 3293509)) (node (lf 6778331173) (lf 1044953874766004360) (lf 1639378441399271468) (lf 123155503644696)) (node (lf 3020201997) (lf 5839151123) (lf 16980549845) (lf 126458870415456))) (node (node (lf 92919001391241) (lf 12819341499) (lf 139103053766813) (lf 3178765)) (node (lf 87971199107208) (lf 106115691421857) (lf 9003056068993060733092) (lf 3342673)) (node (lf 56628540137479) (lf 7315628109) (lf 17114718439) (lf 139648446742556)) (node (lf 4228243495) (lf 1098997070630109380) (lf 1121531563521933528) (lf 4228243495)))) (node (node (node (lf 73733) (lf 11215908654132681343016) (lf 15101272279) (lf 68726792364093)) (node (lf 10403111059) (lf 68723570745373) (lf 69825364451415) (lf 3309861)) (node (lf 35736342732817) (lf 125908377247941) (lf 1908841) (lf 3244397)) (node (lf 57727649128487) (lf 14966989007) (lf 129757943038128) (lf 116560447045686))) (node (node (lf 4764917767) (lf 417811) (lf 8255168603) (lf 69827243663423)) (node (lf 1237015) (lf 35738356211759) (lf 436900847076114464) (lf 3178813)) (node (lf 123708011454621) (lf 127008023044231) (lf 1908965) (lf 100065222246416)) (node (lf 385069) (lf 15101206733) (lf 2023603) (lf 125358553464916))) (node (node (lf 9739988966106397196292) (lf 100617327796375) (lf 68725987057741) (lf 3187075)) (node (lf 118209782145171) (lf 140200551866551) (lf 1876069) (lf 3260743)) (node (lf 95119098552453) (lf 181425459019852) (lf 16980484301) (lf 138548666662936)) (node (lf 11879686309) (lf 14295916691) (lf 16712130791) (lf 138553766936676))) (node (node (lf 9887797121271134789636) (lf 16845889723) (lf 139103322218701) (lf 3244303)) (node (lf 972865490711134344) (lf 106115624304816) (lf 61029942616135) (lf 3178845)) (node (lf 100617059377319) (lf 15906513101) (lf 17114718383) (lf 1736788)) (node (lf 7449600047) (lf 52232641470535) (lf 8523849851) (lf 7449600047)))) (node (node (node (lf 565253) (lf 11879702697) (lf 15101272277) (lf 563017030879117372)) (node (lf 5704458259) (lf 139100906021021) (lf 140202833862875) (lf 3309863)) (node (lf 53328528744465) (lf 56630687948871) (lf 66527500738601) (lf 3244399)) (node (lf 468396903785332744) (lf 13893165199) (lf 811091) (lf 126456051843126))) (node (node (lf 13355786375) (lf 12282388627) (lf 14832853147) (lf 69827176546366)) (node (lf 47830433718279) (lf 69823216672815) (lf 53332488618016) (lf 3244351)) (node (lf 123708011454609) (lf 14027382921) (lf 2040041) (lf 139647641436176)) (node (lf 1433773) (lf 1843409) (lf 1859795) (lf 139652204838996))) (node (node (lf 92919001325703) (lf 1107986125593821334) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 963870386017198226) (lf 1581121) (lf 486445941139456068) (lf 3195211)) (node (lf 125355869642884) (lf 14631420108) (lf 139104127590573) (lf 100066027552796)) (node (lf 11611185293) (lf 1744981) (lf 17114783927) (lf 139653412798566))) (node (node (lf 95667176464518) (lf 68723839311931) (lf 121510330736797) (lf 3211543)) (node (lf 102814874558611) (lf 106115489988768) (lf 61029808136231) (lf 3211615)) (node (lf 127004935774343) (lf 1695823) (lf 140203773255855) (lf 1884262)) (node (lf 16040468655) (lf 51682885648406) (lf 8523833403) (lf 16040468655)))) (node (node (node (lf 13221798021) (lf 11879686313) (lf 16711950553) (lf 139104127525053)) (node (lf 5704491033) (lf 139100905906333) (lf 140202699612375) (lf 3244331)) (node (lf 10625756950164750401552) (lf 14430101703) (lf 128108608659625) (lf 3252619)) (node (lf 92919941079177) (lf 53331750412305) (lf 2023669) (lf 117660629778496))) (node (node (lf 13355901063) (lf 499749) (lf 1810525) (lf 140203773386943)) (node (lf 10256632912558071889926) (lf 11732696719620923932718) (lf 1013431976714698912) (lf 3350935)) (node (lf 1351717) (lf 972891882010476680) (lf 1941613) (lf 100065759117336)) (node (lf 1417261) (lf 5839167571) (lf 16980582645) (lf 136353804124246))) (node (node (lf 9731907717) (lf 4094124083) (lf 139103322218715) (lf 3326211)) (node (lf 2214797335) (lf 35738289143840) (lf 130307497681061) (lf 3342667)) (node (lf 30239321546759) (lf 7315529805) (lf 69826438291503) (lf 123155772080156)) (node (lf 1433647) (lf 121510599237843) (lf 2039929) (lf 1433647))) (node (node (lf 2951695233922430500872) (lf 4362575917) (lf 9298167940976811278492) (lf 3277083)) (node (lf 1286173) (lf 1459212463857246212) (lf 495453140528185382) (lf 3228003)) (node (lf 819750800968704134) (lf 6375989319) (lf 15906709713) (lf 100066832859176)) (node (lf 8781505959783715618958) (lf 8191327264458147414166) (lf 16980598971) (lf 8781505959783715618958))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7618b848907e9 0x94612885af04b1 0xfda12cc5ef0c71 0x164c1ee47df877e) (w 0xb340de47e18c22 0x164c31c42c7858e 0x164031800a8fc7 0x18ac2d086268fcb)) (q (w 0x175425083fc8c4f 0x13f42cc824a8c57 0x13942d184ea8fcf 0xadc0ad824689cb) (w 0x1a2c34f814d036a 0x193432a864f0cae 0x16e428244eb8006 0x16cc32047e98b5e))) (q (q (w 0x165412447eb8b5a 0x1fbe2cd83f68fdb 0xf8e1f585a507c5 0x18821f5c22b0491) (w 0x10023f8c5c70bf6 0x16b420247f38baa 0x126418f83ff87fe 0x1fd618583e6880b)) (q (w 0x1eba34ac7190d29 0x18823fbc7b50a92 0x131c27c47f98b52 0x108c21087c88ff7) (w 0x1d3420f87468ffb 0x17ec31247fd8ffa 0x173431187da8fff 0x17a2400c5e50b52)))) (q (q (q (w 0x1b5a2f5c5eb0b3e 0x4d43b948038e46 0x201e1db84b8900b 0x1d32404c53d0bd5) (w 0x1382405c7490a66 0x10743ce480d8a92 0x20461928402901f 0x18d2409c5bf0bc9)) (q (w 0x205e1fa88158b26 0x1f2a40cc30307c1 0x17ec311481b8842 0x207e19383fe903b) (w 0x18e2410c41d0f1d 0x14443e248238562 0x209e0938752904b 0x19dc05f48298eda))) (q (q (w 0x20b629b85ea9057 0x6f2417c6770181 0x7a41234831843a 0xc0c1f141e983da) (w 0x20d61db84c29067 0x165411686350585 0x20e62a48626906f 0x1eca32ec65d0cf5)) (q (w 0x1b7233dc5bf0b8e 0x6d41a786a30df2 0x20f62b781bc9077 0xe261c18389102d) (w 0x2a40bc22305dd 0x1984352483f864e 0x175c12a46a5836a 0x210e2cc84da9083))))) (q (q (q (q (w 0xb82422c5ff0379 0x171c1f248478552 0xd5a425c4791093 0xd12426c46508ee) (w 0x6f2427c34306d6 0x153c3134851839e 0xf8a42ac47b10a7 0x2a42bc30308ee)) (q (w 0xb3c0de4859846e 0x216e2e685e2859f 0x21763dc81350f3d 0x217e09481270f41) (w 0x189a430c1290ee5 0x125440f48638a7e 0x21962fa8638903f 0x219e2d685bb04ad))) (q (q (w 0x12e2434c5fd0879 0x15242c3486b88de 0x21be233835690db 0x1792351c6a30369) (w 0x11ac3ff48718b9a 0x5dc0d548738b8e 0xe542bc48758a56 0xca442c825690ef)) (q (w 0x188242cc1750bb6 0x3e421e48798b4e 0x88c17a487b87aa 0x154410f858e90fb) (w 0x22063f183f690ff 0x220e06580c70015 0x1dc2442c12701e1 0x31400548879106)))) (q (q (q (w 0x88c0d548898192 0xa7417b488b8a76 0xa3430a488d824e 0xd5a448c451111f) (w 0x10d42de437186e2 0x225603480e89127 0x91a44bc5ef0c29 0xc2427348998562)) (q (w 0x22761d883469137 0x200c38a489f8606 0x208a401c563069e 0x122c44c88238b2a) (w 0x228e2fd86409143 0x652452c71f0ca9 0x229436c48a7828e 0x158a452c34f0006))) (q (q (w 0x194c41548a98566 0x902329c0030ca2 0x1c7c36c482b8456 0x22b62c884d89157) (w 0x1382457c48b07e9 0x8ac12348b18aaa 0xa5c14f81bc9167 0x21be23d886e916b)) (q (w 0x197a45bc14709b5 0x165c26b465f8cc2 0xbe4270466187ba 0x8d40de48b987ba) (w 0x22f61df83f49177 0xbc245fc2b11165 0x46425848c1858a 0xe342a983569187)))))) (q (q (q (q (q (w 0x1612462c58d0b0e 0x1564463c58d03a6 0x23140de48c98b0a 0x23362e1876e9197) (w 0xfea467c6030379 0x1632468c48b0172 0x23342f148d38402 0x12da466c5010b9e)) (q (w 0x17bc30848d5873a 0x236629f861091af 0x17bc22582830c29 0x1a7e34f81b491b7) (w 0x237600186550cae 0x195632b86550005 0x1cea32bc5c109c1 0x233646688df814a))) (q (q (w 0x23860fc81f305dd 0x552471c2210379 0x1a9438e48e5803e 0x23a61b1861091cf) (w 0x23ae0bd88bb04a9 0x23ac11a826f0b79 0x6f2137c17b037a 0x166412348ed82e2)) (q (w 0x23c62c884d691df 0x185236cc6d9069d 0x23d61ee88f38b26 0x138a47bc5bf0bc5) (w 0x173c2f148f98a92 0x23f62ab84e291f7 0x1d6247fc5bf0bc1 0x18e2480c119021a)))) (q (q (q (w 0x193400149038b2a 0x1134258464d8c9e 0x241605c83f88c9f 0x2412483c0af07f5) (w 0x120c2584909877e 0x9c611a82709217 0x92a486c5fb0c85 0x40c258490f8456)) (q (w 0x244602180e28207 0x139a489c41b0bcd 0x165430a43118622 0xf3c11b85bc922b) (w 0x24663868546922f 0x39a02ec05d0105 0x19c0424083815e 0x246e057824a80cf))) (q (q (w 0x1002473c8e70ac5 0x1c402e491d8796 0x247e03680f080bb 0xb8a490c0af07f1) (w 0x164c1fa4923841a 0x19e1128066924b 0xa8e15181b9054d 0x14042e784230bd1)) (q (w 0x42425f42a7919a 0xbe41f14501887e 0x23361e583e68bd3 0x161a493c59909b1) (w 0x179a494c58d06de 0x165c27c492b8a6e 0x27c3ab492d87f2 0x24c629685e2925f))))) (q (q (q (q (w 0x178a499c21905e9 0x6f249ac5cf0a42 0x35249bc2c50592 0x6f249cc007000a) (w 0x12641fe493b8aea 0xf4424a83fc927b 0x33c1e98402927f 0x33c00549418bba)) (q (w 0xb2c24d86449287 0xa640de49458bba 0x1c8c36142938526 0x107c29985e68533) (w 0x179e09782f68a67 0x1b0e01f804104ad 0x251e2ae855f1075 0xd1a4a4c59709f9))) (q (q (w 0x107c416494b876e 0x253e21f84b8929b 0x14124a8c5210bd5 0x7e40c049538996) (w 0x100c12b82550d86 0xb2414946c3819a 0x23024aac2f505ee 0x88410c81bd0526)) (q (w 0xebc26148c192aa 0x13024acc46f12af 0x1264260495b875a 0x118425e495d875a) (w 0xc54286495f892a 0xb2447149618ab6 0x238e17882f7058a 0x94a4a4c94907f1)))) (q (q (q (w 0x136a4b1c5d70596 0x156c281496585f2 0x25a62a4862292cf 0x1902428c1f510a1) (w 0x197c001496b8ace 0x25b62ec85088cbf 0x95a4b7c4cb0a36 0xb44167497182fa)) (q (w 0x25ce0fd8252859f 0x1fca4bac4c709f5 0x1406d47f38936 0x131c27e40db800e) (w 0x25e6467864292ef 0x25ee1db85230689 0x35e06c800901ad 0x24ca06cc46b07c9))) (q (q (w 0xa6c14a81bd0592 0xa6c14a81bc9267 0x259e18a896692fb 0x6ee0db81bb0549) (w 0x18da4bfc4cb0a05 0xca44bd49818bde 0x19142b788ce9307 0x22ac36249858c92)) (q (w 0x1922362c301069e 0x1012323c6470b52 0x16c43a4405881e 0x21d62e4889a8c93) (w 0x17244dc5c511f9 0x1724188405d824a 0x22ae2ed88ea8623 0x9ba1c4c4910711))))))) (q (q (q (q (q (q (w 0x8ac41b426f8bb6 0x196e32d8002906f 0xa328c6510005 0x1a6c0da40038cb2) (w 0x1a6e34e81b48cb3 0xd3a0dac6a10369 0x1b5c1a7469d8daa 0x1b5636d834e8d43)) (q (w 0xd3a36bc6dd069d 0x1ba41e4434f8dbe 0x1b7637583c88db7 0x13221e4c6ed0791) (w 0x1c0c26446df8dfe 0x1bae37e84c88dd3 0x17e2264c7010991 0x1c942fc46ed8e4e))) (q (q (w 0x196639086588bf3 0x194234ec7210d39 0x1c8c34d46518e46 0x1a8639186a08d37) (w 0x19ca375c7230dd5 0x1c7c34646738e3e 0x1a4e38f86928d1b 0x1c22366c71f0d99)) (q (w 0x1c7c36d46fd8e3e 0x1b7e38f86de8db7 0x1ab2335c7190cd5 0x1c6436746ad8e32) (w 0x1b8e38c86e28d9f 0x6d2001c7190005 0x1c6436a41b58e32 0x19d637c86748dab)))) (q (q (q (w 0x1a1a340c6f90d01 0x1be436346878df2 0x1b4637c86d08d8f 0x1bca372c6f90dc9) (w 0x1be432d46f38df2 0x1b5e37c86d68cb7 0x1a6235ec6bf0d79 0x1afc34446998d7e)) (q (w 0x1afe45582508d13 0xd5a361c5dd0d85 0x14fc27446f98ada 0xf9c21f85b70c32) (w 0x1372274c5c907c6 0x210c12046ff828e 0x12741ab4701828e 0x1c2602c89828e07))) (q (q (w 0xf3c38cc30b0015 0x171c23583e507c6 0xa0414187648e3f 0x14bc18483468e43) (w 0xd1a392c3b70e47 0x1c9e29783b7061a 0x5d4421c5db0a11 0x17fc10f82a09157)) (q (w 0x152431386210b1e 0x1c0a475c5310b8a 0x76c31248fd892e 0x6a40e78156930f) (w 0x19260bb852b0c92 0xd124c4c28105c5 0x20ea4c5c3b70a76 0x136426d81c506c6))))) (q (q (q (q (w 0x263e2b38586931b 0x228c32281fd05a5 0x32400542d38bf6 0x264e1d684b89323) (w 0xb3417a4995893a 0x266616482f4932f 0x18424cdc2f907d1 0x22924cec4d90b22)) (q (w 0x21121e1c3c30782 0x2116313862503a6 0x267e0ae816311b9 0x19524d0c5fb0c89) (w 0x121c43249a38162 0x26962d9840290cb 0x19e24d3c16112e9 0x30e06189a98006))) (q (q (w 0x28c04b80b50cbd 0x12432f40a381c6 0x12e04b80a30096 0x1a7a051c2330491) (w 0x42417849ab82b6 0x26be24384b0935b 0x17544d049b18882 0x218e21f88629367)) (q (w 0xaf615e81b30581 0xb063b582cb0ef9 0x1aca4dac59b0491 0x11144d746b3836a) (w 0x26de0b084fc935f 0xd5a315c31f0c55 0x11d440c49b988c6 0x26ee2ca82469033)))) (q (q (q (w 0x21a4dec15f0495 0x268a038c07100be 0x268e1258087816a 0xafc4dfc1b50d71) (w 0x18524e1c25d1383 0x9f613e89c58be6 0x192a4e3c65b0d1d 0x3444a149c98baa)) (q (w 0x78c0f286369287 0x26b615489ac9397 0x27360f181e50c75 0x20724e7c81d0ef9) (w 0x1b824e8c2c70aa2 0x154416346e18d42 0x1b8637083a493a7 0x7141af869d1231))) (q (q (w 0x7844dd89ca9233 0x196435349bb83c6 0xc941fe49d58426 0x7142a349d78bb2) (w 0x276e18f835693b3 0x5c17f865f0d91 0xf2c205840085ff 0x277e2b388a293bb)) (q (w 0x278632d82ab0d45 0x91a4f1c59909f9 0x70c30c49e583c6 0x150417d866093cf) (w 0x27a613b89c48cc3 0x15041ad88f10c21 0x1346268859c91e3 0x25d24f5c02f09f9)))))) (q (q (q (q (q (w 0x1f524f6c1e503c2 0x13624f7c6470ace 0xe1427c49f1898e 0xb44f549f386fe) (w 0x27d6154824693d7 0x25b6291832512d9 0xe924fbc5670b19 0x13724fcc34d0696)) (q (w 0x116a1b0c36106ce 0x195437880970126 0x1c4a049c6d90daa 0x18e226ec9d90d4a) (w 0x135a4ecc2ad0bee 0x159c32349fb86ce 0x27fe192850293fb 0x27aa500c5670a46))) (q (q (w 0xaac34f4a03898e 0x12d41be8634940b 0xab416f4a07891a 0x134630484d09413) (w 0x65a304c01f0015 0x7144f34a0b802a 0x28362b3864a93cf 0x283e1e5840b1021)) (q (w 0x6f203ac0750015 0x4643b64a118432 0x285615486389427 0x136a50bc4790ea5) (w 0x15b44514a19898a 0xd6c1af87e09437 0x1b5c3888544943b 0x288638e8562943f)))) (q (q (q (w 0x20ea511c5170ee9 0x159c2824a2586be 0x9dc5044a278a46 0x80c10386a284ef) (w 0x15ac0bd85049413 0x28ae16182de9453 0x100a161c6b90585 0x28b62ee832701a2)) (q (w 0x922517c3c107b9 0xb1c4c248239046 0x86416389789463 0x131c26d49798442) (w 0x28d638d85629467 0x144c4d3838109f9 0x24a251bc161098e 0x159c4bc85230ace))) (q (q (w 0x102c1e589d69473 0x28ee2ad863493af 0xd1251ec56906ad 0xec41ab4a3f864a) (w 0x17fc3114a418752 0x291615882589487 0x1b5a523c56b0a15 0x18e4524c48d090e)) (q (w 0x123424386d89497 0x293e0e1883a949b 0xd5a528c55b0c75 0xe8425b4a538bfa) (w 0x295e22884b094ab 0x1422508c2211421 0xd1a52cc4070b6e 0xc4c1a14a5b860e))))) (q (q (q (q (w 0xac4411484f909e 0x1541dc83449047 0xd1400d833c80ab 0x297e189833c94bb) (w 0x298619380d107fd 0x18d2531c3d30015 0x15b44644a658bde 0x29a62b7864294cf)) (q (w 0x29ae2a784750fe1 0x12d2536c5cd0bc1 0x1b1c38849f393e6 0x5c537c5450602) (w 0xbec3f04a71839a 0x59412347e18a82 0x59c1254a73855e 0x1a7c32d808714eb))) (q (q (w 0xde427c4a778d46 0x27ce4f98a7986fa 0x1dda53dc20b05c5 0x127c1fe4a7d8a22) (w 0x28062ea8a0094ff 0x1644325855b09f5 0x1412540c6150bda 0x1734153c503054e)) (q (w 0x2a1614186129507 0x2a1e234845d06ad 0x2a2632c870d0a89 0x193a545c41b1059) (w 0xac416f464f8226 0x2a3e1cb8330951b 0xf9a548c3930661 0x175c4864a938b86)))) (q (q (q (w 0x2a5e2a48620952b 0x24cc4714a998b8a 0x25c62ed89709267 0x25e254dc0cd01d5) (w 0xd5a4bcc5d30ace 0x152c2c74a9d876a 0x2a860668400953f 0x189a0bcc17904a1)) (q (w 0x219c2014aa38aa2 0xcc0784aa5819a 0x1b041804aa781d6 0x132c27146c18c9a) (w 0x25ce0fe89729553 0x602555c3cb0805 0x17044984aad807a 0xa7423c87fe9263))) (q (q (w 0x2cc05b865e955f 0xe2e1c4838a9563 0xf82559c5370bc5 0x8641774ab58796) (w 0x105c18483e0956f 0x9440f981809573 0x2af623586269577 0x12c255fc3b70b1d)) (q (w 0xb8a560c443090a 0x264a561c28513ce 0xedc2604ac58932 0x16f2564c40f158f) (w 0x4d425e4acb8996 0x193e245864e959b 0x2b3e1db840f0971 0x12fa568c30b07c5)))))))) (q (q (q (q (q (q (q (w 0x18c3934ad38776 0x28362e98a0c95ab 0x15cc56bc3210a05 0x174c4b54ad98ba6) (w 0x2b6e1d6835692d7 0x15b456ec49d0c8d 0x25a62e2896895bf 0x100a570c12701f9)) (q (w 0x7640aa4ae38bb2 0x2b9e14e862695cb 0xf9a408c5d91021 0xedc52e4ae98612) (w 0x297452f4aeb864a 0xedc207854f14bf 0xc242724aed957e 0x2bc62e380d895df))) (q (q (w 0x2bce20083930805 0x3aa57ac13501d5 0x8341704af7824e 0x2bee2ad84f895f3) (w 0x100257ec22b0b39 0xffa57fc3fd007e 0xf4201432d865a 0x2a0e2b38a829603)) (q (w 0x2912450c1611141 0x17245744a458916 0x20662e3881895d3 0xcfa581c3cb0816) (w 0x2b22582c3af060a 0x88c2c74ac98936 0x2c2618483e2960f 0x6b40d482170305)))) (q (q (q (w 0x101440f83569617 0x290e2a48a42903f 0xcb2586c1f50b15 0x2c1440f432d8196) (w 0x207e02c80cb064e 0x21a2582c3cf15d1 0x10c0744869892a 0x2c4615882dc961f)) (q (w 0x10f2557c5c7155d 0x1882589c4970c02 0xc942854b158b66 0xf4c4084b178bb2) (w 0x2c6e1d4858c9633 0x2c762c783910b0d 0xea429783090679 0x4fc2724b1f863e))) (q (q (w 0x2c8e2b885869643 0xffc02c838f067d 0x10745844b258196 0x2ca622583dc964f) (w 0x100255ac3091569 0x16dc2704b2b87a2 0x139c57284e0965b 0x6a2572c5a50b6e)) (q (w 0x1640774b2f82ea 0x2cce2a684e49663 0x2a5e2e285fb152d 0x94259ac1eb0ac9) (w 0x1b41a34b378596 0x11ac2e383e09673 0x2cf623587f09677 0x2a9259fc17504ad))))) (q (q (q (q (w 0xd62ee8035006e 0x95a552c3530949 0x177448e4b418b72 0x14ce2e08532923b) (w 0x3ba1b5c36b0b11 0x127450d45c180da 0x75e0eb81549437 0x3e61ea80f90121)) (q (w 0x299a5a1c28305bd 0x92a533c351075a 0xcbc5314b458fde 0x298e2ec83ff0802) (w 0x92c155808b11b9 0x20c25a3c24714e6 0x85c2c34831842a 0x2d2631388b50ad6))) (q (q (w 0x23fa5a5c5db04a5 0xfe247fc5cf0846 0xdc1984b4d877e 0xde19e8347072a) (w 0xd3a5a7c5d30a05 0x283a5a8c367084e 0x174c2854a0f8bb2 0xadc41d4b538ace)) (q (w 0x7ac0b44b55856a 0x22aa5abc4f909fa 0x46c3964b598996 0x2d7608c873a96b7) (w 0x2d7e04d80ab0cbd 0x21a25b0c44b11e9 0x2a72434c45f07a2 0xb3c54a4b63874e)))) (q (q (q (w 0x2e43f78248952b 0x76c13381bc96cb 0x2d425b3c6250c42 0x185430980150cbe) (w 0x172455a4b518482 0x17541e88a7e956b 0x2da62f7889094ff 0x3c25b5c28b0c29)) (q (w 0x2dbe0368b6d883a 0x188a28fc51f16b1 0x2d662d185b1053a 0x1a3405e89bd0299) (w 0x2dc6351869f0cb6 0xa2c12081c90c31 0x92c01883f896e7 0xde418e4b75817a))) (q (q (w 0xac4245888096ef 0x21c620f887096f3 0x13624a9c17b12a5 0xc944b74b7b8a7e) (w 0x205640a83f692df 0x2ba25bec4cb1401 0x24325bfc3cb0816 0x2e0e2b38b818ba6)) (q (w 0x1b724ffc4cb13fd 0x16cc2034b858daa 0x18d25c4c64b170f 0x184a5c5c5ef0916) (w 0x5c45234b8d8a8a 0x2e3e084890a948f 0xfea43ec2cb10f9 0xc241f44b9181be)))))) (q (q (q (q (q (w 0x4bc2614b938b92 0x2e561db841708da 0xbca58dc56d1635 0x53c0d6412b8256) (w 0x248618a8920972f 0x247a41ac4211069 0x1b4073491f8842 0x2e6e13982ee9733)) (q (w 0x22ba5cec4730c49 0x15bc4be4b9f862a 0x2e8e1c784c29743 0x116a5d2c5f50b39) (w 0x122c4614ba786ba 0xedc20b84c29187 0xde42c988ae9753 0x176c4a94bab940e))) (q (q (w 0x2eb61ce84b492a7 0x16e41fd89611029 0x176c1288253015e 0x14845414baf8916) (w 0x218e13988629507 0x15e258cc0c71631 0x2ec62c3858f0722 0x2ece2a783b50b1d)) (q (w 0x25a2408c4151021 0xeec2604bb5853a 0x102406c4bb78266 0x2ad206cc3cb0b8e) (w 0x10745824ab58816 0x2c6620a8b189773 0x1c22392c4170e49 0x14444bb47098842)))) (q (q (q (w 0x280e2888a0292ef 0x2ae2153c5cf054d 0x17145214ab98b92 0x2b562108ad49487) (w 0x2c7a293c52711fd 0x149452348ff8816 0x1c7e20b871e948f 0x1f8258fc51113e1)) (q (w 0x105440f47e188a6 0x2eee2078ac4903f 0x28e2324c0050c91 0x14945a44a398ba6) (w 0x141c2d5850a9693 0x142e28989a68a0f 0x1982324c05b0c91 0xd74478466188a6))) (q (q (w 0x269e2298a1c91e3 0x287628a85170f99 0x1cce39985110e69 0x2ef62208449069d) (w 0x144445bc4c7116d 0x22c4f588dc977f 0x65412081e304ba 0x58411588b30496)) (q (w 0x6540e182409783 0x3c0b0822b1782 0x5842898bc1832e 0x2f160a38bc3898e) (w 0x65a5e3c6e90b39 0x178a5e4c1630092 0x5841254bcb8ba2 0x2f3e05c87de979b))))) (q (q (q (q (w 0x26e25e8c6e50e21 0x14e45e54bd388ea 0x2f2e1db84be8a73 0x97e12e825f048d) (w 0x78c477c8ef09f5 0x11bc1ab4bd583ca 0x105c25c4bd788be 0x10445db4bd9876e)) (q (w 0xb427f4bdb8936 0x2f7e05983f697bb 0x2f8602b81730351 0x124a452c3171149) (w 0xf925f1c6a10dee 0x111c1ee4be58666 0x197c3608be7869e 0x2ec119824a97d3))) (q (q (w 0x114c47483dc8467 0x2fae05c8b4491d3 0x10645f6c13501e1 0x2fc6245877c97df) (w 0x2fd62588bf38ee2 0x16b4241864517e5 0x4443a94bf78b66 0x2e8c25e4bf98e5a)) (q (w 0x175424d84069747 0xed423884be880f 0x10b621686dc97f7 0x29ea36ec2850c29) (w 0xb40604bfd822a 0x18d2060c249048e 0x18da5ffc5f5091e 0x1b4c18e47ed8fda)))) (q (q (q (w 0x168c2db83e89803 0x12d41ae84b09807 0x196c34b816a980b 0x1e542888796980f) (w 0x1b5636a86f09813 0x10cc2524c0b974e 0x27fe28e89fe981b 0x82e370820b1075)) (q (w 0x303e3dd81470f05 0x30460ec81cf0b11 0x144609c64d0cc5 0x271e4e3814c982b) (w 0x305e34f869302d1 0x18ea29cc5bf0a71 0x122c31d4c198922 0xb8c1558a089837))) (q (q (w 0x44c52b4c1d85be 0x179e14985e6983f 0x3086125859909f5 0x308e0b282b71165) (w 0xf4c2ee80cf0801 0x309e2a4858e984b 0x188c31385fd08f9 0x2e865d0890c9853)) (q (w 0x692615c0650015 0x21e2616c1ab0032 0x2743ad48798b6a 0x10442614c2f814a) (w 0x33412a4c31826a 0x24722ddc5bb0b5a 0x1bbc22b491d819a 0x544e34c338d3a))))))) (q (q (q (q (q (q (w 0x7ac45949c78482 0x111c5aa883b1302 0x30d6145827b08a6 0x902161c1b50585) (w 0x105444a4c378296 0x122424286d8912b 0x30ee167864a9873 0xf8a59fc5db167d)) (q (w 0x92261ec30b083a 0x141261fc22b0172 0x1b3418e4c418a36 0x5844594c438db2) (w 0x311e0b08198988b 0x2ab61298aad04a9 0x3002624c5d30c85 0xc544834c018cbe))) (q (q (w 0x176c286890784b6 0x92c2cd89049897 0x138c47284e0989b 0x31461e3859c989f) (w 0x12da629c0bb07ed 0x31c0764c55887e 0x316632983f898af 0x241262dc903048d)) (q (w 0xfa24dac0b9136a 0x10fc1ee496592ca 0x317e1f9824c98bb 0xb82630c1ef1075) (w 0x278c44c4c638232 0x19444174c6582c2 0x304e609804e905f 0x252618c80bd1291)))) (q (q (q (w 0x319e2f884470c21 0x278e0b089e3048d 0x194a634c0cd04a1 0x317c62d4c6b8136) (w 0x317e0b082b118ca 0x1392580c0411601 0x9020d0c1a1033a 0x17bc3094c65827e)) (q (w 0x31be221894698db 0xf72638c48b0959 0x51c1204c73877e 0x28404a8a7698eb) (w 0x31e6116824098ef 0x31ee246855d0c69 0x5260a482fd09b5 0xbf60b1831912ed))) (q (q (w 0x195263ec1eb0d49 0x184a63fc69f02be 0x2d0a640c5f304f6 0x9c6264c838232) (w 0x1a42626c0b90052 0xaa416f4c858d36 0x3216642816a990f 0x322615982ad0d45)) (q (w 0x23a2645ca031699 0x11cc5734c8d877e 0x3246036898a991f 0x13ea649c20d1311) (w 0x14ec2c34c958b22 0x29562278a54992f 0x195264cc485069d 0x61c4594c9b817a))))) (q (q (q (q (w 0x252264fc2dd193b 0x7bc27d494982ce 0x61c1204ca183ce 0x26a40604ca39166) (w 0x26a61ce833e8183 0x2f060a384c71781 0x22ca57cc11b15f1 0x1952652c2a902b2)) (q (w 0xc40cc4ca78156 0xf72654c31d0052 0xc641fc4cab8d82 0x28ba656cab10cbe) (w 0x1b241a78301084e 0xbec4fd83dc995f 0x1b241808be693f7 0x32c6215859c97cf))) (q (q (w 0x2992659c6d508b1 0x12441fa8cb58702 0x322e18c8c8a996f 0x32e62b385d31145) (w 0x11624efc5db13bd 0x2ddc1fa4cbb869a 0x111c2f88614997b 0xde422086d8997f)) (q (w 0x12d41fa8c050962 0xbec1ee4cc1877e 0x197c5de834f1987 0x331e026819a998b) (w 0xafa664c031032d 0x11cc5e54ccb8d6a 0x17cc5c64bcb825e 0x111c34e883b0e1a)))) (q (q (q (w 0x333e2f98612999b 0x1dca668c5490f29 0x13d42ce4cd3825e 0x32be1a58cae99ab) (w 0x1b0266bc48f069d 0x13dc12640138026 0x1acc14847ed8fda 0x7342a346b38386)) (q (w 0x17bc646834e8a8f 0x12da66cc48f0922 0x1b4451a4cdb8232 0x14bc2c74cdd863a) (w 0x125c1ab4cdf8a92 0x2946528850699c3 0x338e34786c70601 0x1422672c2cb04a9))) (q (q (w 0x285412a4ce782fa 0x952674c5a90bda 0x3c5054ceb926e 0x3c00a819a9417) (w 0x33be094883499db 0x1cb25a9c52316a5 0xbc32941338266 0x33ce102869e99e3)) (q (w 0xfd401780ab18d5 0x33d63ef8c6b877e 0xe0467bc5f5069d 0x158a67cc63b0c72) (w 0x18f40b08cfb8702 0xad411885f7048e 0x14bc19e463d8366 0x1c0267ec421076e)))))) (q (q (q (q (q (w 0x218e1ee86ff10c6 0x66c67fc0811825 0x340e0e181cb1a03 0x1a7c03981410482) (w 0x300462282b7056a 0x1b24180834906b6 0x2ac32a866f16be 0x13aa682c22b0136)) (q (w 0x341e0a3822b0282 0x96414582b70d3d 0x17dc12e86389a13 0x11242208c429a17) (w 0xa440e181949a1b 0x33ea687c2b1048a 0x3114459863b02b6 0x341c1208d091a1e))) (q (q (w 0x195438e86b10c7a 0x8ac05d80ab16be 0xbc05280a919ea 0x18f63ef83bf07ea) (w 0x146c2b384cb169d 0x33962eb8ce499f7 0x202684c6d70991 0x13e0cc804f0746)) (q (w 0x1e32040c5470e01 0x2bd22a3c757053a 0x1d443d487cb1036 0x114c22386d89037) (w 0x8261048cf295eb 0x33ce3e284730ec1 0x343e2a4852f09c9 0x65a688c473152d)))) (q (q (q (w 0x1a7c10481e11826 0x9ec63c4d138caa 0x32ee1a48cba98f3 0xe8c03ec07d0425) (w 0x33fe67f81988427 0x34564cf8d130329 0x70c2ce84f50329 0x345414582910dda)) (q (w 0x32ea68bc6550d62 0x22dc3808c010c1e 0x2ac05483db0dfe 0x194a68ccb5f0dea) (w 0xbc04580a50156 0x1f7c1df83f51a37 0x347e04586529a3b 0x652690c19100f9))) (q (q (w 0x5845a34d239356 0xd2465d8caa968f 0x10ac13086ec9957 0x349e0ad81949a4b) (w 0x9fc13a8a091a45 0x32aa691c22b0482 0x13a655c65f0dea 0xd7467f404f80de)) (q (w 0x7a4027c04f06d2 0x1954334865f0dce 0x13a694c6510cca 0x197c3738d2900e6) (w 0x199432a866f0cd2 0x13e60081610ca2 0x1f2109c06f0425 0x1cc109836906ba))))) (q (q (q (q (w 0x1b9c0278bd50322 0x1aac33786690cbe 0x1a140908c0102c2 0x7b4039404f8caa) (w 0x33fc5ea8d208323 0xf74360835b06ca 0x5045a38121009e 0x58435586850456)) (q (w 0x32ac6008c450322 0x195433783bf0152 0x70c12f8d12809f 0x13c0ca82410323) (w 0x8ac6558c0102c2 0x1f2027c0a9077e 0x97c03ecd01031a 0x340c03782910366))) (q (q (w 0x2ddc09082fb0706 0x90469183dd1802 0x13c0a38d191786 0x1b4c32d83bf0456) (w 0x1aac34286690cbe 0x13e05486550d62 0xb7413182af0d3d 0x47c264820d0b3a)) (q (w 0xa0c0a08c1d168e 0x6ce342822b1a46 0x1bc2f989ab19fd 0x13241a483830b3a) (w 0x1b4c32d8c0116ee 0x7b632a86690cbe 0xf741b2c3630c31 0x19be32a8af517d2)))) (q (q (q (w 0x17cc45981e30d3d 0x13240f6859d030e 0x50411f866f062e 0x196c32a83bf0456) (w 0x34540f646ab8152 0x90413d828b1a26 0x8ac0d981210d56 0x1954342865b077e)) (q (w 0x344c68041ed8152 0x1bc13d81210706 0x348c5b98c0116ee 0x34645e187e10482) (w 0x2a402781ed028e 0x196c36986690d0a 0x8ac055865f0caa 0x13e05e80bb014a))) (q (q (w 0x7b612382630b39 0xfd2355c5950c21 0xefc68e87df009e 0x8fc12282dc809f) (w 0x194c6098d230332 0x196c32a8cc10236 0xfd4017808b0156 0x194a358c7df077e)) (q (w 0x9d416c8241193a 0x19545048cc1045a 0xbc04580ab0cb6 0x1f7c35883bf07ea) (w 0x1fc08e84b48d63 0x904459806f0312 0x1bb469282630362 0x132468f822b0b3a))))))))) (q (q (q (q (q (q (q (q (w 0x196c3ee83790706 0x22c32a86850cd2 0x328a0c4c3f5005e 0x16743768d2504c6) (w 0x6242648d1f0456 0x196c3588bbd0fba 0x112404580ab16be 0xfd401780a90882)) (q (w 0x12b20c4c7df077e 0x22c05586c106b6 0xfd4017818907ba 0x18f402787df077e) (w 0xd6c5f34189814a 0x12b40558b5f06f2 0xbc0c4844b07ba 0x13c1df87df07ea))) (q (q (w 0x195469186528313 0xefc1fa802f0cb6 0x20437f42638fbe 0x2d7c389844907b6) (w 0xefc1fa87df005e 0xe0e09388c08103 0x822264cb530eed 0x1df2334c19504be)) (q (w 0x47433481590992 0x2f0c1208b77095e 0x2a431e8cf10456 0x1a145af86d3062a) (w 0x2ac04d82630caa 0x51c1fa87df005e 0xefc052804f0102 0x9ec65f40818312)))) (q (q (q (w 0xde45bb8d15069e 0x1f844ce84ad0a86 0x26c36980810896 0xfd401780ab16be) (w 0x2941df81470fbe 0x12b2027c189009e 0x2a5c3ba408196ee 0x20f2131c43f0313)) (q (w 0x16ac4c288a304ce 0x14bc68784e103aa 0x17ec4b485490b8a 0x12be17c848304cf) (w 0xefc13183dd0eea 0x13262108ac684c7 0x98e02782630ef5 0x12fc31083ad14a5))) (q (q (w 0x18f6239812917f6 0x152431e8bf30f95 0x1f6c3e887670b8a 0xfb405482630ea2) (w 0x98e0278483014a 0x1d4c31ec47319dd 0xa466446698ee6 0x2a4334873a8d63)) (q (w 0x1dac4ef87769357 0x30e432a82fd13bf 0x120c1df886305f6 0x218e04d80ab1356) (w 0x1dea4d5c025032d 0x218e052804f10c6 0x1ac41fc802d1355 0x12242428cc50d63))))) (q (q (q (q (w 0x1f6c3b3863d0f96 0x2ac04d88630ea2 0xefc13181470152 0x47a131c04f014a) (w 0x322416e82df041a 0x1d4a431c141047e 0x1dcc26489ab8252 0x13c24180a50e76)) (q (w 0x98c027848b0152 0x7600e81d684c7 0x75e2eb82cb1341 0x3162563c4730979) (w 0x8b468a4bc386fe 0x1bec655849297cf 0x1674431842f17d3 0x348c0a08b470dd2))) (q (q (w 0x195432d8b5f0152 0x2dd404d864d0d06 0x218e05583bf0456 0x2d1e12581611801) (w 0x311427f81ef0ac9 0xd346574c1382c2 0x2d7c0548be9183b 0x99262cc3bf0136)) (q (w 0x8fc27582b50bee 0x13fa275c22b0282 0x32760b08c450c66 0xa440d780731a05) (w 0x3274374859d04c2 0xd6c27582410523 0x123c24880f5069e 0x8ac0908c591a0a)))) (q (q (q (w 0x1a0c5af80a9077e 0xc33f864d0d5e 0x316604d86510cda 0x2d7c05483bf17d1) (w 0x18c45e34be98136 0x2f1e125824902c2 0x9045e383f30521 0x2fa409080f509d6)) (q (w 0x109c22c8cbb06ba 0x2a44318c5907ba 0x1abc3418b5f0dea 0x19b4001867f0c9a) (w 0x2ac027809b0ca2 0x98c1df822b16ea 0xfcc5a34291814a 0x1abe687877489d7))) (q (q (w 0x1dea431c5671891 0x984120813f0d5e 0x8ac374859d0dda 0xf7417c84eb1826) (w 0x12242458485177a 0x26c5af871d0522 0x8ac5ba80ab009e 0x84a130c263077e)) (q (w 0x340c0378d01031a 0x193435386670746 0x1d8c23987c6831b 0x1cc0c642138c4a) (w 0x1944336814702b6 0x1934341812105f6 0x51c0c888a680e7 0x6343738072831b)))))) (q (q (q (q (q (w 0x340c037807c80e7 0x56c039837b070e 0x51c17d8121031a 0x1a0c3338b5f0152) (w 0x1ce04d864d0d4e 0x1f61b0842708b1 0xefc03e807307b9 0x2d7c37a80a9028e)) (q (w 0x30e45de8cc280e7 0x195469180730912 0x90404d8b5f0cb6 0x2ac5ba8261028e) (w 0x2941df82630456 0x57427f4073809e 0x185c1b186c080fb 0x1ac411d859507b6))) (q (q (w 0x26c05583bf047a 0x19545e18af4831b 0x26c05583bf0d62 0x8f40c683dd0323) (w 0xd8c2a2418d877e 0x2dcc131c61904c3 0x1322148c7130506 0x1d043ac87a110be)) (q (w 0x132c2b38c408747 0xb2c32244598ba6 0x8fc30c44eb8bae 0x9ec68b8c008c2f) (w 0x194c33783f9047e 0xa4418083490696 0x2a45af86c919b2 0xefc0c6809b0156)))) (q (q (q (w 0x174c3cb466d87b6 0xe8c16084eb0c8a 0x19be2a286188747 0x2ac18086c70e22) (w 0x1ac411f814107b6 0x1ac411f8365077e 0x1cc1df83db0cda 0xfe21b2c0a5009e)) (q (w 0xd3c33c837f017e 0x2ac1df8b5f0006 0x80c66640038136 0x3224249466d88a6) (w 0x1a8437b866d05ba 0x114c213844b0dae 0x1ae408f8a2a8cdb 0x1a9e35181b50d0e))) (q (q (w 0x1abe2a286df0e1d 0x1a9c2f98ccf0b3a 0x66427f820d0406 0x12441fc8025005a) (w 0xefc336837f070a 0x2e32336c4530896 0x1c4437b84930bde 0x109c22586d70d42)) (q (w 0x1abc30946a788a6 0x17b41d146af8b3a 0xb440d84ff0d5e 0xe1424883f9015e) (w 0xc33686a706fe 0x114c0c88141047e 0xd941ee844b084e 0x13c24180a5031a))))) (q (q (q (q (w 0x6361df80730152 0x2c7c2ce854317cd 0x10bc1fc8c01098e 0x26c0018653069a) (w 0x51c33086b10156 0x13c05283bf031a 0x58427f418d80e6 0x22cc0f18cfe8323)) (q (w 0x5040378b7102b6 0xd9632686670456 0x17cc1b2860d0481 0x4840c886e90b3a) (w 0xdec1c383850366 0x112c2298af506fe 0x195432d8b5f0152 0x2dd404d864d0d06))) (q (q (w 0x48605583bf0456 0x2dd45af80ab1839 0x1a8a0d9c3bf0456 0x8fc13d82091a4e) (w 0x12dc5b98619023a 0xd3c249835b06c6 0x19ba1b2c6fb0456 0xd2411582410282)) (q (w 0x22cc0f18194870f 0x8fc14586a302b6 0x1ba42ce85f3070e 0xd941bf83850322) (w 0x4841ee82910366 0x19543898cd90d06 0x26c5af864d0cb6 0x1cc054804f014a)))) (q (q (q (w 0xefc1158b750156 0x78c459404f831a 0x196c351815b114e 0x90404d827b0516) (w 0x2ac5ba804f028e 0xefc039818d0456 0x1ce00b86c4809f 0x1382090c5b109c1)) (q (w 0x2ec051418d8a36 0x16644fa86468147 0x5840c884fd0ab6 0x636265818c8367) (w 0x7b2148c2310b39 0xd6c36041ed8462 0xe1e1bf8c4286cb 0xa421d1c8d70ef5))) (q (q (w 0x201439d42918be6 0x49c09a875e8c1b 0x198615786a28ca7 0x2602039c07307b9) (w 0x2b1a333c1eb03ce 0x32e43bb466d8842 0x1a9e05287408cdf 0x2dd2357c04f0ed1)) (q (w 0x195416086c78456 0xbec0938c3905ea 0x2ac04d8b290ea6 0xefc111877b0152) (w 0x1dca374c8df0d5e 0x1da406e860d123e 0x237c374804f0ddb 0x1b1c5af46e98eda))))))) (q (q (q (q (q (q (w 0x1b429d894a8def 0x262c49080ec900b 0x1d4a40dc42100da 0x874163485f99a6) (w 0x271a490c2f105ee 0xb0411586c716e6 0x49c17b82f504e6 0x1dec054809b0ea6)) (q (w 0x194a515c04f077e 0x88c51546538152 0x1ba637488df0d5e 0x28ae29881511665) (w 0x2612374c6e90ed9 0x124a563c5d7059e 0xbd2249c3490696 0xa6c14a82c71062))) (q (q (w 0x2a441389219242 0x2ca637488df0d5e 0xbc4083826d1061 0x1d9c14e8473111a) (w 0x2cce3e581350152 0xbdc17882c51061 0x25f44188998968f 0x2cca4cccb47052a)) (q (w 0x237c594878b17e2 0x1ba63b686e9009e 0x1bda594c0a50e7d 0xa0c30c46f7877e) (w 0x197c01483f89667 0x46404b8ab101c6 0x16541204097877e 0x25c1ad834e971b)))) (q (q (q (w 0xefc1ee801719b6 0x2f0e0848b98812f 0xb722e0c4210b81 0x2f1e12089c70382) (w 0xabc5f3c4f502d5 0x2fa61f982490496 0x304e13a827f0d45 0x1d1a40dc3bf1035)) (q (w 0x2e3430a4c1d814a 0xa0c62cc4d51883 0x338c0a64c9d9666 0x18542ca8b730482) (w 0x3274599828306c6 0x13c1df83dd002e 0x324264ec77b0dd2 0x2cd44bb4c918842))) (q (q (w 0x121404b4b358ff6 0x152427240978912 0x10844024ca38a62 0x32ae0548738900b) (w 0x2943a44caf814a 0x122437b834e9977 0xbec3ba4cc1890a 0x1dac1df83dd1982)) (q (w 0xefc25783dc9983 0x12f2257ccc1193a 0x4a43364cc18842 0x1e4c05487570cdb) (w 0x12bc64e88df0906 0x19b633687849987 0x2bc2e08cb90f8d 0xe141fc87fb1973))))) (q (q (q (q (w 0xfe2662c48306fe 0x16745f484c71972 0x120c6628be3085e 0x3274241804f0cda) (w 0x1a5c37b86fb0926 0xf7400b86c70cb6 0x8ac43083bf0136 0x237c25786e91986)) (q (w 0x2a43a9442f8eea 0x1d4a217c42f0927 0x34443aa466d90c2 0x319237dc04f0f0a) (w 0x1bec4b48ca304e6 0x330c217822b0152 0xbe464e85fb095e 0x10be3be83bf07ba))) (q (q (w 0xbe417d82670ee9 0xfe42ad8bdc895f 0xc4ef83191146 0x175c1218483095e) (w 0x25c1df83dd090a 0x1d4c092872c8007 0xb3c45a8aa2812f 0xb446578c1d08e6)) (q (w 0x2afa257c5d71342 0x2a433446fb8a76 0x32742178003095e 0xe3be84830dd2) (w 0x10be112853b0355 0x1dca257c04501c5 0x6f2334c0030896 0x277a374c217043e)))) (q (q (q (w 0x2d7c3bd81891916 0x19a42448bbd0dee 0x1dcc2418003087e 0x19a6345814c8313) (w 0x26ac21f84831981 0x2a4001818911be 0x71c0e0807e8007 0x71e2e086ae8313)) (q (w 0x2d5a345cbe70b39 0xc3be4861898e 0x26ae0528cf50007 0x26ac4efcbcf0e75) (w 0xe5432049ab8006 0x12c2551c3310726 0xe642514bc39786 0x2f0a5eec9a1121a))) (q (q (w 0x2e625e1c7df015e 0x11343ef80af104e 0xc4d586af1786 0x1b9c1d246af8eda) (w 0x46c5af835b06f2 0xbc25884ad07ba 0x1b9e3ef83bf07ea 0x1abc373844b0ef5)) (q (w 0x3746354bc38006 0x2d4c6528b8297c7 0x2d7c5de87dd0eee 0x1f7c017831517c6) (w 0x1abc37383bf07ea 0x1abe5e189ab0006 0x1cfa373c8c7059d 0x17c4218492f925e)))))) (q (q (q (q (q (w 0x211e10088469787 0x2f8e1db853b0b19 0x1dca4c8c9910f31 0x9fc61b4be78d5e) (w 0x271c13a86a297d3 0x319611b8b3e986f 0x161a635c07f023d 0x87e2928567043e)) (q (w 0x2f9c33680af038d 0x1abc05480030fbe 0x22aa001c77d1356 0x71e59f85b90a4a) (w 0x28c357c1e702d5 0xadc34548ab8466 0x1a2e124824b0c62 0x7ac0b586991441))) (q (q (w 0x18ec62d838109ee 0xfd4017804f0562 0x1a6600187df077e 0x2e624d5c0610015) (w 0x7bc2b14a218cda 0x27ee26389fa8ac7 0x122c054866d123d 0x19b40734b3f8006)) (q (w 0x2cfc3b94b998152 0x9025f3c0030916 0x2f9c46f4c8b8392 0x3276027876917cf) (w 0xb72652c8c10ed9 0x195457a4cb99396 0x33061ee809b0156 0x48264ecc9d1a39)))) (q (q (q (w 0x2a6429885490b8a 0x330e3a787490243 0x331661681570349 0xc720e3c859038d) (w 0x18c4368859d09ea 0x1a2c12582490d2e 0xb82345c49107e6 0xac44dd81e918d6)) (q (w 0x2f1c13f8c368d2f 0x14c34b816b13f6 0xda434286630d22 0x1934328865b06ba) (w 0x33040558cb30caa 0x8ac05482b1117e 0x2ec248848f07b6 0x8ac363868b07f2))) (q (q (w 0x32741df804f0006 0x17bc61a8b5086bb 0x19b42e043698456 0x1f7c05784a90152) (w 0x2f2c65745c1967e 0x2ec3a083690e9e 0x1a2c48483f906ba 0xc02784830922)) (q (w 0x32741df86c70456 0x32742e089df0952 0x2bc0368b9886bb 0x1a2c48483f90e8e) (w 0x1b1c115804f0916 0xd7464e8003077e 0x72c0e1807e86d3 0x70c0c482408387))))) (q (q (q (q (w 0xad425a869f023a 0x33e41bc8389056e 0x22f41158449177a 0x288460e41898d0a) (w 0x193433180530312 0x2a405586f70caa 0x1a643ef80af0176 0x13c1ae8369179e)) (q (w 0x327400183bf0d8e 0x626510873a80a7 0xc041a784c71749 0x12b41bc835b16ee) (w 0x22f43ef80af0312 0x1bdc36486d317ce 0x2941ee80a90156 0xefc363822b00a6))) (q (q (w 0x13c3b48c9d0006 0x13e09788c08007 0x2d1c4aa82150525 0x62620f880880a7) (w 0x196a0e1c0030ef1 0xc1c19f41cb816e 0x4bc029435b875e 0xd7629488fa80a7)) (q (w 0x10ba1b4c1511135 0x122c3ef438980d6 0x14a62b8858a885f 0x30e22abc5570379) (w 0x1040c145c18caa 0x14f421185ea8cc7 0x1a2e2d485e28d0b 0x216a34bc48b04b1)))) (q (q (q (w 0x7ac31b46998b7e 0x4b60968ad28d93 0x20262a5830509c9 0x11f242cc48312d5) (w 0xcec32b447d8866 0x8f426d433b8b1e 0x226e1598cb890b7 0xcc2484c31507e9)) (q (w 0x25561a18347071a 0xfaa4efc55b0a0d 0x16ac2734a218562 0x20445e44e78b3e) (w 0x9c27e40819872 0x2cfe0f9818295a7 0x270a1cbc397067d 0x2d461258b4783ce))) (q (q (w 0x32f42564b99987e 0x2f3e1d8858e974b 0xd025f3c0b91441 0x1cea61ac043062a) (w 0xa4c17b4c378d0a 0xc644524c6b824e 0x32760b388dc914b 0x1fa24efc31513bd)) (q (w 0x24ee5a582351276 0x2562659c65b1911 0x2cba65cc7c90ffa 0x15440de452b8a56) (w 0x198265ec627165f 0x17f45b146618556 0xbba475ca9911d6 0x33061118551126e)))))))) (q (q (q (q (q (q (q (w 0x14e629c86850e7d 0x1892664cbd716cd 0x2a43b34ccd916a 0xd0402d8c2a999f) (w 0x7f408288770122 0xbbc17b858d01ae 0xf7417c82230752 0xa74312843f10de)) (q (w 0x16a42d685af1956 0x1d0429e86990bc6 0xd741df83ed0d0a 0x29429c82430b7e) (w 0xd76211882c81af 0x51468345398e7a 0x108c41380ea8a7b 0x16a45da45af995e))) (q (q (w 0x177c3a4880b0bc6 0x10c0cc482d8b7e 0x223409380e70402 0x2a45e285af105a) (w 0x14e40b083f7015e 0x1e12073c3bf0916 0x3aa29cc0e7129a 0x2f1440586531236)) (q (w 0x1ff42f5853902c2 0x8ac06b85df01ce 0xbc40fa884481af 0x173c3bb40e785ee) (w 0x14e614e8b9c83eb 0x17942e7894d0f8d 0x16be2df85df0ffa 0x1d2a293c5270ec5)))) (q (q (q (w 0x108c57b45cf926a 0x2a429387df015e 0x35c2d7848b0b9e 0x14fc37f40d78b7e) (w 0x35c3b645278c4e 0x17442df8ab281af 0x204a2e7c73f0b5f 0xd742e745e58846)) (q (w 0x51c26c40d781ae 0x16042f545cf898e 0x108c14e888d1002 0x181c2f285cd0ece) (w 0x35c39d80a90b7e 0x107c49540d78eda 0x16fc49a45818b7e 0x35e05280d68bcb))) (q (q (w 0x194e12988e11559 0x14e2400c43306ad 0x15bc54a45398b7e 0x141a14fc8b5053e) (w 0x143c47b480b8ad2 0x108c39e481381ae 0x143c2f58c37105b 0x204c06b81f50a26)) (q (w 0x138c14d88e483eb 0x1d242a489690cae 0x108c2d585a90b7e 0x195e28785eb030a) (w 0x1d242a482230675 0x20b421185eb0b56 0x35c28785eb0cae 0x1db405281f51026))))) (q (q (q (q (w 0x7d64e88b8281af 0x161219dc5690b19 0x35c3bc46578ad2 0x35e06b81c29027) (w 0x30a20e1c0bd07ed 0x15242e284e1060a 0x30041a48cf8905b 0x161a472c0ab16be)) (q (w 0x25e42b38b8313a6 0x20b6265882c91ef 0xefc5d28b5f0da5 0x167c2d185029237) (w 0x42417986250afa 0x18d425a82a90bda 0x310c1c083791832 0x10fc22484410c4e))) (q (q (w 0x1f7c18a802f1236 0x11061df848b115e 0x28441828b1d06ad 0x21b2224c4e10bfa) (w 0x145c4be87610ad6 0x1f7e14e850f0eaa 0x24ae3c285170f89 0x25363ba85170ed1)) (q (w 0x24aa4e8ca111486 0xbdc4468135105a 0x171447c482d8a1e 0x11044e8882c91f3) (w 0x204c1eb873b0a1e 0x2a43ef482d81ae 0x35c41682951422 0x110430647df9026)))) (q (q (q (w 0x55a220c22305ee 0x69461685870a92 0xa544be88ed0ad6 0x110611184410536) (w 0x6aa416c2351695 0x11043ef492b9062 0x1122220c0d70a1e 0x17144b48a430b62)) (q (w 0x11043bb44498a92 0x1f7e2ba8b808883 0x274628788f70ef9 0x1dda559c5750a09) (w 0x35e06b844113a2 0x110649b80c50d7d 0x1dd24e8c4490e91 0xc2878af78892))) (q (q (w 0x35c40980030a22 0x24ac0fd8586963b 0x20c4036897d0a92 0xa7414a87550ec2) (w 0x143c58e873b0152 0x204c00185110a2a 0x16c445c40d781ae 0x152441c8969087e)) (q (w 0xc8428348138b8a 0xa6c16387de9073 0x14bc22447df92fa 0x22e61db8cde8893) (w 0x1daa58ec4490ee9 0x29406b4b818172 0x2e760b78cc481af 0x1db2521ca431421)))))) (q (q (q (q (q (w 0xc8440540d781ae 0x87e2a8821e9017 0x174c0de88ed1565 0x22c618288b091db) (w 0x1de219dc3a90675 0x28a465e48fb91f6 0x2ace31285b10bfe 0x70c15888e5115d)) (q (w 0x10bc05d83bf0916 0x10be29188fa8387 0x23962a881d10b0d 0x16942d080fb0879) (w 0x23ee2b48ad681f7 0x161a56bc5bf0ef1 0x2b5c2174ba583e6 0x173e28985ce885f))) (q (q (w 0x2b5e29b86990ef9 0x27c25dac3a906ad 0xac462249f18a26 0x30a639f874b1833) (w 0x51c4f881c30f2d 0x1f3445087948387 0x16fc311853f0386 0x70e2df868b01ae)) (q (w 0x1e4a109c5bf0425 0x84a345c7570c7a 0x188c29f80a90b9e 0x2a467942138b7e) (w 0x178c2d486250426 0x10bc2d785370386 0x16120e1cad70b7e 0x2e92109c3a90ae2)))) (q (q (q (w 0x1a643a845e383f6 0x29b4415879a8d33 0x9cc21181470b7e 0x1f442118a6c9143) (w 0x16fc05286991142 0x84c1ab46998a6e 0x14fc310847b08ce 0x193c3ab88b513e2)) (q (w 0x1ddc60c80d7028e 0x30a421185e10b52 0x14dc06b85bf014a 0x306434542138eea) (w 0x1ddc05280a91852 0x16bc34c821301ae 0x19120e1c1c3085e 0x2a54167856d1002))) (q (q (w 0x207431285510a9e 0x1de2109c5d70bf6 0x73c2c741c38386 0x313c0ea84e2885f) (w 0x17142d485ab12d2 0x70c498852d0a92 0x313c0e784e28387 0x70e0e187788a5b)) (q (w 0x16be2fe84670c51 0x1da22f0c15913bd 0x28a40de41c38386 0x1c02327c5b10bfe) (w 0xe3c2c2468b84e6 0x119c169856f06ae 0x1d5c45a829708f6 0x2aa214bc5490f36))))) (q (q (q (q (w 0x15d454a447b8a36 0x20061cf84b48d33 0x155a450c65b1825 0x20dc12045578bfe) (w 0x12602480e2906f 0x189a498c88901dd 0x11cc45a86250aae 0x15d62ba89528aaf)) (q (w 0x9024a9cce10979 0x17644ff4a6d8282 0x2476206891c93ff 0x2022414c0ff1051) (w 0x148c40548098a5e 0x22de28988b69017 0x28a2554c40d18ad 0x148c47d4a298bb6))) (q (q (w 0x13760e284dc91f7 0x30ea56bc515188d 0x176452c4ba58bae 0x155e2e2855694b3) (w 0x2f52576c8b915d9 0x16d46744bd582ca 0x22ae00088aa9853 0x2cba009c0290025)) (q (w 0x2cbe31286270bfe 0x15c42c64c2b916a 0x215452945718752 0xc8c1a04a538c4a) (w 0xde01b8584986f 0x20322c0c5d10b01 0x2e8c4a945d18a5e 0x2f5c24e895a901b)))) (q (q (q (w 0x1f2465c849d901a 0x203648883408f93 0x237a488c1131519 0x1d8a0e1c1c30d0a) (w 0x1de2342c74b013e 0x253400141c38386 0x1e224a9c1c3129b 0x1e1e50e87870a22)) (q (w 0x1e163c285150f8d 0x256e39e85150e95 0x1e2e3c585150fad 0x122c1fb8d1b115d) (w 0x343448d4c3b877e 0x246e1df83f7005e 0x22bc62d85e10c75 0x16bc6674c478916))) (q (q (w 0x75447d88b106ae 0x70c001850f189e 0x17142a4847b0996 0x23ec45883568b5f) (w 0xd5a62bc4cb0b8a 0x32ae2d485fd11f6 0x15242e28c5d0c51 0x120c4848b4e98bb)) (q (w 0x1dfc28b87949213 0x32f61588c469973 0x143c296898f0b5d 0x15242e281c30006) (w 0x31722d7c9530996 0x313c2d781d50b52 0x138417c847b077e 0x254c2a485c50996))))))) (q (q (q (q (q (q (w 0x16be0e180030a1e 0x12b4045802f06c9 0x99c24183f707ea 0x10fc1ee801705f2) (w 0x16bc3c2878b152e 0x133c0e18003077e 0x17f462b426792a6 0x11ec0ea8c5d0b52)) (q (w 0x171426584e105f2 0xc28789530a92 0x132c62781c3077e 0x143c4a985490b8a) (w 0x246a1b2c1c30006 0x16be001838109de 0x246e2d585b904a9 0x313c17c81d518b9))) (q (q (w 0x30a448d84e109c6 0x1dfa271c5490b8a 0x138c15887970a2a 0x143c2d7863b0552) (w 0xfdc05788af12a6 0xc1b287850916 0x70c1df80d704ce 0x117c23786f884cf)) (q (w 0x1e2c1db8a970b0a 0x28f21b2c5490a1e 0x32ac2c2862108be 0x132c2708305076e) (w 0x70c001850f06ca 0x99c4a985490b8a 0x11ec0ea8c4e86cb 0x2ab43b544e38996)))) (q (q (q (w 0x2c442d585b90552 0x80429681f705ba 0x138c1db88b90b0a 0x9cc2a485c50a1e) (w 0x254c13383651026 0xc06b850f077e 0x32f461d41f78386 0x99e001850f077e)) (q (w 0x87e5c1821f059d 0xd9637488c511d9 0x17ec2b3890912d5 0xc28783bf0efa) (w 0xddc600452d8386 0xf74251808b002e 0x291c5b3843f0866 0xfdc1fa8315005e))) (q (q (w 0x1df45c1896b0906 0x14b42d585b10b46 0x13b40fb83bf07da 0x291c2d18cc88947) (w 0x120c1fa8315169e 0x159c4b585d31436 0x128c3be85fb1706 0x70c001850f077e)) (q (w 0x14443eb44a383ee 0x29f4001452d8fa2 0x70c25187750b5f 0x1e1641287c68df3) (w 0x156c12d82a90c75 0x2bc28485070b72 0x176c45783f7062a 0x99c3b948138916))))) (q (q (q (q (w 0x70c06b86f904cf 0xf74241894e904b 0x201418a82f907ea 0x29439d84211922) (w 0x7dc462c3bf076e 0x22fa412c82511db 0x1f1461d88af09e2 0x16bc00183bf0f9a)) (q (w 0x70c06b86f9104a 0x22240e345af91da 0x35c13384a2838f 0x11cc5a442678386) (w 0xedc32b44a38a92 0x23ac22f846f06ae 0xc28782670946 0x7dc0e180d705ae))) (q (q (w 0x2ef2133c5af0a92 0x1f5c3cd87dd0dee 0xefc1ee843f152e 0x2282251c2670b5e) (w 0x29cc120809b0156 0x1f5c3cd822b0d8e 0x20ac14b4657877e 0x195c54b881d04e6)) (q (w 0x328c270813f0b56 0x143c05484a305f2 0x17140fb82d70006 0x35c13385af0a92) (w 0xa7c3a942978386 0x1714054877d103a 0x1dca251c5af0a92 0x163a14bc4a3052e)))) (q (q (q (w 0x128e171820111aa 0x1dca32bc4ef07e9 0x209612186f99876 0x18ec27881eb180d) (w 0x208c01782b1117e 0xefc24588af1876 0x35c0fb81850006 0x22845e344f18386)) (q (w 0x22fc11586c702ca 0x13c43e387930562 0xefc04d80ab104a 0x16bc26781f7030a) (w 0x99e06b829704ce 0x2f5c1ca8c91195d 0x161410b855711d6 0x152413383b71172))) (q (q (w 0xb5c001850f0b5e 0x35e0fb81c301ae 0x7de3a485110e95 0x99e2d885a30c49) (w 0x159c16788e50425 0x10a41fa42139706 0xa5e36886d716ee 0x10a4278c0b707ed)) (q (w 0x5b22d7c6d7052e 0x11d41ab416d804e 0x20961e7884a9047 0x1632450c47915cd) (w 0x2acc4be82eb0ad6 0x176c1db8ba90a46 0x35c3b748d588d6 0x176c2918ab291cb)))))) (q (q (q (q (q (w 0x17ec4c387f091d7 0x8a412d48ed8b8e 0x253e1c08c009213 0xf143f1838118c1) (w 0x30141fb83fb102a 0x21d24a9c48b13b2 0xf924c3c4cb0a3a 0x286e2e3898f879a)) (q (w 0x69461681d902ad 0x88c660858e947b 0x1d7c4618766948f 0x136253ec43f08f2) (w 0x54c1884ab389ba 0x1fa448343118996 0x18d4154855b0a0e 0x122c40985930fc6))) (q (q (w 0x171c3b747e98bb6 0x11ac239875a9027 0xf142fa8430920f 0xa243514431891e) (w 0x16e45a545f584f2 0xc542ad82a90a1a 0xfdc1fd88150fc6 0xf1c6034ae78bb6)) (q (w 0x2d142f0881496ef 0xadc5bb45e191a2 0x2e45b28b4507ee 0x122c05c85e096ef) (w 0x7d63ef81f48bc3 0x1f7e24587e3188d 0x92c5e3c03107f5 0x11e46664c29817a)))) (q (q (q (w 0x30ac3ab4c2d8b8e 0x2c220b8c17502e2 0x28ec6254c47882e 0x28542d885b50bda) (w 0xc3c1ab4a158bda 0x28ee0bd8c2a861f 0x16dc3b58a291855 0x171c20b85231096)) (q (w 0x1dcc04e875308d6 0x1fa2625c0d70ede 0x85c51e4c5782ea 0x2d2461581710a92) (w 0x14942e3875708f2 0x312c04e852518ae 0x28240e5895282e3 0x23ac13982e3040e))) (q (q (w 0x1d644808a7d13b2 0x12a431687570eaa 0xb7a0e5c48b0b8e 0x9cc3b689538232) (w 0x28545d786250552 0x331a50ac48b1476 0x1e5465c872f028e 0x16342a482010436)) (q (w 0x15ac1ce85230b0a 0x1dfc6158119096a 0x72c23c8a150f1a 0x5c43bc85c70916) (w 0x312c04a80a1013a 0x30020b8c0d70ede 0xfec40a83810052 0x122c04a80a101c2))))) (q (q (q (q (w 0x39e09780e68397 0x1d5c3c9854708f2 0x171c46a875e8437 0xa7423c88ea8eff) (w 0x2740b885c70efe 0x5c416b809d0436 0xccc281421b8b8e 0x212c31a855b0a46)) (q (w 0x16a42d985ed07d2 0xa7423c82670c4a 0x171c10d848b0ea6 0x35c3b78171013a) (w 0x86e1de83f682e3 0x1db2024c0b70091 0xcce0b880b91442 0x12f420b8bcb0eb5))) (q (q (w 0x4242418773120e 0xc407188d107f6 0x35c0c28c07004e 0xadc11580b90496) (w 0x5045b8477f987e 0x9043aa88d5828e 0x23ae1158273053a 0x1782073c29d01cd)) (q (w 0x23ac178885f0a46 0x30fc15482b7056a 0x2740b884ed0efe 0x5c619980950142) (w 0x2e45a28bc716ed 0x5c62f281708667 0xb8c16f82ad1411 0x1dfe11588d48bcb)))) (q (q (q (w 0x11e447686991859 0xa7c42a46998bf6 0x23ae6268c0691ab 0x5c43be86990ea5) (w 0x30fc3b54699813a 0x1a643be8b830552 0x1a6606b876f02e2 0x123c483c3c507ed)) (q (w 0x193433880ac942b 0x28ec00a82409477 0x2dc634c873a9693 0xfda5bbc3c718a5) (w 0x2ebe51d8d1f078e 0x18ec0ac89df115d 0xac424588990fc6 0xadc0ad88b2978f))) (q (q (w 0x25864b083f49797 0x2a625c0c518c9 0x18ea629c0c9187a 0x26f24b0c7e312c2) (w 0x11ac41a49bd817a 0x317609a893298af 0x1c02493c92718e9 0x1c024cdc5c71336)) (q (w 0x29c32d45e98bd2 0x11ea2fac5f50132 0x8ac63a447b8b8a 0xbdc0fc897c98c3) (w 0xb9c0bc4c6585ea 0x154449b417992fa 0x2ba2651c2ef0b1e 0x1524184852f165a)))))))))) (q (q (q (q (q (w 0x8bc17f4b2d8b8e 0x118c1e683e09957 0x2743a943e18b8e 0x2abe39d8aaf1973) (w 0x1ffa5e6c22b1799 0x274c1774cbd88c6 0x187c64b49d3903a 0x15bc2d685c707ca)) (q (w 0x274c4be82e71742 0xb9e2e382231242 0x25a430fcbc50ee9 0x2cb43ba49d384e6) (w 0xb9c3b489d318ea 0x1db43bb822b0bf6 0x2f745d08cbc85cf 0xfb4160876b0bae))) (q (q (w 0x274e31684a90b8e 0x21b6287886d1811 0x274a64bc147163d 0x1db2173c76d05ce) (w 0x274e17385c703ea 0x138a65ec06d1115 0xfd2271c5490a36 0x10745574cc58b2e)) (q (w 0x331e58d8356955f 0x2592664c13105e9 0xb524b2c3bd0b2e 0x2e820dcc1b70372) (w 0x16f216ac29b058e 0x23b426682a104d2 0x2f7423183cd152e 0x2e862fd85c71706)))) (q (q (q (w 0x7462a881d10b15 0x33363c682810ead 0x15bc3128c2d1741 0x171c5ee890d08c6) (w 0xe3c0e8490d8bf6 0x15562aa835683a3 0xc3a29bc5371225 0x48654c81210bfa)) (q (w 0x1bfa489c13518ad 0x14fc1f486ff85f2 0x26f42fa4ba18b66 0x18825eec22b1796) (w 0x31d42d9859916f6 0x51c23585c71336 0x2af45d086249337 0x11ac2e3899b04e6))) (q (q (w 0xfa62e383e89337 0x14a255ec3990b15 0xa5614a897d1422 0x175c54a81d11145) (w 0x125c4b541d18ada 0x2dee20b8af08a53 0x2cba2b8c53b0ae1 0xea46514b2f92fa)) (q (w 0x6f25d0c2230a76 0x17fc1b486e91646 0xda629885490b62 0x17fe1118b2312f9) (w 0x28f2374c2cd15b9 0x171c2fe86210af6 0x151c529457b88d6 0x23f43be45478eae))))) (q (q (q (q (w 0x11ac5ec88050606 0x294e5358ce08c43 0x11ac5ec86210ea2 0xa8414f876a8c43) (w 0x1ffc1e68b1304d6 0xd5c23588ed0b8e 0x129a135c77d14d6 0x1c5a150c417131e)) (q (w 0x22d409c48ed8d26 0x324410b8225108a 0x2f641cc839317c6 0x211623585c71752) (w 0x20621b4c3690241 0x15dc3744819883a 0x30fc4d680e28aef 0x105c4c946e98172))) (q (q (w 0x26b60b7897c9327 0x2cea56ec5790b15 0x171c1878555162a 0x5845e0430f88d6) (w 0x247e09a891e8aab 0xb9a589c2b50d45 0x32ac63a4b15955e 0xd8c29f881d04e6)) (q (w 0x51c17e88b709b2 0x3332591c0d7098e 0x18942a88479152a 0x17ec2e38273103a) (w 0x2824358865a952b 0x166c116822f002e 0x145c0a38c750e02 0x28ec3598cec9677)))) (q (q (q (w 0x2f2c5ee8d0b16ee 0x1ace11589bd0916 0x166c5e0cbe9182d 0xa0459d898897bb) (w 0x4343a54b3b8226 0x4343ab4c2d8ec6 0x333610182e09947 0x149a669c1130ea5)) (q (w 0x301425882ff087e 0x2dc4616452781ae 0x274c312841d08f2 0x149c3be85c70bf6) (w 0x30b6139851716ee 0x30b4241866f17e5 0x8ac2aa8c75137a 0x249a337c51707da))) (q (q (w 0x18943f882730a7e 0x1fc62fd81470b8e 0x2e0c2b386e70f19 0x1e92493c52303ea) (w 0x12b41ce8927162a 0x171c59187f1087e 0xbfc34549278a2e 0xfdc358808b0a4e)) (q (w 0x3014258843f12ca 0x51c28b85c701ae 0x1a2e08489328a4f 0x249c3d4879b0a4e) (w 0x1db40eb8796924f 0x145c2fd8b2312d6 0x19bc493848317e6 0x75e3b485c707da)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(9,3689691127350883926025),(14,11275640973),(26,7969961814377993674887),(27,71335183682459998453629124),(36,391835709717291015),(37,15089819488502061203481),(39,123708011634845),(41,1013416031312748701),(42,1044953874094497927),(46,7674552683927042113669),(51,7674606730971398152334),(56,7674638256169058181253),(57,30226540096645993136242764),(58,788210208870621316),(62,4058752127206894723113),(64,8032641370782863038724689525047302),(65,87971198992407),(67,1787959290313760772),(73,307037240588845604125068541956),(75,88520953921552),(81,47832917008403),(96,212944427136656475319624056836),(97,3173083187703512612868),(107,16979255381),(108,139103322169557),(109,117659959222405),(115,9335151503315935174813),(124,986386185466331283),(125,9039904516195933970589),(129,436900844995346461),(144,9335083946572275892393),(149,7121298999746992775313),(150,1013431976714281105),(153,123705863905296),(164,3837377684775725506565),(182,10847144912193109417993),(184,1139537707841282073),(188,76471679385118692879810695),(196,16711950505),(198,1099008066954502340),(200,4058752127206894788649),(208,8707894634869595381927),(217,77077211823232327721869353),(218,220455974060076),(220,139650796011693),(221,138551150108828),(225,139096274690133),(227,1040432130579177604),(229,4685932415216370524169),(232,1148557007093473463),(235,5131977042960141737567848506253376),(244,30239925592079),(246,441397847418920998),(250,1148557009576845505),(251,8486529178192438960152),(260,1783457341564592145),(261,222853690697250030531020988462),(265,9408979022453585797303),(269,116004785676310),(271,1148557008704037033),(281,47832447107091),(296,104465886920854),(300,69827377741886),(303,33539064520742),(304,1639370194458026028),(305,110016861721360227189096492),(307,139103456428220),(309,76472860084838447811903542),(311,604184562976222496840935071894),(312,9224227824150620070042),(315,572025876515348512),(318,68725651234845),(328,563003834994483255),(329,106115557081245),(330,9335115465172194959549),(331,8214628457660128986473914811645958),(332,3219781),(335,1148557005885464733),(336,628947292734008928875256127694),(337,138551351550108),(339,1121527164670107874),(350,1432213955031851062),(352,106115690905654),(353,4648863265240792809516),(355,140200686117036),(359,140200551833772),(361,77078356160941473930887350),(362,1148557009710751933),(371,631425893080109734024257921088),(382,4464575992130506661895),(383,378344154771636230),(391,76473007712840831697854670),(392,8560329707623531487365),(406,8191327264457945718919),(409,314467601055266492132563820548),(413,127558852665520),(423,224306412503116),(429,8302007723402040770693),(430,2039961),(432,468429892825489444),(434,5172603778516096750461322916217001),(436,9335183030712350187689),(437,8781713156154913759408),(440,130306960736462),(449,106115154288793),(451,3763563682484472832006),(452,11342758033),(453,38387453479846891496267846),(459,7969930302377627345032),(465,138546988810332),(481,3136320334185749331972),(484,15052948535398095282194),(496,1139531116745236676),(497,120960776315076),(500,1139531666299699396),(501,4161200150),(511,999917878962077846),(514,123709488226454),(515,9408852905719624155286),(534,14757823148216879308818),(535,1062977069368320165),(536,572007736318550042),(544,8523265057398753271955),(548,139103590424764),(556,140203236565158),(573,1139540463600836772),(574,8265145769249046364316),(585,1278037),(590,9408979012007151370400),(593,71335183083413068291997728),(599,144128933447737351),(612,123709957603481),(616,37782953708079925550268453),(622,4575283464424686755886),(625,9335151506615074005160),(626,1062977070777794724),(627,1112516666678870180),(628,69218973125751846554542140),(629,1148555358832697527),(632,423386199231766535),(640,1013431975908450337),(643,1071984270166769830),(645,495452590638030889),(655,1040457421293019305),(659,5131977028754340911802030206820384),(660,1148555359436939483),(661,1040432130579267720),(662,9371981942711529709673),(665,136905708314849),(667,136905708437717),(668,9335178538108174475421),(670,38385534842797548581830662),(675,626471412470894145493908504604),(682,468430992873807913),(683,1139536614907035805),(689,1648378493358686271),(696,113811266068649),(698,9408884439714383716527),(699,1148541613930717359),(701,5132041433979724768302516808261798),(704,139104932864183),(727,8214628457660128986473914811645977),(733,968389931113570457),(736,29319956398883712532529156),(743,59380540940329),(744,1139544861513105604),(752,70126220505421030774726681),(753,129757942767783),(754,14905541204448148529184),(755,1013416030843027613),(756,66498890031568349148184617),(757,16712007896),(762,33538191892486),(764,14905536733288342437946),(767,76473265998777012165517481),(772,108312969494662),(774,106113677393944),(779,68726725247013),(783,125351238230057),(784,76472860084838446268399640),(787,139104060407996),(789,1148536666665402575),(798,139103321694361),(803,140203706269886),(804,127008895213703),(806,213856219611140),(807,76473819464163364680687788),(808,216055242866692),(809,609136019684333936175377432744),(810,218254266122244),(811,4095650118955552137298),(812,213858904293420),(813,222652312633348),(814,3318039),(815,224851335888900),(816,1819489987813892140),(817,1035937327917416615),(819,69827377356839),(820,14315123785353289572356),(821,3285261),(822,88520954478620),(825,3252501),(826,3318037),(829,139104663568468),(832,3318043),(834,1035913686403563605),(835,3318049),(836,3350817),(837,139101174423585),(838,3252517),(841,3252519),(842,3285287),(843,572025878663061566),(844,139103723773977),(845,216057927548972),(846,213861052039244),(847,217707194990636),(848,216060075294796),(849,222105241501740),(850,224854020571180),(851,105563317510208),(853,68726725247027),(854,3285297),(855,10847144917140509089798),(856,3837314625581896466439),(857,172884047539382191080055315335099862818840),(862,3350847),(863,1040435979809554582),(864,3689691126247949647876),(865,569517707998579924663146971289),(866,3689754181594427990020),(867,47834259185671),(868,572024227046481959),(870,3252551),(871,3285319),(872,3318087),(874,191870819483724),(875,222657145061452),(876,217709342736460),(877,14647120165776485146642),(878,563017029805154349),(879,218259904036963),(880,405368501919383568),(881,3285329),(882,3318097),(883,9408911461860494532791),(884,7121289937014279577608),(885,216060880781411),(886,106113140523048),(889,3318109),(891,224855967047735),(892,1008876141358522422),(893,129757473013929),(894,3252585),(895,887268507200036905),(896,468429891147628585),(897,1148541615004664012),(900,127008693756039),(908,117111210000518),(911,139103322153094),(912,138548934615101),(913,1031443076219535496),(914,125909182619784),(915,1031448024222597253),(921,8486529173794392449040),(959,215419098289389616188862119940),(962,8486529217774857560160),(963,1035953269896061033),(965,9371981909726180876393),(996,631425893744192491542287220760),(1006,463924093772251215),(1007,70126220505421030774784055),(1008,68726255427661),(1009,69825297276990),(1010,10268852361),(1011,3837386676579804168214),(1012,70126220757660545743331415),(1013,140203706269907),(1014,4685936904520669257750),(1015,51682885394454),(1016,77078356043842929910652969),(1017,9408852906269715611798),(1018,1098997070630109317),(1019,1067469668241670228),(1020,1139546511787262172),(1021,495453140528439366),(1022,119305065463832),(1023,1148557009576755388),(1024,436900846203306001),(1025,4095636601008770613294),(1026,123708212846745),(1027,123709958095064),(1028,15369609380),(1029,15503843494),(1030,70125372275003635812999190),(1031,977386682524008512),(1032,1040449725516685462),(1033,16980549716),(1034,572017632124526614),(1035,106115624304809),(1036,1139527817807634585),(1037,1013402835159277653),(1038,1148557009576886460),(1039,1031448024155627655),(1040,977381184965869622),(1041,1139532216391082190),(1042,1139529467276009619),(1043,106113677860892),(1044,88521223381056),(1045,4026982436),(1046,1040435980078080166),(1047,3172948079714691497988),(1048,106115355779241),(1049,120960776315085),(1050,123709823385753),(1051,96113661366432239106506788),(1052,1071984270166843558),(1053,3320765255823988736044),(1054,140203773083820),(1055,118210855846020),(1056,1148522370866495638),(1057,8560329705973257527462),(1058,9335065928325072945321),(1059,105015239254048),(1060,1139531666501050578),(1061,1139529467276443805),(1062,121510330744989),(1063,70126110225840184721735812),(1064,105015844151461),(1065,139102986543292),(1066,139101979771037),(1067,118761551667357),(1068,140204511649887),(1069,468429893160960051),(1070,7895931627206777421888),(1071,106113677393948),(1072,727940178971597763232290635782),(1073,140204511649982),(1074,69825498669118),(1075,116010759012502),(1076,1139534415481462938),(1077,9335065933273479381197),(1078,626469599450991515338571325494),(1079,139103053660317),(1080,140204444647649),(1081,1148557008301629628),(1082,1044961022799683748),(1083,1144045712428294318),(1084,139104060407987),(1085,9224371956933029240979),(1086,1148524020133863584),(1087,1139538263033618601),(1088,572008835561537558),(1089,118207768879236),(1090,972883632921452680),(1091,84122774044758),(1092,100615582834820),(1093,106114214838408),(1094,1139516820409262233),(1095,68727664771101),(1096,68727664812061),(1097,74357940935342691024781490),(1098,968361891083763857),(1099,69827377725500),(1100,571992890495352870),(1101,572024227247915055),(1102,1044953874564677768),(1103,1044953875101622408),(1104,1139540462392582301),(1105,1148557009711120606),(1106,31133160660864922755940356),(1107,468429889805295654),(1108,110621398467688930677891135),(1109,10847144930335655264275),(1110,554002134774620196),(1111,572010484829143110),(1112,9335151507164830122189),(1113,4161200166),(1114,139100905914525),(1115,56631627382825),(1116,139103590686896),(1117,100617327853740),(1118,51682885673030),(1119,69823350890534),(1120,106115154313373),(1121,4685909894469454929945),(1122,123706400235605),(1123,130857454665901),(1124,9298230997419579539660),(1125,71939646538214769784389806),(1126,1098997070764351684),(1127,140204578291884),(1128,4685909891719534927897),(1129,130857454665777),(1130,1148557006959206557),(1131,69827377856604),(1132,130300517498972),(1133,572025878663045185),(1134,2140029502323630850052),(1135,1245269),(1136,106115489980583),(1137,106115490046112),(1138,16980279383),(1139,4095636594410358423596),(1140,563017029335531597),(1141,16949421652080503519083001931184021508),(1142,3006759),(1143,4058752127206357917734),(1144,563007134804615245),(1145,68725651431484),(1146,563000536661000252),(1147,1148557008771539137),(1148,1139538264443338916),(1149,135255434215631),(1150,140202833862860),(1151,125908511531215),(1152,864776896871931929),(1153,69825297104947),(1154,391858252256043033),(1155,51683154124822),(1156,9076653868810755031091),(1157,122602056810528),(1158,631425893670441573737523839166),(1159,3691298838),(1160,4685909879624235933725),(1161,1139534415078629529),(1162,68725651243059),(1163,75566940623001156706558099),(1164,4575283472122811891761),(1165,124807321936022),(1166,999917329071923353),(1167,123708011520153),(1168,1148557006153785504),(1169,292766963879641105),(1170,67626274054214),(1172,130857454641328),(1173,8560158547195238596744),(1174,4058752127208035762198),(1175,819740904289640502),(1176,7969817686545534091396),(1177,139101174423712),(1178,16712106215),(1179,106115691372716),(1180,117657945956485),(1181,77077581330118790929023142),(1182,74357239914028594649227462),(1183,9076811514592278274246),(1184,972895730301067411),(1185,118209782145156),(1186,9408965501208202059959),(1187,38387490413869084560539692),(1188,468430991934283783),(1189,1044958823105200264),(1190,1026913082138091605),(1191,4095636590559383044100),(1192,16711999704),(1193,436884902144081945),(1194,70126184012817578937352326),(1195,1013430876934611104),(1196,1139534415280054432),(1197,8486258962214796730392),(1198,1013428677844263072),(1199,8302021240249377882269),(1200,609136323133165828765366542398),(1201,1148524020133937318),(1203,9076843046387409870919),(1204,139105000005820),(1205,140204511650014),(1206,127008761372838),(1207,127008962699430),(1208,1040432131183132807),(1209,1108016912255041711),(1210,495453140528439334),(1211,544992186539229222),(1212,140203236270257),(1213,1040455223477846152),(1214,139101174472878),(1215,9076870068535266418886),(1216,69827377872958),(1217,1040455223477338247),(1218,1148553159809417388),(1219,127008962683044),(1220,35737349390365),(1221,1013428676703101064),(1222,2109620692289712716710386317246500),(1223,1098999270056067285),(1224,76167972019532010070442038),(1225,1013431976714739919),(1226,1148541614803321039),(1227,1148524019664150688),(1228,1139516820879122592),(1229,9335065928318159986729),(1230,4612172464368527310884),(1231,31131979875570177766735876),(1232,1148557009710989502),(1233,14646962519995230396420),(1234,9261373529272213880982),(1235,68725181653069),(1236,972886384317628497),(1237,761192459464155270),(1238,9334921799941246754983),(1239,572010485097168925),(1240,572010485097603104),(1241,1148557008100319422),(1242,391851654649405465),(1243,3837386691973973729321),(1244,1139532216055480524),(1245,69822679752751),(1246,391843407506776071),(1247,175375997321260),(1248,4648867771589467684908),(1249,4648867771589669011500),(1250,68725651243067),(1251,30225359324858747822686214),(1252,9408965508355497582782),(1253,69827176046639),(1254,69825296998447),(1255,1139544861982556286),(1256,76473118249173588908998680),(1257,77078356025828530931294272),(1258,2361444477154332344336),(1259,127008492937429),(1260,69825297129531),(1261,119861197504711),(1262,1108007568553975958),(1263,1044962118283944007),(1264,160951247718107404027761311748),(1265,3837386676580274069545),(1266,247725470584791078),(1267,68725651152941),(1268,68725651284027),(1269,468430992672219143),(1270,468430992873758767),(1271,9408974506756511072358),(1272,486445391383175204),(1273,3837386691975785865248),(1274,105007051849766),(1275,1148545463832150192),(1276,184724061036560),(1277,3837386693624248025165),(1278,140203236507838),(1279,130857387729111),(1280,140203236540631),(1281,544992186538844167),(1282,14610114074992051601452),(1283,572024229395554336),(1284,1819489987478298665),(1285,57177356419077),(1286,1148555359436914878),(1287,127008023158934),(1288,12953534641),(1289,105559626096665),(1290,69825095983126),(1291,139103053717532),(1292,1022374296796299300),(1293,1139531666702401749),(1294,1035953266741813289),(1295,4021840617514677665836),(1296,69823350890518),(1297,125352446599209),(1298,32946549363266367393218604),(1299,1148553160413692070),(1300,1044962122311065775),(1301,125907236135081),(1302,972895731106373767),(1303,50583642480708),(1304,1148553159809441964),(1305,468430992873914404),(1306,1819515279198765102),(1307,463926292258414633),(1308,140203236368577),(1309,3099179118368118587396),(1310,8744801651408015532198),(1311,8560329700476840444040),(1312,1786065),(1313,1139536612759666865),(1314,4686035998007800373303),(1315,76473118316730334515224745),(1316,1824027674583752780),(1317,14942434723934132338750),(1318,1783495277937418316),(1319,27203708975711765798461486),(1320,70126220825214540153864254),(1321,9408979012007621206222),(1322,563003284902903825),(1323,563003286043754525),(1324,70126220933327874010955926),(1325,8560262142083711697029),(1326,1044953874766020741),(1327,70126110225840185393381574),(1328,999917878961954951),(1329,8523395679932774531204),(1330,69827377872990),(1331,9408974512256620175567),(1332,1148555360443285679),(1333,140204712829133),(1334,32988704645161),(1335,4021840609817492029444),(1336,490947340065611837),(1337,463906499438460975),(1338,463901001544548359),(1339,2089231806845254059076751080964100),(1340,468430992672694351),(1341,292766964148076561),(1342,5152358504695403008716067936895001),(1343,1148538315999994054),(1344,42374132388109497791028127430919815206),(1345,140204444541154),(1346,68727664902209),(1347,123709890928846),(1348,4021840609816753848364),(1349,2040021),(1350,571992890830938144),(1351,1035945575395221638),(1352,1035950524204638342),(1353,1121515068766961860),(1354,77078356124907729108574262),(1355,140204712960220),(1356,139105000005852),(1357,972895729294246041),(1358,123709689569486),(1359,1044961021591658672),(1360,74357129233564152391721113),(1361,77078245480481431196590214),(1362,1144037465621381325),(1363,118757994471559),(1364,968391028141875336),(1365,9076770979996407218326),(1366,74357424264358147099312296),(1367,1148557007764758721),(1368,1842020078028251140),(1369,2515276312909971341079932716826660),(1370,125908847091925),(1371,106115624304815),(1372,1031448024491663570),(1373,69520245214845237038596230),(1374,1062972121566273712),(1375,129757943177392),(1376,563003285842878496),(1377,563000535318634528),(1378,1013430876934693071),(1379,140202632208556),(1380,140202833797280),(1381,75566940623003906559590578),(1382,8302034753247350628505),(1383,123709958095063),(1384,120960776315013),(1385,3837386691973973352455),(1386,125909182128261),(1387,4464575966839121977352),(1388,1148545463832297679),(1389,123709689569484),(1390,76775497444674020832575662),(1391,140202833731774),(1392,8043649699386536173714),(1393,8523368657784919343254),(1394,8560320690527531237508),(1395,69822218338743175975985174),(1396,125908578640082),(1397,8560329705424709935237),(1398,76473118393303624419164336),(1399,1062977070777933988),(1400,1139534415280120018),(1401,9076770979996205965462),(1402,1783494178157273166),(1403,1139538262027108452),(1404,436884902143926289),(1405,1076417492459208774),(1406,67076786634807),(1407,9076798002144061571207),(1408,9076770979996205637767),(1409,139102651064525),(1410,125908578640019),(1411,1062977069368484009),(1412,125908847100117),(1413,70126183859670450447646854),(1414,1071986467646464175),(1415,972865490711134217),(1416,571992890830938160),(1417,14905541203348301398060),(1418,631425893080096212230259531840),(1419,1071984270166909094),(1420,127008022667411),(1421,140203303493808),(1422,139101174464612),(1423,544994935452770340),(1424,1062977070777794597),(1426,65289927291495658212761735),(1427,125908847075481),(1428,100065759371318),(1429,9076798003793396162710),(1430,139103590613205),(1431,1139544860908855470),(1432,972865490711134343),(1433,68726725247041),(1434,906210194384796718875747663942),(1435,1148524020133838998),(1436,8560262142083107987609),(1437,36573732722542418837446685),(1438,1148557009039925461),(1439,1035927981732978822),(1440,1108010315185176726),(1441,68723839320096),(1442,423386197419933718),(1443,4648867771589668995111),(1444,25389656046391433957097478),(1445,1040435979809603750),(1446,47834460635158),(1447,9408911461862038323398),(1448,311980235037594166445973274646),(1449,140203236311206),(1450,38386715538020300621275180),(1451,727940178971584252433408524294),(1452,1139540463332106397),(1453,79171347292193),(1454,83569393803297),(1455,27448221702),(1456,563003285440069692),(1457,15101280465),(1458,423386197889835033),(1459,9335178535359059845294),(1460,69827377766429),(1461,68727664771117),(1462,117108727029896),(1463,117109331067033),(1464,139103724306519),(1465,68725651161133),(1466,391858251249369095),(1467,51682885427219),(1468,4685909891719199383574),(1469,139103322153170),(1470,140203236565207),(1471,15369691349),(1472,100061396803607),(1473,140204712976574),(1474,27204004159657838140555282),(1475,9261373532570748764310),(1476,631423777755100336306609701014),(1477,572025879535558743),(1478,8254881828),(1479,122606351818844),(1480,423386198426525721),(1481,125908847075538),(1482,123709353894045),(1483,8560081978854747472005),(1484,2555799030972009993921715719315478),(1485,106115624206397),(1486,70126110077201604266000553),(1487,896286151345365074),(1488,9334984852535388856489),(1489,1013430876934627488),(1490,9408965508355497320620),(1491,105181121517887267174752284),(1492,123709823819936),(1493,4685909891720273322016),(1494,114905475432480),(1495,232759024621524324023441342468),(1496,9372008966515296960686),(1497,1139538264174731440),(1498,14631444684),(1499,1013431976445812881),(1500,125908376821907),(1501,123709823836367),(1502,1837521980522930254),(1503,544992186539212841),(1504,2048684319705342670231765751488518),(1505,4612109407376003186714),(1506,56631627276329),(1507,574473998380409084107232305202),(1508,3837386660635610390535),(1509,69822679736361),(1510,56628540153878),(1511,129757943013552),(1512,2990417),(1513,139103053717710),(1514,468430989786751023),(1515,139103322218702),(1516,123709958095061),(1517,1148541614467260561),(1518,2048728887662524720214251361591302),(1519,423386199231766547),(1520,8560113501852780404871),(1521,130856984641705),(1522,9003002017000365547717),(1523,572004985794387993),(1524,55529699688493),(1525,423386197419933721),(1526,1013428676367425672),(1527,1013427027099984008),(1528,139644487065687),(1529,139652338819167),(1530,1144031959606591520),(1531,963886331485495391),(1532,85771571437601),(1533,1013431975707672733),(1534,292766964148019217),(1535,69826371084375),(1536,3763487110841554223108),(1537,124809335447748),(1538,53332622811168),(1539,30829305680793252013326340),(1540,8486529194685113376822),(1541,307037240588872628475169177628),(1542,1144037465621504206),(1543,1026938374059638821),(1544,1071984268623061157),(1545,222105711386670),(1546,1475820599486753849348),(1547,17531416839961858464342022),(1548,572013781887410217),(1549,572017632325853246),(1550,123155503644757),(1551,563003286044024861),(1552,4058752127205888016406),(1553,69825901027375),(1554,999917878961954963),(1555,1139538264443191472),(1556,423386197420032007),(1557,1139544860908699805),(1559,14228357145),(1560,8302025743298779947161),(1561,29017651170518961356374044),(1562,1044949475913162761),(1563,8560226112736332939399),(1564,1783478785128718412),(1565,572010484829167670),(1566,120960574496901),(1567,47832917008409),(1568,68725651243044),(1569,3763541157889266212870),(1570,56629010030633),(1571,125909182677205),(1572,1148555359906750654),(1573,1040432130579177619),(1574,391843405828792327),(1575,73753182904656193364787368),(1576,549493036447842323),(1577,8117526759768415461522),(1578,121502545084448),(1579,1139534415078359193),(1580,4612176966318283071548),(1581,572008833883758630),(1582,1139534413736370329),(1583,38387232159450402621153321),(1584,55529364185129),(1585,436884902143983641),(1586,1139516820409344160),(1587,68726725238869),(1588,968378385771577497),(1589,869291496783978649),(1590,69827377856572),(1591,2576175538225075449395465706487852),(1592,572010485164728400),(1593,50583374045252),(1594,55529364144169),(1595,31131979925114721940111385),(1596,8389091364),(1597,572024229798355023),(1598,1842033274382549031),(1599,143617668984422448746939432964),(1600,8389492795),(1601,563003284097843225),(1602,30829748429675369062522886),(1603,105007723020320),(1604,1819524072808636460),(1605,59927410655277),(1606,563017029469773901),(1607,1139540463197888669),(1608,123708347064473),(1609,292756517915172881),(1610,554003234286264358),(1611,544994935452770345),(1612,15052980065543490486348),(1613,14647106637931078631428),(1614,255033179546521786635035754500),(1615,2398355985748178837541),(1616,468430992672546863),(1617,6715317457702084681753),(1618,100616052645952),(1619,218258762514438),(1620,98531291680769657035685929),(1621,378344154771906566),(1622,123616465476733266517180420),(1623,10470228053),(1624,441403896880578610),(1625,38385793133245025526792196),(1626,572025878461669447),(1627,572025877991931983),(1628,1277977),(1629,125354526933077),(1630,106114214838425),(1631,68725584339004),(1632,9335119960524209971369),(1633,66498151963673406984716312),(1634,54432134520902),(1635,1148545462959702192),(1636,869299193499558033),(1637,14462814842529937571886),(1638,292768063793995808),(1639,139648446742613),(1640,1139541010067259446),(1641,85768417058849),(1642,4501469469831491633191),(1643,15053115173532311601228),(1646,4095636594411230838790),(1648,1148541615004565708),(1650,1148524020133937302),(1651,74357498236005667501957255),(1653,9076667379610442629270),(1654,57177826205701),(1656,2619680866042317520900),(1659,1837538475210555468),(1661,140203236565190),(1662,1031448023015129241),(1668,3763586205431351590988),(1669,69825297096763),(1671,139103590449316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506315,get4 s2506315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c40e586e90f49 0x155463a82730d66 0x145c06b86070456 0x424499876a82e3) (w 0x5c43b6848b0a4e 0x1dcc3ba81d70ed2 0x1d4c23c87f082e3 0x1da428b8b3b0efa)) (q (w 0xe0466e41cb82e2 0x91c45784f703d6 0x2f43f1863b1206 0x75e2458b790562) (w 0x11e44128c5301d1 0x1dac3a9841d00d2 0x149c0848b5b16ba 0x149e24587691676))) (q (q (w 0xb8c26e823d163d 0x72c0eb85268aab 0x5c63b9877502e2 0x33320e5c5230675) (w 0x2abc3b6433b8566 0x138c337c2e70a4f 0x1df42a485c7103a 0x16cc18483e88d67)) (q (w 0xa545e943e99532 0x156c521858a852b 0xa544b485ed0c6a 0x12b41ce876d0a92) (w 0x1acc24583e9087e 0x2eb42c5429582e2 0xd5c2b6877c8d67 0x12dc100839d0b16)))) (q (q (q (w 0x285c089827305c6 0x10fc23a84630a92 0x15242e389cf07d2 0x122c66984b088eb) (w 0xfa423c843f08ea 0x5c63b98171052a 0xa5639c81110e51 0x2d2a1f4cb771475)) (q (w 0x584610417d82fa 0x1ba620e8ae888eb 0xacc60980a10cb5 0xf141fb80b310ca) (w 0x116e36a845a8e53 0x1b5663a8cab0e01 0x212a3f8cbab0969 0x16bc51a4927883a))) (q (q (w 0x273e24587f092cb 0x1f8c2b1c5630c69 0xbc6214a178b26 0xf8a51ac3f507ee) (w 0x1d9c184841d08f2 0x121422284b09487 0xc541f9880c888b 0x5c6254817087e7)) (q (w 0x10fc2c6856b165d 0x203625a84b1073a 0x1df4557c2d71629 0x32f40fd858c962b) (w 0x2c8e1118b2f0a76 0x4fc08481030481 0x14ec65e81ad18ca 0x22343a9822b00da))))) (q (q (q (q (w 0x1df2081c1710446 0x2032490c1091242 0x171c4908b150a4a 0x2c8a490c1710446) (w 0x12d4258839d087e 0x22c00a8cf0962b 0x1f8c440824107ea 0xbd413982a91206)) (q (w 0x248458a810905ee 0x88c08180dd0b8e 0x203c4e9410382e2 0x2782490c0d70f52) (w 0xb7c00a81e30382 0x2786115824105c6 0x16cc2fd89270ecd 0x278413982810c4a))) (q (q (w 0x171c1158c291242 0x40c258843f16ee 0x18941398b48924f 0x1db4089875308f2) (w 0x37406b85fb0b8e 0x30a4081892716ee 0x1db2493c77d0456 0x249e081892703ae)) (q (w 0x1df43b585d71219 0xa0416f82a913c3 0x30aa58ac4a907da 0x27843a982d108f2) (w 0x1df44f0c5c70ed6 0xb9a59dc1131647 0x1ea4407878d043e 0x2c5410fc17101ae)))) (q (q (q (w 0xfb45918103124e 0x2cec08189270952 0x249c10f84a907da 0x4245b7421f8206) (w 0xb7c0f1820a85cf 0x82e4d782811312 0x1b8c6098a7b13f1 0x19dc33c865d0d36)) (q (w 0x197404580be8cbb 0xfdc1fa82b3005e 0x82c22d83c510ca 0x1fc406e876d13b2) (w 0x181c60284b1096a 0x87c493810301ae 0x3b205fc17105ce 0xc2459c41039112))) (q (q (w 0x14c42a48b07101e 0x1b429a83468417 0xd5a10fc309083a 0x87c1d983e10756) (w 0xece3958309083a 0xe741c88c550241 0x14c41118b070b0e 0x2ec64d41218a92)) (q (w 0x10fc13984a28177 0x15242fd8a9712d2 0x128e155869a8723 0x17ec241896b0cdd) (w 0x19be29883908cbb 0x2fa33bc479152d 0x16dc45846798cba 0x9cc6438bf68dc7)))))) (q (q (q (q (q (w 0x171c1f687ff1092 0x19e425b843f1093 0x2622493c0bf083a 0xbe43a984d71232) (w 0x1ddc1a38479098e 0x181c4b5853b1092 0x17ec24284890906 0x5c405f806d083a)) (q (w 0x19e43ba8927073a 0x135e33c81710cde 0x11e441280751855 0x8941dc8071010a) (w 0x2d6c3a9841d00da 0x5c408981090b8e 0x2fcc33c84d700e3 0xb7a03ac0bf07da))) (q (q (w 0x149c4e940858502 0x28404a865e817f 0x7044a488dc89af 0x1d2c04c82af0556) (w 0xa0404e82df0482 0x8ac0898989014e 0x197e03a873a8a4f 0x12c41fb83c5174d)) (q (w 0xfbc66a466f896a 0x12142fc8565125a 0x1c54377866f0912 0x301c328864d0cb6) (w 0x25415782ab189a 0x30fc071824b0142 0x35c303865f0172 0x8ac3168171030a)))) (q (q (q (w 0x1d405f8b710a4e 0x2fe03a80bf16ba 0xe0427b80a11801 0x20543be45278062) (w 0x2e41fd8b770a4e 0x285c476816a8a4f 0x1df440a838109ee 0xc41fb8171030a)) (q (w 0x2d140f380b907f6 0x197c05c80bf16ca 0x2e7205fc0bf17e2 0x88c29d8b2f10fe) (w 0xd02090c5c70242 0x13e20b5c5350612 0x30521c0c59707de 0xfdc07183c70142))) (q (q (w 0x151a1f7c3fb0632 0x27459782230ae2 0x151e258843f0f1a 0xfdc1e280a10125) (w 0x1db2049cc050962 0x12c421f839d0242 0x2fc32f8547096a 0x1daa090c5c702e2)) (q (w 0xaa44864547817e 0x1ffc13989530ae3 0xb5c25485c707da 0x24a2fcc5d70cbe) (w 0x38c1fd839f0052 0x302a049c4b507de 0x165c1e2809d13e6 0x10fc2fc854687df))))) (q (q (q (q (w 0x16222fcc1210962 0x1674100855519a2 0xacc2ad84f305c6 0x21945ff872907ea) (w 0x27460583c50856 0x1e6c4e789d90a76 0x24c05b839d180a 0x61406b84b50962)) (q (w 0x15542ce44f38c0e 0x219439484c70566 0x30143be877513b2 0x2d02215c4b10856) (w 0x1394270819f0b56 0x10ac2a4830902d6 0x2bc1ce85c70a76 0xfc418a80b709e6))) (q (q (w 0x2fc049809d1816 0x12d46028171030a 0x35c18b865f0962 0x181c1f783f50c0e) (w 0x12c425a8c0501ae 0x24e09085f90cbe 0x302c43288a917fd 0x273c2d7809d0e36)) (q (w 0x301404985f90fae 0x181c09084b50962 0x1d45b8865f01ae 0x24e04e845a80eb) (w 0x1d41f6865d17e5 0xfb404e89e08243 0x1d424580bf0952 0x2fcc32f812105ae)))) (q (q (q (w 0x21d203ac07507da 0x1a2c3b640bf8a6a 0x151c32f80750232 0xd0c0fd866280eb) (w 0x21b4184806d1116 0x13b42878c091042 0x178c44541218446 0x2bdc2a4897d00da)) (q (w 0x144428781710eea 0xec44dc419f80ea 0xc2458385ff1986 0x67c0fb89d10a92) (w 0x143c28884ed0c0e 0xd5a0cfc17100ea 0xc241d483b107c2 0x1d0440787a30416))) (q (q (w 0x14440b880d7033e 0x7d4557419f80ea 0x2dc43a5420b8b8e 0x2fcc406877687df) (w 0x143c2e383ed0446 0x67c105817100ea 0x13ce31689208857 0x1c6c1a28a17173d)) (q (w 0xe74407829700da 0x30a425a84b1180a 0x13cc3d4848b0fe2 0xfbc215878d0456) (w 0x143c0b880d7033e 0x149c5a2419f80ea 0x16342ad8bfe852f 0x301404e839d08b6))))))) (q (q (q (q (q (q (w 0x122c3f884b50962 0x181c111877d0857 0x1d4287817101ae 0x67e3b6820b033e) (w 0xe4422dc5110ee9 0xe460cf80750a1e 0xb841008bad0b19 0x2e0c4b582a90906)) (q (w 0x1d428787770ace 0x13ce1c885fb033e 0x13b429681d71811 0x149c20e8b2c8a4f) (w 0x1d4229ac075033e 0x14d42a3c73f03ae 0x1f5a29ac4f3033e 0x1df22d7c79703ae))) (q (q (w 0x1d4287822b178e 0xc844c783568bc7 0x10fc1a383450606 0x1b425a84b1073a) (w 0x178c3cd848b083a 0x143c0b885c70b5e 0x14d41f784f300ea 0x300c27043ef833e)) (q (w 0x171c04e8a7d0612 0x152403a850f0952 0x1d41f7819f0a4e 0x23ac07143918722) (w 0x28404a82af0496 0x1e5c05c822b07d6 0x67c1f786990722 0x32f20cfc171030a)))) (q (q (q (w 0x1e8a1c8c22318ca 0xa5a1f7c7a50a22 0x14b40fb848b0172 0x5c41f78aaf0722) (w 0xf845da429780ea 0xc2420e821f1032 0x22841dc8bf889e7 0x16dc2798741160e)) (q (w 0x143c2e3830909c2 0x42414b854900ea 0xee439544f382e2 0x45c3b68b071142) (w 0xa5c2a484f3021a 0x42403a850f02e2 0x22846514297833e 0x302409085490e7e))) (q (q (w 0x35c14b878d0f2e 0x4860cf807502e2 0x5c45b883910ed9 0x486090819f0212) (w 0x19c1a2803b151d 0x1ccc20e806d0772 0x290a01dc50f03ee 0xecc23c8a9703ae)) (q (w 0x19dc2a3406782e2 0xec08980670e72 0x67c08481190236 0x4841f6817100ea) (w 0x464173873e8077 0x67c09081710076 0x4840388b708077 0x206201dc03b033e))))) (q (q (q (q (w 0xd0c1c683570dc6 0x1074036821f07c2 0x161a033c3090b8e 0x25f46608ba10af2) (w 0x222c111820b02de 0x1d428783ef00da 0x5c4033803b02e2 0x10aa038c0750a1e)) (q (w 0x82c499852d0212 0x181c1f781f70446 0x1d4287817101ae 0x1122038c0710076) (w 0x48649b8253135a 0x67e1e2865717fd 0x1fc42588c050125 0x4843b640938916))) (q (q (w 0x28ac27085ab0b72 0x171c03885490612 0xec03a850f02e2 0x30f41f0882280e3) (w 0x14ac324800b0c12 0x312c20e806d1016 0xec0388b7102ea 0x71c5b8412182e2)) (q (w 0x1c409081c78622 0xec03a850f02e2 0xfb42b882de80e3 0x2f4a090c5d705ae) (w 0x9cc54a86250ada 0x90c2e385fb0242 0x30f4081412185ae 0x122c25881d7887e)))) (q (q (q (w 0x1c425481210a5a 0x1d4173806d083a 0xd5a090c1710076 0xfb44f0420b879a) (w 0xb5c01d82430952 0x7dc04e862d00e2 0x259210fc0750242 0x21945ff819f0566)) (q (w 0x230c25a8c050126 0x87c296848b139e 0x7dc08c80d70c0e 0x24e03880750242) (w 0x2a5c40e81d117a5 0x20da090c5490b8e 0x1af42c481c10ab6 0xe7410089cd1912))) (q (q (w 0xb8c16f834f0dae 0x11144e784b5180a 0x67e24581130502 0x67e0cf809d0ea1) (w 0x300c23c8a7d0e71 0x1384090819f0952 0x143c2e3830900ce 0x1524038803b00ea)) (q (w 0x4f2033c1710126 0x2c61e8b6f08f2 0x2dc462586490712 0x5d403882d70952) (w 0x71c0b8803b00ce 0x1d4287817100ce 0xb14416403b8076 0x86c5bd40679256)))))) (q (q (q (q (q (w 0x1c62358bd90906 0x1d63b4899b0ee9 0x1dca038c0b900e1 0x1e1c03a403b8076) (w 0x14bc01b40758076 0xedc03a85490612 0xde1f6803b082e 0x294c0fd857b094d)) (q (w 0x11ac2e383ed165e 0x2f8c1cc80370446 0x11ac01b822317b2 0x194203ac76d0076) (w 0x5a42ce8691045e 0x29d2049cca10c62 0x198434f865b0176 0x211431041218556))) (q (q (w 0x2f645488c90827b 0x5a419182a082d3 0x171c1f68bd91922 0x1cec316846b006e) (w 0x1d416b8037027a 0x1fb44da413d8076 0x2f020b4c0b90562 0x1fec31a83190b2a)) (q (w 0x5c615982ad12ea 0xfec1fa8a0317b9 0x284049419f89ee 0x25d43fd83810632) (w 0x2372049c4c70c66 0x157c5f48a030166 0x18ec4ec89031102 0x2160858084838f)))) (q (q (q (w 0xea085c0a1038d 0x2114135813d00e2 0xdc03a803b05ae 0xf1c5f48cb280e3) (w 0x15520e3c3f70fde 0x37c26d8b1f06c6 0x16746448c130296 0x71c05983f10cb6)) (q (w 0x18bc0cf84fd0632 0xab4263816902e2 0x5a404980a10566 0x1d4c096872c8127) (w 0x9d411f898c8167 0x131c17082df13da 0x5a408a80b282d3 0x42c2418491091e))) (q (q (w 0x181c049808508d6 0x1c401b803b030a 0x116c3ba8075027a 0x2dc18c83fa80e3) (w 0x2161e38bde80eb 0xec23583691531 0xde3bb8071006e 0x1c7a038c2c504e1)) (q (w 0xdc01d8b710e12 0xee0458a3a806f 0x242a049c0370ef1 0x2a2c04940b3887e) (w 0x17dc15a86388127 0x4f606688108217 0x5a624d840f07f9 0x180c51488cb0a05))))) (q (q (q (q (w 0x25e462485b10c02 0x29020b8c2cb0ace 0x18c076419f94fe 0x7462258614838f) (w 0x7de1e5840907f9 0x25f417589730b15 0x86e2a7862710f2 0xff210fc56912fd)) (q (w 0x2974005426b8b4a 0xec42bc8c10852f 0x31fa150c1b706a2 0xdec66242e782b6) (w 0xb9c4d1431194f2 0xc6611580950142 0x1414281804102fd 0xe0622f880686d3))) (q (q (w 0x1dbc01b84090ee1 0xdc3b7438d8702 0xece0878c928723 0x4563b681150e59) (w 0xf8624a840f0701 0x70e3df81c30cf5 0xfbe3ae809d0e89 0xe421f8c3e1026a)) (q (w 0x105c50d440981ae 0xfc406b84090f66 0x13aa1f8c58108be 0xfc4499442b892e) (w 0xbc40e9893687e3 0x1d120e9c29d111a 0x4bc0e980d7014a 0x74e1f083f1191e)))) (q (q (q (w 0x74c1c6843b020d 0xa7409786250386 0x117c1f083f10a72 0x24c3b741078bfa) (w 0x74e18f83fc8127 0x11ac07380d907dd 0x24e04988130ede 0x1dc2073c09f0eb9)) (q (w 0xf86049838d81ae 0x74e24c840f03a5 0xc7c5308c25052d 0xe9e24c840f074e) (w 0xd5c1f8c40f12b9 0xebc10d44f392b2 0x103c2ee846f12b2 0x11cc657421b87c2))) (q (q (w 0x103c10d8357158a 0x3174083809307c2 0x41e2ea88a28127 0x104409a895d17ad) (w 0x2e8c54e8c308437 0x4d410d84bd092a 0x167c3fc421b8822 0xf861da8c30875f)) (q (w 0x9aa239c4950701 0x17540b4426b8b3e 0xd14297831282d3 0x149e2d489a4897b) (w 0xa3e143828f1385 0xffc20184390949 0x15cc1958b4e8807 0x29944ef83f48873)))))))) (q (q (q (q (q (q (q (w 0x3e00780e28a57 0x14d656189e90d3d 0x14e62ea849b1341 0x10667d804108b1) (w 0x295a2a3c28b14d9 0xfa45d741118222 0x1556221834e87d3 0x38c013802909f9)) (q (w 0x33c04840299406 0x1e3a2b4c3d3046e 0x1e7a2b8c79101ae 0x8d4508457b8006) (w 0x16be55682f50b03 0x5d40d48be11355 0xdc3d645e39896 0xa0c12045f981ae))) (q (q (w 0x105458082968bff 0xa5e19285d91632 0xf0c36581ed0d35 0x7140ca41ed8636) (w 0x1a6a0a1c14313e2 0x27ac38a824b0462 0x7b600181ed0aca 0xf0e24d87eb02d1)) (q (w 0x130223dc54908f5 0xd9c61945658822 0x18be24d81068c43 0x302318c5fb12d1) (w 0x1926115809b0156 0x329a326c37f1075 0x11a44ab465d8136 0x159624d85648cbf)))) (q (q (q (w 0x13c2331c46d07c5 0x115c32d83c5091e 0x284052809d012a 0x106433144f18de6) (w 0x19be24c8afe8cc7 0x2d3a33bc49515fd 0x16c4300860306ca 0xd964b585670a4a)) (q (w 0x31d2328c0950ca1 0x46c4914679922a 0x19ee195821e8237 0x2b9229bc5c30a6d) (w 0xd1a345cae90612 0x22ec67546e39482 0x1764195893c8ddf 0x1c6e20283568de7))) (q (q (w 0x1c7e0e681c505c5 0x12c2394c4cb1085 0x9ec17347339932 0x151c04a80a10fdb) (w 0x1fbe115824b1056 0x8423f8c22b0bfd 0x196c35480b7095e 0xb7c0f186a30d36)) (q (w 0xdec1d2421185c6 0x922354c4b70962 0x43c17147f996a2 0x1254595410f850e) (w 0x202e1438a8c900f 0x203622589a7096d 0x11fa408c553179d 0x172409c35106aa))))) (q (q (q (q (w 0x17603183ab072e 0xe5e2c282190af1 0xbba179c29305e5 0x265c63543ab8b02) (w 0xe5c2c74581824e 0x107e20f8950872f 0x2066532896707e9 0x24240ec3b1153d)) (q (w 0x176433d40918472 0x19ee2a5818c8473 0x2a8205fc153017d 0x208e20a88218bba) (w 0x29d2416c5d71461 0xd44552483793d6 0x2126113812a908b 0x41e2b684a1020d))) (q (q (w 0x18e211cc51b0471 0x46417145638ac6 0x21fe2ea8a3090db 0x95a440c32f15c5) (w 0x222e2ee8237019e 0x5ae02d832302d5 0x18da191c5d90801 0xa1415c48a19942)) (q (w 0x29940f78d0b1076 0x1b5c35d85ef0c72 0x2d9c0fe88a29153 0x171c0fec5fb0c8a) (w 0x20f641e8ba49177 0x1942465c2b115f1 0xde418846518142 0x168c2cf8a268623)))) (q (q (q (w 0x176c1948ce691bb 0xf561ea88928653 0xcbe2ed832f19cd 0x1d12449c0d112e1) (w 0x1e0a475c74301ae 0x9823c0c78101ae 0x35c3df42618e26 0x741ba47bf8f66)) (q (w 0xdd61e683e6803b 0x1b743448455023d 0x47e41d834f0e3e 0xf061e084471785) (w 0x13bc3a581750a55 0xefc28783f514ca 0x71416e44ef8006 0x26041c286388a57))) (q (q (w 0x14ac2a2870d0d3a 0x114c22382830bde 0x200a295c28318da 0x18dc0f28385084e) (w 0x2a141b382dd0c72 0x1b7614188970bde 0x43a428c23510a1 0x10740e3410f841a)) (q (w 0x18640f18a2491db 0x2b0c4f482e305be 0x242e2e48aca9207 0x1abe12486af0495) (w 0x17b42c88afb0c95 0x9640f78a64921b 0x70e2df81c2922b 0x22c21c0c4970701)))))) (q (q (q (q (q (w 0x4d42b248b18b8a 0x10ae300842a8acb 0x19da10fc51b043d 0x14bc40e467787a2) (w 0x138e2e284e2903b 0x193a0b8c5d702e1 0x1ff43e4464f8b52 0x50e28981428f93)) (q (w 0xa2289c41501d5 0x116c3bb40298a22 0x1ff61db89f688b7 0x2ccc620853f1641) (w 0x246614182f907b6 0xfd42488af50ef5 0x201418a82f907ba 0x24861df80d71922))) (q (q (w 0x1d3c39f85ef15f9 0x248e1df80d71242 0x1094350c4910d41 0x17bc1ab84ef191a) (w 0x178c28f874f0642 0x1bac37e80d71246 0x133c0c285190e0e 0x2024001850f09da)) (q (w 0xd9456c8ce08a3f 0x125c1b249278ea2 0xd9437b879a86cb 0x32442f1832106ae) (w 0x132c404851f124e 0x133c0c285190e16 0xd96001850f09da 0x1f6c3cd87f10f51)))) (q (q (q (w 0x35c48f8c4b1242 0x13bc64686a08a3f 0x1d3c3a885ef1246 0x1c2400545e381ae) (w 0x2c19489228d43 0xc28786a10ea2 0x248c24784ee8d43 0x147c3a787510bc6)) (q (w 0x1162277c0d70d42 0x54c27789f7033a 0xedc2878365027e 0x1c1c37586fd0996) (w 0x133c00181850a32 0x16720cec0a509da 0x2d3415480af1212 0xd961df85ef1302))) (q (q (w 0x3422277c0d70ef5 0x2ffc2f78365191a 0x1dec1df83f50922 0xc5427684cf01ae) (w 0x132c282855b0e52 0xd962ed80030a1e 0x762a5801d1011 0x12fa28fc1350991)) (q (w 0x237a2f1c4a910be 0x1a861db84b90842 0x1bae254866d11bd 0xacc0c98047023d) (w 0x1d042958c6d1412 0x8b45af823b047a 0xd3c2f784a9014a 0x1b7c28c859d0dae))))) (q (q (q (q (w 0x108434e86d90e0a 0x11542f186eb0976 0x123c2488073087e 0x17bc64688190906) (w 0x176c1b2815909de 0xedc001850f077e 0x47e26584ed099e 0x12ec210822b1651)) (q (w 0x120c36f86eb0b3a 0x133c1db8a3515ea 0x47c2f78c8d09da 0xf7422a8447087e) (w 0x14fc0c6411f877e 0x206451a859f18ce 0x132c27680030a1e 0x1a8211ec3bf196e))) (q (q (w 0x120c2478073087e 0x133c08f82f9047a 0xefc65b85ef191a 0x19ea08fc0d70ef6) (w 0x19b425d423d860a 0x28ba1b2c4a90842 0x111c65f8c6714e2 0x2b643be434b8696)) (q (w 0x132c001850f06ae 0x7cc1b444bb823e 0x333a295c5890a0a 0x74238852b0ace) (w 0xc142a5823d0b3e 0xedc001850f0976 0x12ee08f819d0996 0x11c466785670b09)))) (q (q (q (w 0xd5c182854b003a 0x143c25d85db11f6 0x67426583b70006 0x1804294401d823e) (w 0x3e611b80f8833b 0x7425dc19d0ef9 0x11543bd401d823e 0xfc07483dd0cda)) (q (w 0x3244402833105f2 0xfb4254842100da 0x1dda01fc3bf01ae 0x14a63b4811f8a2a) (w 0x1cec1aa8003007e 0x43c3b1403f803a 0x2edc26487350252 0x43e28a874b0842))) (q (q (w 0xd9621f845506c9 0x299201fc0a5007d 0x331c3a844c98cae 0xc5417c8cfc8a57) (w 0x120c21f83f507ba 0xefc09a851f106a 0xd5c21f89948bc7 0x1e2c17c830507ba)) (q (w 0x132418a8c9119fa 0xfc00e83bf07ea 0xc46f842109de 0x13bc1db83648caf) (w 0x1da21b2c48311be 0xd941ee82f9100a 0x145446f83bf0cae 0x120c08743658006))))))) (q (q (q (q (q (q (w 0x1e2446f80dd0006 0x13bc00e8365118a 0x114c1bb8a34821f 0xbe418283dd06ae) (w 0x43c1fa831519fa 0xfc26783bf0696 0xfe1b288df09de 0xd9401f85e30f49)) (q (w 0x28ba00ec01d11be 0x111c633834b09a6 0x150c644403f8006 0x206c39d410f950a) (w 0xd2c00e894c8697 0x14121a5c0a5003b 0x174c2d888cf03e6 0xeb61d6839a86cb))) (q (q (w 0x158a218c0f30861 0x111e67b871d19ae 0xa2c63681c91055 0x17c421386148393) (w 0x114e06b87ae884f 0xfda267c9e50329 0xe1e05c8905070e 0x178e06b80370f61)) (q (w 0x225a32bc37f1969 0xdec532469d8202 0x18c074437d86fa 0x1b7e2368ad08d43) (w 0x1bae28a81610fcd 0x1bf61e6845d1571 0x2e5a382c4f71029 0x54c0d6470780ca)))) (q (q (q (w 0x1e260dd88e08e53 0x2642090ca730241 0x148c198478b818a 0x1e2e3c587988fb7) (w 0xcfa2fac5f51055 0x105459847e79482 0xf4c3f948058196 0x18423f9c411018e)) (q (w 0x4245fa4819889e 0x5d4033481b9266 0x7741b9855880cf 0xdce245891483bb) (w 0x2ab238ecc7d0e39 0x168432048c592e6 0x24260328a5a91c3 0x16dc572801910e9))) (q (q (w 0x24862258c72923f 0x5c2130c6a504c1 0x240c25b49238a36 0x22ec0838bd29207) (w 0x7840f284fe9177 0x12b41af861089ff 0x16ec4114927889e 0x1ca603287289257)) (q (w 0x180c30a88311735 0x180e16584eb0bda 0x1622418c2af0cb1 0x175445d492d8a96) (w 0x24f64ca8ce09177 0x12720adc15b099d 0xe041ab449d92b2 0x105c2618ba306de))))) (q (q (q (q (w 0xda21b7c46b167a 0x174c2b384cb0a36 0x133e5c187bc86d3 0x29da4a4c0370ef5) (w 0x19bc1ab494d8162 0x11343da466f8cee 0x28c1578a0492a3 0x1a3c3468675015a)) (q (w 0xfa2051c015029a 0xdc22943e99852 0x19d664f882a88a7 0x28d2347c0cb1101) (w 0x1dba440c48b196e 0x255e5458953814a 0x2a224acc38d0ef5 0x1eda4b2c54718ea))) (q (q (w 0x18041ab4967814a 0x4741d0854492d3 0x1a9432c87130d06 0x25c64a388e68743) (w 0xd761ae89570e75 0x2d429e80e1032d 0x22cc5e682b50162 0x249c5aa40b182c2)) (q (w 0x3862f781c904b2 0x157c0b289bb03e1 0x20fa0f4c2b703d2 0x7c6300849f10f6) (w 0xf1449380a11149 0xfdc04283fb0b26 0x9ec4e2487b8172 0x1fbe0a387ee92af)))) (q (q (q (w 0x13544b9c36314dd 0xf745b98c410c32 0x112c0e885930156 0x1bfc1f144d58456) (w 0x3272307c43f0c1e 0x8ac1f5824b03ce 0x7a463d883a8dff 0x20ce234883292eb)) (q (w 0x3142354c80d0d51 0x1c1c2ac497f845e 0x14ec55f87291212 0x15661db80930446) (w 0x1bba383c49b158d 0x24dc2ee82510f12 0xa941348aac8ddf 0xeac32941bb8376))) (q (q (w 0x2afc29181ba84d3 0x2972152c09305d6 0x16321d5c523064a 0xe9e1db83a70af2) (w 0x12645dd81f70901 0x15e443b835106aa 0xc7c24c839a83ef 0xcd419c80208737)) (q (w 0x7641cd8357127e 0x7dc2c5855303ba 0xb2c1648077074e 0x9a409b82e9126e) (w 0x13c2ee800511c6 0x15641db83ab0126 0x7dc2c54021881e 0x24dc16482e503b6)))))) (q (q (q (q (q (w 0x1de2ee83b70126 0x4de10c82eb0b5d 0x162c15281b703ed 0xbd42ee83b70126) (w 0x13c2ee8077026e 0x191c2da88c4826f 0x1774165849b128a 0x4dc0ed81ba83b3)) (q (w 0x13c2ee809304d2 0x15641db83ab03b2 0x14bc0104137881e 0xb2403b8a11074e) (w 0x13c0ec8137058a 0xedc20783ab0ab2 0x1ce405487428043 0x4de1a5876e80ef))) (q (q (w 0x1d120ddc2211021 0xd6a00ec743003a 0x1084031894b0fb6 0x76e1838351000a) (w 0x1eaa0eec1370ee1 0x74027813701ce 0x2b4200ec02103b6 0x7600e841708d2)) (q (w 0xb2c2158adf06ad 0x76e1748aba81cf 0x1df43bd828d112d 0x10fc0fbc0930ea6) (w 0x39c20b86df15a2 0x130421984c2854b 0xba605287aa85cb 0xbae3e1834b0f6d)))) (q (q (q (w 0x8400e82a503b9 0x1d741a5875a803b 0xa962978abe8043 0x2ea421f8b9503ed) (w 0x12a404e885e83ef 0x7de0ee80e703ee 0xbc219ac4a90c19 0x964154861504e6)) (q (w 0x1e2c07542f18bde 0x10fc24182f10e9e 0x1df419a8ba90982 0x105c1db80930486) (w 0x740ee80e703ee 0x7de403835681cf 0x33c4a0880713b5 0x1c6a178c5dd081e))) (q (q (w 0x177420780d10cee 0x344178800a81a3 0x2b72068c01d01ce 0x24dc1648a110aa6) (w 0x1bba073c351058a 0x14ec02981bb1286 0x7642bc40538126 0x20442a985230b16)) (q (w 0x13c37781b70442 0x14c1a883b70126 0x105c419404f9286 0x1ef41a587b080a7) (w 0x13c02981dc83b3 0x239a00ec01d01a2 0x1ad415c404f8cae 0x12342b08a6481a3))))) (q (q (q (q (w 0x21f45c7860285e3 0xe945e88544866b 0x11443ad433986be 0x10fc5c9435b8896) (w 0x204429180e686bf 0x2af2073c2cb0762 0x1dc21cdc4a50752 0x18dc16043a591ca)) (q (w 0x17f4520858b0ab6 0xaa412186230bda 0x24dc2a882c51422 0x105409e86c2874f) (w 0x17e43d687b9183a 0x11f4411881a8757 0xba2215c43f111a 0x1dba2acc8eb11ca))) (q (q (w 0x741d5842b11be 0xb14508893701ce 0xe9c2d285a70b8e 0x39e49b85510c4e) (w 0xcdc4218b590275 0xee4033817500da 0x14ec4cc8a471762 0x24dc508855101ce)) (q (w 0x25f416482c5003a 0x177413440678592 0x1ef2073c067102e 0xdc3b842c58bc6) (w 0x17e43dc42c98ab2 0x39e07382c8866f 0x2b8400480c503b5 0x16a40388b2f086e)))) (q (q (q (w 0xbbc1348a110b3e 0x19c40b80e71266 0x1d7422687aa8013 0x297c18a83fb1036) (w 0x30f43138bf30b06 0x22241a98437066e 0x3f405780cd01ca 0x284422086bf00e2)) (q (w 0x24cc09382ef0442 0x140a072c5230892 0xc9431382670afa 0x5f409d80d5020a) (w 0x1afc11a8071011e 0xbbc11382211422 0x3942ed85231266 0x23ec0dd835680e3))) (q (q (w 0x1c42d885fd0c9e 0x7400485230bb6 0xee403c400980ce 0x7fc2c6825b0072) (w 0x15ac0bd81cb0b72 0x1c629185db1452 0x1cf43a48c970e95 0x19c55b800880f3)) (q (w 0x35604e87608013 0x1d8c1b18bc905fd 0x8bc052809d09b2 0x51c63a87010b32) (w 0x39404e875481cb 0xa74139878701aa 0x141c19283ee81ab 0x148c2b5817b16e2))))))))) (q (q (q (q (q (q (q (q (w 0x25f414e80dd01aa 0x1c610c807081ab 0x1e0c3dd8c0f13e1 0x2c7c0a3878081cb) (w 0xb14072803708a6 0x8dc0e3800a81cb 0x133430d861d0b7a 0x39e20a85dd019a)) (q (w 0xe6c12a843310f1 0x3340bc80e701fb 0x3942ee892b0b76 0x1c410c80791266) (w 0x33407e407992fa 0x3962ee82191256 0x1b5426e81630329 0x31d41b1822d0152))) (q (q (w 0x1ce43a581470e02 0x39e3c3873d0e92 0x1eea07ec6b3066d 0x165463a410588a6) (w 0x58e3e187830c6a 0xdc06b88150f6d 0x94408280af02c6 0x2fcc07e855b03f6)) (q (w 0x24cc0728109066e 0x1c403c853f01ce 0x19c303801d01aa 0x8640ef829d04e6) (w 0x2312038c00912fa 0x313c2c385ab0b72 0x14bc2e2854909c6 0x86414d806700e2)))) (q (q (q (w 0x4ea033c00912fa 0x26640b78cbd0712 0x2414e897d00ce 0xd8c17f4009803a) (w 0x1c62278c6e80cf 0x96403cc69b01a1 0x1792068c48b06e6 0x1dc206ac33b1826)) (q (w 0x179c3ab40e59716 0x51c307899c81cf 0x17a421f867881fb 0x58e20f87728277) (w 0x2943db8b8b0f55 0x1d445c5874482f3 0xa9c2ad8a8302f2 0x170c3bd81630b46))) (q (q (w 0x17ac21185210b7e 0x104c2f541638a42 0x58e49a81630a42 0x5e614181d10edd) (w 0x2b20bdc485120d 0xb4324417d9156 0xac451088bf0377 0x9240dd8246838f)) (q (w 0x56452c41bb8456 0x72e51088bf015e 0x1fb20edc2830ce9 0x7fe04d80ab0516) (w 0x1cc210cc8ad1509 0x11e43ae422f9196 0x99e05c877084b7 0x1e7a153c36d1769))))) (q (q (q (q (w 0xfaa164c79d01ae 0xd4e5aa82ff810e 0xe261458c8b0c25 0x202a18cc3190d3d) (w 0xd1a1cdc2870d3a 0xe9e18486fd16c6 0x25521d5c2ab1061 0x11e456844138616)) (q (w 0x271c2a086d8883f 0x2640538b750caa 0x185430c85930be2 0x108e115828d16e6) (w 0x2492215c4890959 0xa34211861506f2 0x162c2f688d886f3 0x2dcc5a344418c82))) (q (q (w 0x184426980728893 0x3aa039c3bf191a 0x16cc1f3444d881a 0xf1457e43e78b42) (w 0x239c41d80d1098e 0x17bc46b89270a86 0x225c68583731716 0x3445b483a081a3)) (q (w 0x31c425883731a16 0x34644b88d7039a 0x22a20e6c523162d 0xd5a1d0c25916aa) (w 0xc7c592445388e6 0x137629187fc89a7 0x190a271c3770635 0x1dba283c56f161a)))) (q (q (q (w 0x13dc45745218006 0x2e322accc1b0fc6 0x1c7c1718a850382 0x32c507456184fe) (w 0x1ecc0b187b08ad7 0x14f615a853c8af3 0x12b2211c4510845 0x1144211848906f2)) (q (w 0x58c2e7874a86f3 0x14cc3a481890e7a 0x35c3de44238b9a 0x103c51f45338af2) (w 0x125c230812c8af3 0xf2c205862a8afb 0x103c37987768b07 0x1c641f1458d8796))) (q (q (w 0xf2c1f2859f0cde 0x10f22d2c40f00a6 0xd5c24a8b2b011e 0x167c2d081d30b4a) (w 0xf2c207805307ca 0xf9665c873a811f 0x10f63ab809d0e7d 0xf9224ac2230df5)) (q (w 0xd5c20280c708da 0xf96047846908ba 0x1dac3ba850b0ed1 0xf9406980331316) (w 0x103c18f840511fe 0x16341e581d30bba 0xf2c3fa800a8067 0x34a135c31f04d6)))))) (q (q (q (q (q (w 0xcc2ad83ad0072 0xc7c24c840507ca 0xce1e581d30bba 0x1264019832d04d5) (w 0x23c54383e5081e 0x117c23789da8067 0x23e47287aa8073 0x1902069c28d1881)) (q (w 0x74e2ea8601093e 0x126c2b2836d1599 0x152c29784e084d7 0x16b4549432d860a) (w 0xa0412d87c086db 0xd9c2a2425b8506 0xa0c30a8a85075b 0x117e503883a87cb))) (q (q (w 0x19a2234c52f0dc5 0x2ac0dd882b0756 0xa0c48c8b608acb 0x7ac0f788b28b1b) (w 0x169631887ba83df 0x31e464081470759 0x205c13443ad8362 0x28cc04a806684d3)) (q (w 0x131c28880a509b2 0x96e12d879e80cf 0x169e3ab828d0f31 0x2ee43f2841d0e45) (w 0x1ba459383cd054e 0x1cac08b84b6854f 0x2743a345a98e72 0xa5425b45af8ebe)))) (q (q (q (w 0x16bc2d482a7013a 0xcf41ce83b70772 0x10fc29782a70612 0x11fc1e68ae8852b) (w 0xdc4098331047a 0x12a414a85c907da 0xa545bf83ee852b 0x11ac19b4295854e)) (q (w 0xa5415385ae867b 0x16a648f8ae8852b 0x16a22dfcb050015 0x16fc2d4c30900ca) (w 0xa5629782950e4a 0x8f61a8823d0661 0x14da14ac2950ef1 0xa5614a830906da))) (q (q (w 0x16c196872508fd 0x2ba4596868b0b6e 0x172414a800506ea 0xc241f1852f0612) (w 0x2c1d4816a852b 0xc241e7835715ca 0x1194574816b8a5e 0xdb614a8b0908ee)) (q (w 0x11941b685a908d1 0x14bc18482951612 0x2e041338790852b 0x1cec08b872c86db) (w 0x2e4a1bac2a7096e 0xee41ba843f079a 0xea41d88357073a 0xa0c1af8c4086eb))))) (q (q (q (q (w 0xf3e46b877c86bf 0xa5420b83750ee5 0xa5420b877286eb 0x14de02d8c3688ff) (w 0x2e9458545a98016 0x15b429b83410726 0x170e111881c8b7f 0xd5a2e6c4831461)) (q (w 0x173e2d88601065a 0x205432b84f71005 0x113c2218beb11a2 0x122c34b88d7056e) (w 0x82c5c945e38172 0x25d22f2c80306ee 0x17bc11581c91902 0x179e46b8443089e))) (q (q (w 0x123452680a106a5 0x299417885e486a7 0x7242f383530742 0x10fc227844318da) (w 0xa9c3a287c111ae 0x14fc23f82950816 0x1cea178c5490a96 0xbc429f82a70bc6)) (q (w 0x13dc3ea435388fe 0x17845f588d1102a 0x122c1a9874f0172 0x14bc153854905e2) (w 0x1c1419942f188fe 0x122c05c8beb11a2 0x96e583825a8667 0xdc3a780a10665)))) (q (q (q (w 0x29da12dc18504b6 0x28419987bd1846 0x249c1d043538456 0x1d2c24583c518f6) (w 0x167404683530e8a 0x96c2f781c918f2 0x6141158b930482 0xdd414a840b054e)) (q (w 0x13142db818d08fe 0x139409f85c909c2 0x96e297830905e2 0x317c18880d10e9d) (w 0x256c01b848b18e2 0x3463a2873d0e96 0x30a440a8161129d 0x2e45f588d10666))) (q (q (w 0x145405843338916 0x25419987830f7a 0x2e4c21f80d10142 0x11fc14a840b0456) (w 0x172427085b7031a 0x96c297830905e2 0x30d427e40b1854e 0xc243bb8161032e)) (q (w 0x14a43b483750a5e 0xe1c40c87d481a3 0x2414125817b09ea 0x165c2c885990172) (w 0x110c12f8a4e84b7 0x18443098195089e 0x1d3c0b087dd02b6 0x96c39e874b12b6))))))) (q (q (q (q (q (q (w 0x13145ba84e10a7e 0x3442cc85910b2e 0x11fc29783090b92 0x662068c037054e) (w 0x156c1a0804311a6 0x5844db84fb062a 0x96e39e874b12b6 0x1aac48284ab07e5)) (q (w 0x2e45f5824b0b36 0x1da40b087768497 0x96c3bd853f0496 0x4fc43a84e5098a) (w 0x14bc153830901a2 0x34601b847f06ea 0xda422c81f313ed 0xdd429780d10efa))) (q (q (w 0x102c3b882430162 0x4fc3f840d1852a 0xa54205877083e7 0x2e408a80e284b7) (w 0x16ac32142f18e76 0xbc2199c56d0b62 0xb1c153804300d6 0x96c18480d11456)) (q (w 0xbc4551834085e3 0xa5420585370666 0x16c42d580d106ea 0xbc629783090996) (w 0x922133c2670e75 0x1aac30c8753051e 0x594601843f08ca 0x1cec3bd87770496)))) (q (q (q (w 0x14fc178835704ce 0xdd4297880909ca 0x96c26580370162 0xa9c14a840b08fe) (w 0x173443d424b8612 0x1dec3bb81f30eda 0x1122133c4cb0b56 0x8ac09f824103e6)) (q (w 0x92c133873a851f 0xc24515847f054e 0x92e12d803701a2 0x92e12580b10ef9) (w 0x332a0b5c3cd02d5 0x29dc0b3827f0ca2 0x2e4c21f828f0faa 0x79c12e815908b2))) (q (q (w 0x28461f890f0482 0x1df409f8037012a 0x21d40b5822b0162 0xcb406880bf0a5e) (w 0x96c05c85c90496 0x2e4c232852a84cf 0xde43a087390446 0x5ac133874f03e6)) (q (w 0x92c43a832d017e 0x3440c2825b006e 0x14bc15385c90162 0xa8c13840b188fe) (w 0x10cc21b882d107a 0x2fe167860108ca 0x392068c2a70e75 0x235c29f85890ab6))))) (q (q (q (q (w 0x14bc3be877b0446 0x11fc1ba82950816 0x7ce19a876a81cb 0x7cc3cc80bf06ad) (w 0x14bc07285c31636 0x28ac21f80b108fe 0x2c1a072c2230612 0xdd429780e50a92)) (q (w 0xdc23c83ee81cb 0xa5420582a703e7 0x85c43b83408497 0x68e2c785850346) (w 0x96e3cc835f0f19 0x17020d0c1a104a5 0x12c41bd86e1008a 0x25425b80e3001e))) (q (q (w 0x11dc1f7890102f6 0x2bc2b6835706b2 0x2fc0d0891b0b12 0x4fc0d1825b059e) (w 0x63427285ab0b72 0x14bc15385c909c2 0x10fc05883750816 0x3441848a2b07be)) (q (w 0xa54072847f0496 0x17b4308877a801f 0x1c843ac4045887e 0x2742d4835708ca) (w 0x245c2de82290482 0x96c02284df0b92 0x54c05883df027e 0x394007853f0a96)))) (q (q (q (w 0xa541ba80d10496 0x1e9a022c3090a5e 0x1df446b87c11186 0x102c12d80450bae) (w 0xa541ef843f0162 0x39423f824b01a2 0x11609f800f0a7e 0x2e9424181150961)) (q (w 0xd5c2df856d00d6 0x1ae2d8843f017e 0x1ac5f98a130961 0x1e32035c43f0816) (w 0x21d403587991666 0x14fc2a58045130e 0x344072824b001e 0xa5429783091456))) (q (q (w 0x10fc058847f06ea 0xd5c2b68642801f 0x1df42d882cf017e 0x1dac3bd843f11ae) (w 0x21d4272853f0a9a 0xc2427388091a1e 0xe8a022c0b10a5e 0xd041ca85850a7e)) (q (w 0x14bc18481550032 0x1df421f800f06ea 0x93c137406b808a 0x132c3f485db1216) (w 0x2134198843507de 0x11fc3be806b06ae 0xd0411e82a707be 0xdd429783090032)))))) (q (q (q (q (q (w 0x55400282950816 0x1ae2e4800f008a 0x192c2da893904a9 0x2fc1ab83950726) (w 0x8f403582cf0bae 0x55400280190682 0x102c29783090b92 0x11414a82a706ea)) (q (w 0x1534217400f801e 0x1141ba852f001e 0xa5420582a703e6 0x1daa007c0b10ed6) (w 0x1f435240458162 0x113c145834f00e2 0x235c63685150886 0x1f043de87831902))) (q (q (w 0xe545d2877d115e 0x641a083151522 0x15341bb88fb000a 0x5ac0a9853f0a92) (w 0x16b42d983bd0416 0x2e4c43a84e1065a 0x14bc18485c91806 0x11fc1ba82950816)) (q (w 0x106c3bc8045001e 0x12426b400f852a 0xfdc05c82b8808b 0x200c22383c50d7a) (w 0x71413b845e80d7 0x226c171844f0886 0xa0c44b8a850232 0xc460b407d8bde)))) (q (q (q (w 0x2fe0e0882a8163 0x3252068c0a50375 0xfaa072c9cb03c2 0x1592016c8b3005a) (w 0x456141822b16e6 0x2d820a9c59516e5 0x112c1418b3318b2 0x215428388b482d7)) (q (w 0x6361ab83b10a9e 0x13ca0d0c46f10a5 0xd5a0d1c40f08e6 0x126c0ddc10710d6) (w 0x103c23983b70efa 0x1da45e687d6838b 0xdc3ec81630312 0x1f0c06b80b90f6e))) (q (q (w 0x14c1ab4163838a 0x105c4be83810aee 0x6261ae87bf10e6 0x6243b8838d0721) (w 0x12720b1c1c502c6 0x6263a18421026a 0xdc3a2885d06dd 0xb5c254838d0312)) (q (w 0x11cc1db81ba8313 0x108a0ddc40f0936 0x23ac3a68b3d0a7e 0x21c43e441c58312) (w 0x6240e181c5026a 0x1eda0c4c4a90376 0x4d43e180d718ae 0x58c0c487510436))))) (q (q (q (q (w 0xe34489808e82c7 0xdc1ae874c811f 0x23e047874511d6 0x12a4047860d0345) (w 0x6262078452811f 0x6241f8812f185d 0x626019808f0a9e 0xcc0c48c8f185d)) (q (w 0x68e1d28189811e 0xe640e1c22317c5 0x7160d1846b1326 0x7ce20b86fd061d) (w 0x18944be81fb1479 0x88c0e184a70bfa 0x7cc5ec853b092a 0x6240b1862d038a))) (q (q (w 0x58e0d185c708d6 0xdc34c8bcd0fa5 0x90c1ae877106da 0x1da40d18189011e) (w 0x30bc03b408f82c6 0x1a4415784a280ef 0x404586af07d6 0x1b2445940018456)) (q (w 0x196c06a408b856e 0x12441c541638142 0x1b720c4c37d0aba 0x72458941a38562) (w 0x25443b241c3856e 0x35c3e141c586b6 0x10fc44740d78f6e 0x7ee5e4816283e7)))) (q (q (q (w 0x8a604780930f21 0x2c44183271555 0x6b60d68768847b 0x1da2125c4bd09a5) (w 0x2c643bb42238446 0x2c64005424f8016 0x96e49084ee84a7 0x1da2133cbf90ee5)) (q (w 0x11c41f0405780ae 0xa9c3ca426f86ae 0xa34228861884e3 0x8f6554823c84ef) (w 0x8f611e85dd0ed5 0x1da2147c0cb01d9 0xa3c00541a98352 0x24a214ac4151552))) (q (q (w 0x862151c643108e 0xe144734219828e 0xee00a803a8573 0xc261f582f1805a) (w 0x101a187c4170dbd 0x2d743b943338fd6 0xd065ad8772866b 0x1dba1a9c0330edd)) (q (w 0xdc2b840d981b2 0x17142e8435b8f22 0xda629d876886bf 0x197a1b6c2c50a65) (w 0x1054269436f882e 0xdde20e87f486eb 0x29a2135c41104d5 0x3234277437d859a)))))))) (q (q (q (q (q (q (q (w 0xe1618684688703 0x13ba1c3c03315d9 0x794072403f807e 0xe2e2888b3481cb) (w 0x6221c6c5ef1135 0x5143bf4189862e 0xa62638028862f 0x1da207ec0fd0275)) (q (w 0x53c3b4421d843a 0x85610a8768829f 0x1da21cac5310ed1 0x8943b443a38a4a) (w 0x85e10b8768844b 0x1da2036c06d0ed1 0x16c3b4406180c2 0x5be0b7876880b7))) (q (q (w 0x1da20bbc1770ed1 0x5443b4417582ea 0x196032876882a3 0x1da20b9c1730ed1) (w 0x6ac3b441a5834a 0x69e0d387688357 0x6020bfc18502fd 0x6140aa4181830a)) (q (w 0x1ce03984ee82ab 0xd0a0c2c2230355 0x22821d8c41500da 0xa9c3ce43cd8abe) (w 0x24dc17943df8f46 0xb2c13442f3824e 0x23cc2288a3a84d3 0x59427d408d811a)))) (q (q (q (w 0x7e40bf41ef83de 0xbd611182f487c3 0x90436a859b0d61 0x28241d6853487df) (w 0x1c4c04a865b0caa 0x11602280490142 0x12dc1bd84271205 0x2a20dc4b107e7)) (q (w 0x6600c84239116 0x6a2211c0610845 0xedc2bc442780da 0x2d2c0a78936885f) (w 0x5fc1d144338352 0x159c2d885030a1a 0xf645df443592d6 0x10de2258b3287b3))) (q (q (w 0x104e002841d0825 0x111e03683690689 0x243a224c17512c5 0x165c05c890509ea) (w 0x117e0308bee88a7 0x2582234c0c501d5 0x94412b82a90b72 0x176c0ba8ae7015e)) (q (w 0x24c402b800a88d7 0x11fe0938a9a88df 0x2b42246c40b07c5 0x11940f84495909a) (w 0x7c62c1849514fe 0x119628b82830275 0x222c42082d10301 0x1640058b19046e))))) (q (q (q (q (w 0x334076806300da 0x24607b809085a3 0x3de032805b0015 0x156c2cc89f51391) (w 0x12760b08191136e 0x2cda251c06101d9 0x60a064c0c902e6 0xd414741839602)) (q (w 0xa3e11181ac806b 0x10ca150c2a102a9 0x8540ab81bd046a 0x5d40d581a9043a) (w 0x104c08142158746 0x87611283408207 0x33409e817510cd 0xc14297889c844b))) (q (q (w 0xc160ba8422846b 0x222c12a81f90301 0x6a212ac237019e 0x6aa1a0c1ad167e) (w 0x104e128825710a2 0x108e0ba83a30355 0x3392219c517114d 0xdfc1fb44bd846e)) (q (w 0x31425e437f87f2 0x6a620981a8897b 0x1fec5328ca10c99 0x17bc26389470c6e) (w 0x150c0a584d88827 0x1d6245807489a7 0xd7a26cc00f0f09 0x11c4ea435f8996)))) (q (q (q (w 0x26417388a7032e 0x56c14482790bea 0x8ac0538c61028e 0xa262ea82d484f3) (w 0x119c16980fb03f9 0x1e7207dc5d5093e 0x1d6423181fd8152 0xa240838a9710de)) (q (w 0x29ac0fe42d38c62 0x21bc3ac82d306ae 0x18c41448107152e 0x88c0a781a683fb) (w 0x53e032836910fe 0x69e24f83d11045 0x16c1b481730309 0x190c2b3818080b7))) (q (q (w 0x33467285b506fa 0x5ce2ea82cb18d2 0x60614d81b905dd 0xf2c03683770529) (w 0xa260b088ee8373 0x1e3a14ac20d15ad 0x23e3ce808f0126 0x24e56a881f0015)) (q (w 0xc1c24081a70681 0xc9c41f894b0c12 0x103c1b4844700da 0x69e09487f3076e) (w 0xd5c4ed856d0785 0x126c567847108c2 0xb4e2cf88e08537 0x25dc3fd871d0715)))))) (q (q (q (q (q (w 0xd064638364860f 0x2fea1b2c56713ee 0x25a4322412f825e 0xdf62ea849b15be) (w 0xe2e3a5809d0ec5 0xc542ad80af0665 0x5840d98289049a 0x125c25f43338936)) (q (w 0x24a456d43c388ba 0x6741d1822313ee 0xf4203445d8ace 0x1fac2e984350a1a) (w 0x126c4b585b10ace 0xed42a9858a807b 0xf601e832b06ae 0x4d4234845f08dd))) (q (q (w 0x257c13744078832 0x1302137c13512ba 0xdbc1db83c30e06 0xdc4261436f882e) (w 0xdc620783f105ca 0xb944648399094d 0x2a172c65f0982 0x8dc02bc05700c2)) (q (w 0xfc62bd879c8787 0x10d63c780030f21 0x4560b5844b0229 0x106e141844b0835) (w 0x5360a6868d0e1d 0x32c222fc1150ef5 0x2743b244618852 0x26fc15d44638e9e)))) (q (q (q (w 0x15445eb86268577 0x9b44344467820e 0x119c2b78357037a 0x14e431781070342) (w 0x5360a683e48343 0x11020dec34b0ee1 0x9b61ab843f0ada 0xf963bd81fd0ee9)) (q (w 0xff2220c55b1391 0x16343ca44678b66 0x3ec0c6446982d6 0x1e6407dc5fb020e) (w 0x2a43ab836908d2 0xb442ea878d0f26 0x175407d418d882a 0x3741f6845e81f7))) (q (q (w 0x2bc41480ea85a3 0x9ec04d80ab0dfe 0x1e9422584d516e6 0x105407d82d10f4e) (w 0x634249822b0486 0x2bc37f418d8ee6 0x127c2a88ac685a3 0x41c43783570c4e)) (q (w 0x1d3c22fc8d5053e 0x1d4c20d80a50e7e 0x1dcc3b680a9066a 0x3ec3a74335831a) (w 0x90c1f68739022a 0x307435380a50152 0x69a07dc18d066a 0x2b3c26084470072))))) (q (q (q (q (w 0x3ec207849b076e 0x3ee0838bd68073 0x1d9208ac29b08c5 0x3ec08a418d8536) (w 0x237a08ac49b159e 0x53463c40398072 0x78c05082c30be6 0x4642b0886d05be)) (q (w 0xe43b7414d8506 0x69e00187708073 0x10dc3ee83630d89 0x13bc1df803f04b6) (w 0x1dea19ac0ab0ee2 0x9cc14184ef0b4a 0xcd628883348837 0x1f540b5858d0f99))) (q (q (w 0x69c3b9833506da 0xe40de803906d2 0x12ac5b940398eda 0x150459943358ac2) (w 0xe601c876e86db 0x8ac051833507d1 0x2d5a051c7f1002a 0xc6e26380290636)) (q (w 0x1d4a19ac1130889 0x88c054873b0b02 0xe63b780a50072 0x1086036842117d9) (w 0xe8c1d8830d04a5 0x5de4b78177064a 0x6ac0e782cf1275 0x5d41d1806d084e)))) (q (q (q (w 0x24a410e82a2839f 0x17ec08381d306ae 0xe8c2b385d30ef6 0x67c14b41078072) (w 0x159c0e683a3082a 0x67e50085b7064a 0xa0c59484d51839 0x159c0e68175020e)) (q (w 0x67c3538039033e 0xe8c2c641078072 0x73c0b58cba833f 0x13541d1819f08d2) (w 0xe44ac82830ee6 0x73c353419f820e 0x74e01c819f0f1a 0x1c2c28c82fb0101))) (q (q (w 0xf7437b865d0da6 0xefc22581d30d8e 0xfc4164879f0f4e 0x13b4083819f0f42) (w 0x10e454e40818072 0x126c4b585b106ca 0x2040de8107833a 0x2162040c0390746)) (q (w 0x112c30884ad0bda 0x23dc1ce853f0ef6 0xe8c3b989f70b0e 0x20401c82230ace) (w 0x20601c808108ba 0x19c20cfc3a50ef5 0x5405683090756 0x6051814b0002))))))) (q (q (q (q (w 0x20e0ac8083121d 0x1fc2040c0810edd 0x1912000c3790002 0xaa40578315170e) (w 0x17546228bcd0366 0x16cc18a849c815b 0x74e2ea840107fe 0xa5e5e6821d815e)) (q (w 0x9ec0e8c5f303a1 0x132c28e88b08547 0x11d41548440859f 0x5a21b2c161049a) (w 0x1bac1b283150b66 0x126c0e980af0936 0x145410e836482d3 0x74c18a846683a7))) (q (q (w 0x6ce28a85d50366 0x5a628a840f02d1 0x164c1e389271149 0x5ec1fb83fb001a) (w 0x3322006c0af1112 0x133c3bd41d38596 0x28745c187ce843b 0x1d4a1b2c0810a2e)) (q (w 0x1dec1d5c76b08be 0x7f43ea43c78ee2 0x20428a836516fa 0x1dec05483aa83fb) (w 0x13bc1fbc7710757 0x109e5be87c48803 0x5ac21b814112e5 0x2ac47983dd1882)))) (q (q (q (w 0x1e5221cc2830896 0x25cc21b444196fa 0x10e4040444596e6 0x1e5a21cc7730802) (w 0x47c04044418882 0x50465082ba888f 0x117630a8c410b22 0xa2c4cf823f0329)) (q (w 0x26c05582a308ba 0xe0c3b1445d8896 0x1e8a1c1c7a50e96 0x1dd2233c17116fa) (w 0x11a63b5876d1246 0x229c0cd81e702d9 0x11a41c1416d828e 0x11740b680a50ed6))) (q (q (w 0x10e415e86b90d2a 0x100404080a90c5a 0x1176233877682db 0x5b428785150a2e) (w 0x5b621c80810ed6 0x11c11f8b470325 0x165408e86190a8e 0xc041c0880d06c6)) (q (w 0x29412d80ab0cba 0xc28b844b0152 0x1aec35b82990d0e 0x5b43b882bd0d6a) (w 0x10e420080810c5a 0x16d8ee6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2535553769544134258031175299039256),(1,66527433515093),(4,1144053406526529657),(6,453132301362529157024077037655),(7,1876181),(9,3689691127350883926025),(12,7932924201697455186054),(14,123708011634809),(16,8301998720048258031644),(20,4464575992126815543303),(22,4161200135),(25,15101255893),(26,972895729294188679),(27,139102516093015),(28,1148544363044741160),(29,3099219652964190969862),(30,42373970151126170817317549511334543533),(31,66526561099861),(32,140203236565127),(34,309511306356219118164832944153),(36,391835709717291015),(37,15089819488502061203481),(39,314474553005986137548154847276),(41,15101239501),(42,1044953874094497927),(43,84122438541352),(45,106115154108456),(46,65289632094028340084744325),(48,84121834528808),(50,9195003944),(51,4464575992127083978758),(53,1416248422427171174350860178514279040777830425),(54,10268778536),(56,314474553005990655443782287404),(57,302089107283003952454703890501),(58,4685936918815997894663),(59,14228357272),(60,2361467000100808409132),(62,572025878662881305),(64,140201960611880),(65,752189108969865271),(66,51682885181459),(67,1787959290313760772),(69,69827176095791),(70,309514329371897559621503598596),(71,1139534415010627648),(72,945858736622321811),(73,1031448024155627666),(75,88520953921552),(81,20771215915286340538450540155227045912),(86,77077212323132438330400809),(88,21460573363691889757585447),(89,122610378350624),(93,1787976884513071108),(95,32989040222253),(96,212944427136656475319624056836),(97,3173083187703512612868),(100,9408708772935536533544),(104,47284704755767),(105,68725651046429),(106,1819524072808456224),(107,1144053407936053374),(108,139103322169428),(109,117659959222405),(112,38388006895683750626705463),(114,572014334193311791),(115,68009198616287243846205468),(123,9799016488),(124,986388934245400723),(125,1148557008301695191),(126,65289853135174709732483113),(129,574473699433001616003793363080),(130,1139536064412590180),(131,1148545463832289495),(133,69825297080375),(135,122106193817089299280568383),(136,563003286043729937),(138,1148541614467252348),(141,436884902009708561),(143,126451958226985),(144,2089303610390326816050881071562756),(149,7121298999746992775313),(150,1013431976714281105),(151,1013431975707943069),(153,123705863905296),(155,123709286195287),(157,65289853135172510507565097),(158,1040449725516931225),(161,463926289976598566),(164,3837377684775725506565),(166,311998672521564486079806242841),(167,77077212323181370826334248),(168,125905692565544),(169,68727731879981),(170,94569074032681),(173,3837170492802037260324),(177,38385793034159237124734982),(180,77077323003606226436546601),(181,563005485268770881),(182,631417127703406828973571096624),(183,100617059360808),(184,1148545463832027319),(185,77076953969679648659914793),(186,127005875298344),(187,1040457422433624104),(188,954831848667357249),(189,53332421566486),(190,48854727042712331440346837525450653700),(191,819750800901324841),(192,9372085506265264292013),(193,609136020532996765651261833383),(194,1044941227563221032),(196,572025879065714767),(198,9408974508407456235548),(200,4058752127206894788649),(206,140203236532443),(207,14363033724),(208,1148557008301646012),(209,572025878998425655),(210,1044931881714614312),(211,117655865196629),(212,74357498019799896817729576),(213,1044931881714384936),(214,1044931881580167208),(217,631416523388494332407526645801),(218,220455974060076),(220,1098996520873828392),(221,140204712927447),(222,123709420413013),(225,1819524076835168311),(226,1135023664799686749),(227,4685860351023786680344),(228,69827377422381),(229,574474001885821943895133003831),(230,130857387614374),(231,1148544910854660136),(232,563003285440004155),(233,9408708772937080184977),(235,7969952807178738925661),(236,8486515701484524347494),(237,562985691710414889),(238,123709421158521),(244,572013781216280623),(246,772468305686171296656277982380905747113042722044642639876),(247,468430992672481327),(248,9408825884671951413405),(249,121504424476701),(250,1148557009576845505),(251,74357239914028594380767382),(253,2576123542324171619412141500735506),(254,631414407620623465876586045504),(255,4612068857934510366759),(260,1783457341564592145),(261,117112150016204),(264,14456672959355533238530143528209760260),(265,9408979022453585797303),(266,8523422688884007436328),(267,11879702568),(268,4612172464368527089705),(269,1139534415212847257),(270,9408803352374055583830),(271,1108012517295775942),(273,12953460776),(274,1040449723704746024),(276,1139534415145738326),(279,524930102672417253277450035241),(281,47832447107091),(282,125908578574472),(284,127008962699471),(286,65289927318492512938655798),(293,294039692322463433646375127142949352169604),(295,968358041517850726),(296,104465886920854),(297,1040449721691324548),(298,74357424376948135702872105),(300,69827377741886),(301,53332153114692),(303,33539064520742),(304,4021840605968463151148),(305,110016861721360227189096492),(307,123155772473377),(308,9408947489556995211447),(309,9408852905719288570009),(310,5172623582534041796593379932766333),(311,8302007728899263537305),(312,959366786456518710),(315,68726725287965),(316,3837377666082014568477),(318,68725651234845),(324,4058752127206357917737),(327,1044941227429003304),(328,563003834994483255),(329,106115557081245),(330,36573806365385931802943496),(331,631416523388494323061677809705),(332,3219781),(333,140202833797277),(335,1148557005885464733),(336,76775349870719779136897065),(337,68725986992187),(338,129757741850800),(339,15369674905),(348,4095636603756207259692),(349,38083524784860919811653676),(352,106115690905654),(353,4648863265240792809516),(354,1139537163924217958),(355,140200686117036),(356,1139528367697559616),(359,139103724937421),(360,45640749980970453422981124),(361,140204176163038),(362,1148557009710751933),(370,42208100607864294487784918638227226784),(371,17531453724441157293981700),(372,117661971955737),(373,9371959417022582866041),(376,25389729855890675002966039),(377,58337423097466038848299161),(378,106115624075304),(382,4464575992130506661895),(383,1787963140617740292),(386,69823399006939383589814312),(387,2555883222985489329609869976092716),(388,3099332257799154663448),(391,123709353599109),(392,468430991934496847),(395,26296276646654005882429458),(396,2140070035821533929497),(397,3635421659530673657595164001299092140122701849),(401,8523395679932775022742),(404,1044962122311065735),(406,134155788370125),(407,8560329705974398378119),(409,631417430045465645774994333737),(410,436899197473005597),(411,1139533865389334624),(412,4021840612566875078672),(413,571992889958408224),(414,9335047914476721348704),(416,77078282337941882249281713),(421,123703179010133),(423,224306412503116),(425,15101255764),(429,1139528365683712054),(430,249),(431,139103724937412),(432,468429892825489444),(434,77077433670597804372729961),(436,1908776),(437,8781713156154913759408),(438,563005484933161025),(439,140202833780896),(440,1067476821175042208),(441,572025878663061551),(442,968387732492722311),(443,1098995421160874117),(444,4612122915423689965597),(446,1148541614467678398),(447,47834259382294),(448,67076048461901),(449,8486326488717590757400),(450,1031444175931900037),(451,9335097460120071225520),(452,68727664427053),(453,126454307422310),(454,572025876515356719),(456,139096341798996),(458,15638241320),(459,76775497453693314849685697),(461,572025876515315741),(464,314474552378742799696000426028),(465,15638257704),(466,16980295892),(467,8560320698225455177864),(469,1148536110801657910),(470,1639378990081204265),(471,139104798736604),(472,8560257632985922347048),(473,35736879603729),(480,563001636575420442),(481,824257148368265256),(483,1148486080472203292),(484,15052948535398095282194),(486,4686022491058282971183),(487,139646366220380),(490,74357940935342691024519315),(492,4464575992130372788265),(495,864775247806234688),(496,860287595594170409),(497,120960776315076),(498,1148536110801780800),(499,138003206545604),(500,232759024621528839717965201412),(501,4161200150),(503,257522056758416179545308995620),(504,7896161332229927927872),(505,37782510959200007860224032),(507,1148486080472457270),(511,999917878962077846),(513,628947897159993720095716720790),(514,123709488226454),(515,8301994206005082398760),(516,16979533911),(521,2576175536109455283082613892792364),(525,9408803302893414785085),(527,1139529467276009605),(528,123708011388968),(529,1040432131048800296),(531,9408879932265525444704),(533,436899747228942415),(534,14757823148216879308818),(535,1044962122244219016),(536,698236568946338024480699547666),(537,544991083470594086),(538,7896161326732369788982),(539,563009333559468097),(542,100066028355638),(544,9408807851574160031798),(546,2535548817784161588456612119855108),(547,1148544363044741225),(548,9408879915220948369448),(550,968391028611686550),(553,463925193283657753),(556,140203236565158),(557,126459139006569),(558,77077581258057343163990080),(559,1148557007630295197),(560,53882311630898),(561,138548935327868),(562,65289853135181856356442153),(565,8523219990610918957096),(569,1139534415481471191),(573,139103724937380),(574,8265145769249046364316),(575,7969961819877565243545),(582,120960709206212),(585,1278037),(586,972894631326097541),(593,972861642218971176),(599,144128933447737351),(605,127008694296702),(606,1148524020133732499),(612,38388006931717495716503634),(616,37782953708079925550268453),(617,563007134804754477),(618,563003285440004151),(619,27447730182),(620,8486511197329034125408),(622,140203236532400),(625,1468287283748200454),(628,69218973125751846554542140),(629,1148555358832697527),(631,8322211925),(632,122408425141372623522463769),(639,468430990793383983),(640,1013431975908450337),(645,495452590638030889),(649,118208238657686),(655,123709957873817),(656,116556353568855),(659,1130522268155822230),(662,9371981942711529709673),(668,1148557008301646014),(670,38385719310238285677346822),(675,68722832547881),(682,15053106167432971141196),(683,1139536614907035805),(684,38387195238944507204976679),(688,68723839180832),(689,13503588686185123004494),(692,118209782169747),(693,1040449725718012039),(698,9408884439714383716527),(702,1148541614735728785),(710,8560320643241886785601),(723,1135007172124975158),(727,123155772538976),(733,968389931113570457),(743,1148555910065201358),(767,68723839221796),(772,108312969494662),(779,68726725247013),(783,125351238230057),(784,32946770778245046251143196),(791,1148557009174143191),(792,140204712960188),(798,139103321694361),(803,140203706269886),(808,26373988358),(810,218254266122244),(811,69827377619015),(812,213858904293420),(813,222652312633348),(814,26642915334),(816,1819489987813892140),(817,1013427027301343385),(819,69827377356839),(821,3285261),(822,88520954478620),(825,3252501),(828,563005484933021737),(829,1099005318041018564),(832,3318043),(834,1035913686403563605),(836,3350817),(839,8523368657784918974599),(841,3252519),(843,572025878663061566),(845,216057927548972),(847,217707194990636),(848,972865490711134341),(849,222105241501740),(850,224854020571180),(852,101554380970547025157554192),(853,68726725247027),(854,3285297),(864,3689691126247949647876),(870,3252551),(871,3285319),(872,3318087),(875,222657145061452),(877,14647120165776485146642),(878,572025878998425662),(880,405368501919383568),(882,3318097),(883,9408911461860494532791),(886,106113140523048),(892,1008876141358522422),(895,31131979925111421794402308),(896,468429891147628585),(899,1148541614467506348),(900,127008693756039),(908,117111210000518),(912,138548934615101),(915,1031448024222597253),(921,123314012683421475182051360),(1007,70126220505421030774784055),(1008,68726255427661),(1010,10268852361),(1011,981903479311728776),(1012,70126220757660545743331415),(1015,4612140912229073756182),(1016,68723839262756),(1017,1148541614467260563),(1018,1098997070630109317),(1019,1067469668241670228),(1020,38083524775852071021019158),(1021,495453140528439366),(1023,1148557009576755388),(1024,436900846203306001),(1025,4095636601008770613294),(1026,118208238657671),(1027,9076811514592278274198),(1028,15369609380),(1031,977386682524008512),(1032,127557107581101),(1033,1135030266232430748),(1040,8191327264458147291289),(1042,1139529467276009619),(1043,106113677860892),(1044,88521223381056),(1045,4026982436),(1047,3172948079714691497988),(1050,123709823385753),(1051,3837386691972967055367),(1052,1071984270166843558),(1053,3320765255823988736044),(1055,118210855846020),(1058,139653010940109),(1060,869299194304897169),(1061,1139529467276443805),(1062,121510330744989),(1063,70126110225840184721735812),(1067,118761551667357),(1069,468429893160960051),(1071,106113677393948),(1072,727940178971597763232290635782),(1073,140204511649982),(1074,69825498669118),(1078,436884902009765913),(1088,314474552673922236670552981580),(1090,972883632921452680),(1091,84122774044758),(1092,100615582834820),(1096,68727664812061),(1097,1040449723704950919),(1098,968361891083763857),(1099,69827377725500),(1100,571992890495352870),(1103,1044953875101622408),(1105,1148557009711120606),(1106,31133160660864922755940356),(1107,468429889805295654),(1113,4161200166),(1115,56631627382825),(1116,139103590686896),(1117,1148557008100319445),(1118,51682885673030),(1119,69823350890534),(1120,106115154313373),(1125,4685909879623900274705),(1126,1098997070764351684),(1127,140204578291884),(1133,572025878663045185),(1134,140204176105638),(1140,563017029335531597),(1142,117108257243269),(1144,563007134804615245),(1146,563000536661000252),(1148,1139538264443338916),(1149,135255434215631),(1150,140202833862860),(1153,309514329667076999896604573728),(1158,631423777164660360175984369734),(1159,3691298838),(1160,4685909879624235933725),(1162,69827377741871),(1166,999917329071923353),(1171,563017030140936269),(1174,8781695140107338227888),(1175,819740904289640502),(1182,9408852910118341902540),(1184,972895730301067411),(1188,117106310848599),(1189,1044958823105200264),(1190,2089231806845254059076751081005060),(1193,1736729),(1195,8389361723),(1202,309517955854104914440478900265),(1203,139652204838937),(1204,140204578554060),(1205,140204511650014),(1206,127008761372838),(1208,314470320990746151607964385324),(1209,490947339595644932),(1211,544992186539229222),(1212,140203236270257),(1213,1040455223477846152),(1215,67076786675731),(1216,69827377872958),(1217,1040455223477338247),(1218,1148553159809417388),(1220,35737349390365),(1222,2109620692289712716710386317246500),(1230,4612172464368527310884),(1231,31131979875570177766735876),(1235,68725181653069),(1236,972886384317628497),(1240,572010485097603104),(1241,1148557008100319422),(1246,391843407506776071),(1248,4648867771589467684908),(1249,4648867771589669011500),(1253,69827176046639),(1255,572010484829118496),(1258,2361444477154332344336),(1259,127008492937429),(1260,69825297129531),(1261,119861197504711),(1262,1108007568553975958),(1265,3837386676580274069545),(1267,68725651152941),(1268,68725651284027),(1271,9408974506756511072358),(1273,3837386691975785865248),(1277,3837386693624248025165),(1278,140203236507838),(1279,130857387729111),(1280,140203236540631),(1285,57177356419077),(1286,1148555359436914878),(1290,69825095983126),(1291,13503588675189469765710),(1292,1022374296796299300),(1294,1035953266741813289),(1295,4021840617514677665836),(1296,69823350890518),(1297,125352446599209),(1299,1148553160413692070),(1302,972895731106373767),(1304,1148553159809441964),(1307,463926292258414633),(1308,140203236368577),(1314,4686035998007800373303),(1316,1824027674583752780),(1317,14942434723934132338750),(1318,1783495277937418316),(1320,70126220825214540153864254),(1322,563003284902903825),(1327,70126110225840185393381574),(1328,999917878961954951),(1329,8523395679932774531204),(1330,69827377872990),(1331,9408974512256620175567),(1333,140204712829133),(1337,463906499438460975),(1339,2089231806845254059076751080964100),(1340,468430992672694351),(1344,42374132388109497791028127430919815206),(1346,68727664902209),(1347,123709890928846),(1348,4021840609816753848364),(1355,140204712960220),(1356,139105000005852),(1363,118757994471559),(1365,9076770979996407218326),(1368,1842020078028251140),(1369,2515276312909971341079932716826660),(1370,125908847091925),(1376,563003285842878496),(1380,140202833797280),(1383,123709958095063),(1385,3837386691973973352455),(1387,4464575966839121977352),(1391,140202833731774),(1397,8560329705424709935237),(1399,1062977070777933988),(1400,1139534415280120018),(1401,9076770979996205965462),(1404,436884902143926289),(1407,9076798002144061571207),(1409,139102651064525),(1415,972865490711134217),(1416,571992890830938160),(1420,127008022667411),(1422,139101174464612),(1441,68723839320096),(1442,423386197419933718),(1443,4648867771589668995111),(1449,140203236311206),(1456,563003285440069692),(1460,69827377766429),(1461,68727664771117),(1462,117108727029896),(1464,139103724306519),(1465,68725651161133),(1466,391858251249369095),(1467,51682885427219),(1470,140203236565207),(1471,15369691349),(1473,140204712976574),(1474,27204004159657838140555282),(1476,631423777755100336306609701014),(1477,572025879535558743),(1480,423386198426525721),(1482,123709353894045),(1484,2555799030972009993921715719315478),(1497,1139538264174731440),(1502,1837521980522930254),(1506,56631627276329),(1508,3837386660635610390535),(1509,69822679736361),(1510,56628540153878),(1514,468430989786751023),(1516,123709958095061),(1517,1148541614467260561),(1522,9003002017000365547717),(1523,572004985794387993),(1524,55529699688493),(1529,139652338819167),(1534,292766964148019217),(1537,124809335447748),(1538,53332622811168),(1539,30829305680793252013326340),(1540,8486529194685113376822),(1542,1144037465621504206),(1545,222105711386670),(1548,572013781887410217),(1551,563003286044024861),(1553,69825901027375),(1554,999917878961954963),(1555,1139538264443191472),(1556,423386197420032007),(1561,29017651170518961356374044),(1564,1783478785128718412),(1565,572010484829167670),(1566,120960574496901),(1567,47832917008409),(1568,68725651243044),(1570,56629010030633),(1571,125909182677205),(1574,391843405828792327),(1581,572008833883758630),(1584,55529364185129),(1585,436884902143983641),(1590,69827377856572),(1594,55529364144169),(1595,31131979925114721940111385),(1596,8389091364),(1597,572024229798355023),(1600,8389492795),(1601,563003284097843225),(1602,30829748429675369062522886),(1604,1819524072808636460),(1610,554003234286264358),(1618,100616052645952),(1620,98531291680769657035685929),(1622,123616465476733266517180420),(1627,572025877991931983),(1639,139648446742613),(1641,85768417058849),(1654,57177826205701),(1661,140203236565190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f34012809b105d 0x1dea15ec0ab15ae 0x10063bb83639706 0x5b41548081057a) (w 0x26c173443987da 0x10e6052843888cf 0x10dc5b0854704c1 0x986141822b02d6)) (q (w 0x98e225826316c1 0x25dc0a1814903d9 0x5842858a37098e 0x20413084388287) (w 0x5260b682af0556 0x2f3415e81411299 0x4415782ab0456 0x2b5c28a8161032a))) (q (q (w 0x20415484ef043a 0xabc130814902da 0x460b680810556 0x52627783e50ee1) (w 0x3184453825d08cd 0x13bc3b881fd0292 0x5b405582a90022 0x1aec15f41ed8102)) (q (w 0x65404d815f0cb6 0x7b40d881af0282 0x18b40b680810156 0x44277877103fa) (w 0x294417415f8552 0x9604d80ab004a 0x940c9823f09a9 0x26c2a382e7121e)))) (q (q (q (w 0x96055822b0546 0x2d8430c801712e5 0xfb401241938896 0x960af816d0102) (w 0x12b42418a0d0eed 0x17b44de86c1134e 0x25cc11986110d56 0xaa43168193168e)) (q (w 0xc28b85150896 0x7b6040825b002e 0xe0418e85951379 0x2ec180837f07f2) (w 0x1ae435b82990d9e 0x6c40d782bf0d6a 0x145428b801703da 0x1dc400183bf04b6))) (q (q (w 0x18b4008815f004a 0x463b9816d0102 0x4415485390ef5 0x96008834b0ee2) (w 0xa0c17185010c29 0xd5c1da85ed004a 0x126c2ea86450c02 0x9600882a915be)) (q (w 0x9601281bd0021 0x218c26e85230681 0x1e9a0afc3b70ace 0x1ce20b6c799003a) (w 0x1e520d7c741025e 0x7b62d885a1065a 0x7b400e832d0f45 0x18041ab85b10b42))))) (q (q (q (q (w 0x175424d8adf0c8a 0x941a587710552 0x10fc56741ed8022 0xaec0f3843283fb) (w 0x7b40fe861504ba 0x19142f680810c5a 0x14e42ea849b02da 0x941a587710552)) (q (w 0x7f430840258022 0x1dda0f6c3591512 0xd5c3bd81ed0a16 0x156c2b385ed0c02) (w 0x14e424d86470c8a 0x1dc40408adf0baa 0x7b615482ab055e 0x1044084804b035d))) (q (q (w 0x151425c84bf0e26 0x1854309843f08aa 0x1e92025c3b506b2 0x88417740ad815a) (w 0x2040258273015a 0xd5c32385670bda 0x261456f86450c02 0xd2c3b8849b0baa)) (q (w 0x9ac09786848097 0x156c040850b0f4a 0x18041ab86470ace 0x1dc424d85d50c8a) (w 0x12e0258adf0696 0x7b43b885390ef6 0xaa4008834b004a 0x28742d085ce804b)))) (q (q (q (w 0x175424d81070c8a 0x2b62878adf0102 0x1454056815f03b1 0x126c4c240ad8102) (w 0x6fc3b881af8baa 0x441a580ad004a 0x44c1e340118552 0xb74141877305c2)) (q (w 0x9a2012c0030022 0x2e0c3b5876d05aa 0x2a020f6c5d50ef6 0xa8c4cf8195047e) (w 0x656225809b0156 0x1dda0fec0250ed9 0x1dcc4fe8081032a 0x65601281ed0baa))) (q (q (w 0x2a43b588c10ea5 0x120c22584b10212 0x7b40ca81fd0ee6 0x31143bb4025804a) (w 0xc540578b88832b 0xa244f1824d0ab6 0x26cc4f785d502c2 0x204622840083db)) (q (w 0x22cc151846683fb 0x2043b98ced0467 0x96008802503fa 0x93605582330ee5) (w 0x1dec3b5845f19a5 0x97600882e10ee6 0x9a63cc82cb0f4d 0x9ae31682c10ed9)))))) (q (q (q (q (q (w 0xb7212ec02504ba 0x4412e826b0506 0x1041f0425d804a 0x654040428988b2) (w 0x159c451877a832b 0x1dda0cac5d5032a 0x31144598159039a 0x6560ca863f0102)) (q (w 0x2040128011049a 0x96001877104ba 0x94008827f05b9 0x93600183f6839b) (w 0x934225828b1881 0x943b980810282 0xa66163876c84bb 0xc3b8819503f9))) (q (q (w 0x7f61158546832b 0x58414c88630eed 0x2dac2ca85ed048e 0x6fc00881950896) (w 0x97404081cd004a 0x42456440258ee6 0x69c008802505c2 0x126c4d9816c839b)) (q (w 0x1d620b6c1bb04d2 0x743ab41bb8536 0xdf405481bb025e 0x7343b8812f8936) (w 0x39a12ec0250006 0xb2c16382cd0442 0x1db2073c0a90376 0x18b416081bb839a)))) (q (q (q (w 0x6fc025422184ba 0x1dc424d81af03da 0xf2025c0810006 0x6ec1638979059a) (w 0x12c3bb8567033a 0x1dc411082430666 0x2040018025039a 0x2df41b240258022)) (q (w 0x143c2c687748097 0x47c01241af8a2e 0x168c10941bb8102 0x143c5be87cf1402) (w 0x6bc0dfc0810a2e 0x145422081bb084e 0x6be04080250a2e 0x145c008841b05b9))) (q (q (w 0x6be0d78081004a 0x1454287845d0881 0xe0a0e6c0810a2e 0x14543cb80a9014a) (w 0xe4c4b441ed8102 0x27f451c8cfb10c6 0x1ca110c78d0f2a 0x120c2448a0d0bda)) (q (w 0x96c67d831507ea 0x5c43d087a30896 0xefc277850f0442 0x886144879480e7) (w 0x8840b8c1710ed9 0x145c287803f00e6 0x7b40e687710102 0x6be01281af00e7))))) (q (q (q (q (w 0x73635588e91511 0x91c0ef85950b36 0x1164020815902fe 0x288c04040418486) (w 0x112c142804082ff 0x18c40ac877b04be 0x9cc223817f08b2 0x1dcc28b801105ba)) (q (w 0x1060d78081004a 0x168c0ff81f50ef5 0x1164282882b0f46 0x4445981590316) (w 0x20401285170a1e 0x159c2e98041035e 0x17c39340118376 0x3094049800b0272))) (q (q (w 0x103c564801d14c2 0x28743cb849b0536 0x94040851503b2 0xedc37340418022) (w 0x143c02085670442 0x9405680810a2e 0x1fcc04940418022 0x24e14487ba80bf)) (q (w 0x10412181bb020e 0x145c008834b015a 0x4604080250a1e 0x964d980b3152d) (w 0x1c3413182db0d51 0x27a435186590dca 0x11c0cb40418896 0x8fc32e8383133e)))) (q (q (q (w 0x1c3413180a50156 0x2a434f865913aa 0x255c00889e70136 0xe0a023c44b0102) (w 0x112c0528615192a 0x8fc0098196815b 0x13fc2cb88e907ba 0x112c04d84fb192a)) (q (w 0x1e92009c1e503c2 0x4c39a87630256 0x79410280ad04e6 0x8043b5804703c2) (w 0x9ac04080a90022 0x8b417d8ab28027 0x51c63a87010b32 0x8340b58040808f))) (q (q (w 0x1dcc04dc2070406 0x2b60088081049a 0x2ce26383d90b39 0x2cc1c1412b8f2e) (w 0x294305823b0256 0x4c0a3899d1882 0x1dcc22580810152 0xc3b880ad0756)) (q (w 0x309c02087d48027 0x80c10387350772 0x28740f687c7041a 0x4c28785150a2e) (w 0x4e00882010102 0xaa416c80250ef5 0x1ddc0408011188a 0x20430f8776804b))))))) (q (q (q (q (q (q (w 0x1dcc0d38025015b 0x2f143bb40258026 0x9404080130292 0x78c13089c0804b) (w 0x279c05582a30466 0x50c3bb40b38896 0x83410180410fc2 0x204008844b13ce)) (q (w 0x8c40e6412b8c5a 0x74209cc5950b36 0x4e412389c11386 0x112c4f3816117aa) (w 0x4e43f081428273 0x18b4095877717aa 0x943b980810022 0x80c02040138026))) (q (q (w 0x9622589e7041a 0x84a009c4470025 0xaa41b140418b8a 0x4ae1268013032a) (w 0x1684300867b06ad 0xd5c1ce892c8273 0x50e241849f095a 0x4e41ab854d06d5)) (q (w 0x15d45068601119e 0x146c11c81430ed6 0x80400985670896 0x5c414441398022) (w 0x4ac04d87710272 0x146c00180810022 0x148c2c3409b8026 0x1dd40a3899d0a7e)))) (q (q (q (w 0x112c00985670402 0x26c04080110256 0x44040862d0166 0xf6c380409b8256) (w 0x1dca059c2830cf2 0x6fc220409b8136 0x4ae040851709da 0x1e443bd80410f75)) (q (w 0x20428b850f0256 0x13b4049821c8083 0x12c15488b28127 0x13bc02082430126) (w 0x26c0c785170026 0x92009c0810022 0x204008809b0a2e 0x12e04d80730026))) (q (q (w 0x64c45981e31385 0x112c02589e7004a 0x63c28b862d0026 0x1dcc04080110136) (w 0x4c02f81148027 0x4c1a587710eea 0xa040d0818c804b 0x204101804704e6)) (q (w 0x9600980250022 0x11e2b3862f0ef5 0x4c1a580250ee1 0xd2c0b68770804b) (w 0x3ec54b404b8026 0x1043ea81d90f9a 0x12c01285150a2e 0x96009834b0102))))) (q (q (q (q (w 0x4c07d8a970159 0x4c023877b004a 0x96009834b0ee2 0x6dc2b3819d0079) (w 0x1062a682a4807b 0x4b42be847104d9 0x1cbc5ed83bb125e 0x1c1a023c49b0baa)) (q (w 0x83402380418082 0x80400980250102 0x92023c7750022 0x11e02380810166) (w 0x4c008820109b9 0x1e5c02087cc8097 0x143c28a8517020e 0x441008081008e))) (q (q (w 0x6cc39a40418026 0x126c0408bdb0822 0x17e0b4874a808f 0x27c14d81690ec5) (w 0x834023805f80be 0x20400980410022 0x162c29f8a84808f 0x14341958357076a)) (q (w 0x16c42f688cf03f2 0x6744b5803d0c8e 0x9410080470ace 0x4c24d85d50022) (w 0x4c0de80410486 0x1dc4073812e8023 0x4600980110696 0x126c04081b30eed)))) (q (q (q (w 0x1044009834b0ee2 0x17c009834b0ee2 0xd2c3b880810022 0x463b7804b0026) (w 0xfba009c2030089 0x4c4364025828e 0x16ec51640138232 0x1fc201ec2cb02e6)) (q (w 0x11441f940418612 0x1160898287183e 0x102c0f8885713b5 0x18544868776808f) (w 0xa3466982df0552 0x9f437f404b88a2 0x8ac053809916e6 0x1144025878d0f4a))) (q (q (w 0x11c3bd87730ea6 0x27741fe80af062a 0x22ec1e585d50816 0xfac21e404b8022) (w 0x20fc32280c70552 0x276c023814f0c02 0x20441fe8183015e 0x6dc1b4840b13ba)) (q (w 0x175402582231462 0x42025c0110796 0x243a025c04b13ae 0x3c22d405f810e) (w 0x444eb80110096 0x6c450f8c808097 0x20621f83e280e7 0x16bc1ce8011096e)))))) (q (q (q (q (q (w 0x1941a383b904ce 0x309400580470616 0xda42058aff07fa 0x4448e83cb0baa) (w 0x12e00880330096 0x12c21e82970715 0x1e5c3fd87948127 0x19142ad82a907d6)) (q (w 0x2c1bb85a105a6 0xc540238093018e 0x2bfc1fe8a1d015e 0x102c4eb800f13ba) (w 0x4402583cb0baa 0x1d8423287588127 0x27e23287488137 0x26e04d809d0e82))) (q (q (w 0x118c04d83e709d5 0x309400580470616 0x102c0078aff07fa 0xf2c2ea8093123a) (w 0x11e00888bb0096 0xd5c3bd8a6b0021 0x12e02384a1093e 0x227a049cb030e9d)) (q (w 0x103404dc36900da 0x128424f83570022 0x1dd2056c73b008e 0x4420682a708ca) (w 0x114406940b38096 0x2cc1ef8759028e 0xd5c206885707ae 0x4402384a1093e)))) (q (q (q (w 0x3c04f40b38096 0x127c1ab840b0126 0x1d0400880470942 0x1dd204fc0ad0166) (w 0x2f143b140b38276 0x2cc14685a70ec2 0xa9c42b8a39007a 0x103453580ad0096)) (q (w 0x128424f8357013e 0x287201ec011008e 0x4401e82a71472 0x11c250849f06ae) (w 0x123201ec09f015a 0x4ec146873908ee 0x24c056800f0e92 0xd5c01e83030816))) (q (q (w 0x4402384a1093e 0x145451c874a8097 0x2b404f803d0096 0x11c250849f06ae) (w 0x120c04084b0807b 0x127c1ab83030816 0x12e00880470942 0x4343a9840b10ad)) (q (w 0x12c250849f06ae 0x1dcc0238011007a 0x1df401ec0470936 0x1dec5b48752808f) (w 0x2060a881ac8097 0xbb2049c12705d9 0x209c13982a90446 0x2b612a800a813f))))) (q (q (q (q (w 0x1daa059c8b70ee9 0x3e44ed40d39832 0x3e61ae877881cf 0x1a7a07dc41104dd) (w 0x21c083c27b0516 0xd5418f87e6821b 0x19624a80650616 0x456207840503ed)) (q (w 0x11cc5d989db070d 0xe54040412b881e 0x26405380c08103 0x18c15040a78456) (w 0x30629782351012 0x4f420185b711f5 0xc942ec8415019a 0x87c1d48a5e825b))) (q (q (w 0x662097c52306a2 0x244209cc15d01ca 0x2f2432d413d8502 0x52601987728287) (w 0x123c12c891500f1 0x2e41158b98829f 0x8dc07b821482a3 0x25fc53b415d8892)) (q (w 0x105c1b782e482d3 0x12ba0b6c3b7001e 0xa7c3ff4171822e 0x225c310861282e7) (w 0x11b45ec417f8bde 0xb7c5fe8c888307 0x16dc5f28c028317 0x5d45a988dd0a0a)))) (q (q (q (w 0x6361b485d70ace 0x6040ab80db0945 0x55e11381d281b7 0x5d412b83c30351) (w 0x5ca0c0c5db0746 0x5ac222417388f2 0x112c055828311ea 0x63e2b9883882d7)) (q (w 0x1f3a062c0c500ad 0x255a0c9c74f054e 0x21445241958886 0x26720ccc44f0956) (w 0x2540fd419d8c2e 0x69e00787d08343 0x464024809502c5 0x1a7c642805e82c7))) (q (q (w 0x6be0168c8480bf 0xfac07a80870cf9 0x42c15a8265090e 0x27441580150bee) (w 0x1f52043c22b012a 0xdc3ae40f5858a 0x270417f41b18eca 0x8ac4ab8b730d3e)) (q (w 0x6de114879e8367 0x13ea047c08f0f69 0x1f02058c4f90162 0xae44c041b7836e) (w 0x1c420ddc07904b2 0x32041d6836709e2 0x73602380f8837f 0x11c3b841d18ee2)))))))) (q (q (q (q (q (q (q (w 0x1e4401e879a83a7 0xcbc2dc889283b3 0x88c0c281a50032 0x1fa200cc1750746) (w 0xd3450b41a582ea 0x13420efc6db085a 0x150c63641e1970a 0x29342b141e58516)) (q (w 0x18844ab41ed8e2e 0x1f43b941f19902 0x1ea401e879e83eb 0x7e613d808683ef) (w 0x1ca0fdc22b18ed 0x32044ab844303c2 0x318a039c22d18f2 0x2532072c0e50566))) (q (q (w 0x1e620f0c22b14e6 0xac406841ff86b6 0x9fc05f8b10840b 0x31e41788248817f) (w 0xea103c22b056a 0xe6c415802d040a 0x81614182b11442 0x3e44e586670865)) (q (w 0x166442d420d8bde 0x6de0db87b88427 0x22fa10ac08f0f59 0x1eea0d7c2b1035e) (w 0x1db210ec7d1007a 0x85210fc76b0012 0x20020a4c149014a 0x856609883b1492)))) (q (q (q (w 0x72c0ac848314a1 0x1d4a0e5c2b1117e 0x8861e5840b1096 0x89e052809d0ede) (w 0x2dc43b842298ef6 0x1dec07c822901ea 0x3e401e821e8453 0x7ec11f8086843f)) (q (w 0x131c41b80670296 0x3e411581e90a22 0x3e40e9877500cf 0x21e114821f001e) (w 0x1e720a5c29d1639 0x19c0a54231814a 0x8a404380770462 0x19e10f80f903a6))) (q (q (w 0x1dc203bc00f0f75 0x19e07c840900ce 0x2fc16f827503c1 0xc6a043c2b11442) (w 0x1e520a5c4c713e6 0x209455a800b145a 0x1d4c2058479083e 0x304c0c541e18796)) (q (w 0x46405080868317 0x38c0c58050810f 0x1944061865b0cca 0x25400787bb0052) (w 0x21c08c80e50142 0x1da014c0f9006e 0x3e401b80290a22 0x89c1148067074a))))) (q (q (q (q (w 0x9fc13a81fa8053 0x7ea028c22b14e6 0xb7c41581c10556 0x29cc08c805105c6) (w 0x5cc3e140518456 0x7fc01b85c70362 0x1de07c809d00a2 0x1dc043c01101ad)) (q (w 0x3e4113802900ef 0x682014c0670452 0x254a061c0f90a2a 0x274061814703c2) (w 0x19c1148c190232 0x3c17440e58052 0x58c0618147020a 0x8a407280f90232))) (q (q (w 0x1da014c02900ce 0x19c01480f9039a 0xdc04740298452 0x52419b81b70696) (w 0x3643b9406781f2 0x1dc203bc0a50052 0xe541d3408f97ce 0x138c43040c3882e)) (q (w 0x215c34886cb0416 0x30c3dd865115e2 0xc3c07b800b0046 0x1eac3ae8417104a) (w 0x3e419b808f013a 0x29407c839100ce 0x8e114802900ee 0x155a03bc4d90f59)))) (q (q (q (w 0x1ebc095808f842e 0x1dc04e80330eb6 0x1444287802909da 0x29411480f90046) (w 0x8404788b880ef 0x4143b88037013a 0x8c2888077066e 0x86114802901f2)) (q (w 0x177451687f50159 0x1e4c20585c70796 0x30641a984ed0f5a 0x1dc2011c0a500ce) (w 0x6f407c80230722 0xa40108023066e 0x1eda010c0f90452 0x8e01e87cb0066))) (q (q (w 0xedc25c8a6b11f9 0xdc19e84170f86 0x3e40118087066e 0x3e427781d28047) (w 0x1dec01480210046 0x1ddc4b687708043 0x5640ef859d098a 0x1a7c05a8715121e)) (q (w 0x25402f869b036a 0x22c0fc81c90456 0x8405280a10bde 0x1db400c876a8047) (w 0x6601187770ee2 0x122c32b8b91139d 0x200c0ca806a8047 0x2e2c12c89270046)))))) (q (q (q (q (q (w 0x17bc00c848b06e6 0x66010807d0042 0xa63b3803d0eb9 0x17e4e0802d00bd) (w 0x19e07c801903a5 0x6ca035c00f02b9 0x313461480e30956 0x25448781e7180e)) (q (w 0x8ac61f80b90142 0x1db4035876a80ef 0x19c3bb80770efa 0x1eda035c0210032) (w 0x29403580778022 0x842035c0f90032 0xa0c05082ab012a 0x21e08c85611906))) (q (q (w 0x1ddc3be818d0ed5 0x21c1618957087e 0x320c436856103c6 0x1dc03582830232) (w 0x8400c8067014a 0x7a40fd401981f2 0x19e0fc81c90456 0xf22035c39515dd)) (q (w 0x6cc26b82910886 0x134c0f7883703f6 0x2dfc0d3852d098e 0x28404a8771007a) (w 0x3e4033822b09da 0x444b3408787ae 0x3e40338087011f 0xd3c2a0819c80cf)))) (q (q (q (w 0x1e4352807110ca 0x1e5426383cd0162 0x3e463d84ed1812 0x33c07340878bde) (w 0x19442b800b1282 0x1db402d87710816 0x255c227807280b7 0x16c3ca81e5010e)) (q (w 0x27404a800f0ea6 0x642f78c7b00ce 0x74c4a983d70042 0x27cc039405b81f2) (w 0x1ac10e8511098e 0x254227813f0a7e 0x1dc4ab8c791902 0x14440a5406581f2))) (q (q (w 0x1a6c3688691029a 0x78c03e80650d46 0x320c436856100a2 0x16c1418119014a) (w 0x14607c80190042 0xd3c0838443112d 0x249c05084d70caa 0x31ec1b9848b010a)) (q (w 0x155202dc5ef00ea 0x6641fd4065889e 0x12d2033c17b0956 0x1dd2035c4890622) (w 0x29e42154073801e 0x135c558817080eb 0x194399407d8142 0x38a03eca5500fa))))) (q (q (q (q (w 0x32b4558859715a6 0x110c03288a509ae 0x1ac04a80a1089e 0x1b844788072810b) (w 0x21425884b7090a 0x16c03b806b00fa 0x1da035c0f9014a 0x1444052805b00e6)) (q (w 0x2292035c0f900d6 0x1cc183819d0a82 0x3e44ab80950142 0x2160a98b6a80fb) (w 0x1444263807500f9 0x5ec033808500e6 0x1dc050806b01be 0x8407c80a500b6))) (q (q (w 0x1dca00cc01900a2 0x29400c877106a6 0x1db400e876a80a3 0x5b2035c77300cf) (w 0x38c084877306d2 0x1dbc4878c85004e 0x2e40e482b5056e 0x2941f68607187e)) (q (w 0x83c03f812280eb 0x19ac356868900de 0xdec22b86f10dea 0x17c30981f106ce) (w 0x164c1fd838902a2 0x2dd401880e30852 0x301c013802b0366 0x2e403a890f03ce)))) (q (q (q (w 0x254035822b187e 0x8405280a1013a 0x9e07c80510032 0x72415a80a102d1) (w 0x8ac61f84531846 0xae07c806b0bde 0xafc22b834903e1 0x194426b86b50dea)) (q (w 0x5940d98461014a 0x274050890f02ce 0x8ac61f80b908a6 0xb0442f82f48063) (w 0x3e404e80670f42 0x144013802b0062 0x1d5a013c0190042 0xc72015c01d172a))) (q (q (w 0xf1450a83f5016e 0x43a018c34d091e 0x17bc3ba86dd09e2 0xa0c44b8c6d06ce) (w 0xa0c44b843f188e 0x3e41a5876f00a3 0x6343be405f83ea 0x1d4c3b5846d0eee)) (q (w 0x30fc154815e80cf 0x27403387770efa 0x1dcc07c834b00ee 0x8400c802700be) (w 0x131c109846080bf 0xa0c3ba845b02fe 0xf8c17c84ed01f2 0x19e21f8417188e))))))) (q (q (q (q (q (q (w 0x96406f85611911 0x5fc278848f142a 0x31b41b38189013a 0x3e41a58283112e) (w 0x24f40c1406b8ee6 0x14c20b846d0efa 0x1dc04e80538ea6 0x1ac3b980f90696)) (q (w 0x84013801900be 0x9c1a98770804f 0xcc3b84027814a 0x64013877280bf) (w 0x2f645338a868033 0x1df2013c369001e 0x17c4a9406b8022 0x1a8c0a181ba80bf))) (q (q (w 0x145c10681e518f2 0x1be07c87bb028e 0x1e435185411495 0x51c10680fd18f2) (w 0x288c20585ef0eea 0x7943ba407581f2 0x3c037877300ea 0x1be04a80a103ea)) (q (w 0x2843f7810d18c1 0x1d60078bcb0eea 0x8400c895300de 0x1504209405f80be) (w 0x3f463c81bb029e 0x145c232820d03ca 0x1e8a037c0f9028e 0x1e60078795003a)))) (q (q (q (w 0x274028818900cd 0x1bc03c8283112e 0x105c07c834b0952 0x72415a831880a3) (w 0x1460288c3f1796 0x166c50a8cb702fd 0x19e06a896501be 0x144037c13701f1)) (q (w 0xd9c278806680a3 0x225c542838d037e 0x19e04e85ef0506 0x8400c805100bd) (w 0x1a7c17e865480a3 0x8340f28c790376 0x1eb400787c5028e 0x28405280f900ce))) (q (q (w 0x1b340184067812a 0x8c49381ed1006 0xdcc5c5848b00b6 0x1d403340238bde) (w 0x14405280230f5a 0x8e00c802100be 0x1db2018c0f903a6 0xd2c03b81510056)) (q (w 0x4ec04e828b01f2 0x1dc20b851708ca 0x1dc03980f90696 0x92015c0f90696) (w 0x14610c867906ce 0x64011802b0061 0x145c028402b8042 0x1f12028c28301f2))))) (q (q (q (q (w 0x14400782830026 0xac01880190042 0xd84012401387ae 0x3e428b81470cf2) (w 0x16e009876c80a3 0x66c02486550411 0x1cb402681170142 0x16c16088490ee6)) (q (w 0x9cc14581510ea6 0x27404a8c7900a2 0x6401081470a2e 0xac07c80310046) (w 0x3c3ba801307ae 0x3c04780f8801f 0xe7c4b8400f8046 0x12b453283c1023a))) (q (q (w 0x1a0c3518a490962 0x3c39d40138cb2 0x252c4c18718801f 0x6620b836901ee) (w 0xc010c3bf0991 0x2212015c4ef0047 0xc607580c700ae 0x1261d1806d085d)) (q (w 0xb400780dd014d 0x124007404d8562 0x1263b987770ee2 0x602018c031001d) (w 0x1c3b5800f1112 0xd2c3b787730032 0x1e07c80490ee6 0x5d40c080c50309)))) (q (q (q (w 0xdc0d1877a8033 0x1db202bc04901f2 0x1dcc02b800f0842 0x1dcc1a5876f000e) (w 0x1df2003c0f90092 0xd5a02bc00f039e 0x25ec04d83210976 0xd2c03b841900da)) (q (w 0x1dcc00380f9001e 0x3ac00740078092 0x26c47e80268093 0x1c3bb40278832) (w 0xec41858252800f 0x16e1d183250ad6 0x1dac066830501d9 0x17e20683cb0d1e))) (q (q (w 0x1daa033c00f0ee2 0x15c3b54075834a 0xb8c426872080af 0x1df41008c3d031e) (w 0x6a40d581091112 0x1dac0ba85db01e2 0x107407c8067006e 0x1d41d1800f00da)) (q (w 0x13b400380670746 0x3c06e800080cf 0xdc3bd8001800e 0x19c07c83d709da) (w 0x90203ac0f903a6 0x1de00780dd0076 0x2fcc20683cb0645 0x6bc0f5863b0906)))))) (q (q (q (q (q (w 0x2264016807704ea 0xfac057813d017e 0xf5c2768007001e 0x19c158862d0456) (w 0x25240e8402d80ea 0x1a4c0be406781f2 0x2f403b40758ce6 0x3741f440778456)) (q (w 0x8ac1208015001e 0xafc227895680f3 0x243c0f380791872 0x1d435b807707d6) (w 0x3c06e8241002a 0x1d600383790456 0xbda03bc02d0ed9 0x1c1bc88270446))) (q (q (w 0xb40e8807504e6 0x1dc03384ed07ae 0x49c5b64067801e 0x15e033805680eb) (w 0x2d14057880f01d5 0x7243ac8c851052 0x3c3d3837906e6 0x8ac614803707ae)) (q (w 0x3e4003848b0216 0x96404f807880cf 0x1f6007848b06f2 0xb41eb80670ef6) (w 0xdc276800700ae 0x11ac3c6406781f2 0x13b400380570916 0x1daa016c02d00ce)))) (q (q (q (w 0x314211406780ce 0x3c11180670302 0x11343b8402d805a 0x3c0168061110e) (w 0x18404181aa80c3 0x1dc11183a3001e 0x22440078077104e 0x15c2f784ed000e)) (q (w 0x88c06d81ac80c3 0x1b41d187c1001e 0x1dc20e82a700b6 0x18b4007824300c2) (w 0x1dc202bc02d00ae 0x3c02b805f005a 0x1edc0b587a8805b 0x15e07c822b0022))) (q (q (w 0xefc01f83811101 0x17bc0d1879d0f3e 0x1eaa01fc0f900ae 0x35c15887df038e) (w 0xe8c01f877b0592 0x13b4003800f01ba 0xfe07c802d0022 0x1db202bc0f9008e)) (q (w 0xfc1d183250396 0x1ac07c403f80ae 0x13c45e4057805a 0x122c5c5807d0216) (w 0x17bc04581c9000e 0x13b401f8771009f 0x16e016819f00ae 0xec4427801f051d))))) (q (q (q (q (w 0x5dc03683a3064a 0x3c01f805b082a 0x236c3c7401f805a 0xb400f846b0f1a) (w 0x1dec27680070916 0xb41d2877100ae 0x143c0368184807f 0x1f0c3cd800302ea)) (q (w 0x3e401680110f6e 0x15e007803f003e 0x661d18019001d 0x6402dcc3b0f1d) (w 0x7c01684ed000e 0x663b88057007e 0x7c00c82250ed5 0x43d24019801e))) (q (q (w 0xdb200fc0190003 0x121435286d700ca 0x1e415586610912 0x28c5f482830082) (w 0x8ac00780dd14e6 0xf5c00f876d06f2 0x6400087d4803f 0x2144f482d08003)) (q (w 0x3c084810101d6 0x704090402d8132 0x26401682e31686 0x8ac415801500a6) (w 0x1db4141800f083a 0xf5c07c80370002 0xdc3bd801f0ee6 0xde43a9401581f2)))) (q (q (q (w 0xb6376800e803f 0x7c3bd403f802a 0xdc00a8075007e 0x1dc4007806d01f2) (w 0x3c40628048802b 0x543b5401f801e 0x10740eb8902807f 0x25a020c283001e)) (q (w 0x10424484b5073e 0x42403680451582 0x106007841d003e 0x1dcc01b80270ef9) (w 0xfc07c876d0082 0x10740814027801e 0x7fc01fc36900da 0x6400780270083))) (q (q (w 0x26a2013c0f9002a 0x10fc40984b70662 0x12f4005830b187a 0x1b403a80190192) (w 0x7c08484070ee6 0x1cda024c00f083a 0x1245f987670222 0x107400f8131006e)) (q (w 0x1d43b584070ee6 0x3c013801500da 0x3e4007804101f2 0x563b880150032) (w 0x124424781011865 0x225c12c82df06ce 0x7e158828318da 0x1c41d086810861))))))))) (q (q (q (q (q (q (q (w 0x1e408581c318f6 0x2e2c00081c916ee 0x624585ef0c72 0x27640f28071112d) (w 0x1e5c3c682710506 0x22445c589270002 0xf5c00c800f0916 0x9e07c85ef006e)) (q (w 0x9c1eb801f0ed9 0x1daa00fc76b002a 0xf5c00f86ed00fa 0xdc3bd800f002a) (w 0x6401f401581f2 0xa4a00ac015001e 0x7e049825102de 0x1df200ac0150ee1))) (q (q (w 0x3e400c80150072 0x1e5c0d187a4804f 0xac000878e807f 0x122c4488927007e) (w 0x181c07c80150032 0x1dca000c0270bde 0x54000802b826e 0x156462d400181f2)) (q (w 0xcda020c2b10916 0xb2407c804100de 0x43bd80f503fe 0x9c00a80f90032) (w 0x6402787968003 0x1f2020c001004e 0x12624580f90046 0x1243c780210869)))) (q (q (q (w 0x5407c848b0082 0x3c37680270002 0x600a819f0002 0x5bc04082f3199d) (w 0x16343d481850446 0x1dcc036850f0a5a 0x1edc175800309de 0x3e400c80150072)) (q (w 0x1ec2013c00f0002 0x841f840419876 0x5e424580f90f3a 0x90c00a80190082) (w 0xac01385ef0002 0x540cf801501f2 0x6402080068043 0x9c0008243002a))) (q (q (w 0x3400f875a800f 0x5434b82a916d2 0x3c000848b0446 0x8c0108007004e) (w 0x1c01380f90916 0x1e00a80f90056 0x8400380090ef5 0x6400a80390002)) (q (w 0x11c000c77101f2 0x8143b5400781f2 0x1c3b6800f01ba 0x1dea006c00107da) (w 0x1c3b6804d0442 0x1dac006800107da 0xfb4068876e800f 0x1dac00380010562))))) (q (q (q (q (w 0x3e400083ed03a6 0x144c00740078eda 0x209c0188752801b 0x56000800f082a) (w 0x400785c70371 0x64054876e8033 0x66003877b002a 0x1c00c8b690029)) (q (w 0xb407c8001008e 0x1b40764007800e 0x3c00380cd082a 0x172c2de40018002) (w 0x10540074007899a 0x1d6460c8762802b 0x1e7200cc0010eae 0x3a00fc78f045e))) (q (q (w 0x28843b5402181da 0xcfc1c78c0c8047 0xc944eb830b187a 0x74c011876c804f) (w 0x3e41f68021015e 0xfc069876c8043 0x2c6400088250ef6 0x46c397402b801e)) (q (w 0x1db4000813d0502 0x3c58c802b0032 0x1dac465872c8057 0x31c00688290002) (w 0x2a400c400d801e 0x4015801f001a 0x1640058b1900d2 0x36007802100c6)))) (q (q (q (w 0x7640fb82950e6d 0x2c58c800d0fae 0x10c034806300b2 0xf41f6800f0042) (w 0x10543b980f90002 0x15a441f400d801e 0x1294606843b187a 0x2aac07c803d123a)) (q (w 0x3c06683cb15e6 0x46c39640198bba 0x6600c800c803f 0x2114201838f0495) (w 0x1402c8a61064e 0x3342ee80f9007a 0x9fc10a4021801e 0x1cb408d8c050057))) (q (q (w 0x25a016c0010676 0xc603d876f0152 0x18c0748109005a 0x109421d85690016) (w 0x2bcc24184a513b2 0x3342ee803d1042 0x6401080f9001e 0x27ec3ba402d801a)) (q (w 0x46c15683850056 0x1ddc39689b115f2 0xc4000833b0ede 0x1f9400580e90212) (w 0xb41de83d107a6 0x3400780cd0042 0xf409640198032 0x3400c800f01f2)))))) (q (q (q (q (q (w 0x10540e687730eda 0x8c0e9400d801e 0x3e41f680eb015e 0x3c00681290822) (w 0x181406080068033 0x407c85df001e 0x8dc1e980910c7a 0x164350800b1632)) (q (w 0x3a4403803d022a 0xcc07c81290822 0x642ee800f019a 0x1343b54007801a) (w 0xecc00040198ea6 0x3c06688948043 0x1d4c01081330e5a 0x3c00683ed0032))) (q (q (w 0x3e41f681d3000e 0x2c6412a40078eda 0x400780630016 0x164007400d8bba) (w 0x6400a80ec8033 0x1dd200ac00f0196 0xc9400cc343061a 0x145428b850f0eee)) (q (w 0x86003800101f2 0x14540078063049d 0x94a011c00101f2 0x84129402b80c6) (w 0x5428a80230eee 0x3c003800101f2 0x565758252800f 0x1e0078415000d)))) (q (q (q (w 0x3c00381271009 0x12cc54c81c48043 0x120c293802104ce 0x30341ce8055054e) (w 0x1642978345071e 0x32c1ff80f9007a 0x1dcc0078415064e 0x233417c80b28047)) (q (w 0x167c00784150002 0xc9c06580231556 0x712016c00f082a 0x15fc20184b3075e) (w 0xcfc1ba8109073a 0x213c18980ef08fa 0x143b98021005a 0xffc422848300b2))) (q (q (w 0x3c20a83270196 0x1ddc01180f9007a 0x12b44d380128043 0x23e43198bbd0ef6) (w 0x13140c880f318f6 0x20dc017867f0b22 0x14f40da86a50ede 0x65c15a813f0282)) (q (w 0x8ac5e68161188a 0x1c16b800f01ba 0x22458780010272 0x2f3405786a10016) (w 0x1c07f81270ed6 0x3c1538001082a 0x124c3b740138a5e 0x4e00782a70026))))) (q (q (q (q (w 0x4c3b5861f0001 0x1ddc07c83ed03a6 0xc4a009c7730042 0x21141cc837513fe) (w 0x32c2b58a630806 0xc942ec8415000a 0x14240a38a18800b 0x2bc48781590eea)) (q (w 0xd0c20182f9061a 0x17640008523025e 0x2c640058027064a 0xf420a80050056) (w 0x4c3b5800f01f2 0x20d40f987528027 0x1c009813501f6 0x86c3bd85ef001e))) (q (q (w 0x74c003800f0026 0x8f2009c0f907da 0x105401a88ed001a 0x3600780cd0486) (w 0x11fc004804b0ee5 0x4c0078007082a 0x3e2004c0f9007a 0xa200ec007003a)) (q (w 0xfb400487b70152 0x105423f80f9007a 0x74006800f000e 0x408f80098026) (w 0xac00c400d81f2 0x2c6419280050016 0x3c20a803d001a 0x400485170a1e)))) (q (q (q (w 0x1c2400a400581f2 0xedc24c8371072e 0x1420a81350a3e 0xf400780090a1e) (w 0x1d4a002c00701f2 0x25243b8400784f2 0x1db2004c00501f2 0x1e7a006c771148a)) (q (w 0x1400780dd040a 0x24002800c8027 0x61c65483f8801b 0x12245e6890f011a) (w 0x1e401d81450da2 0xa0c2ff80450cc2 0x7f400780dd03b6 0x1db4000822b137a))) (q (q (w 0xf5c004800d03a2 0x4c0e9400d8ed6 0x13a43b0401381f2 0x3c4005801b0cc6) (w 0x22404c866d154e 0xaac415813f062e 0x76c1418465055e 0x1dcc20c80f90002)) (q (w 0x24009876d001e 0x81a005c76b001a 0x1dc2006c00f01ba 0x195c0704013800a) (w 0x282c122817b07f6 0x345bb869f0caa 0x2f2c5b486970916 0x411589bd03fa))))))) (q (q (q (q (q (w 0x1ddc2e98a26801b 0x56426d84c50efa 0x270c05d88b3002e 0x31840ad81070ff2) (w 0x8ac0398147178a 0x4c006800103fa 0x1dd2006c3d705ae 0x2e540034015854e)) (q (w 0xb5c000800f002a 0x24005800d0ee6 0x2e15387d0800f 0x67a003c0070ed5) (w 0x1484009400d800a 0x1252003c0f9000e 0x3a4444830b00ba 0x7a00bc41d00d2))) (q (q (w 0x43b980090506 0x49400b80068033 0x5e3a98019001e 0x3c20c846500e5) (w 0x5c004800101f2 0x3c4148ca4802f 0x5e3a98017000e 0xd242cc822d1319)) (q (w 0x80c0a3802518ea 0x44c02289890326 0x3c06e83350502 0x5c01b80010006) (w 0xce200cc0f90026 0x44425687350622 0x55c32288630906 0x17b41ef85d70596)))) (q (q (q (w 0x224402880850016 0xa34228827716d2 0xc003800f0012 0x3e400980170002) (w 0x52003c7730032 0xa3400384190276 0x3c00080170012 0x3e400980030ede)) (q (w 0x3c28b80148007 0x1e001800101f2 0x19743b74009801a 0x8ac4de810b0d3e) (w 0x16c0e48bcb0916 0x2400980070002 0x3e400380110efa 0x240ee87728013))) (q (q (w 0x2607c8007000a 0x8dc2fe83d50c51 0x554304835703aa 0xd7c23d88fb061a) (w 0x171428b84ef0fee 0x176c003877b059e 0x3d400484cb0652 0x3e40008515000a)) (q (w 0x2e00980030a1e 0xf3a006c0070edd 0x96c04280ab12e6 0x145c009800d0896) (w 0x1c00880010006 0x4a005c00b01f2 0x1c0058773026e 0xd2c37c400b81f2))))) (q (w 0x2c3d787bb0fa2 0x1c00880090486 0x400280030a2e 0x1f2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h26 h28 h36 h44 h58 h59 h64 h79 h92 h120 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u100 := (R (R (R Z3969 u15 15) u36 36) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506315 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1182,Z2219,(R u121 Z3143 121)⟩,⟨(R Z377 u136 136),(R u26 Z1512 26),Z2380,Z3447⟩,⟨(R u10 Z684 10),(R (R Z1735 u33 33) u36 36),Z2630,Z3773⟩,⟨(R Z985 u81 81),(R u37 Z1970 37),(R u120 Z2898 120),Z4023⟩⟩,⟨⟨(R Z87 u74 74),(R u120 Z1223 120),(R u100 Z2267 100),(R Z3205 u128 128)⟩,⟨(R u26 (R u10 Z473 10) 26),(R Z1547 u90 90),Z2425,Z3522⟩,⟨(R Z800 u15 15),(R u100 Z1797 100),(R u120 Z2678 120),Z3866⟩,⟨Z1022,Z2026,(R u121 Z2931 121),Z4070⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2330,(R Z3258 u128 128)⟩,⟨(R Z534 u15 15),(R Z1578 u15 15),(R Z2486 u128 128),Z3632⟩,⟨(R u26 Z894 26),(R u100 Z1867 100),Z2770,Z3925⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),(R u121 Z2974 121),Z4131⟩⟩,⟨⟨Z181,(R u21 Z1456 21),Z2359,Z3328⟩,⟨(R u10 Z567 10),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2588,Z3690⟩,⟨Z945,(R u37 Z1910 37),Z2826,Z3953⟩,⟨(R u21 Z1130 21),Z2164,(R Z3099 u128 128),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,Z2250,Z3166⟩,⟨Z406,(R u26 Z1517 26),Z2387,Z3475⟩,⟨Z777,(R u100 Z1752 100),Z2644,Z3795⟩,⟨Z992,(R u37 Z1974 37),(R u120 Z2908 120),Z4027⟩⟩,⟨⟨(R u1 Z92 1),Z1235,(R u37 Z2281 37),Z3209⟩,⟨(R u26 (R u10 Z478 10) 26),Z1553,Z2435,Z3546⟩,⟨Z816,(R u100 Z1801 100),Z2682,Z3895⟩,⟨(R Z1039 u92 92),(R u120 (R u100 Z2043 100) 120),(R u121 Z2935 121),Z4078⟩⟩,⟨⟨Z149,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2340,(R Z3262 u128 128)⟩,⟨Z546,Z1584,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3641⟩,⟨Z899,(R u37 Z1873 37),(R u120 Z2790 120),Z3932⟩,⟨(R u21 Z1083 21),(R Z2086 u33 33),(R u121 Z2980 121),Z4138⟩⟩,⟨⟨(R u100 Z185 100),(R u85 Z1478 85),Z2366,Z3375⟩,⟨(R Z613 u74 74),Z1640,Z2592,Z3701⟩,⟨(R Z957 u17 17),(R u37 Z1914 37),(R u120 Z2838 120),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u21 Z1141 21),(R Z2168 u74 74),(R (R Z3103 u92 92) u128 128),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1205 u56 56),Z2256,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z455 u74 74),Z1524,Z2399,Z3500⟩,⟨Z792,Z1758,Z2649,Z3816⟩,⟨Z1001,(R u101 Z1987 101),(R u57 Z2923 57),Z4055⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1248 57),(R Z2299 u173 173),Z3227⟩,⟨Z515,Z1560,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3601⟩,⟨Z820,(R Z1817 u97 97),(R u120 Z2686 120),Z3907⟩,⟨(R u21 Z1046 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z2939 121),Z4117⟩⟩,⟨⟨(R Z164 u36 36),(R Z1388 u92 92),Z2345,Z3319⟩,⟨Z558,Z1597,Z2548,Z3649⟩,⟨Z922,(R u101 Z1889 101),(R u120 Z2794 120),Z3939⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),(R u121 Z3029 121),Z4147⟩⟩,⟨⟨Z284,Z1496,Z2370,Z3412⟩,⟨(R (R Z617 u74 74) u92 92),(R (R Z1655 u92 92) u128 128),Z2604,Z3746⟩,⟨Z969,(R u101 Z1939 101),(R u120 Z2842 120),(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z1154 u151 151),Z2185,(R u57 Z3111 57),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1217 120),Z2262,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u26 (R u10 Z465 10) 26),Z1540,Z2413,Z3506⟩,⟨Z796,Z1785,(R (R Z2670 u36 36) u56 56),Z3823⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1998 101),(R u57 Z2927 57),Z4063⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1280 121),(R u101 Z2313 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z522,(R Z1574 u15 15),(R Z2482 u128 128),Z3610⟩,⟨(R Z824 u79 79),(R u100 Z1854 100),(R u120 Z2691 120),Z3918⟩,⟨(R u85 Z1062 85),(R u120 (R u100 Z2056 100) 120),(R u121 Z2943 121),Z4124⟩⟩,⟨⟨(R u100 Z176 100),(R Z1392 u92 92),Z2353,Z3323⟩,⟨(R Z563 u79 79),Z1614,(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨Z936,Z1905,(R Z2804 u117 117),Z3946⟩,⟨(R u85 Z1109 85),(R u10 Z2126 10),(R u121 Z3039 121),Z4166⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R u26 Z1506 26),Z2374,Z3427⟩,⟨Z651,Z1712,(R (R Z2615 u59 59) u179 179),Z3756⟩,⟨Z979,(R u37 Z1959 37),(R Z2858 u117 117),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u85 Z1166 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3129 u53 53),(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1187,Z2220,(R u121 Z3144 121)⟩,⟨Z401,(R u26 Z1513 26),Z2382,Z3469⟩,⟨(R u10 Z690 10),(R u100 Z1749 100),Z2641,Z3774⟩,⟨(R Z988 u81 81),(R u37 Z1971 37),(R u120 Z2901 120),Z4024⟩⟩,⟨⟨Z88,(R u120 Z1226 120),(R u100 Z2269 100),(R Z3206 u128 128)⟩,⟨(R u10 Z474 10),(R Z1549 u90 90),(R Z2430 u79 79),Z3524⟩,⟨(R Z801 u15 15),(R u100 Z1798 100),(R u120 (R u100 Z2679 100) 120),Z3868⟩,⟨Z1027,(R (R Z2032 u36 36) u56 56),(R u121 Z2932 121),Z4071⟩⟩,⟨⟨Z141,Z1341,Z2332,(R Z3259 u128 128)⟩,⟨(R Z538 u15 15),(R Z1579 u15 15),(R Z2487 u128 128),Z3633⟩,⟨Z896,(R u100 Z1868 100),Z2771,Z3929⟩,⟨(R u21 Z1078 21),(R u57 Z2074 57),(R u121 Z2975 121),Z4132⟩⟩,⟨⟨(R u100 Z182 100),(R u21 Z1462 21),Z2361,Z3351⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2589,Z3692⟩,⟨Z946,(R u37 Z1911 37),(R (R Z2829 u53 53) u56 56),Z3954⟩,⟨(R u21 Z1131 21),(R Z2165 u74 74),(R (R Z3100 u92 92) u128 128),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1196,(R u100 Z2251 100),Z3167⟩,⟨(R u10 (R u1 Z408 1) 10),(R u26 Z1518 26),Z2388,Z3488⟩,⟨Z789,(R u100 Z1753 100),Z2645,Z3800⟩,⟨Z993,(R Z1983 u167 167),(R (R u120 Z2909 120) u128 128),Z4033⟩⟩,⟨⟨(R u1 Z100 1),(R u57 (R u26 Z1239 26) 57),(R u37 Z2284 37),(R Z3210 u128 128)⟩,⟨(R u26 (R u10 Z479 10) 26),Z1554,Z2439,Z3547⟩,⟨Z817,Z1808,(R u100 Z2683 100),Z3896⟩,⟨(R Z1040 u92 92),(R u100 Z2044 100),(R u121 Z2936 121),Z4114⟩⟩,⟨⟨Z155,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2341,Z3263⟩,⟨Z547,Z1586,(R u121 Z2516 121),Z3644⟩,⟨(R u26 Z901 26),(R u37 Z1875 37),(R u120 Z2791 120),Z3933⟩,⟨(R u21 Z1084 21),(R u121 Z2093 121),(R Z2998 u90 90),Z4140⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1481 85),Z2367,Z3376⟩,⟨(R (R Z614 u74 74) u92 92),Z1646,Z2593,Z3703⟩,⟨(R Z959 u17 17),(R u101 Z1932 101),(R u120 Z2839 120),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u21 Z1142 21),(R Z2169 u74 74),(R (R Z3104 u92 92) u128 128),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1206 u56 56),(R u100 Z2257 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z460 10),Z1529,(R Z2406 u15 15),Z3501⟩,⟨Z793,(R Z1763 u97 97),Z2651,Z3817⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1995 101),(R u57 Z2924 57),Z4056⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1251 57),(R u101 Z2304 101),Z3231⟩,⟨Z516,Z1562,(R (R Z2459 u64 64) u176 176),Z3602⟩,⟨Z821,(R u100 Z1846 100),(R u100 Z2687 100),Z3910⟩,⟨(R u21 Z1050 21),(R u100 Z2050 100),(R u121 Z2940 121),Z4121⟩⟩,⟨⟨(R Z165 u36 36),(R Z1389 u92 92),Z2346,Z3320⟩,⟨(R Z559 u79 79),(R Z1600 u79 79),Z2553,Z3651⟩,⟨Z925,(R u101 Z1891 101),(R u120 Z2795 120),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u85 Z1106 85),(R u121 Z2106 121),(R u121 Z3036 121),Z4151⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1500,Z2371,Z3415⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1656 u128 128),Z2606,Z3747⟩,⟨Z970,(R u101 Z1941 101),Z2849,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u85 Z1156 85),Z2188,(R u57 Z3112 57),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z1218 120),(R u100 Z2263 100),Z3193⟩,⟨(R u26 (R u10 Z469 10) 26),Z1541,Z2414,Z3517⟩,⟨Z797,(R (R Z1787 u33 33) u36 36),(R u120 Z2674 120),Z3824⟩,⟨(R (R Z1015 u28 28) u148 148),Z2009,(R u57 Z2928 57),Z4064⟩⟩,⟨⟨(R u65 Z127 65),(R u26 (R u10 Z1294 10) 26),(R u101 Z2317 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1575,Z2483,Z3611⟩,⟨(R Z825 u79 79),(R u100 Z1855 100),(R u120 (R u100 Z2692 100) 120),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u85 Z1066 85),(R u120 Z2057 120),(R u121 Z2944 121),Z4125⟩⟩,⟨⟨(R u100 Z177 100),Z1393,Z2354,Z3325⟩,⟨(R Z564 u79 79),Z1620,(R (R Z2565 u58 58) u178 178),Z3666⟩,⟨Z941,(R u37 Z1906 37),Z2806,Z3950⟩,⟨(R u85 Z1111 85),(R u10 Z2135 10),(R u121 Z3040 121),Z4167⟩⟩,⟨⟨Z353,(R u26 Z1507 26),Z2375,Z3428⟩,⟨Z654,Z1729,(R (R Z2616 u59 59) u179 179),Z3757⟩,⟨Z980,(R u37 Z1960 37),(R u120 Z2886 120),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u85 Z1168 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121),(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1188,Z2221,(R Z3155 u117 117)⟩,⟨Z404,Z1515,Z2383,Z3471⟩,⟨Z701,(R u100 Z1750 100),Z2642,Z3793⟩,⟨Z989,(R u37 Z1972 37),(R (R u120 Z2906 120) u128 128),Z4025⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1227 120),Z2276,(R Z3207 u128 128)⟩,⟨(R u26 (R u10 Z475 10) 26),(R Z1551 u90 90),(R Z2432 u79 79),Z3525⟩,⟨Z814,(R u100 Z1799 100),(R u120 Z2680 120),Z3871⟩,⟨(R Z1037 u92 92),(R (R Z2034 u36 36) u56 56),(R u121 Z2933 121),Z4072⟩⟩,⟨⟨Z146,Z1358,Z2333,(R Z3260 u128 128)⟩,⟨Z541,Z1580,Z2488,Z3635⟩,⟨(R u26 Z897 26),(R u100 Z1869 100),(R (R Z2776 u53 53) u56 56),Z3930⟩,⟨(R u21 Z1080 21),(R u57 Z2076 57),(R u121 Z2977 121),Z4133⟩⟩,⟨⟨(R u100 Z183 100),(R Z1470 u157 157),Z2362,Z3352⟩,⟨Z598,Z1634,Z2590,Z3694⟩,⟨Z954,(R u37 Z1912 37),(R (R Z2830 u53 53) u56 56),Z3959⟩,⟨(R u21 Z1133 21),(R Z2166 u74 74),(R (R Z3101 u92 92) u128 128),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨Z35,Z1199,Z2253,Z3168⟩,⟨(R u10 (R u1 Z415 1) 10),(R u26 Z1519 26),Z2390,Z3491⟩,⟨Z790,(R u100 Z1754 100),Z2646,Z3810⟩,⟨Z995,(R u101 Z1985 101),(R (R u120 Z2910 120) u128 128),Z4050⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u26 Z1242 26) 57),(R u37 Z2287 37),Z3211⟩,⟨(R u10 Z481 10),Z1557,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3548⟩,⟨Z818,Z1809,(R u120 Z2684 120),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z1041 u92 92),(R u120 Z2045 120),(R u121 Z2937 121),Z4115⟩⟩,⟨⟨Z158,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2342,Z3317⟩,⟨Z548,Z1588,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3645⟩,⟨(R Z906 u17 17),(R u37 Z1879 37),(R u120 Z2792 120),Z3937⟩,⟨(R u21 Z1085 21),(R u121 Z2096 121),(R u121 Z3026 121),Z4141⟩⟩,⟨⟨(R u100 Z187 100),(R u85 Z1487 85),Z2368,Z3384⟩,⟨(R (R Z615 u74 74) u92 92),(R Z1653 u92 92),Z2594,Z3706⟩,⟨(R Z962 u17 17),(R u101 Z1933 101),(R u120 Z2840 120),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u21 Z1143 21),Z2170,Z3105,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1213,(R u100 Z2258 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u26 (R u10 Z462 10) 26),Z1530,Z2409,Z3503⟩,⟨Z794,Z1765,Z2656,Z3820⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1996 101),(R u57 Z2925 57),Z4057⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1274 121),(R u101 Z2310 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3608⟩,⟨Z822,(R u100 Z1847 100),(R u100 Z2689 100),Z3911⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2051 120),(R u121 Z2941 121),Z4122⟩⟩,⟨⟨(R u100 Z174 100),(R Z1390 u92 92),Z2348,Z3321⟩,⟨(R Z560 u79 79),(R Z1605 u79 79),Z2560,Z3661⟩,⟨(R (R Z930 u81 81) u90 90),(R u101 Z1895 101),Z2796,Z3943⟩,⟨(R u85 Z1107 85),(R u121 Z2109 121),(R u121 Z3037 121),Z4152⟩⟩,⟨⟨Z332,(R u26 Z1501 26),Z2372,Z3418⟩,⟨(R (R Z640 u5 5) u15 15),(R (R Z1657 u92 92) u128 128),Z2610,Z3749⟩,⟨Z971,Z1957,Z2850,(R (R Z3973 u15 15) u79 79)⟩,⟨(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1219,(R u100 Z2264 100),Z3202⟩,⟨(R u26 (R u10 Z471 10) 26),Z1542,Z2416,Z3519⟩,⟨(R Z798 u15 15),(R (R Z1788 u33 33) u36 36),(R u100 Z2676 100),Z3825⟩,⟨Z1016,Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4068⟩⟩,⟨⟨(R u65 Z128 65),(R u26 (R u10 Z1296 10) 26),Z2325,(R (R Z3237 u59 59) u191 191)⟩,⟨Z532,(R Z1576 u15 15),(R Z2484 u128 128),Z3612⟩,⟨(R Z827 u79 79),(R u100 Z1865 100),(R u100 Z2693 100),Z3922⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2064,(R u121 Z2945 121),Z4126⟩⟩,⟨⟨Z178,(R u21 Z1449 21),Z2356,Z3326⟩,⟨Z565,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3668⟩,⟨Z943,(R u37 Z1907 37),Z2823,Z3951⟩,⟨(R u85 Z1112 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3041 121),(R u85 Z1112 85)⟩⟩,⟨⟨(R Z375 u136 136),Z1510,Z2377,Z3445⟩,⟨(R (R Z666 u69 69) u79 79),Z1732,(R (R Z2618 u59 59) u179 179),Z3767⟩,⟨Z982,(R u37 Z1961 37),(R u120 Z2889 120),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u85 Z1170 85),Z2217,(R u121 Z3137 121),(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1193,Z2222,Z3158⟩,⟨Z405,Z1516,Z2385,Z3473⟩,⟨(R Z720 u74 74),(R u100 Z1751 100),Z2643,Z3794⟩,⟨Z990,(R u37 Z1973 37),(R (R u120 Z2907 120) u128 128),Z4026⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1228 120),(R u37 Z2278 37),(R Z3208 u128 128)⟩,⟨(R u26 (R u10 Z476 10) 26),(R Z1552 u90 90),(R Z2434 u79 79),Z3545⟩,⟨Z815,(R u100 Z1800 100),(R u100 Z2681 100),Z3872⟩,⟨Z1038,(R u100 Z2042 100),(R u121 Z2934 121),Z4077⟩⟩,⟨⟨Z147,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2335,(R Z3261 u128 128)⟩,⟨Z542,Z1583,(R u57 Z2490 57),Z3639⟩,⟨(R u26 Z898 26),(R u100 Z1870 100),(R (R Z2777 u53 53) u56 56),Z3931⟩,⟨(R u21 Z1082 21),(R u57 Z2080 57),(R u121 Z2978 121),Z4134⟩⟩,⟨⟨Z184,(R u85 Z1475 85),Z2365,Z3372⟩,⟨(R (R Z612 u74 74) u92 92),Z1635,Z2591,Z3696⟩,⟨Z956,(R u37 Z1913 37),(R u120 Z2837 120),Z3960⟩,⟨(R u21 Z1140 21),(R Z2167 u74 74),(R Z3102 u92 92),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z1204 u56 56),(R u100 Z2254 100),Z3178⟩,⟨(R u65 Z443 65),Z1520,Z2394,Z3495⟩,⟨Z791,Z1755,Z2647,Z3813⟩,⟨Z996,(R u101 Z1986 101),(R (R u120 Z2911 120) u128 128),Z4054⟩⟩,⟨⟨(R u1 Z103 1),(R u57 (R u26 Z1245 26) 57),(R u37 Z2290 37),Z3226⟩,⟨Z512,Z1558,(R (R Z2457 u44 44) u176 176),Z3598⟩,⟨Z819,Z1811,(R u120 (R u100 Z2685 100) 120),Z3902⟩,⟨(R u21 Z1044 21),(R u100 Z2048 100),(R u121 Z2938 121),Z4116⟩⟩,⟨⟨(R Z163 u36 36),Z1381,Z2343,Z3318⟩,⟨Z554,Z1592,Z2541,Z3647⟩,⟨Z921,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2793 120),Z3938⟩,⟨(R u85 Z1103 85),(R u121 Z2100 121),(R u121 Z3027 121),Z4146⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1488 85),Z2369,Z3385⟩,⟨(R Z616 u92 92),(R (R Z1654 u92 92) u128 128),Z2600,Z3742⟩,⟨Z967,(R u101 Z1934 101),(R u120 Z2841 120),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u21 Z1144 21),Z2181,(R u57 Z3106 57),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u120 Z1215 120),(R u100 Z2260 100),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u10 Z463 10),Z1536,Z2411,Z3505⟩,⟨Z795,Z1782,Z2662,Z3821⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1997 101),(R u57 Z2926 57),Z4058⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1277 121),(R u101 Z2311 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z521,Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3609⟩,⟨Z823,(R u100 Z1851 100),(R u120 (R u100 Z2690 100) 120),Z3917⟩,⟨(R u85 Z1060 85),(R u120 (R u100 Z2054 100) 120),(R u121 Z2942 121),Z4123⟩⟩,⟨⟨Z175,(R Z1391 u92 92),Z2351,Z3322⟩,⟨(R Z561 u79 79),Z1606,(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨(R (R Z934 u81 81) u90 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2797,Z3945⟩,⟨(R u85 Z1108 85),Z2117,(R u121 Z3038 121),Z4153⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1504,Z2373,Z3424⟩,⟨Z650,(R (R Z1658 u92 92) u128 128),Z2613,Z3752⟩,⟨Z972,Z1958,Z2852,(R (R Z3974 u15 15) u79 79)⟩,⟨(R u85 Z1159 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z1221 120),(R u100 Z2266 100),Z3204⟩,⟨(R u10 Z472 10),Z1546,Z2420,Z3521⟩,⟨(R Z799 u15 15),(R u100 Z1796 100),Z2677,Z3854⟩,⟨Z1018,Z2020,(R u121 Z2930 121),Z4069⟩⟩,⟨⟨(R u65 Z129 65),(R u26 (R u10 Z1305 10) 26),Z2329,Z3257⟩,⟨(R Z533 u15 15),(R Z1577 u15 15),(R Z2485 u128 128),Z3613⟩,⟨Z883,(R u100 Z1866 100),Z2753,Z3924⟩,⟨Z1076,(R u57 Z2067 57),(R u121 Z2973 121),Z4130⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1452 21),Z2358,Z3327⟩,⟨(R u10 Z566 10),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2574,Z3670⟩,⟨Z944,(R u37 Z1908 37),Z2824,Z3952⟩,⟨Z1129,Z2144,Z3052,Z1129⟩⟩,⟨⟨(R Z376 u136 136),(R u26 Z1511 26),Z2379,Z3446⟩,⟨Z671,(R (R Z1734 u33 33) u36 36),(R (R Z2619 u59 59) u179 179),Z3769⟩,⟨(R Z983 u81 81),(R u37 Z1969 37),(R u120 Z2897 120),Z4018⟩,⟨Z1180,Z2218,(R u121 Z3138 121),Z1180⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
