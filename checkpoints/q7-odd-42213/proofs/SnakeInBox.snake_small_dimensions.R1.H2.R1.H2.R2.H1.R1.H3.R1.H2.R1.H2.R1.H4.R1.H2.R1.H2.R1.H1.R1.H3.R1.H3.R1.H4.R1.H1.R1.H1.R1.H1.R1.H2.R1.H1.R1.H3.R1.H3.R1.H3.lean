import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2543612 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136350717116456) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 12101532530700077023240) (lf 2089087)) (node (node (lf 92918464454789) (lf 136354877866086) (lf 92918464454789) (lf 92918464454789)) (lf 15906349229) (lf 1794259) (lf 3522857)) (node (lf 10537345173) (lf 105015777091763) (lf 1585320401457348688) (lf 3285391)) (node (lf 1286173) (lf 8523341855) (lf 8389500973) (lf 10940022812))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 1794253) (lf 1148555359906676926)) (node (lf 112711552868493) (lf 16040452239) (lf 1540282755446259734) (lf 3440955)) (node (lf 47832446984211) (lf 136901614297257) (lf 129757540286628) (lf 3187075)) (node (lf 855771350710796430) (lf 516145) (lf 140203773452463) (lf 92369580261406))) (node (node (node (lf 2617434119) (lf 15436636262) (lf 2617434119) (lf 2617434119)) (lf 128104984289417) (lf 1062963875027648652) (lf 3318163)) (node (lf 114910844559501) (lf 97318457376912) (lf 12839492374438441746460) (lf 3490121)) (node (lf 118209782145171) (lf 12550824091) (lf 1071983720075411622) (lf 98965710602256)) (node (lf 794653) (lf 13490495621) (lf 1728691) (lf 12080930868))) (node (node (node (lf 22541666164741) (lf 138551887888456) (lf 22541666164741) (lf 22541666164741)) (lf 1925295) (lf 5436465225) (lf 3408153)) (node (lf 14161240211) (lf 103916265447589) (lf 123710025162911) (lf 3440987)) (node (lf 84122707067016) (lf 103915996946589) (lf 136904835915945) (lf 92369177608216)) (node (lf 10773132750418740527108) (lf 127007083520135) (lf 17114816731) (lf 1925283)))) (node (node (node (node (lf 1335429) (lf 12080144436) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 1044949476249747652) (lf 1720444884026638398)) (node (node (lf 92919001391241) (lf 16644923512) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 14698569875) (lf 3309867)) (node (lf 99516339626117) (lf 105015777091735) (lf 17181712606) (lf 3441009)) (node (lf 846763051944411276) (lf 96114251522628260181950494) (lf 16980484269) (lf 10469531676))) (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 1925327) (lf 141304224751841)) (node (lf 918828891648401540) (lf 401455) (lf 122060220809366) (lf 3408193)) (node (lf 84023517438318590189256710) (lf 136901614280857) (lf 1612349146718330950) (lf 3359103)) (node (lf 999903581552427150) (lf 565315) (lf 1144045712696787118) (lf 13087522846))) (node (node (node (lf 10134560903) (lf 16643981379) (lf 10134560903) (lf 10134560903)) (lf 8560118005452542083208) (lf 100949364644900102929432590) (lf 3482023)) (node (lf 936845489248256140) (lf 12148170899) (lf 69825498701911) (lf 3244363)) (node (lf 118209782145159) (lf 4094124085) (lf 7047274537) (lf 109960827043856)) (node (lf 794641) (lf 1613957) (lf 1024053) (lf 1597475))) (node (node (node (lf 40133852274697) (lf 15772336214) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 5436416017) (lf 3293467)) (node (lf 29139004497941) (lf 846777897163571364) (lf 140202699612375) (lf 3318163)) (node (lf 101165338624136) (lf 851282596235411612) (lf 15638012073) (lf 13087473688)) (node (lf 99517145063557) (lf 127008023044231) (lf 2072701) (lf 16912769148)))) (node (node (node (node (lf 1597575) (lf 123157382692916) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 1044949476249747592) (lf 141304358887647)) (node (node (lf 7379454313395251101828) (lf 17047576702) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 14094467220) (lf 3424565)) (node (lf 6641530511650192507012) (lf 855785096552530070) (lf 1892579) (lf 3539313)) (node (lf 103364630315148) (lf 105015642808479) (lf 1957999) (lf 123155772080156))) (node (node (node (lf 11074117765) (lf 139650191573046) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 7315497029) (lf 141304157634784)) (node (lf 96217938927759) (lf 3288670225) (lf 1794139) (lf 3547567)) (node (lf 87421443301511) (lf 1116994424628641944) (lf 131407277777095) (lf 3506559)) (node (lf 253977) (lf 1728707) (lf 1657385143260479536) (lf 126454441230366))) (node (node (node (lf 11208351879) (lf 17046683715) (lf 11208351879) (lf 11208351879)) (lf 483373) (lf 14027448463) (lf 3178761)) (node (lf 1543675923) (lf 6863008549520194945170) (lf 69825364418639) (lf 3359055)) (node (lf 1677910037) (lf 4094074909) (lf 8121032777) (lf 15771762704)) (node (lf 1351843) (lf 47833655336967) (lf 17181909224) (lf 13423108168))) (node (node (node (lf 79791760533807327459983364) (lf 126458870415456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 123709085573265) (lf 3211559)) (node (lf 86321931657363) (lf 846777897163456660) (lf 122609976598687) (lf 3424615)) (node (lf 102815008792731) (lf 1135011022027194524) (lf 893035) (lf 126454038577176)) (node (lf 12148121765) (lf 8486466154191170060422) (lf 141304224768189) (lf 100066832859176)))) (node (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 745539) (lf 1153061709118554334)) (node (lf 86321394720901) (lf 11745419407) (lf 52232641372183) (lf 3424567)) (node (lf 30238650343447) (lf 101717107974313) (lf 15906414757) (lf 3449251)) (node (lf 122606218076311) (lf 860289795624386718) (lf 8523735119) (lf 138548935098396))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 101716705222821) (lf 14027432077) (lf 3227907)) (node (lf 113811198697607) (lf 97318524493969) (lf 14698569883) (lf 3342663)) (node (lf 118207768879239) (lf 12819341499) (lf 1071984270166999238) (lf 86871082516496)) (node (lf 1946361873) (lf 13758963909) (lf 2056403) (lf 139648580960286))) (node (node (node (lf 13356032135) (lf 126457259802696) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 16040845519) (lf 3326229)) (node (lf 14161191059) (lf 101716973740181) (lf 140202833862875) (lf 3424599)) (node (lf 101715094462613) (lf 8389107741) (lf 16712016103) (lf 85772107743256)) (node (lf 1351717) (lf 127007486189767) (lf 140754200363192) (lf 15033720928))) (node (node (node (lf 92919001325703) (lf 138553498501216) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 123709085524113) (lf 3408169)) (node (lf 10537312403) (lf 170428463505430) (lf 9371954918371161129118) (lf 3195245)) (node (lf 120407194820755) (lf 4228309039) (lf 1925347) (lf 138548666662936)) (node (lf 30239724216359) (lf 12101532530700077023300) (lf 1153060609606910140) (lf 117659019165736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138549740404776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 12101532530700077006856) (lf 210015244632158)) (node (node (lf 92919001325701) (lf 138553901154406) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 1728659) (lf 3162411)) (node (lf 99516071190661) (lf 101717107957927) (lf 141302345490641) (lf 3342703)) (node (lf 4093878299) (lf 69823216705591) (lf 7315497005) (lf 92369446043676))) (node (node (node (lf 4630683653) (lf 109963377180726) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 1925325) (lf 141304359002361)) (node (lf 95118293049477) (lf 8781505959783715618958) (lf 1540282755446259734) (lf 3326271)) (node (lf 47832447049751) (lf 136901614297241) (lf 129757942939812) (lf 3219847)) (node (lf 999886538786652302) (lf 499761) (lf 131407143362735) (lf 98966650126366))) (node (node (node (lf 4764917767) (lf 876611) (lf 4764917767) (lf 4764917767)) (lf 6789194545579406164104) (lf 5436465223) (lf 3326211)) (node (lf 792713258540826760) (lf 97318323159184) (lf 1826911) (lf 3539273)) (node (lf 100615985488007) (lf 16845856923) (lf 1908841) (lf 100065222246416)) (node (lf 204817) (lf 1679557) (lf 137454121795762) (lf 12214255651))) (node (node (node (lf 40133852209157) (lf 139651399532616) (lf 40133852209157) (lf 40133852209157)) (lf 1532067) (lf 5436448841) (lf 3473689)) (node (lf 7748434236364146507923) (lf 103916265447573) (lf 140202833862863) (lf 3277149)) (node (lf 101165338640532) (lf 139100905971885) (lf 128108608430249) (lf 98966247473176)) (node (lf 99517413531813) (lf 127008023109831) (lf 17114816699) (lf 16643981347)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 936859236700815496) (lf 1720444884026638398)) (node (node (lf 110511187435657) (lf 16912449643) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 14161584277) (lf 3326251)) (node (lf 10537312389) (lf 101717107859607) (lf 140752589668560) (lf 3457393)) (node (lf 86321998758028) (lf 105015911309471) (lf 15906480301) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 15772074038) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 1053962173398220994) (lf 141304291885304)) (node (lf 918828892453707908) (lf 3288703017) (lf 118211594469526) (lf 3440961)) (node (lf 87421443301523) (lf 136901614182553) (lf 1612349146718330918) (lf 3383707)) (node (lf 2080612377) (lf 581699) (lf 7449944113) (lf 109961766567966))) (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 14027448519) (lf 3514795)) (node (lf 936845489248256136) (lf 12550856883) (lf 53332690001951) (lf 3260747)) (node (lf 7895918115861830975622) (lf 4094124061) (lf 66527500755017) (lf 117657408552976)) (node (lf 1335331) (lf 1630279) (lf 2039929) (lf 1335363))) (node (node (node (lf 40134926016521) (lf 136353804124246) (lf 40134926016521) (lf 40134926016521)) (lf 7315267629) (lf 101553310987325458780586000) (lf 3178789)) (node (lf 29138736029701) (lf 846777897163571348) (lf 122610245099679) (lf 3490145)) (node (lf 1269787) (lf 1135011022429913260) (lf 136904835670185) (lf 109961363914776)) (node (lf 12148088997) (lf 8486466157489772093634) (lf 68726792364093) (lf 17046683683)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 1044949476249731208) (lf 141304358887615)) (node (node (lf 7379454317793297612932) (lf 138555109113976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879702671) (lf 14094467220) (lf 3473717)) (node (lf 1237015) (lf 828762948696850582) (lf 15906709701) (lf 3252619)) (node (lf 1302559) (lf 140200551833775) (lf 8523735143) (lf 126454307012636))) (node (node (node (lf 13221601413) (lf 13422362691) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 7315628109) (lf 3162371)) (node (lf 113810124972175) (lf 401449) (lf 1558297154291458074) (lf 3178821)) (node (lf 100615985504407) (lf 1116994424494424216) (lf 128108608413863) (lf 3539327)) (node (lf 6509813785) (lf 1859779) (lf 1657385142991847472) (lf 15771877406))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 14966972615) (lf 3211529)) (node (lf 10134659219) (lf 1482805) (lf 69825364418591) (lf 3178833)) (node (lf 1677910025) (lf 8389107765) (lf 8121032745) (lf 136349106503696)) (node (lf 1368227) (lf 56630687883271) (lf 140754200363192) (lf 14362001443))) (node (node (node (lf 84122371432583) (lf 15033262176) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 123709085556937) (lf 3227943)) (node (lf 99516071190675) (lf 1499191) (lf 140202699579551) (lf 3457383)) (node (lf 120407194837147) (lf 1564735) (lf 909419) (lf 10201423896)) (node (lf 12148056197) (lf 8486466157489704943750) (lf 139105067180221) (lf 11274838056)))) (node (node (node (node (lf 1409359877) (lf 138550545711156) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 1153061709118554302)) (node (lf 95117487743109) (lf 16040452263) (lf 188022797295686) (lf 3473719)) (node (lf 47830836387863) (lf 101717107974297) (lf 129757943185604) (lf 3473785)) (node (lf 122606218076303) (lf 1144019321196298414) (lf 8523735087) (lf 139648446742556))) (node (node (node (lf 7231862348606289805445) (lf 15033172035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168319113) (lf 15906480325) (lf 3252619)) (node (lf 113811198828687) (lf 97318390276241) (lf 16846119067) (lf 3375433)) (node (lf 118209782161559) (lf 12685107355) (lf 1071984270166999206) (lf 9663963152)) (node (lf 237593) (lf 13758963909) (lf 2056371) (lf 11274616867))) (node (node (node (lf 7305658333200028598407) (lf 13422649416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 16040714383) (lf 3211543)) (node (lf 10403111059) (lf 103915996995749) (lf 123710025195679) (lf 3473751)) (node (lf 101715094462601) (lf 103916399665309) (lf 15638257865) (lf 86871619387416)) (node (lf 29140078370853) (lf 113812943986823) (lf 17114833147) (lf 15435874339))) (node (node (node (lf 110511187370119) (lf 139653010145376) (lf 110511187370119) (lf 110511187370119)) (lf 11611185293) (lf 1008921229322191048) (lf 3424553)) (node (lf 12147925139) (lf 170427993604118) (lf 9371950412022486253726) (lf 3309933)) (node (lf 981871590655615122) (lf 4228309023) (lf 2056427) (lf 139648178307096)) (node (lf 30239321546759) (lf 12101424440460528091144) (lf 140754468946108) (lf 123156577386536))))) (node (node (node (node (node (lf 1106053) (lf 139649252048936) (lf 1106053) (lf 1106053)) (lf 88859811120685952352403462) (lf 114912455614661) (lf 210015244632126)) (node (node (lf 110511187370117) (lf 139653412798566) (lf 110511187370117) (lf 110511187370117)) (lf 8707709976289488437388) (lf 14698602707) (lf 3195179)) (node (lf 10268876933) (lf 101717107957911) (lf 140752589668560) (lf 3375473)) (node (lf 6241624093) (lf 69823216672815) (lf 13429788191944845393964) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 117659958689846) (lf 4630814725) (lf 4630814725)) (lf 10920688686960707141640) (lf 1695939) (lf 141304359002337)) (node (lf 112710479093893) (lf 1450033) (lf 122609976533143) (lf 3350935)) (node (lf 47832446984199) (lf 101716973658265) (lf 1892455) (lf 3391869)) (node (lf 999903581552459926) (lf 175926021685296) (lf 140203773255855) (lf 100066161770526))) (node (node (node (lf 4765048839) (lf 1925187) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123428) (lf 6376005711) (lf 3350935)) (node (lf 936828446616682632) (lf 12282405043) (lf 53332690034775) (lf 3162443)) (node (lf 118208171532423) (lf 9224227824150620029082) (lf 8121032807) (lf 9664225296)) (node (lf 6509764625) (lf 13758931077) (lf 1024121) (lf 12215148598))) (node (node (node (lf 40134925950981) (lf 123159664394326) (lf 40134925950981) (lf 40134925950981)) (lf 1925307) (lf 6510223433) (lf 3490073)) (node (lf 1220629) (lf 101716973625493) (lf 123710025097375) (lf 3293533)) (node (lf 828746454143238280) (lf 139100905971869) (lf 16712016073) (lf 100065759117336)) (node (lf 95119098552453) (lf 118211393151111) (lf 16846119099) (lf 16644333688)))) (node (node (node (node (lf 1204359) (lf 109963242962996) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 8560226109437932765320) (lf 141304358985967)) (node (node (lf 110512261177481) (lf 16913358972) (lf 110512261177481) (lf 110512261177481)) (lf 7449600047) (lf 1720516) (lf 3375413)) (node (lf 12147990677) (lf 105015642742935) (lf 140752589668560) (lf 3482023)) (node (lf 103364630364308) (lf 140200551866551) (lf 139104127393965) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 136351656640566) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 5436448837) (lf 141304291885280)) (node (lf 87420906365063) (lf 3288703017) (lf 122060220711062) (lf 3473729)) (node (lf 100615582834835) (lf 833265998702641304) (lf 1612345848116068390) (lf 3441023)) (node (lf 253981) (lf 1614019) (lf 7449747505) (lf 117658348077086))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034107016) (lf 14966989007) (lf 3547567)) (node (lf 936845489248239752) (lf 12282388627) (lf 69825498701855) (lf 3293515)) (node (lf 7896026202252887867526) (lf 8389107771) (lf 66527500754985) (lf 123154966773776)) (node (lf 303139) (lf 47834058006599) (lf 25233924200) (lf 1597603))) (node (node (node (lf 40134926082057) (lf 138552827412566) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 123709085573321) (lf 3227941)) (node (lf 10182728842672787832836) (lf 828761849185206420) (lf 140202699612319) (lf 3514795)) (node (lf 10404224882845128286226) (lf 1135011022429913244) (lf 1117020816129196200) (lf 117657945423896)) (node (lf 11342749829) (lf 7896134315035445444742) (lf 1711436585126035516) (lf 17046986878)))) (node (node (node (node (lf 1597587) (lf 12080472116) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 647235) (lf 140204578824415)) (node (node (lf 7379454317793767399558) (lf 139654620758136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16040468655) (lf 1605780) (lf 3522869)) (node (lf 30238247673875) (lf 855785096552431766) (lf 15906709669) (lf 3375481)) (node (lf 6375596055) (lf 140200551833759) (lf 7449927759) (lf 15771861020))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 14027432133) (lf 3187075)) (node (lf 96217938911367) (lf 3288670225) (lf 16846151899) (lf 3227973)) (node (lf 118208171548823) (lf 4228358203) (lf 127008828350631) (lf 83572547584016)) (node (lf 253969) (lf 1613893) (lf 1657384043480219696) (lf 136350046027806))) (node (node (node (lf 11208417415) (lf 117661166649416) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 16040714439) (lf 3178773)) (node (lf 10403094675) (lf 33538661720085) (lf 105784551419033653416149022) (lf 3211601)) (node (lf 1677893641) (lf 4094009373) (lf 7047028777) (lf 138548129792016)) (node (lf 1466531) (lf 98531217785703672605851654) (lf 17181909176) (lf 14362632278))) (node (node (node (lf 92918464454791) (lf 15772418144) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 114912724066449) (lf 3309863)) (node (lf 10268876947) (lf 34638307581975) (lf 140202699514015) (lf 3506535)) (node (lf 120409073885339) (lf 4228341815) (lf 1941739) (lf 15771828248)) (node (lf 6641602578041397330052) (lf 1646665) (lf 141304224653501) (lf 13087604776)))) (node (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447522) (lf 1695949) (lf 1153061709118423230)) (node (lf 95118293082253) (lf 12819226767) (lf 188022797295638) (lf 3506487)) (node (lf 47830433718279) (lf 136901614297269) (lf 129757943185572) (lf 3506553)) (node (lf 122608365592731) (lf 1144019321196232862) (lf 110621361574202983892762670) (lf 10603487262))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 128105521160357) (lf 13758931085) (lf 3260675)) (node (lf 1187857) (lf 97318457409704) (lf 1126021967331868826) (lf 3424585)) (node (lf 100615985488019) (lf 16845873339) (lf 1044962122311188646) (lf 10939924496)) (node (lf 6509797401) (lf 1646789) (lf 1859795) (lf 11275624488))) (node (node (node (lf 1122313) (lf 15772221512) (lf 1122313) (lf 1122313)) (lf 1433763) (lf 8781650092566125265038) (lf 3293463)) (node (lf 14161207443) (lf 103915996995733) (lf 123710025162959) (lf 3490135)) (node (lf 101715094446217) (lf 139100906021045) (lf 15638257833) (lf 10200834072)) (node (lf 29139809902597) (lf 127008023060679) (lf 16980599003) (lf 15436374118))) (node (node (node (lf 110512261111943) (lf 15435915366) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 941365585509941392) (lf 3457321)) (node (lf 86321931657349) (lf 1396149973036613654) (lf 1843297) (lf 3342701)) (node (lf 981886983818403986) (lf 8523341879) (lf 1941613) (lf 86871887822876)) (node (lf 56628540153895) (lf 99135754491495030974873608) (lf 139105000063164) (lf 126455112319016))))) (node (node (node (node (node (lf 1204357) (lf 100067638165556) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 110514274869385) (lf 210015244501054)) (node (node (lf 110512261111941) (lf 16643981419) (lf 110512261111941) (lf 110512261111941)) (lf 1433647) (lf 14430134419) (lf 3244331)) (node (lf 12147957909) (lf 105015777091751) (lf 15101313232) (lf 3408241)) (node (lf 103914386186389) (lf 69823216672799) (lf 16980484301) (lf 100066027552796))) (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331929636) (lf 1794255) (lf 141304358969569)) (node (lf 112711552966797) (lf 3288719401) (lf 122060220809414) (lf 3375425)) (node (lf 84022336846697872777953286) (lf 136901614280873) (lf 61029808136231) (lf 3416479)) (node (lf 999903581552459918) (lf 1597507) (lf 1076488969238724782) (lf 10603749406))) (node (node (node (lf 9597689991) (lf 1925315) (lf 9597689991) (lf 9597689991)) (lf 8560081976655523119240) (lf 5302181903) (lf 3449251)) (node (lf 7674638247921714299016) (lf 12550840499) (lf 53332690001999) (lf 3195211)) (node (lf 118209782210711) (lf 1548349) (lf 7047274569) (lf 13087408144)) (node (lf 794649) (lf 13758931077) (lf 991285) (lf 548899))) (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 1053944579064430754) (lf 53331750363153) (lf 3522841)) (node (lf 29138736029715) (lf 103915996881045) (lf 140202833862815) (lf 3211615)) (node (lf 101165338640520) (lf 139100905906333) (lf 16712016041) (lf 10201096216)) (node (lf 11611218085) (lf 127007486173319) (lf 9372081034554964132026) (lf 16912449571)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 1044945627757707400) (lf 141304358985919)) (node (node (lf 110512261243017) (lf 17046683755) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 1720468) (lf 3391797)) (node (lf 12147925125) (lf 855785096552530086) (lf 17181712592) (lf 3506545)) (node (lf 103364630364300) (lf 140200551866527) (lf 1135037413930401964) (lf 117658213859356))) (node (node (node (lf 10000375941) (lf 138550679928886) (lf 10000375941) (lf 10000375941)) (lf 101716168335525) (lf 7315529805) (lf 141304291852512)) (node (lf 113809185431687) (lf 401453) (lf 999917328870719638) (lf 3522881)) (node (lf 118207768879251) (lf 1116994424628740264) (lf 13208364209916567142438) (lf 3473791)) (node (lf 6509813789) (lf 1630403) (lf 1657385143260479568) (lf 123155906297886))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (lf 385069) (lf 16040730831) (lf 3383707)) (node (lf 1204243) (lf 12550824083) (lf 69825364451415) (lf 3342667)) (node (lf 1253401) (lf 4094074925) (lf 57731273269289) (lf 126453501706256)) (node (lf 319523) (lf 56630687899719) (lf 141303956185273) (lf 13422362659))) (node (node (node (lf 79790579942186610048679940) (lf 139652339056726) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234853) (lf 114912858284177) (lf 3162407)) (node (lf 10182836931262867980292) (lf 846776247694688404) (lf 140202699579599) (lf 3359079)) (node (lf 87421711769747) (lf 1135011022429847708) (lf 1925227) (lf 123155503644696)) (node (lf 99517413499013) (lf 8486430125394151096454) (lf 141304224768237) (lf 98967321215016)))) (node (node (node (node (lf 873787397950718084) (lf 15772057652) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338427527) (lf 745551) (lf 140204578824383)) (node (node (lf 7379454317793767399556) (lf 139654889193596) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 12819226791) (lf 1761367) (lf 3359031)) (node (lf 47830433718291) (lf 855784546461073558) (lf 15637979301) (lf 3424633)) (node (lf 87421577519247) (lf 140200551768223) (lf 7449927727) (lf 136349911810076))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 101716168335497) (lf 15906513101) (lf 3195139)) (node (lf 113810124955783) (lf 401425) (lf 14967070875) (lf 3342661)) (node (lf 100615582834823) (lf 1414164371881811994) (lf 131407143297191) (lf 85771570872336)) (node (lf 794655) (lf 1459208065340948484) (lf 2056419) (lf 138549069316126))) (node (node (node (lf 13355901063) (lf 123158724870216) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 13893165199) (lf 3277077)) (node (lf 12013707411) (lf 1387141674136010772) (lf 123710025195735) (lf 3359063)) (node (lf 1261021641035644936) (lf 8389107757) (lf 66527500509225) (lf 139647641436176)) (node (lf 1859747) (lf 118211393167559) (lf 16712007864) (lf 15033172003))) (node (node (node (lf 110510650499207) (lf 136354475212896) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 123709085556881) (lf 3375401)) (node (lf 99516339626131) (lf 170428463505446) (lf 9371954918371161194702) (lf 3539303)) (node (lf 102815008776339) (lf 8523341883) (lf 1958123) (lf 136349643374616)) (node (lf 1368103) (lf 44535120453641) (lf 140754468946156) (lf 109962437656616)))) (node (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 1679555) (lf 1153061708313116862)) (node (lf 112710479126669) (lf 16040583343) (lf 188022327394326) (lf 3522871)) (node (lf 47832447000599) (lf 101717107875993) (lf 127558517031076) (lf 3539321)) (node (lf 105014031999119) (lf 516157) (lf 140203773452495) (lf 10940039198))) (node (node (node (lf 2617319431) (lf 15435874371) (lf 2617319431) (lf 2617319431)) (lf 128105521225897) (lf 15906480269) (lf 3293443)) (node (lf 5435957257) (lf 97318457409680) (lf 12839492372788972978204) (lf 3457353)) (node (lf 118208171532435) (lf 12819325083) (lf 1071984270166769830) (lf 92368640737296)) (node (lf 237585) (lf 13490495621) (lf 1859763) (lf 12080021539))) (node (node (node (lf 40134925950983) (lf 136352864600136) (lf 40134925950983) (lf 40134925950983)) (lf 1532079) (lf 1712209) (lf 3375385)) (node (lf 12013756563) (lf 99517816152213) (lf 140202833862871) (lf 3539287)) (node (lf 828746454143238280) (lf 139100906021021) (lf 136904835915977) (lf 10939990040)) (node (lf 10773096719422698307588) (lf 118210990497927) (lf 16980598971) (lf 1925155))) (node (node (node (lf 84122371432581) (lf 15772467302) (lf 84122371432581) (lf 84122371432581)) (lf 12684992653) (lf 1761491) (lf 3506473)) (node (lf 99516339658901) (lf 1396149973036613654) (lf 6510338129) (lf 3211631)) (node (lf 981886983952621714) (lf 8523341871) (lf 8389501005) (lf 10469269532)) (node (lf 56627600613383) (lf 12101532526851584983048) (lf 140754468831420) (lf 15771959336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20a244cc3cf0935 0xd1c2fe489b8a8a 0x7bc1b082f0913b 0xb14188489f8212) (w 0x4240f482f09143 0x22961c386069147 0x229e13c827b0311 0x13940d4805708b9)) (q (w 0x97c148829502fe 0x22ae21e80a89153 0x1aec456c72b0dad 0x1924379852c915f) (w 0x7f425086498db6 0x1a5a458c3cf0a9e 0x1c9c39248b38e56 0x22d62df853a8e4b))) (q (q (w 0xbba45bc5930c09 0x22e62e0848b03d6 0x5fa45dc5b90c31 0x22f60c581910676) (w 0x1b64323872d0c0d 0x139426d842a917f 0xdc07c80169183 0x123a461c48d091e)) (q (w 0x231e2fb88c58b72 0x17da464c12305f1 0x4d425448cb8bb6 0x233e3958728919b) (w 0x1242468c8bf0939 0x5f2469c10f077e 0x232a46ac2cd0596 0x206c40e88d78c46)))) (q (q (q (w 0xc9c2eb48d99032 0x2376083848e91b7 0x17ea46fc7270d51 0xca440048e18bb6) (w 0xd8c2fd48e3864a 0x1742472c6250bb6 0x1c6434848e78c46 0x11fc27984a88d23)) (q (w 0x23a640787a3103a 0xc42475c3950629 0x15943bb48ed872a 0x15a428d48ef8ed6) (w 0x23ce107853c91e3 0x1a3a375c6ed0dd5 0xf7425548df91be 0x23de1dc848c91eb))) (q (q (w 0x238c3f7832b1031 0x23e62ed85f891c7 0x181a47dc3df0959 0x1cac35348fd86fa) (w 0x240631288e091ff 0x1e0a093c65b024d 0x1e1232dc7970656 0xee424a4903820e)) (q (w 0x241e2be85fc920b 0x2032484c1070fdd 0x1cac382490b820e 0x175a487c6ef121b) (w 0x41c40c49118ad6 0x1906320865c9227 0x207232ec1071035 0x1ba43664915820e))))) (q (q (q (q (w 0x245e129841b0d12 0x126a48cc0fb002d 0x78c1784447888e 0x94c322868a9237) (w 0x247608081608d17 0xc5248fc47f091d 0xd942fd4921841a 0x233627988cc9247)) (q (w 0x201a481c1011205 0x1fc2492c7ef063e 0x249649283250636 0x249e3c1831f0f0d) (w 0x24a620784350821 0x1a3a495c27104cd 0x212c00b492d8e4e 0xcac416484b8fca))) (q (q (w 0xf7c255492f863e 0x24ce2ed877a9263 0xbaa49ac5db1245 0x24e6086893786ca) (w 0x24da49dc2070629 0xe341334937858a 0x23fe47f8728927b 0x174a49fc5c10925)) (q (w 0x74c12449418c46 0x1c6438b494383a2 0x1bba4a3c6ab128b 0x170418949498e56) (w 0x25362ee84bc9297 0x1432344c68904a5 0x2434394494f89ce 0x1272486c6050e53)))) (q (q (q (w 0x5a4a8c64f0dae 0x1f123d4c79f0f52 0x254e0e981d50626 0x20c409b812d002d) (w 0x43c48c495590a6 0x255e01a84949233 0x241624089050855 0x256e48c8959891e)) (q (w 0x5c1dc810b0929 0x230c24084830856 0x40448288c292bb 0x257e1de8490920b) (w 0x5a4acc3af12b1 0x25644b0c10501ea 0x56c0d44959875e 0x6dc3a587ad0196))) (q (q (w 0xf2424849638392 0x259e23f84a892cb 0x258623f8961091d 0x25a63b1831d0ec9) (w 0x25a41918329100d 0x25860e9896092d3 0x12324b5c5c90ef1 0xdf417b496d8786)) (q (w 0x25c62be851c92df 0x19e24b9c1c10eb1 0x5a2347c68f0e4e 0x10ec2c7472781fa) (w 0x25de25b84f692eb 0x25e60d481a108a6 0x1b7a482c3d91209 0x25ee34f84a30c9a)))))) (q (q (q (q (q (w 0x1640e983d912b1 0x25f61de851e92b3 0x25fe1dc8495006a 0x12324adc1d312b5) (w 0xee44bf80170906 0x25fe02c81d3075e 0x257a4b5c5dd12d5 0xefc24649818902)) (q (w 0x170c4c080d7002e 0x25fc215848112d6 0xebc1ec895b0ec6 0x14d4299805903a6) (w 0x11fc4b6496b8eea 0x25fe0db875a92db 0x74c1d785b91185 0x26060e0875900b2))) (q (q (w 0x230a4c1c1d9044d 0x74c1d783ed08fe 0xcb42eb48c380b2 0x261e1118533130b) (w 0x125435d83b507f1 0x42c23285550c9e 0x132424d80170dae 0x18842e1877b0906)) (q (w 0xebc4c383070606 0x14dc02c81d30796 0x14cc2eb876b0a6a 0xf8c3b684531302) (w 0x25ac0e087591186 0x192c36e849a930f 0xdf426482f70d3a 0xadc06587349313)))) (q (q (q (w 0x1a5c32786a7074a 0x1de41b9835305ee 0x26243bd86230c42 0x8dc10782310eca) (w 0x114c3b689870ec2 0x230c22b844b07c6 0x1d8c0e087591302 0x25ac29b81f70796)) (q (w 0x260629985d10bae 0xacc11381d90a39 0xb9424849878aaa 0x16d41fc8971076a) (w 0x191c32587090d82 0x16e44c3867b0cfe 0x1074229858f0c42 0xacc23287750796))) (q (q (w 0x230c4b946478aaa 0x7dc31186470c97 0x9543b085d10ed6 0xc9c18e821b052e) (w 0x191e02c81d30bae 0x1cb436cc7190db1 0x192a4c3c49b12e3 0x1dec4c4876d07c6)) (q (w 0x260416989690c8e 0x14cc0fb83cb0bae 0x191e4b585350a6e 0x192e32786d70935) (w 0x1862327c7190d79 0x1c6434c496b8bb6 0x181c17b86998e5a 0x262e03587349303))))) (q (q (q (q (w 0x146c28f827d0b1d 0x263e1b18266931b 0x263a33dc7190cf5 0x183c188498f86ba) (w 0xbb24c8c2cd0b86 0x132424d4993858a 0x265e0b984bc932b 0x99a4ccc5870a35)) (q (w 0xe6a4cdc35f06ce 0xe6e0d481a3067e 0x38a321c6450c85 0x9dc4ba46458592) (w 0x7ac28e824d0a3e 0x9e41334975864e 0x228417682eb0716 0x3dc00b499d858a))) (q (q (w 0x268616585c2933f 0x1a7436ec6ed0db9 0x26961b986069347 0x22824d3c2cb04cd) (w 0x26a63b2876312d2 0x170a4d5c37d1301 0x14cc2e849ad8bba 0xa3c118821a935f)) (q (w 0x26ce2f182669363 0x1b024dac9a305f5 0x26e633f89b78dda 0x11944ddc22b0802) (w 0x199a4dec2b30aaa 0x18e400146678c9a 0x5c40d246398c76 0x8544d383108c77)))) (q (q (q (w 0xb1417449bf83a6 0x1a0632686809383 0x99a34fc64d0d3d 0xdcc30249c38416) (w 0x11942aa8400938b 0x19363268694938f 0x264a34ac1f11381 0xed428f49c9863a)) (q (w 0x11941fc49cb83b2 0x1a1e3438252939b 0x106a4e7c06d07fd 0xd6c13346c98d92) (w 0x1c3438549d186c2 0x178427689968e17 0x275601a82ea93a7 0xbaa4ebc02b0125))) (q (q (w 0x1c3435f49d984f2 0x37e06f82d08d7f 0x27024edc19b0185 0x1a439f49dd863a) (w 0xc7445049df80da 0x278e2c4851c93c3 0x18ce31a86330005 0x27741758035133d)) (q (w 0x18d6162831d13a2 0x127a4cfc70d0cf9 0x44c25049b5936a 0x364069899093cb) (w 0x27741758035002e 0x26ca4c8c2c5063a 0x85431a49b38af6 0x5cc215463583a6))))))) (q (q (q (q (q (q (w 0x27a61bd82fc93cf 0x26c24f5c5db0c35 0xdcc17e49b183a6 0x191e0e3864693db) (w 0x1641d783d912b5 0x27be18e85d692b7 0x147a4f8c53311b5 0x1b5c24f49f38792)) (q (w 0xe5431046d7823e 0x27de2e4882e93eb 0x74c1d7895d07d9 0x5bc0c6495d80b2) (w 0x27ee04e80c893f3 0x230e4ae83dd1185 0x2576254811305f5 0x170a4fec3c90929))) (q (q (w 0x38a4ffc483059a 0x280e07c8a0182de 0x1882502c483059a 0x6f43c24a07871e) (w 0x32c04f847a9413 0x1fc0624a0b8186 0x283e03589bc941b 0x14cc508c3230bad)) (q (w 0x10e423d4a138c8e 0x19da21cc0cb0186 0x1a5e34b8a158e56 0x191c02c83af12c1) (w 0x1fc44c487f892c3 0x286619585d6942f 0x1d0a50dc6470a66 0x26f402e806b0196)))) (q (q (q (w 0x175a50ec9891046 0x114c1e58a1d12c6 0xa3c14b84570896 0x7dc50d821b142e) (w 0x191c29983cb03a6 0xebc4b083ed1426 0x120c247496380b2 0x28760658756942f)) (q (w 0xa3c4de805d00d6 0x218c50d821b100a 0xf2c0e981f70c46 0xfb422b844b1426) (w 0x258c2e88059075e 0x6324b1c53312c2 0x9844ac4a1b82e6 0x258c2eb832b0436))) (q (q (w 0x191c299805903a6 0x282c3aa49639426 0xa644de805d00d6 0xcac4d8821b1006) (w 0xf741f188610bae 0x1641e581d303ee 0x258c299864709fa 0x5bc0d04a1f9426)) (q (w 0x16444689049443 0x1d52482c1d3075e 0x283c225805d0196 0x241443083ed137a) (w 0x26c410d88030532 0x74c0fb85d70656 0x191c02c83af0796 0x258c50f8a130a66))))) (q (q (q (q (w 0x24140e08798920b 0xdec17b490592c6 0x24162e4890492c7 0x284e1a183410b85) (w 0xdaa50fc0991419 0xe34310436b8676 0x74c12f85e30436 0x281e2f18a06871b)) (q (w 0x127a511c08f02d1 0x268c24f4a258226 0xca42eb42ff85fe 0x1d0402e80ca9347) (w 0x20342258a0f137a 0xf2c0fb895907da 0xa6440b8059075e 0xcac47189b10436))) (q (q (w 0x172c0e983230652 0x2584482864700b2 0x241613c836e8c8f 0x83c4e48991071a) (w 0x1641d781d30c6a 0x175a1c6c5370a6a 0xdc229ac5330c8e 0x16c21b6c36d04b2)) (q (w 0x20421b8c6030e52 0x172443c46358b92 0x279a4acc8110c8f 0x23040d481a508ae) (w 0x13842834961875e 0x26c62e488969323 0x283e43d89e78c52 0x1472513c9af0a6a)))) (q (q (q (w 0x1252514c51f0876 0x112c2834a2b876a 0x1e6c4618a2d88a6 0x268c3bd88910376) (w 0x21ec513881d0a66 0x268c4ac48c38a6a 0x189c29a86230a66 0x18d24acc9af1186)) (q (w 0x21d40ab80e5071a 0x198c229862310f2 0x1b5c413867d0e1a 0x1b411586770e56) (w 0xf6442b85550566 0x25643b783e310ca 0x189c29a81f70796 0x6a21c6c9af1186))) (q (q (w 0x44c08d87af072a 0x1cac36b8827071a 0x1b42aa822b0cee 0xf8c1ec886510ae) (w 0xf2c0fb845308ae 0x189c4ac876f0566 0xe3629a89af1186 0x191a331c95b07d9)) (q (w 0x230c33ec6270c46 0x198a36bc535135e 0xe3443a8059075e 0x230c31386d71022) (w 0x12421c6c535135e 0xed448c866388fe 0x19fc37686c107fe 0x215c03685550456)))))) (q (q (q (q (q (w 0xebc1e5838d07ba 0x7dc4ac876f0566 0x1b5c408805903a6 0x14d44d788c30c4e) (w 0x21e44f88634871b 0x189c1c687fb0c46 0xe3629a89af1186 0x18d626983810c0d)) (q (w 0x1b0619181330621 0x155436bc06d0455 0x256623484009187 0x180a4adc0b10195) (w 0x1ca42d949af8b26 0x27c638c872c8e53 0x289e2ac85110a79 0x28be00380050295))) (q (q (w 0x99a518c09d0321 0x13742534a338b42 0xb144ea89dc946b 0x50424384aa93ab) (w 0x28e623f84aa946f 0x1d2251dc48102f9 0x187251ec06d00ce 0x11a43a04a3f89ce)) (q (w 0x290e2b285d69483 0x291602b80590625 0x642523c4550b51 0xebc48c4a4984f6) (w 0x16c448785289233 0x2936288853a9497 0x87a527c7190e11 0x17044a58311052e)))) (q (q (q (w 0xe14267891694a3 0x111421785810706 0x16cc2d886050c06 0x1cac38c87050e5a) (w 0x7f429786ef0de2 0x1c142d943838b26 0x294e0258166870b 0x40c0b4802b05d9)) (q (w 0x229626988a494ab 0x1bc438c872d0c15 0x295e08382ec8c17 0x143a52cc60b0a55) (w 0xfdc2d94a5b88e6 0x27c64f886f087ef 0x126a52ec60b0a51 0x23043d14a5f8db6))) (q (q (w 0x1482460c80b102e 0x1c343794a6185ce 0x1bbe50a86ee8de7 0x74c1478137043d) (w 0x1eda386c30f0622 0x2856436889709a6 0x298e0b3802902c5 0x2412532c5590bad)) (q (w 0x241617682eb0672 0x1af2533c10705d5 0x100c2da86bd949e 0xa8a534c06b08d2) (w 0xf2c29e4a6b8162 0x29be10a830e94db 0x1274538c8ad0e29 0x29d60b8834494e7))))) (q (q (q (q (w 0x29de014802b05e1 0x294a53cc1710319 0x17e44464a7b80aa 0x24ae148892a94fb) (w 0x6a253fc04d0a79 0x41c2484a818986 0x2a162df82e89507 0xbb2543c4690805)) (q (w 0x11fc5414a898b7e 0x2a3621f80aa9517 0x12b2321c6430005 0x8641894a8f89be) (w 0xbfe1e782fe9523 0xe72549c0b10351 0xe4c49e4a958672 0x2a5e12f836e927b))) (q (q (w 0xc3a54cc1f305d9 0xe4c30d8a9b8536 0xa5c1894a9d8bb6 0x100254fc2c51142) (w 0x11a42c985b30d7a 0x228454f8a949543 0x27664ec82ec952b 0x12a238bca4f0e2d)) (q (w 0x164c2d84a4f89be 0xdcc2c886209547 0x1abe35886ae954b 0xe4418a82990351) (w 0x2a9e49e88a08d63 0x1272554c0310321 0x2aae269863512e2 0xbac54f899d1529)))) (q (q (q (w 0x2a744c74a95858a 0x1440614a9d858a 0x1541874aad8096 0x164c305852e955f) (w 0x1c64378460b879e 0x1c6609981628de3 0x1e1a558c5130bed 0x1e32559c82f06b2)) (q (w 0xbb255ac86106b2 0x125446385c10a32 0x23b255bc10711ba 0x20ba55cc2c50266) (w 0x148255dc7b70246 0x181a55ec5f70b6e 0xcc4554abf89a6 0x8760e9821c9157))) (q (q (w 0x179a168c1d505a1 0xebc1f945e78af6 0x169e2bb85a687e7 0xfba1f5c3af07d5) (w 0xebc1f643ef875e 0x86e0e9821a87db 0x87a110c1d30441 0xebc1f8421f83a6)) (q (w 0x16a62bb85a887e3 0x7d22c7c5750b1d 0xd0406f41f583a2 0x2ae618d8ab881bf) (w 0x291a495c1d11255 0x15c42c24a478aee 0x8160e782048b0b 0xeda101c1cf0405)))))))) (q (q (q (q (q (q (q (w 0xeac1ea43b78752 0x16762b9859c87ab 0x7820efc1cd03bd 0x1fb44aa41e1839a) (w 0x275618e89d492ab 0x27a2560c3211221 0x134422349e98246 0x29a615a8a68888f)) (q (w 0x22a2305c5470c15 0x2a7c4ce42938526 0x26762a38aa09153 0xa1c1c5490705) (w 0x18dc001463f8c7e 0xe31e80028c6f 0x94a31ec68304a5 0x1a8419b42538d0a))) (q (q (w 0x1a0e362841a866f 0x106a342c6c70835 0x1b3420d46a18d96 0x106e367841a8d8b) (w 0x12ca224c6d10891 0x1cac22444b38dc2 0x199637686648893 0x18f2337c7210cdd)) (q (w 0x1c84341463d8e42 0x1b1e39186f88d07 0x94a31bc7230c6d 0x1c8c34242538e46) (w 0x19b6389866c8d0b 0x1ad2339c7130ce5 0x1c0400146b58e26 0x1a8638086a08007)))) (q (q (q (w 0x1b92334c6e90cd1 0x1ba431f46cb8dd2 0x1b1637486c48c7f 0x1962351c6a50d45) (w 0x211c00b46598d4a 0x109621280168d4b 0x5a1d8c3b1002d 0x1f2400b43ad875a)) (q (w 0xe9e1d380168d9b 0x5a1d7c3af002d 0x107c00b43b38766 0x1b3e3fa8016883f) (w 0x5a368c835002d 0x214c00b46e1909e 0x1ba641c80168dcb 0x5a376c821002d))) (q (q (w 0x1da400b46f99082 0x1c4e41e80168e03 0x5a390c80b002d 0x1e2c00b47238e8e) (w 0x5600a842a802f 0x10aa395c7cd0855 0x44215400b8016 0x10ae3f0872a8023)) (q (w 0x37a352c7e10d49 0x72c36640df83aa 0xe9e3e583a68d9b 0x1b3a1d9c1d70765) (w 0x1f4436846cf8f7a 0x1b863f486e08da3 0x1ba2372c7ed0dc9 0x1f1437646e98faa))))) (q (q (q (q (w 0x1be63ee86f88ddb 0x1c4a380c75f0e01 0x1f0439047138fb2 0x1c8e39e87228e43) (w 0xc5200bc781002d 0x1554534472b937e 0xa4e00682928e7b 0xec23a3c56712e9)) (q (w 0x123c24a8483077e 0xd441a987988ed3 0x4400a884a8f17 0xeb23e4c8890016) (w 0x212a3e6c137025a 0x23223fac137025a 0x1a7c17c480b86f6 0x229441ac7331043))) (q (q (w 0x4241cc123070e 0x17ea41ec4d909c6 0xe1c46448418502 0x7ac16482ec908f) (w 0x214e49e8310909f 0x229607a81050d9d 0x25d640683cf1025 0xbb24dfc5931025)) (q (w 0x2a861628a6983d2 0x2b0e1a983590f09 0x2374562c4830759 0x4b43904ac7892a) (w 0x2ab41894ac9826e 0x15042c886049597 0xd41744acd8b6e 0x2b462328402959f)))) (q (q (q (w 0x16c2569c5db0c39 0x7f42954ad58b22 0x16ec2fe4ad78b26 0x2b6e2dc84aa95b3) (w 0x16d22d6c5ad0c09 0xb1c53a4add920e 0x15c42b985b095bf 0x73c0e6822695c3)) (q (w 0x13ac242899695c7 0x4fc0714ae58bba 0x5bc1648ae7890e 0x1bec2c24ae981ee) (w 0x45417c46fb8d8a 0x2bae2798ad2822b 0x6a2576c5df0bf5 0xc32b4aef815a))) (q (q (w 0x195e086848e8007 0x164c2954af188fe 0x2bd60fe852c95e7 0x2bde07d810f074d) (w 0x14a257cc3db0815 0x7ec17d4afb8b26 0x2c00886e495fb 0x2740614aff9122)) (q (w 0x3bc0ab4b01815a 0x11fc0e7895c9607 0x2c1608c82f892bb 0x181a47dc14511f5) (w 0x5144984b07919e 0xbbc16283309263 0x1a0c3694b0985e2 0x29ae1c88a6a8da7)))))) (q (q (q (q (q (w 0x3ba585c39515a5 0x10c29640038006 0x1b411440438082 0xbbc2dd85fa81df) (w 0x2c3e0368400961b 0xc5a588c0390759 0x18c430e4b13842a 0x23d623f88f4962b)) (q (w 0xc5a58bc9b70e39 0x4342494b198432 0x7445884b1b88fe 0x2c764a385cc9623) (w 0xbea58fc71f0b99 0x541d74b218232 0x4341b28b089647 0x2c00886e8964b))) (q (q (w 0x1a9a593c869002a 0x233c47e4b29960e 0x2cb62ef85fc9657 0x8aa597c8b305f1) (w 0x16e42464b318dde 0x2cd62c886029667 0xbe259bc3b507fd 0x1a7c37b4b3986fa)) (q (w 0x2cee34f82f68def 0x2bfe448801515fd 0x1e9a59ec0e5123d 0x23e259fc85109e6) (w 0x112c23d48f98c46 0x15ec30c88909683 0x7540e882e89687 0x2d0e2bb8b42968b)))) (q (q (q (w 0x14f25a3c5bb05d9 0x12aa5a4c4af0b7a 0x43c00b4b4b87d2 0xf7c5914b4d821a) (w 0x2cbc3534b2387ae 0x234e23f88d2969f 0x2cba5a6c0fb1699 0xa6c10d4b2f86fa)) (q (w 0x12425a8c53d0a72 0x2b3c1754b5381f6 0x2d5614f85a6959f 0xbf25abcad312d6) (w 0x121c1d84b598dee 0x2d7604f819096b7 0x186a5afc0b10191 0xe445374b61872e))) (q (q (w 0x4344e882ea94df 0x2d9654f898e96c7 0x16a25b3c0ad0185 0xdec17c4b69889e) (w 0x80417b41198232 0xfe44194b6b86f2 0x3225b6c3ab0752 0x1f225b7c0cb004e)) (q (w 0x81c1874b71886a 0x2dd623f85c296e7 0x14ea5bbc4e9094d 0x18041c6c539071a) (w 0x14c422a83ee96f3 0x114c25283ec8a63 0x49410144a580ae 0x2df628c849296f7))))) (q (q (q (q (w 0x32406580270155 0x2dfe0898314804f 0x186a5c0c10502d1 0x18a42ea4b838b4e) (w 0x2e1e31385d4970b 0x2e2609581310d9d 0x18225c5c4c30935 0x17045414b8d8e62)) (q (w 0x26725c7ca55005a 0x15f42914b91879e 0x29fe0258a7e9727 0x5925cac02b13e5) (w 0x12a25cbc3130096 0x1fc0b44b998276 0x4ec4a584aa9737 0x2e7e02686ce973b))) (q (q (w 0xfba5d0c07b0761 0x12ac2548ba388a6 0x4c40b34ba5890e 0x164c3044ba780e6) (w 0x58c02481689753 0x2eb62c485fc9757 0x1fba5d7c90f0a5d 0x14d429d4bb18b8e)) (q (w 0x1b745c645358a72 0x57a5c6c8990b26 0x146a5d9c0fd00fe 0x30a5dac5590a22) (w 0x2a6a5dbc0b1051e 0x50c3674a9b853e 0xef424a4bb9827a 0x43c07d86ce9777)))) (q (q (q (w 0x2efe10c8a26977b 0x2abe1628aaf13c1 0x17ea5e0c9f10a55 0x2f0e2ed8623153a) (w 0xc525e2c055043d 0x144429a4bc783ee 0x111c2244bc98ab2 0x111e4568599079a)) (q (w 0x1232224c47f0919 0x1a45c84bcb877a 0x2f3e0348a86979b 0x87a5e8c8ad093d) (w 0x1aec2004bd3851e 0x2f5e4f8860497ab 0x2a6234ac3610d29 0x134c3054bd98212))) (q (q (w 0x52451c460b8702 0x2f760cc818a97b7 0x127a5efc1cf05ed 0x14442e14be1823e) (w 0x2f961be885097c7 0x2f9e2468037091d 0x123a393c0830e4d 0x189c5f24be995ee)) (q (w 0x22fc2514beb8a12 0x3541d34bed89a6 0x12e45f3848f17df 0x13241be88be97e3) (w 0xeac2a189cc97e7 0x2f225fac6bf0752 0x208436f4bf78b22 0x2fe608f8be11043))))))) (q (q (q (q (q (q (w 0x187c5fdc2a10351 0x2fbe0828bee97fb 0x12525ffc5c71091 0x2022600c10b077e) (w 0x15444e64c038b8e 0x20ca602c3a90756 0x2f2c4194c07877a 0x29c42e64c098aa2)) (q (w 0x30242e64a7197c2 0x302e2ed86209813 0xbba606c9fd074d 0x303e2e3880903e6) (w 0x30462cf83d90a71 0x6a2609c0e1091d 0x27f41d84c158176 0x2fbc3e5848f0906))) (q (q (w 0x30660f582f0982f 0xd940be4c1b864a 0x132445f4c1d8676 0x213260fc3ab132a) (w 0x11fc4664c218b8a 0x309603f81609847 0x29445e4c2781fa 0x48c1d58bec9853)) (q (w 0x30ae1d5849e97db 0xe9a616cb1707fd 0xffa617c0150016 0x30c61d483ab0aae) (w 0x2bd2619c27d03e9 0x2c5c2e64c358756 0x1b42ab8c31186f 0x30562728c149863)))) (q (q (q (w 0x103a61cc4e70c3d 0x22b45f04c3b87ba 0x30fe41b8c3d8e2a 0xe9a620c33b0bf5) (w 0x3022621c0d50216 0xeac5f088ad0e2a 0x164c5eb85289813 0x7ac288897c988b)) (q (w 0x312606a8c12988f 0x171c6078c1d1011 0xbbc0f48330981f 0xcec6018af705d6) (w 0x2fc40c0817d0682 0x305c62483a70b96 0x123c2e08c0e8683 0xe9c1a087891886))) (q (q (w 0xd065f88c211892 0x176c3118c4102f9 0x305e0e3883a981f 0x266c0bf8397147e) (w 0x176c60785fb0676 0x303e42287cb0c46 0x20dc60ec47f17cd 0x21441be83a7183e)) (q (w 0x310c4fe4c0f981e 0x17ec19d817d183f 0xe9c3148be70b72 0x312e08289fc9883) (w 0x303c3b381051819 0x30361d38c411076 0x207a488c32b1221 0xd044248bf1181a))))) (q (q (q (q (w 0x303e238850c981b 0x12aa620c5650ba1 0xbaa626c4a908a6 0x1a7c4644c4f8652) (w 0x57a628c4a30dbe 0x188c5694c538112 0x315e2af85d098ab 0x20ea606cc491819)) (q (w 0x2022624c789037a 0xcec6278c598b92 0x123c2e080e102fa 0x2134624876717de) (w 0x31261948c5897df 0x30345f78c1f074d 0x304c5f883411092 0x21245f88bef1886))) (q (q (w 0x30d25f7cc0d0682 0xcac3f94bf18a9e 0x307e2c885289827 0x310e2e489a31011) (w 0x1742627c543109a 0x48c6284c5b8c4e 0x31245c34c5186f6 0x21246068bef109a)) (q (w 0x27c42944c5d8682 0x31161d58c4493e3 0x311462fca65107d 0x2144631c37d18c3) (w 0x21346248c4f18ba 0x207c1a08849181a 0x164c4f889ae9893 0x1cbc47e4c4f8756)))) (q (q (q (w 0x15642e84c5d8de6 0xe9c0f989f298cb 0x6c43c487a702de 0xdf435783a506b2) (w 0x135424b814c98cf 0x1e9c0b786e70352 0xd340d8878904a6 0x10541d2835906ae)) (q (w 0x213420c88430f8e 0x1d9c5f784fd181a 0xf7441b44159892 0xbf4461811f1066) (w 0x1a9c35588b30cf6 0x86c14c8297082a 0x16442cd853b03ee 0x319c39988fd0c0a))) (q (q (w 0x31942e7851116a2 0x20fc19387f30566 0xdf42e48c451012 0x2134624876718c6) (w 0x207c1a08849181a 0x20dc08f84a2882b 0x1b640d887a709c2 0x10661d588fd0e5a)) (q (w 0x2fbc20a84d58986 0x105640f8c490ece 0x2c12373c5430bad 0xdf445b4387870e) (w 0x20cc57b8bba8f8f 0x105419387f30aaa 0x150c2eb83411092 0x31641a08849082a)))))) (q (q (q (q (q (w 0x213220acc0d109a 0x303440488438b92 0x7f40368b3095ef 0x20fc41982b3186a) (w 0x150c2ac85650fe6 0x2bdc2ea85d1064e 0x1d9c20a88510c4e 0xd044248bef1892)) (q (w 0x11fc2534341903e 0x129c02b84a8882b 0x30d42ac883e95ef 0x1b41ff86bb1292) (w 0xea41d585651066 0x1fca582c543103e 0x2c165828b318ace 0x5ec0c98c4f167d))) (q (q (w 0xfa441f848f0202 0x2bdc25584c3096e 0x2c143b3813908fe 0x2c162a18341001a) (w 0x31125f7c47f15ed 0x2fc44194c0d8a92 0x1e9c59f893118ba 0x11fc62187670362)) (q (w 0x236c40449318986 0x24c43f98b3f8b92 0xdf452e493197de 0x312631188510b26) (w 0x103a62ec3ab0ba2 0x20cc1ef83bd00fa 0x31742eb832d0a8e 0x318e40f814f0986)))) (q (q (q (w 0x1fca633c37d1889 0x175c1938c698a92 0x31261d58c4898d7 0x207c6318c6b18b9) (w 0xcac6344c5d8986 0x1d9c2e885d71892 0x130c498884d18ba 0x2c141a0881f17de)) (q (w 0x85c22c85a89263 0x42624c53d0a72 0x12140084c5d889a 0x24a425584ad089a) (w 0x318e02580550822 0x13e2634c145095d 0x12dc29f861108b2 0x12ac57b814500aa))) (q (q (w 0x13e62de83e90ba2 0x4e442884d50ecd 0x17442558af70c4e 0x13561f485bd09f2) (w 0x1545478c490959 0x28e227cc3e90a7a 0xfa426a853d00aa 0x207c5828931107e)) (q (w 0x15425544d58682 0x2c163138c649263 0x147c635c58b03e9 0x441e1851b18db) (w 0x268c06f85c30972 0x18340e387670656 0x175c2888bc90b3e 0x20ec1a08005108a))))) (q (q (q (q (w 0x37e6328559160a 0x157c4198bf514bd 0x2fcc4ca4a5f8756 0x2da42084b058756) (w 0x29fc29c821717eb 0x157c1f08511144e 0xffc4578be098df 0x1d9c2aa806d18e3)) (q (w 0xeac19383290fe6 0x150c6304c738752 0x31bc4198c730bae 0x21341be85c91012) (w 0x2144582883b0c52 0xd0440f80df18ca 0x319a06fc4d5106e 0x2c1631388510a8e))) (q (q (w 0x231c24a85130ba1 0x21442a38c4e918f 0x318628484c309ce 0x97c1a1833f1705) (w 0x12dc226817f09f6 0x318400685090a1e 0x5fe41f883b160a 0x18721a1c4d3189d)) (q (w 0x236a5aac61916aa 0x303462287f30a86 0x17241be88091707 0x189c3148851109a) (w 0x17662b285d8988b 0x3102606c37d1819 0x20ec0bf8833188a 0x20fc40f84d50682)))) (q (q (q (w 0xef428d417f81be 0x313e1d58be0988b 0x2fc437a89b71399 0x31861d483ab0a9e) (w 0x1d9c633c32b0ba9 0xeac4e64c73989e 0x1b6c35f85470752 0x20cc63087f318e6)) (q (w 0x207c26a88371882 0x31860bf80df107e 0x2732639c4c911f9 0x2f8436d86bf0a8e) (w 0x175a63ac3a90756 0x31e61958c778ace 0x26ba63acc750ece 0x15ac59f4c7b8992))) (q (q (w 0x31f6311884d167f 0x21444ca897118f5 0xeac63a883318fa 0x21342b28c4292e3) (w 0x20cc2328b6c98eb 0x1d9c428862318ea 0x26dc36e8c4f132a 0x1fcc2a48c350dea)) (q (w 0x20fc0bf8c6112e2 0xeac26a883701be 0x154461b40df903e 0x12520bfc833180a) (w 0x71c3b344d5820e 0x20241de84d512e3 0x37c424817f0b8e 0x30161de866282ff))))))))) (q (q (q (q (q (q (q (q (w 0x12ba61bc47f11ed 0x12ec0be4c6187ca 0x4042474c7d8bbe 0xcba640c47f18ff) (w 0x16e42fd4c8380f2 0x321e25c848e990b 0x2122644c7150b99 0x30243b34c219842)) (q (w 0x5f41b484b911ba 0x17ec2fb833b0502 0xeac5fc4c0998fa 0x44272839a97f3) (w 0x5f41e1804704be 0x41c25c849502c2 0x21142e3880911ba 0x20ec06f8849001a))) (q (q (w 0x1d9c1a0813102fe 0xdf45f687a717f2 0x34604862510a2 0x207c06f88490682) (w 0x3172604c17f1076 0x17dc28785090876 0x1cf41b2890698bb 0x20cc3a287f3065e)) (q (w 0x58403d807300f2 0x2fb43d3813102c6 0x3174312885106fa 0x321c24784950b72) (w 0xd041d488450202 0x20ec604881f01be 0x2f945fc490782fe 0x24d44284be58c4a)))) (q (q (q (w 0x2fe42e3837d1012 0x3024483876717ca 0x20ec40f80df1092 0x13840bd490782fe) (w 0x161c0084be5896e 0xcec25685fd07ca 0x31f40bd817d028a 0x2fb6422800d17ca)) (q (w 0x12e40068be515ed 0x195c60144b997da 0x2bda5f2c83708fe 0x2f9425c4bed8b72) (w 0x5fc41d8907106e 0x30841a080df1092 0x41c5dd40df81be 0xd0624183b082ff))) (q (q (w 0x12e64228011185d 0x257a483c2830b1d 0x144428f4be58906 0x30260dd878897f3) (w 0x1d9c1de8495021a 0x13942834c2182fe 0x317626b894c985f 0x123c23f8c3f0b99)) (q (w 0x20cc40f85510756 0x1740b04c3f9842 0x30ac1ff81131917 0x1c5438e88ad136e) (w 0x123c23f88370b9a 0x1d9c2a883a90756 0x30866108833187e 0x41c0868c090ecd))))) (q (q (q (q (w 0x137425c4c099842 0xdf41d24c2189ae 0x13642f084bc987f 0x300e6048c02991b) (w 0x211a647caf7075d 0x17da423c12312f6 0x10dc4bdc48d0b72 0x12044a64c91886a)) (q (w 0x268a4a6cc910972 0xca42ea4c938aca 0x2c146498832992b 0xca464a8a65107e) (w 0x210e31488429927 0x324e64988090a1e 0x143c313841910a1 0x141c64987670986))) (q (q (w 0x106640f8c031092 0x2ce2649cbf1107d 0x17444244c97823e 0x159c4244c999806) (w 0x16ca64ccc991806 0x1e9a64dc2b708d2 0x136426d8851108e 0x163a423c4c30756)) (q (w 0x2fa462c4c9d8502 0x121457b4be98902 0x2f8445783fa993f 0x1b45f48c9f106e) (w 0x117c40f83a90756 0x210c2844be98832 0x212424088dd1012 0x3d41d34c9f9806)))) (q (q (q (w 0x2fa464f87669943 0x10145a84be99066 0x303441f898d18de 0x15942e8862710a2) (w 0x212440f884517d2 0x17a411184191806 0x7dc2a0883e97d3 0x1a044a4822b17e2)) (q (w 0x1ac1fe86c30d76 0x20cc3a28555056a 0x11b4238844f0896 0xea41d58be90972) (w 0x2fa620c845f103e 0x2fc40fb8a27107d 0x1aec34089490456 0xad403583fd0d86))) (q (q (w 0x20cc3a28555181b 0x12e423684710896 0x31be22f83a90756 0x2fa42db85bd0979) (w 0x212420c8c6f01be 0x1d125f4c81f1806 0x11c42258833181a 0xea41d584b908da)) (q (w 0x109c4a64c0d88be 0x207c2e88543181a 0x2134314841901be 0x2536601884917d2) (w 0x113441b88470971 0x106440f894d1842 0x30844238836929b 0x2fa62b385d0908f)))))) (q (q (q (q (q (w 0x30364a68c990fe5 0x20fc610c5610bad 0x2fac4048b83064e 0x210e313884310a2) (w 0x212440f8847181a 0x211e4a687f31806 0x12e4226884317d1 0x300c424881f108e)) (q (w 0x12e64a687f30832 0x210e37a89b716d9 0x20fa423c5470a52 0x25245f8894d976a) (w 0xff603583fd0d76 0xff25c1c64f0d55 0x1fcc2aa83a90756 0x300c424881f17d2))) (q (q (w 0x20cc21b843508be 0x12e423b874508e6 0x2c144a643fd8832 0x10d421b883307fa) (w 0x207c20c84b908e6 0x2fc21fecc031092 0x207c2ac883f1086 0x159441984650a86)) (q (w 0x174459883fd1076 0x12e62a48c348833 0x20fa3a2c2b30b65 0x1cc463d860317ee) (w 0x13241d5849b0dba 0x1fca421c3fd1076 0x29fc1d3494d8566 0x1234209803501b2)))) (q (q (q (w 0x2ed44c684371776 0x144442283bd12fa 0x106442188510c46 0x1d9c2aa8c12960b) (w 0x20cc23281c716da 0x175c36d86bf160a 0x297c24d83fd1076 0x297e1fe883b0756)) (q (w 0x1b6c3f986f30971 0x207c1d5849b167e 0x210c4288623109a 0x12e652f883f0832) (w 0x22642a388af16d9 0x12e4457c83308ca 0xff441d8a5f107e 0x313c63a87668973))) (q (q (w 0x152461a86f50dba 0x213440f8b3f0fe6 0x210c42884190c46 0x297c582883e94bf) (w 0xdcc0d24a5f8aca 0x2db436186af074a 0x20243f983530aaa 0x20cc2eb89a30656)) (q (w 0x156464987f2960b 0x2db435d89490ace 0x2c12598c8330a86 0x44c2eb832b129a) (w 0x37c6278c2b0ece 0x132c3d384c3109a 0x20cc2328b310972 0x188c52f83fd1076))))) (q (q (q (q (w 0x207c20c884310a2 0x14443a38c5881bf 0x155402e883f0fe6 0x1afc1fc83fb0a8e) (w 0x20cc23280df0db6 0x2144311884d14be 0xea442283ab1086 0x37e20c83fd1076)) (q (w 0x1d9a1d4c3fd182d 0x207c59883a91886 0xfee23f8bca8753 0xea406fc0df106e) (w 0x119406f88328753 0xea61fe883b0752 0x14f225cc9490a59 0x157c1ee8b5118c6))) (q (q (w 0x211a421c5110e8f 0x211e41983ab0b26 0x207c4a6c37d0c09 0x2db435d88cf17ee) (w 0x20cc2328847107e 0x214406f83fd1076 0x10641d4884d0c46 0x106608982f88753)) (q (w 0x1fcc2eb832b12e1 0x20cc1d485430aaa 0x37e1fe883b01be 0x26221d4c1051941) (w 0x1ec0b043fd83fa 0x1e404183a6903f 0x26261f784a692e3 0x212252fc0df17fd)))) (q (q (q (w 0x297c40480df1812 0x297e083891e81bf 0x259a582c4850951 0xb2c4954b318276) (w 0x9241258313062a 0x20fc3f9820f063e 0x37c422854b0aae 0x2db61668312967f)) (q (w 0x20fc3f9820f12e2 0x152e06f854b0aae 0x16f428f8c330a35 0xc8c5ff880892e3) (w 0x2fc606f8beb8636 0x59a5f2c0f517c9 0x20225ffc13700f6 0x212226ac5c709aa))) (q (q (w 0x13565f884d50bae 0x22ba5cbc137172d 0x21445c3883b0996 0x294409987a70686) (w 0x170423f8837172e 0x20fc06f87cb0922 0x4dc529894a8687 0x4141d3848d01be)) (q (w 0x15942a1834301ea 0xd0e26a856714ca 0xb140838b6505d5 0x17142e3884d1012) (w 0x212406f88450f96 0x252c0258a5089ab 0xd0c26a47a782ca 0x4141628a9889ab))))))) (q (q (q (q (q (q (w 0xe9c06f85c71012 0x37c26a8137025a 0x37c5f583431092 0xe9e22f850a8687) (w 0x152c59f44d58986 0x22be31185d48a97 0x232a1d4c0590751 0x83c1894a518c4a)) (q (w 0x12c0268b9c94a7 0x58c0838c58967f 0x2d9418d8c5896cb 0xa941d24b6581be) (w 0x152e2a1854a973b 0x41c4ec8aa71529 0x171c40482c50636 0x2fae06f88450f96))) (q (q (w 0x1e2663f81c10f11 0x1b6c379852d18bd 0x37c19183ab132a 0xea448f4bf183ee) (w 0x2fc441b847f0956 0x22bc4288b851076 0x21241918b65109a 0x1e221d4c0df17d6)) (q (w 0x2e1441d83a91296 0x37c5f588490646 0x301a1d4cb65109a 0xd0c2eb88490a96) (w 0x301a2a5c3a90a86 0xc7c42487f30aae 0x37c1d4854b0646 0xf243e643a98686)))) (q (q (q (w 0xd0c06f87cb0752 0xea64568a248687 0xbb22a5c5651421 0x59a3c4c1eb01e6) (w 0xeac57d47f3811e 0x214613d81f4906f 0x264a57dc395062d 0x1d9a5b2c31903d6)) (q (w 0x2b7a5f5c3431862 0xfa45ad4adf871e 0x62a5f8c4ad0952 0xa542d44c03813e) (w 0x7ac16382e8980f 0x303601c81f49813 0x1ce2609c51111e5 0x25fa60bc1c9036e))) (q (q (w 0x266c596497f838e 0x15442e64b2d84ce 0x4400a87009857 0x1912618c7750016) (w 0x3172619c48301f6 0x2eb41334c35890a 0x2eb61c8838b131e 0x28fa621c33f02f9)) (q (w 0x42627c5b90c4a 0x17f262cc46d08e6 0x29862de85b914c2 0xbe262ec93d13d5) (w 0x99a62fc8b3023e 0x17dc1408c638672 0x12145bb4c6f8bf6 0x31d6098816096ef))))) (q (q (q (q (w 0x148263dcc430345 0x15746094c938b16 0x49457e81de9827 0x1a24343863f0cda) (w 0xa8422d85a683bf 0x3266264849c95fb 0x16443e984f30c3d 0x1fac3ce8373023e)) (q (w 0x2c845ef82fb0a56 0x19dc459894912de 0x157c3ed82b315c6 0x2b8a64fc1cf0a86) (w 0xf3c159852d0dde 0x73c2a185590fb6 0x2e9c5318b5a9943 0x1efa466c135119a))) (q (q (w 0x322c1124b5b8b92 0xacc4b7869b133e 0xcac19187bb0f86 0x322e0b181cd039e) (w 0xacc39d80890f75 0x3946454ca3856e 0x329607281629917 0x1f9c652832916b5)) (q (w 0x322e64587eb0c46 0xe92652ca650fb5 0x182c3e74ca78d4e 0x4cc2a587d30f3a) (w 0x22da305c1cf0276 0xdf4654c69f0e66 0x1f6c30587c312de 0x1fac0ad81cf14ca)))) (q (q (q (w 0x267c112460b8c4e 0xbec041869b0f76 0x4cc09587c30d9a 0x17408981cd039e) (w 0x6dc3eb4cab8092 0x32ac3ce860b195b 0xca40b4460b9946 0x1f9c2e48ca38f7e)) (q (w 0x32643f586231957 0x73c17d869d0dba 0x1f5c3148caa995f 0x4d43e187d3195e) (w 0x32ae30581130266 0x17243f386291959 0x182c6518cab0f3a 0x18d2305c0e51916))) (q (q (w 0x164c3ed4ca3919e 0x32b60dd877e9957 0x1dfc0a181090d99 0x34c0d881bb0f3a) (w 0x230c377852a995f 0x1eec3e785490566 0x73c2c98b651486 0x329431387eb063a)) (q (w 0x1bbe18e85d5063a 0x1f5a652c31d0ba9 0x32bc3778cb1838e 0x72c4e88cac8ddf) (w 0x1bbc18e8a9f0fbe 0x1b3413d8aac995b 0xe2c07b82671256 0x70c3ce877f0e76)))))) (q (q (q (q (q (w 0x1f7c0e581b10376 0xbac4ea82e90626 0xc7454f82c5195a 0x1e72377c6ef13c2) (w 0x1bbc3ae8ab9036e 0x27545c387d693ab 0xdcc36049d5863a 0x1cbc31a86050f3a)) (q (w 0x73c2c9852b0de6 0x1cbc4e289e08d83 0x14ac3e986f30276 0x15643ed85930d82) (w 0xb140e789a30a86 0x27543f586ef0eba 0x1bbe57987da8d83 0x27162a181cf0ab6))) (q (q (w 0x3be0e681cf01dd 0x3bc3dd855d0ddd 0x150c0e789c50f9e 0x1c544a4871f0d02) (w 0x1bbe0878a6881df 0x1b044e2c5c50fc5 0x29a60e0877e93ab 0x27543f382c51272)) (q (w 0xacc57149398632 0x173438f8681195b 0x24e43dd8543195f 0x1f8a49cc6c10fc6) (w 0x32ce2a186c1195e 0x150c36085cd0fc5 0x1fac3128a9c996b 0x72c0f580ef05d2)))) (q (q (q (w 0x27543f382c50fbe 0x32d418c89390fae 0x1d72077ccb30f76 0x1eec5b280ef020e) (w 0x1bbc36640ef9966 0xc4c10680fb1273 0x9224eac319058a 0x1faa0f4c1e90052)) (q (w 0x1e740f1893d1556 0x1240a187d30492 0xc340f486cd0292 0xc6407787df0396) (w 0x24e2077c0d30226 0x34c077830f00aa 0x3be18c82c513aa 0x2aaa0f4c2910489))) (q (q (w 0x3bc5b2430d8236 0xc6416286ee81df 0x24e6261849c8ddf 0x32ba4eac2151499) (w 0x1eec36087e30aa6 0xef420640ef81de 0x1a5e34b896e8d83 0x2b4a526c5531959)) (q (w 0x2f7c3f5837309be 0x2bca54ec1cf12de 0x17041764caf839e 0x99c2fa8c089967) (w 0x9244f1851d0416 0x1f6c047851103d6 0x150c2a885450f9e 0x1eec2e687df0396))))) (q (q (q (q (w 0x22cc4cf8715149a 0x18943f5896f0d36 0x73c5c287e3156e 0x29320e5c0ef0f86) (w 0x73c31287eb0d2e 0x32d62738508956f 0x25bc4f487eb0f3a 0x29340e786771166)) (q (w 0xc943f187bb156e 0x297c3e981cb0652 0x32220e5c0ef0f86 0x32de0e7896f1166) (w 0x1f3c623cc470fb5 0x32e62a185510a8a 0x1fac55b87bb196e 0x1f0c31486250fc6))) (q (q (w 0x47c3e94ab781de 0x2a760e78a9d05f6 0x1514623cc470f75 0x1f3a65bc5430aa6) (w 0x32de2e68cb70aa2 0x2adc54e88b30e2a 0x3bc3e181cb0eba 0x2adc2a185d0953b)) (q (w 0x174265dca9d0fc6 0x32f654e87e3156e 0x2a743f18ab7193d 0x1f0c0e5875d197a) (w 0xdcc5ef4c9f81de 0x1e743f584e718aa 0x2a743f18b2112de 0x1b411486771166)))) (q (q (q (w 0x73c65d8c9f0f9e 0x1f0c0e5875d039a 0x47c17d41cb81de 0x1eec19385d4993f) (w 0x2adc54e87e30396 0x2a760f889e28397 0x164c1b989eb0fd5 0x2ade2958bdf0b22)) (q (w 0x175419481c70eb9 0x1f0a65dc1cb0fae 0x2baa65ec0ef06fa 0x2c845ef879d06e6) (w 0x16f44be4aeb839e 0x33062a985cc997f 0x154c2a28c470f9d 0x32dc3f14c478aa2))) (q (q (w 0x1a045264cb79976 0x32ec3f18cb70e3e 0x29a61b28a68996f 0x306a661c1cb0fae) (w 0x32dc3dd8cc3020e 0x47c57587d29837 0x73c4b782fb0fd6 0x1c5465c85cc95d7)) (q (w 0x32dc3dd8aeb1166 0x3bc3e18c1b0eba 0x2d42575ccbb0fc6 0x1eea60dc5cf1892) (w 0x17343f18327195a 0x1a6c459899f0e2a 0x1a6c3798af2996f 0x164c5e04af392de)))))))) (q (q (q (q (q (q (q (w 0x18125e0c1cf116e 0x2f7c34f873317ee 0x72c3eb80ef0f86 0x18bc1be8bc10fb6) (w 0x72c07787c30fd6 0x13cc0d44bf795d6 0x1b3408f80ad0fa6 0x41c08780fb0eba)) (q (w 0x1cec3ce81eb05e2 0xdcc1bd81130f76 0x2f7c17d8a4d0392 0x173438f869f0d02) (w 0x73c5fb86230fc6 0x72c3eb80ef0f86 0x72c3eb8a6915d6 0x1f4c279895c8d9b))) (q (q (w 0x1eec192875d023e 0x1e7438f8681149a 0x188c3f1837b0b9a 0x2f7c17d8cbd0fd6) (w 0x1f0c0e786cd196e 0x18ba366caeb01de 0x1d7239dcaeb0396 0x1cec0e3895d9346)) (q (w 0x1b342a181cb0fae 0x188c62387e28397 0x2bac36685430396 0x1f3c4cf88c28397) (w 0xacc4b788430d36 0x15642e886270fd6 0x3bc3e187df039e 0xca43ae83270f76)))) (q (q (q (w 0xdf42a48bc08d9b 0x3bc3e186270fd6 0x2a3a39dc3270f76 0x14b408987eb0796) (w 0x22cc4a482fb12de 0x19dc6564a4d839e 0x1cec2e88543149a 0x3bc3e186cd0fb6)) (q (w 0x1812366c3270f76 0x25bc1be873b8d32 0x293607787c3039e 0xca43ae86cd1961) (w 0x119442187ce8d9b 0x1c4429585b30fb6 0x2b8c33b86811292 0x88c3ef81cf0566))) (q (q (w 0x1b3463b4a6981de 0x29a653487bb151f 0x29a4373c6cd0dcd 0x18842dc84a894d3) (w 0xdec089879d09e6 0x22cc5ef82fb06e6 0x1eec1598ae30cee 0x73c5348591151e)) (q (w 0x1f5c37380ef0f86 0x32aa373c6cd170e 0x1fac52685d70ab2 0x1f3a366c6cd0dce) (w 0x1f4c373c5651942 0x159c3dd479d8d9a 0x73c64f479d8f3a 0x29a63ce88da949b))))) (q (q (q (q (w 0x19dc4598a4d12b9 0x1e7407787c3195a 0x1b343e98a690f76 0x25f4172849481df) (w 0x15241de87db0a22 0x1e742eb83270f76 0x236c3dd46cd81de 0x3be3ce80ef0aaa)) (q (w 0x271407786cd0f9d 0x2d6c077c1cb0fce 0x1b3622a83ec8397 0x2576479879d8a76) (w 0x28923f1c5c70fc5 0x10dc28d49c58796 0x1fac65787da944b 0x29a619085d6949b))) (q (q (w 0x1742547c3231709 0x72c3f38aeb8c52 0x2f061a385fa96b7 0x26525efc5b90925) (w 0x2d6c6584bf78796 0x327e5f98c98988f 0x73c4d54ca1823e 0x26ac50887c29357)) (q (w 0x1fac2648c470eba 0x72c3f385d10c46 0x159c3ebcb5b0fae 0x1eec37387d68fd7) (w 0xae44ad46e78fd6 0x123a3f5c0890faf 0x113428749ab990a 0x32161658a7496b7)))) (q (q (q (w 0x3bc3df86e70fc5 0x32ae089849c8dcf 0x1f9a657c3b51769 0x2cf43e94cb78396) (w 0x18a46584b3d8dce 0x176c2ac8a4c9963 0x174459e82d71782 0x25240e587e7039a)) (q (w 0x3bc3df8ae30cee 0x72c3f38cb10566 0x15541fd87ce8397 0x72e37387d30396) (w 0x72c349899f1959 0x210c1858a268397 0x1f3c3ed88f507ba 0x150c2aa85490bae))) (q (q (w 0x1f4c3ef82230396 0x159c62341cb8dce 0x17520e5c1cb0f76 0x1f4c191813b1916) (w 0xf760e5875d0dce 0x1f6c3058ab70f85 0x1a4c2ac82d707ba 0x19dc4cf88b31292)) (q (w 0x1eec159835115c6 0x73c63f877f0ace 0x11fc07787bf039a 0x72c3ae86e70fa6) (w 0x1dfa0e7ccb70a86 0x73416b835118fe 0x1f4c23f80ef0f7e 0x210c3ed41cd8dce)))))) (q (q (q (q (q (w 0x2b8c2aa85490f9e 0xacc0e68693133e 0xcac191860b0f76 0x1d740e785d10bae) (w 0x1b9c3e987df0396 0x3be07787bf0fc6 0x241a0e5c3430ecd 0xc7455741cd887e)) (q (w 0xd0e18c8aa0839f 0x2b5a1eec3250f11 0x345d2460b8a92 0xa4e21382928dcf) (w 0x1bea3aec107158d 0xc745e146fb8ae2 0x111e26884468ecf 0x25604a8005012d))) (q (q (w 0x25e16082550585 0x2382160c2c907b9 0x118422342c38c46 0x2c342dc8b7c87bb) (w 0x248a223c5fb0bfe 0x1daa3bfc10d118a 0x25aa3c4ca3d1316 0xc842e947bb8c4a)) (q (w 0x1f0e23c850e8f7f 0x1f3e1e78117093d 0x14a23e9c5670489 0x192c38a47db879e) (w 0x1f7e08f81568c97 0x123a3f1c3cf093d 0x48417d47e79232 0x23d60818b9a9087)))) (q (q (q (w 0x241e09780f302c5 0x262e44685c51111 0x293626684cb10dd 0x29343d684c90f71) (w 0x2a8630685c2949b 0x1272557c5a10c41 0x134c24e4ab78246 0x171443c4ac78246)) (q (w 0x2b8e2e0848e95af 0x15dc5194b0d85da 0x2d6c2844a338a82 0x2d6e311896a967b) (w 0x16bc2d9826b0df5 0xdf45a783a49737 0xa7413f8c62969f 0x6940d1818b031a))) (q (q (w 0x213e07d884e853b 0x2e96024804d0959 0x180a394c7290c11 0x1ae41ea4603899e) (w 0x133c268891687ab 0x11c400546b981de 0x18945854bc188ee 0x311e2de84929787)) (q (w 0x18ca1c1c0ef0705 0x3bc31b463381de 0x190e07786428c6f 0x18fa31cc0ef0c71) (w 0x3bc344463f81de 0x1a2e077868a8d13 0x18f2343c0ef0d0d 0x3bc129463d81de))))) (q (q (q (q (w 0x245e077891684a7 0x77a001c0ef0005 0x3e436740ef81de 0x318e2b38a6883bf) (w 0x322e07880fd1095 0x19d631f86750405 0x29a2350c6a10dc5 0x157429d46e38ac2)) (q (w 0x1942656c511041e 0x2240b346518c66 0x32de23287289963 0x59a65cc4650b65) (w 0x1fd44258cbb80f2 0x443894cbd8e4e 0x330e43a80150016 0x12a2662c9450b99))) (q (q (w 0x17da663c4870282 0x158c29d4cc98b76 0xa040c84ccb8b7e 0x74c4e14ccd8506) (w 0x333e18d8a9e9387 0x126a070c0e11475 0x18dc0934a3b879a 0x95412f8368824f)) (q (w 0x334e18c89c099a3 0x335610883e90a79 0xc541888207134d 0xc6c54c49a78642) (w 0x24f43104cd78206 0xefc082849499b3 0x3376087849299b7 0x89c66fc67b0e59)))) (q (q (q (w 0x164c2a481fd0c0a 0x338e2e3888899c3 0x2232672c04d07d9 0x16429c4ce78b8a) (w 0x33a62bc85770a76 0x864675ca450a81 0x1dd2676c5790aee 0x3643524cef82ce)) (q (w 0x15ec56782eb0b86 0x3fc3ba4cf18af2 0x31a61f48c6899e7 0x5a267ac5c7102d) (w 0x1a9267bc16701a6 0xbda67cc12d026e 0x15d46224cfb83fa 0x159428e4c458af2))) (q (q (w 0x89c46181d910ba 0x15b267ec5790aea 0x33fe29285cb077a 0x122c67c82d10b85) (w 0x33dc0b38107020a 0x222467e877502d2 0x17428e852119fe 0x15ec113822b03b2)) (q (w 0x15242bc857504ca 0x311442e4cf98ffe 0x10bc369846a988b 0x16cc30184c909a2) (w 0x15bc2c98aa3093a 0x11fc4c446d3908a 0x160448b4cfd97de 0x15ec2ba85f699ff))))))) (q (q (q (q (q (q (w 0x340e10f830e9a03 0xc42682c1fd0455 0x340a5e2c30f178a 0xfe2681c1cf058a) (w 0x15ec5ba4d07879e 0x21fa5bac2c50af2 0xf2c29f4d098ab2 0xf5632183d49a17)) (q (w 0x150418b83cb13c9 0x34361628cf493cb 0x303628e8c0d0a35 0x343e2bc857504b6) (w 0x344604c83c90075 0x1a92689c3c90a41 0xe6a079c0f30206 0xeba081c05700a6))) (q (q (w 0x128268ac03701aa 0x295a5f9c4c917e6 0xaf268bc2c50636 0x346e1308d1984b6) (w 0x15e42ba81eb0a39 0x347e59d871e9a3b 0x34862e38d1d102d 0x33cc3ca4d239a36)) (q (w 0x346c2ae8d2299e7 0x14ec11885d69a4b 0x15dc69288890ac2 0x12a2692cd1b0af2) (w 0x22dc43f4d279296 0xdf4694c8cf1a4a 0xc7c09983149a57 0x2f441e786d29a5b)))) (q (q (q (w 0x151446788ad054a 0x31da369cd2510fe 0x15e42ba851d0472 0x226211ccd211112) (w 0x237c1d24d21915a 0xbb407f836e91bf 0x7f44b7436f85d2 0x34c638f869f1a5f)) (q (w 0x127a038c65100e1 0xaf21e9c3d3024a 0x8e6130825b0472 0x186a328c3230ba9) (w 0x33ca699c5770af6 0x3c43524cf38382 0x2e9c39386a49a6b 0x1ecc3ca872799ee))) (q (q (w 0x71c0db81c10eea 0xafc15e8241047e 0x90611c825b04c2 0x262a336c66d0d0d) (w 0x90443a86270c4a 0x9046808ce68483 0xaf411f85d49317 0x96c120898b1112)) (q (w 0x346a120c23904c2 0x33ba4c5c2390ace 0x34ac38a4cef838e 0x224411c85430b9a) (w 0x34ae4c588890482 0x29f269bc06d0459 0x15d42bd834706a6 0x171c5ba881694fb))))) (q (q (q (q (w 0x262c4448d2b1056 0x1734694871496eb 0x150c18a83731a53 0x22444c588890472) (w 0x2640624d2b8482 0x21d43a88a7708f2 0x70c1a3885d0f2a 0xe943f181bb038e)) (q (w 0x1c7c38a86af115a 0x4f43ba86a50b9a 0xe740cf81330286 0x34ac089830f06e6) (w 0x21fc152826504c2 0x222411c85431a4a 0x2dd443482411316 0x96c11f82bc94ef))) (q (q (w 0x33d411c8a7704c2 0x34a253bc98b1112 0x262c44482390a86 0xdf4694c2411122) (w 0x9044488a771056 0x34c4686882a94ef 0x8e42a187ff0b9a 0x262c4448d2510fe)) (q (w 0x29de53b82411122 0xdf43698b7f1055 0xafc69480bd06e6 0x173438a871b0e16) (w 0x22242a1826104b6 0x21a412088911316 0x8e453b823f16ea 0x12c119821e817b)))) (q (q (q (w 0x8e602c89308467 0x348a11fc4b90e29 0x90605e8d1b046a 0x33ca12dc597122d) (w 0x175c44444b9838e 0x2f411882350482 0x147205ec2611a32 0x86a11ac5790aea)) (q (w 0x329a120c53b19d2 0x902369c8b30566 0x9062bc82610aee 0x1862498c5c9102d) (w 0x262e2bb857b09ce 0x175c19583291a1d 0xdf441a860894ef 0x1dd25bac4c9023e))) (q (q (w 0x29de43a8a77038e 0x26025bfc5d10c52 0x2dd42648bf30a4e 0x29da4c0c11f06fa) (w 0x338253bc5d10c4e 0x1ffc1be887f0566 0xc74193882b0482 0x76453b88910bae)) (q (w 0x2dfc4468931046a 0x9060ec82d6846b 0x140253bc4c319f9 0x1f6a5bfc4650992) (w 0x2243934bf3921e 0x1dd43a887b30f2a 0x71c0e481b70382 0x8d42b387fe8e4f)))))) (q (q (q (q (q (w 0x33860808162994f 0x33ba674c5650469 0x22c44de811300ba 0x233443483cf03fa) (w 0x8d42ac887f0fc2 0x329c42e81c70eea 0x7243a881b70f66 0x29ec10f4cef99d2)) (q (w 0x98409988eb19e7 0x59a686cca70446 0x17431080cb033e 0x15ec67789bd0986) (w 0x108c23d80bd0aee 0x21a41e7842909fa 0x1f840e48751119a 0x20ac0fe8ce910ba))) (q (q (w 0x1dd40db87b31a1a 0x156443f8ca7038e 0x298c69a40bd846a 0x1dd409a8ba702c6) (w 0x1ecc0e48751038e 0x108e0e08795036e 0x32e43f0cd210e09 0x150c2ac887f0b26)) (q (w 0x217465382b3046a 0x108c43484c919d2 0x21d205ec0bd1122 0x262a211c0bd170e) (w 0x20d447e48cd8c4e 0x262e1be8835823e 0x21a427081471a4d 0x14841da83ff079e)))) (q (q (q (w 0x7dc0fe81d91056 0x1a0432788c3045a 0x15e42ba87330e5a 0x340c4984ce980da) (w 0x329c11182350ab2 0xdcc1be882b04c2 0x2e144468ce9116e 0x224465382b30a86)) (q (w 0x21d40d887b3119a 0x21742ac887f017a 0x26ba674c2350aca 0xd1c1d24987930e) (w 0x261e1e7898699df 0x2e9c10f8b6d0d49 0x298c02e8b910ea2 0x134c3d9813302ce))) (q (q (w 0xf3c1c1882b130e 0x88c422856f04c2 0x7f467c438390fe 0x2cfc352456f8446) (w 0x4ec373816714c6 0x1ccc340856f1056 0x159465382b3135e 0x1dd411a855910fe)) (q (w 0x29dc211889119d2 0x8d42ac85650852 0x15941c1885c8853 0x21a411a85590566) (w 0x1dd45c2888d0852 0x224405e887519d2 0x8d205ecca70846 0x6c43d943838ace))))) (q (q (q (q (w 0x22440e38875119a 0x22cc67d8d088847 0xacc53e83a50d4e 0x20ac3ff88170853) (w 0x1dd4191832b0652 0x224430d83730846 0x2f42e785770af6 0x32a467d4423846a)) (q (w 0x2f42e78d008adf 0x156411a4577846a 0x22dc66f88c2908b 0x2336159837d03fa) (w 0x23fe45b88ff0749 0x2334415831d1261 0x8d43ba856510ba 0xe0c3ff884510fe))) (q (q (w 0x108c05e8577111a 0xfbe02983ee8707 0x1ffc40b837d0851 0xc8c19583291056) (w 0x2f42e784230706 0x8d667180bd846a 0x1ffa1c1c03503e9 0x1adc1db44239a3a)) (q (w 0x4f450144298c86 0x17f22bbc483059a 0x23363ca884586ca 0x126a498c3770c09) (w 0x15ec42244438886 0x19c23548458aea 0x29de03684029407 0xe9211ac235102d)))) (q (q (q (w 0x15d45284a7d8566 0x45c08e864296db 0x1e544228cf4823b 0x166c34346438376) (w 0x32a61e5849a994f 0x259a66fc3191141 0xfb2671c14709c2 0xabc1d24ce980ae)) (q (w 0x1544622435786ae 0x311605e88890a86 0x22243ba86431119 0x2f444485c5017a) (w 0xdfc1bb86888c87 0x2ffc07981628eeb 0x190c18d83cf10ba 0x21764a48c8881e7))) (q (q (w 0xe043d981331141 0x2ffe321831b06e6 0x1ffc67882b319dd 0x190c18d820f19da) (w 0x164c2974ced858a 0x7dc676887f01e6 0x4cc162831b0626 0x252438f86af0c86)) (q (w 0x2f444485cd0e2a 0x3cc0d687b281e7 0x3ce5ff88450f2a 0x121c52a8a7b0d49) (w 0x21a409d85c30626 0xc6c2bc857b01e6 0xe92079c2c50c86 0x15d42bd8579913a)))))))))) (q (q (q (w 0x22419281668d4b 0x1ffc3a884190c86 0x1a7c35282b3056e 0x2222352c88d0d5e) (w 0xdf435280bd163e 0x3ce44680f31056 0x3ca352c1070c85 0x3ce05e88890b8a)) (q (w 0x31d23a8c10b13f9 0x3cc67a484580e6 0x14ba079c0bd1112 0x339a43fc31503ee) (w 0x3cc448887516da 0x108a079c0bd1112 0x150c05e88890aa6 0x2f44448cf501e6))) (w 0x1e7 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,62871669684270893469147278),(33,1612345848115683335),(56,178283313818643190094904737796),(74,900812294652559497),(75,11879645328),(94,2040043),(111,1491011),(112,116010960257179),(119,421967749017640905964235219188644524998660),(121,1925216),(129,76774980796214072717860999),(138,1396149973036507155),(140,170427993546777),(142,15089828501747556081668),(147,163424406791147737239764647940),(191,13490364569),(229,548888),(230,16913375373),(231,1121500773102297223),(239,6198813155830516449320),(240,1315079681447600132),(244,70124745022643199228035236),(250,810742502202318980),(257,10847144907794660253702),(258,10847144912193109417990),(269,819750800968704134),(270,1035927981531660455),(271,1035923583082487942),(272,1035927981531652230),(281,1035925232752582793),(282,1925300),(284,118211594215559),(287,1697914241036107814),(288,1387199398966370324),(297,1769972931565568044),(301,2251609940426824538008949281472556),(329,68009752131199995640766599),(334,579423039746007819116631736468),(352,99517144965267),(353,140204713124028),(360,837769598330101906),(383,31133049917342388060471318),(390,69824827088921),(411,1891545932383084570),(416,116009349464196),(417,824258248953725061),(427,175930249560109),(437,1135011022027194523),(438,138551150149788),(439,623978001639660807331530440857),(440,4685968450061844856880),(449,810742502202318997),(450,1855543526596149296),(451,1396185707164459033),(454,9187550532977523703934),(461,76774980719648479999344782),(467,140752589668433),(468,227059285286982),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(475,178125984538628),(489,1540287703248461831),(490,252563344724350999821138575364),(494,1860056470931497033),(501,1035945575865450695),(502,963883583378350214),(503,1035941177416278159),(504,1035945575462789254),(505,1035945575865442438),(507,111225234156656598360391689),(509,1761481),(510,38387195238940657773371433),(522,14899929286),(524,170434436251703),(525,15053020595190753755202),(527,923326993851793540),(530,932334193106534532),(532,2804215883863232135172),(533,119860593524899),(540,67707446857794294348103816),(545,1540282755446349903),(547,1153060605445709972),(548,1761476),(594,122608969900183),(601,1891563526716874778),(604,129204764188769),(618,140752588628049),(636,8560329705975069728903),(664,1076488417469587590),(666,9187550532977523703905),(677,136902688039065),(695,572013781686083625),(699,100615985537171),(700,11807055755334629441584),(706,1639378441399271468),(711,138554371571884),(718,13503584176538181550126),(723,131407076245678),(724,139654017433774),(726,1720444882080219185),(748,140754200109240),(755,1144052860663316666),(769,1720444884026613847),(773,1612358492499664937),(793,1751936540138848260),(794,210015244443679),(795,1769950938648330244),(796,1787965337157812228),(797,8191210155471250104470),(798,1751958533056086060),(799,1823994134176776196),(800,3318039),(801,1925272),(802,7748447747163028619411),(803,138553498271797),(804,1544791853705510950),(805,207264250781766),(806,3547445),(807,3449161),(808,140754199961753),(811,14094344349),(812,3350805),(813,6825997952935096811548),(814,1134991228737126452),(817,14430011540),(818,3514649),(819,3547417),(820,3318043),(822,1319612968828518444),(823,3186983),(825,3252519),(826,252559716987521837668862312452),(829,3449129),(830,1157565308677652533),(832,3547433),(833,14352044320389790793794),(834,14499618272979467206722),(835,1783483730447679532),(836,1819512527466643500),(837,1842030525603495980),(839,2531625),(840,3449141),(842,828762948898234525),(843,163286000001062),(844,3137847),(847,3547447),(848,12876304794493026664514),(849,3350847),(850,15772065941),(855,3547457),(856,8191183131675536384150),(858,3252549),(860,2576128491667288936085707345477676),(862,3023177),(863,3481929),(864,1044949476249747592),(866,14942340130748496445506),(867,3219821),(868,14610298737421724516418),(869,3318109),(870,1076477972109123718),(871,756685010740740136),(872,900800198816596040),(873,170978219360297),(875,89464347903039054343880729),(876,3449175),(878,3514711),(880,1134987379439861884),(881,136904701305001),(882,1143994578694602878),(883,1035946125218201747),(884,963850593599782998),(885,3514721),(886,819735405523927094),(887,100617462030469),(888,3449191),(889,3481959),(891,2941239),(892,1035908187637710950),(893,37480722203628425615786028),(896,684627416702812184),(901,3481969),(902,569509848836932697064733999257),(905,1008886589873487968),(907,3088753),(908,828762947421675668),(912,810728206269186100),(913,657604719426961424),(914,3416445),(915,129204965679201),(916,38387453524886736060530736),(917,70730683699002957085638806),(925,170982581846078),(926,486428896494166033),(930,1657385142991847465),(931,616564870247980526487073112232),(936,1286277),(942,815240603264663684),(947,77078356174458869278744738),(948,110511791440006),(954,1819524075560099884),(959,140754468380829),(964,900803498021822473),(965,138548934582325),(974,574474002033391393989526339718),(979,4665476675153802595281603067560084),(980,711649014467035166),(989,1148557009174143198),(991,1153058409375260841),(993,140752589496465),(995,210015244574775),(996,1117012568181407864),(998,7268841412844082880644),(999,12618036865012607426579),(1001,9187307307807158878372),(1003,7674633757517367353480),(1005,13208364209916567281737),(1007,10330568524683177787400),(1008,1661884893657489481),(1009,1540287703248609302),(1011,945865335302799494),(1013,7674633757517367419025),(1017,905324691513876630),(1018,9150409303414520447096),(1029,170430141227039),(1039,905307647808536711),(1040,188570405363734),(1050,4685896380920115945497),(1051,1612358492567167043),(1052,69824827285535),(1054,9408893443614701092999),(1056,1153060609606918317),(1057,1396163716931960851),(1058,716156463324733575),(1059,900789751375331395),(1061,1116972980930379896),(1063,101167217844371),(1064,810740302977540228),(1065,631420148985217471730276384918),(1070,24093073512),(1087,7261573110939566342481921585242182),(1100,1540287703718486089),(1101,1035927977974374454),(1103,828761848849604741),(1104,855785096552554646),(1105,6936804533563372576901),(1106,756688860038086696),(1107,779213455781740692),(1108,579411555725583813176189960340),(1109,108313439240333),(1110,3383639),(1111,140204713124024),(1112,31133308234815862091358230),(1113,3383607),(1114,1071984270166614182),(1115,210015244574782),(1116,950367835888459945),(1117,1153061708313116883),(1118,8043492071200085131404),(1119,188574767759422),(1120,8302039248048467902494),(1121,10920801280799883444249),(1122,2056340),(1123,140754468937876),(1124,1396163717401862175),(1125,140754603188460),(1126,9335178530962019885084),(1127,3383679),(1128,572008835561537558),(1129,118210990350469),(1130,981885336094474395),(1131,140204713124076),(1132,8707673920001390084148),(1133,136904768397481),(1134,14094344345),(1135,169878707732528),(1136,140754603188412),(1137,833250051756556328),(1138,1148557008301367469),(1139,140204713124072),(1140,6641503475754548494366),(1141,9408668240539762811030),(1142,9408668240540568117398),(1143,1049422284114690072),(1144,1062973770363863209),(1145,8560329705973257527465),(1146,828761847507329157),(1147,14094541001),(1148,1148557009912430780),(1149,999917328266420359),(1150,210015244501047),(1151,572013781686124592),(1152,140204712927420),(1153,84122639171612),(1154,76169374120719644240347284),(1155,968375087102369939),(1156,756688860037414952),(1157,900804048113434676),(1158,202868419051582),(1159,3023207),(1160,136902687924377),(1161,1116976830227611700),(1162,1143998427991883828),(1163,262470492037476332793191841836),(1164,896315842521899142),(1165,6936804533563641110676),(1166,86321931665544),(1167,1761428),(1168,7010591510957722353799),(1169,1153060609606459549),(1170,833250047327371304),(1171,6825997952930667626524),(1172,1044947826982305928),(1173,1053947328648847525),(1174,3416373),(1175,833258850064728118),(1176,210015244632123),(1177,1139548704635600920),(1178,1153061709319413917),(1179,9334881264245931221140),(1180,188031454339094),(1181,7010591510958125162646),(1182,9408893424920318804130),(1183,13154803860),(1184,1148557009912398008),(1185,1044936279962443912),(1186,3449209),(1187,3088705),(1188,3383655),(1189,950360688727212182),(1190,210015244632119),(1191,1153061707440586911),(1192,227055460081686),(1193,101166009729078),(1194,9371635123209427206198),(1195,13154689157),(1196,12101532526851584565256),(1197,7674638264415529607304),(1198,4706091024657542299553403883536518),(1199,14094508180),(1200,579423947990079194407487381654),(1201,170427993604127),(1202,14094073989),(1203,14899929238),(1204,1121498015665127448),(1205,1153061709319880926),(1206,1761485),(1207,170432825581606),(1208,8560239617486827618436),(1209,85772108308504),(1210,8486403092793753395252),(1211,9371954918370892693659),(1212,628941247698974383220349649038),(1213,140754468831428),(1214,127558517072036),(1215,10604445793),(1216,4685936918815998140441),(1217,10921215642752396894246),(1218,9187523483888545759384),(1219,572013783833829449),(1220,69521425950599287018160262),(1221,572008835561480217),(1222,9298212983020935807172),(1223,9335106447525834768546),(1224,123709488234655),(1225,828762948898160788),(1226,1540300898059345990),(1227,9224371956382669463709),(1228,1139538264241840324),(1229,9335106447525364908189),(1230,38387195130844919390937096),(1231,3481897),(1232,1126024165750956215),(1233,136904768397465),(1234,210019539738718),(1235,616564868735153834017265303702),(1236,75262642718388286111776792),(1237,140754468438164),(1238,1139534965237235890),(1239,210015244574814),(1240,139654889193525),(1241,1148555905367113890),(1242,391851654179504150),(1243,3514697),(1244,2695465),(1245,257515709381291302889053274120),(1246,3578997151558109806600),(1247,1035926878865449012),(1248,846777897297813668),(1249,8634116660276118233255),(1250,188029844250711),(1251,12101501001654193168392),(1252,1121496924677243028),(1253,127558515990565),(1254,12101532540045925859396),(1255,99135754459968184181399577),(1256,8633927506343123763357),(1257,1148538315596882077),(1258,1071984270166646959),(1259,7379454324941129851014),(1260,828761849185280148),(1261,67404108413587084887031944),(1262,1121499673590669476),(1263,756683907134595081),(1264,1121500773102297238),(1265,1139538264241578148),(1266,56829324605287432133439569433671221335),(1267,9482770505096359821365),(1268,1396163716931960863),(1269,1153061709319880894),(1270,1396220891536605206),(1271,136904768413877),(1272,1724939137402593350),(1273,127558516768901),(1274,9408965508355497320607),(1275,138550679355445),(1276,846764151657365651),(1277,7674638263315883761806),(1278,1212549),(1279,137454121574547),(1280,63475173286816934754680979),(1281,6815127335798129937043953392230409),(1282,824246153520529555),(1283,1148548761762881695),(1284,810733701343641625),(1285,554659404659050865896937603208),(1286,7674534665130284777605),(1287,9482770505089715798069),(1288,136904768413849),(1289,124258908332187),(1290,9372081014208897974367),(1291,1212563),(1292,136904768299161),(1293,986391683158745236),(1294,76774464183775224637931536),(1295,7674552683927042113669),(1296,7010478906672111837326),(1297,905324691513876628),(1298,1044959372391325892),(1299,136904701427878),(1300,127558517104804),(1301,1212485),(1302,15101190343),(1303,963857191877664901),(1304,846771848238760081),(1305,631419243840446821342454792354),(1306,1013428127752904902),(1307,118210789040275),(1308,14430027926),(1309,1540282755446333513),(1310,900799093062967305),(1311,9445881521098324426911),(1312,810727103200305204),(1313,16711753912),(1314,896317493198864519),(1315,139654017376430),(1316,846771848775704724),(1317,4058770142157374799920),(1318,1144031963700273247),(1319,1148541614467727510),(1320,140204713017569),(1321,8523224525002509721750),(1323,828761849185206425),(1324,38387453524891684802379814),(1325,140752589529289),(1326,38387453524891684802445374),(1327,14429888665),(1328,9335115466820724105365),(1329,101165338640517),(1330,16711999672),(1331,846777897163571353),(1332,136904768413865),(1333,71937838568131166416920721),(1334,1044962122310926407),(1335,8523224525002509770911),(1336,4464580488032411901977),(1337,207264250781718),(1338,75564874335441879278280861),(1339,99135754491495030840434713),(1340,846779544954445972),(1341,101166278189191),(1342,175926021685289),(1343,1044962122310688903),(1344,855771350442295391),(1345,115461875736729),(1346,1022420481855627428),(1347,12101532526851450347528),(1348,1022418282630906004),(1349,118210654806169),(1350,1067447680156934276),(1351,1139547610023387289),(1352,8523224525002509566087),(1353,8191210148874180280465),(1354,628944268906646712829074391188),(1355,1135011021691650204),(1356,828761849185075333),(1357,1076461478293684399),(1358,1139538264241643693),(1359,828762948898250902),(1360,9482775003198496850098),(1361,13577375654783514107952),(1362,1148555358832025663),(1363,631420148985217473379543826582),(1364,846767450192248965),(1365,69824827088918),(1366,792725353370058887),(1367,9408965504507206680751),(1368,1153060609606885573),(1369,1135007172124975158),(1370,1135017067729715261),(1371,1540282755446136863),(1372,1148518522441425049),(1373,9297978755151536250903),(1374,1153060608667058340),(1375,1720444882482872351),(1376,136902688039081),(1377,98966516506685),(1378,950367834143244420),(1379,1540300897387995167),(1380,6752319063033396625460),(1381,455617249381100916695742120071),(1382,115461677079162465094197310),(1383,846777897163571333),(1384,12101532540045925842952),(1385,1153061709319749822),(1386,1657456061760471088),(1387,138553498476640),(1388,139104060145843),(1389,138003139313814),(1390,111230510583050449021698096),(1391,77078245219249011094184093),(1392,202317321011248),(1393,1466516),(1394,1139531116677685405),(1395,7932901679850289528979),(1396,968373436358566035),(1397,139104932921569),(1398,140754468438203),(1399,8191210140077483237511),(1400,14429888669),(1401,572014334193360934),(1402,13208337187766832390185),(1403,122060220809351),(1404,7674777890300112208007),(1405,9408663734191356371094),(1406,16040902799),(1407,1144034165945630846),(1408,53199119352651849338519687),(1409,5679758047641222033877368202919940),(1410,122060489285782),(1411,227057674731582),(1412,74960337607122626161082516),(1413,9445881522747390484639),(1414,101167217803412),(1415,99135754491495030974652441),(1416,108312969494662),(1417,8523251546600273993878),(1418,77078319285482020820205758),(1419,3088713),(1420,8523251546600273789063),(1421,118210654806173),(1422,21542936680),(1424,1396146123605008409),(1425,579421832775745762476176982148),(1426,76473708490929757775700120),(1427,981902380337037398),(1428,176480139853886),(1429,227057674731575),(1430,76473266007766068068892829),(1431,227057674412054),(1432,122060220588185),(1433,2056388),(1434,210022760964190),(1435,12101951378659562012680),(1436,170432825581590),(1437,238048428613670),(1438,17181712591),(1439,7932928714642126086279),(1440,1008921229187940551),(1441,140753260757118),(1442,103366442524835),(1443,1130504673687797908),(1444,70126220933327874010955926),(1445,1040449725516660871),(1446,99515802632220),(1447,571990141716267030),(1448,70126220951332925597876358),(1449,115461875736723),(1450,9445881521098660233422),(1451,9445881522747927675086),(1452,1616826354777767958),(1453,1148557009912447198),(1454,923341288241266833),(1455,7674638264415529607308),(1456,9445881521099196719263),(1457,70728949664524332602507421),(1458,100617462030484),(1459,6493970066010503446663),(1460,139654017458350),(1461,170431214968879),(1463,936845489248256133),(1464,9150566960191495512184),(1465,7010591510958326538409),(1466,4685968444013389733913),(1467,140202431144134),(1468,9408961004756541432034),(1469,727939573918184966781059522583),(1470,130306222104724),(1471,12987079838376689066057),(1472,101165338525829),(1473,2695489),(1474,139104932864184),(1475,140204444491960),(1476,6198822165229935296552),(1477,188031454339142),(1478,4685936917166730846270),(1479,828761847507263621),(1480,38387195193896963441565704),(1481,127556503502957),(1482,127558516547717),(1483,6789226075723727536263),(1484,999917328870596761),(1485,7464233776522854857858349510787138),(1486,175933739221052),(1487,7342560826347343609896),(1488,63778253305456582278062212),(1489,1035950523265114246),(1490,122060220211335),(1491,828749752879423623),(1492,1720444883556876350),(1493,101165338624135),(1494,626473226376064848064735887519),(1495,13614192579538177277990),(1496,98967321780264),(1497,6789108968389319204997),(1498,136905037242564),(1499,6457112614357020278920),(1500,6752265023136403062824),(1501,1646740),(1502,815243901531111464),(1503,1121523314097315975),(1504,8634089656273022886021),(1505,9408979012007553851551),(1506,69520245219352135872135336),(1507,855785096552300583),(1508,136905171460193),(1509,1720521),(1510,38387195193896963441631249),(1511,12101532526851450413073),(1512,227054990180374),(1513,1035925232349929606),(1514,15200585535083281694728),(1515,197370860912702),(1516,828761849185149061),(1517,118210789040263),(1518,8227964015537009361036),(1519,16845930644),(1520,1540278906014588953),(1521,137454457340082),(1522,13490135187),(1523,1720453),(1524,17181909161),(1525,66525352976425),(1526,138003609215111),(1527,14899929223),(1528,8523395679379461947524),(1529,13614192579538177417289),(1530,76775608134141813517041800),(1531,1540340482491293783),(1532,127558852575396),(1533,8818543570815791915158),(1534,77380661294717441678762134),(1536,13490167941),(1537,923324245609709713),(1538,14430052500),(1539,139654017433777),(1540,846779546632364201),(1541,1148557009174118590),(1542,8707908162161353261224),(1543,1153045214564835473),(1544,9408884439714182586569),(1545,127006882062505),(1546,8301967182757513912470),(1547,10604380257),(1548,846777897163497620),(1549,42706601713193713310457339045624594600),(1550,1761413),(1551,1612420065218322502),(1552,136904701313193),(1553,140202162249881),(1554,689133216293068933),(1555,707149264204210309),(1556,65894021045722573658275973),(1557,25233924169),(1558,13909313446075121041416),(1559,123709018464415),(1560,981897982155882520),(1561,99516138307731),(1562,1139534415481462938),(1563,14430085321),(1564,9445881514501254660255),(1565,8560329699926145007752),(1566,1697904892972556313),(1567,1441221703773904944),(1568,17181909193),(1569,981889732597473426),(1570,1925225),(1571,15235317908),(1572,76775349875234927529214087),(1573,1253509),(1574,118211594543254),(1575,9408979012006815711391),(1576,423386198426705951),(1577,6789163011584847675537),(1578,1148557009912316094),(1579,140754200355017),(1580,8634089656273023344775),(1581,140204444549345),(1582,633902378470239620021729198242),(1583,1860034479021023257),(1584,8191322758109539254407),(1585,16711606441),(1586,17181909223),(1587,140754199847065),(1588,8523395679382683246727),(1589,8744680027829260558468),(1590,586853704657659565798866616452),(1591,77380587633866126736605346),(1592,257517825001475639486164705288),(1593,1720444883154165815),(1594,716156463324659847),(1595,16711614633),(1596,16711491737),(1597,549711270947250233615007760526),(1598,1139548704904274066),(1599,14094147737),(1600,14429692057),(1601,74960226931168379862589575),(1602,75564874335441879613825181),(1603,14698111124),(1604,27649843304),(1605,9150292209824074612856),(1606,1148541614736162970),(1607,67103316034428948330987652),(1608,140754468610253),(1609,1017926228882333860),(1610,140754199945369),(1611,1396185709312139289),(1612,1540300898059345942),(1613,1657385142991790097),(1614,138554371571901),(1615,572010484828921878),(1616,572010484828921881),(1617,227057674674207),(1618,140754199961781),(1619,14610393324560650289196),(1620,188029843783767),(1621,188026622558295),(1622,130857387352233),(1623,136905037242437),(1624,828755250437603473),(1625,950360688592978068),(1626,140754602959007),(1627,314470019275885660304069607472),(1628,13577299091390355546160),(1629,828755250437603463),(1630,614073876825520414928655237240),(1631,127557510439076),(1632,25233924137),(1633,1008926177124515936),(1634,28253823080),(1635,122060220588179),(1636,140754468831411),(1637,8781690621112601616550),(1638,130303739011220),(1639,824258249356419222),(1640,103915929854108),(1641,846777347407683748),(1642,8560329705974398263431),(1643,824258249557745797),(1644,631424986680973997978596769954),(1645,13490135173),(1646,115461875736709),(1647,855784546662424726),(1648,101165607100566),(1649,123709488029855),(1650,963883583378350217),(1651,16913358969),(1652,963883583378350231),(1653,589329282504680839952236593287),(1655,175934544527408),(1657,8486331031906617188505),(1658,15772057721),(1659,101165338615944),(1661,1396172513494884393),(1662,1035949974515990728),(1663,2535571103424878000936832075251758),(1666,89464348038150891925479432),(1667,99135754595085519656919108),(1669,1071984270166507591),(1672,6051239202691822452869),(1673,129757540024453),(1674,7342691439533838475398),(1675,100617461989529),(1679,207262103035942),(1680,1860043277261791305),(1686,7010586999661312336025),(1687,1396185710385881129),(1689,140754603040958),(1691,89464347903039054343864345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543612,get4 s2543612 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543612 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x339a211cb2b0e29 0x70425c8795126e 0x190c211882b0636 0x222407988910b9a) (w 0x3cc44884c9017a 0x12e646789ae8847 0x2f4444842319e9 0x2ae40db87b28847)) (q (w 0x108c11a80f30c86 0x15ec0e088cc846b 0x15d640b80f30aea 0x6322bdcd330845) (w 0x1e545a18399033a 0xdcc1d2834706b2 0x98431882b30af6 0x108c30084fd04ca))) (q (q (w 0x8d42e6871f0d5e 0x2f4444888d0d4a 0x1c9c079423581e6 0x8d43ff8643064a) (w 0x3b2079c8170aea 0x3ca076c6330caa 0x3ce05e88890b8e 0x3cc4348a5f0c85)) (q (w 0x311405e888919ea 0x3ce2738bc2817b 0x6a40288299043d 0x221211acafb072a) (w 0x9863c98883126a 0x1e1c3cd8afb0ef9 0x8d6273823484cb 0x2402211c0670459)))) (q (q (q (w 0x149c17e457586ca 0x3cc40e45278c0a 0x201c3d1881b1022 0x1d642ba87788af7) (w 0x18ce3b1876f0ef6 0x208c3d580f310c5 0x195655c87ae8c87 0x1a9607f831b126d)) (q (w 0xc4a32ac655104d 0xacc57047278636 0x1ece10c853c8f2b 0x8b23ffc9a50621) (w 0x20ba010c01b0042 0x248a40bc7790636 0x176c41387870c4a 0x21a616287269057))) (q (q (w 0x21d60ed834f05ad 0x16a135c26b0459 0xa9c3434889815a 0x10cc2c242ad855a) (w 0x2246028821e911b 0x1882120c3470481 0x2bfa44ec1a908b6 0xc442848cd8bba)) (q (w 0xc3a491c52110a3 0x127a49ac1d503a6 0x19543b749378242 0x29562d087ba8cab) (w 0x7d258fc12105f1 0x2f41334b2b8b12 0x1cae05e872a84cf 0x266a454c0bd1151))))) (q (q (q (q (w 0x2f44e8499b817a 0x263605e898c93a3 0x24aa4b0c0bd12c1 0x2f449e492b817a) (w 0x263e05e898e927b 0x2a9a54ac0bd1529 0x2f44294aa7817a 0x2e05e800a90a7)) (q (w 0x52008c0bd0021 0x2f441e4015817a 0x2d0e05e8b62907b 0x2c8a3b3c0bd0ecd) (w 0x2f45d64b23817a 0x2db605e8c6e96c7 0x31723a3c0bd0e8d 0x2f462c4bad817a))) (q (q (w 0x2cb605e8b2c9787 0xa725e0c0bd1781 0x2f44d3429d817a 0x2ffe05e8cd8934f) (w 0x49a05ec0bd1385 0x16d2093c1cb01a2 0xa9e2d7859d054e 0x1f8a4e1c12b0dc1)) (q (w 0x195443d4c458226 0x2c39046559022 0x31760a1831498b3 0x1e1c3be8ab90f35) (w 0xb1418d82ea98df 0xacc2da4cd9904e 0xbd617a822699cf 0x1bb21bcc3790d11)))) (q (q (q (w 0x1b82676c00b002a 0x2f0c0058cf1802a 0x2bfa67ac47308da 0x1be267cc47308da) (w 0x340600580150022 0x316600a801118b1 0x340e00580150d9d 0x99a684c4310b5d)) (q (w 0x31ec0d44d0d872e 0xea63dc131016e 0x15745fc4d0f8132 0x2c0088cf097f3) (w 0xd241a7868899e3 0x346e1ac87829a33 0x16d268ec1c30e6d 0x74417643a18742))) (q (q (w 0x2bf40d44d2383aa 0x2ff61cb8bfc9a4b 0x2aba693c3970c3d 0x243764aaf872e) (w 0x28c3764d298026 0x6340b8816f04ce 0x266a694cd290322 0x176c0eb8621072e)) (q (w 0x34c604481689a57 0x2dca699c1eb17f1 0x274448d4b73927a 0x1c9a48dc393127a) (w 0xae40614727841a 0x62c0c881971336 0x2c406141978132 0x34e61078afc9a6b)))))) (q (q (q (q (q (w 0x2482520ca410805 0x266c6944921826e 0x5c41334d298f8a 0x6440c6809d1a77) (w 0x34e43104d3d9336 0x4cc1ca88eb0352 0x1e82475c31f0bb6 0x34e640187f101e6)) (q (w 0x99a69fc1eb19a5 0x30626a0c3910716 0x2d402d4c1986ca 0x33342fe4d438412) (w 0x5400880169a8b 0x9e42ff4d478016 0xa760b7829c9a93 0x1c026a5c98f0bf5))) (q (q (w 0x35363ac80f70212 0x1c9a6a7c45f0805 0x13d46614727858a 0x165c2d84d5189da) (w 0x340e0088d029aa7 0x294a676c01119d9 0x29e41334d55858a 0x16fc4794a799336)) (q (w 0x1c826abc56314a6 0x83462e4d5981a6 0xa76095829c98bb 0x356e10480790485) (w 0x357609e81430e25 0xa726afc59b0c09 0x3504696429d8026 0x334c0f18d409a5b)))) (q (q (q (w 0x358e1c8893a9ac3 0x32b26b0c98f1ac1 0x31626b2cc13148e 0x34a26b3c4db09ca) (w 0x99a694c20b0422 0x21fa31dcd410c76 0x166c2d8487f86e6 0x35044cd8d449ad3)) (q (w 0x16dc2df83170722 0x291c1c88bfa9a8b 0x16d25fdc8f30a76 0x1e43684d6b84de) (w 0x50c09e884a9adb 0x15843ce853c9adf 0x35c6523853a8f3b 0x35ce29181cd0075))) (q (q (w 0x1b826bac13d002d 0x35de09b812d151e 0x332c18a829f148d 0x294e1078d5714a6) (w 0x278a665cafd034d 0x4c44254d5783ce 0xa5c0d44d798256 0x11dc3e44d7b8532)) (q (w 0x26cc56f4d7d88e2 0x19245f04adf84ce 0x35fe27287c88c93 0x1f226c0c0791095) (w 0x1d45804d8389da 0xf741e68bd49603 0x36162c48266879b 0x2b626c3c9e304cd))))) (q (q (q (q (w 0x361a174c2e90afa 0xa3c4c78c09150a 0x15a4542c249049a 0x1bb256cc1eb011e) (w 0x1e43704c098256 0x10ec2c74d878106 0x27441784d898a3a 0x164429d4d8b81fe)) (q (w 0x2a126c7c6051b1b 0x19d24a1c1eb1286 0x166e30280630b36 0xbc416381e304cd) (w 0xf431f467585d6 0xaec5804a858e26 0x165c100852a9603 0x165e2bf8cfe8403))) (q (q (w 0x1eea67fc5a50c41 0x138c3e44d918b3e 0x13d46c14d9389b2 0x208641087e29b07) (w 0x14ea6b4c2a91ad1 0x4c44e14d9595aa 0x365e2c8853e9387 0x1f225c9c3b51725)) (q (w 0x4c46044d9988e6 0x4c409586e49813 0x367650382669b37 0xeba5ebcbd70a55) (w 0xa3c1104d9f948a 0x1b82110c24d0492 0x2f52124c13d0286 0x642126c3cf17a2)))) (q (q (q (w 0x13244c34bd5839a 0x368e1c883169b43 0x1f226d2c20f1aca 0x4b41894da789b2) (w 0x365e1e58d969b53 0x34b40f382bb0485 0x161c3e44d2d8112 0xfb42a04dab8bfa)) (q (w 0x21dc52d885e9b5b 0xde61ba837894b7 0x36be2d0839713d5 0x65a6d8c3811751) (w 0x2243e28c0901fa 0x36ce5238bc8832f 0x17ea6dac2b71721 0x1d7c2ed8db79336))) (q (q (w 0x36ee59a85349b73 0x14e40fb83cb1369 0x14c1f64dbd8a76 0x116422d839a80a7) (w 0x25e45134dbf8b46 0xa6c14f8dc18542 0x1ac5434dc38b52 0x37162b28822950f)) (q (w 0x176c30d845915a5 0x370e6df8dc29b8f 0x289a366c6cd16a1 0x37262d483ed0536) (w 0x10326e5c70b1971 0x29d41334dcd88de 0x373e22c863a94eb 0x16a26e0c2151b81))))))) (q (q (q (q (q (q (w 0x37066a08dc11b9e 0x99a6e7c27903e9 0xa844bc4dd1816a 0x146c595851e9ba7) (w 0xf040f9851e9657 0x375e02a853c9bab 0x20126ecc5530fed 0x168429d4ddb8aa6)) (q (w 0x377e2a987ee9bbb 0x2fe26f0c5530ff9 0x14f26f1c3c103da 0x136c46a4de59ae2) (w 0x29d246ac1a90342 0x14f253ac317042a 0xc0c45a82671ba6 0x17bc53a8dd38596))) (q (q (w 0x1b4253ac511181a 0x379e00a800b0022 0x377613380bd1bb9 0x99a4ccc3bb1331) (w 0x25043bd4c85990a 0x35045e34de9865a 0x6ec3c84bc7844e 0x37b600281f49bd7)) (q (w 0x37be60682710a39 0x365a6f8c5dd0bf9 0xe3c6864d9783ee 0xff61e783fc871f) (w 0x2c4a686c13302c1 0x16dc6dd4b139a82 0x17fc2be83709b77 0x37ce2d08bac86e3)))) (q (q (q (w 0x14126fac5a713d5 0x1caa282c46d09ca 0x16fc6e94df79a82 0x34626e9cdf71a82) (w 0x1c626fcc1f90c7e 0x177c6c24dfb8646 0x2c2e6a88b0a9bfb 0x17f42c48d411909)) (q (w 0x37fe2c385f6990b 0x379e27684f51bcd 0x1dc2700c4ed1a05 0x380e2c885931792) (w 0x38162fb85b71819 0x33ec5d4c6991751 0x38266e18bc89c0f 0x266a705c42f0df5))) (q (q (w 0x17fa706c5fb1b5e 0x37f64cd85fb1bfa 0x368a6facdc71be9 0x50c6e44da3842a) (w 0xe444ea83170b46 0xfb26e4c559042a 0x16a429d85390432 0x16246a489e29c1f)) (q (w 0x2b845f9887c9a93 0x16641c24e118ae6 0x2caa709c46107ba 0x26e45684e15876a) (w 0x143a00dc01b0042 0x16844ea49b98c52 0x96e2ca825a9c2f 0xe540998d2513e9))))) (q (q (q (q (w 0x11d404f84408b2b 0x1422692c5870776 0x374c5894da79b4e 0x2c4e2888d491bfa) (w 0x14f246fc8df05ad 0x1cc4254dd387ce 0x2d41508dac9c33 0xa3c11940b58176)) (q (w 0x335e1628cd68467 0x3552490c31f1241 0x4cc6044d558632 0x1e562a987949813) (w 0x34126d6c5451545 0x72c038454d8a9a 0xeae1d583d480e3 0x2b621eac9d115bd))) (q (q (w 0x15545434ad9864a 0x19d65a28674950f 0x22a256fc0f31615 0x3463d48a99a46) (w 0x246e18c891a9617 0x34b25a2c59f1b7d 0x15c42cb4c7b863e 0x96e2b9825a8b2f)) (q (w 0x2a5205ac2990169 0xc7c65e4d059a46 0x1ffe2dd87fe997b 0x110a1e6c4610799) (w 0x83c6944443888a 0x43457182ea888b 0x109c5854ae386ca 0xa76078829c9617)))) (q (q (q (w 0x32120cbc133032d 0x75c6a24c859336 0x2b4c52a8b6c9a53 0x2b4e03687de94ab) (w 0x2962295c90f0a55 0x382c2d9490f8b26 0x34b62388d0294b3 0x218a206c3db0819)) (q (w 0x134c6d84d458aca 0x7dc6e1853a9b63 0x180459c896f0226 0x1a646d84dbf8a22) (w 0x1f2234cc37d1192 0x83c5fd48c98b4a 0x36c62dd831697f7 0x16a26bfc4db1afd))) (q (q (w 0x350c208853f08a2 0x350e1f0821100b6 0xeaa674c45519d1 0x18ea1d5c5990b26) (w 0x14b231dcd411526 0x263a37bc2f70dee 0x2a4e48088e51be6 0x6926e1c549044d)) (q (w 0x2cf46d34e1b82e6 0x296e43b862514b6 0x369e0e081c70eb1 0x38761f08217144d) (w 0x182e0fe8b590c15 0x349a5acc1fd1379 0x387e3f283d51b06 0x33fe27a839719fd)))))) (q (q (q (q (q (w 0x14442ac859f16f1 0xbfe0fe82fe9c43 0x33446fa83390731 0x388e6bf850a8733) (w 0x1a6a59dcb3b0dbd 0xaa43454e258e16 0x263c33a4e27855e 0x38a62a987fa8ceb)) (q (w 0x1ef26ecc5511bb1 0x365c3044e2b8aa6 0x22b426489951a3e 0x14224cac715119e) (w 0x11b46174d1f89b6 0x26561be89949b2f 0x99a716c3e1075d 0x1ea2576c98f15da))) (q (q (w 0x16dc2fd4e2f802a 0x38ce14f8d649c63 0xc3a71ac5451025 0x17d4576820703d2) (w 0x7ac28f852303ae 0x34fc1b18319058a 0x148e2a2885883d3 0x280271bc5d110bd)) (q (w 0x18a471b4a018906 0x357c35c4e3790ae 0x200457587fa9abf 0x36bc4cd82c29c73) (w 0x188c3ec87af0f22 0xfe01f82049c77 0x38362ed86231c19 0x25f459580351775)))) (q (q (q (w 0x15642888e3d877a 0x2cde1e58b369c7f 0x37f458983051b91 0x3702182c5590ba6) (w 0x7dc0ec853b13c6 0x55c461822d0226 0x156428886610cf2 0x19da330c55500da)) (q (w 0x16246574b07960e 0x130c24c863b07fe 0x26dc0ab8113160e 0x1b4116867f0cca) (w 0x357453a872a9627 0x278c4f9872b9a82 0xd1c1cf8b1303b2 0x1f642ac8511092e))) (q (q (w 0x70c3a681b10f5e 0x29d643d81bb0f22 0x278c4f985f50e55 0x29d416b81d90a3a) (w 0x1e441828661125a 0x144441387d90f5e 0x6c40dd85550ab2 0x2bac71d84970566)) (q (w 0x38fc71b81b10376 0x38f2182c559038e 0x357a330c5110ab6 0x2c1c24c840108c6) (w 0xb5c0ab8349073e 0x233c33289b710ea 0x19e433b867f125a 0x1554159806d045a))))) (q (q (q (q (w 0x29e42e08a6e8cff 0x35bc1e4810b0926 0x141a395c7e51bee 0x35fc3e48a7588e2) (w 0xd9c6f885210786 0x19fc0ec872b0b12 0x1d4c3cb80f3112a 0x6c40e181bb0f6a)) (q (w 0x71c43b866110be 0x20b442488870a22 0x38e2182c3050666 0xc144008559038e) (w 0x19fe0e38810860b 0x2064583c55915d6 0x9546e04305860a 0x12746dd8113190a))) (q (q (w 0x1d7c24b877b0992 0x1564575876f1792 0x385c3118db89627 0x1d6c0e087591626) (w 0x1c1445688cf036e 0x155423285910b66 0x1dac3b78bc90566 0x1d942ac8e3d15d6)) (q (w 0x144418287770ec2 0x2c4e07c8a16860b 0x25f459580351551 0x2aa6288855b077a) (w 0x32be1e4895713e5 0x232a6afc5c7100d 0xc4a420c5db1082 0x20726dcc1d503a6)))) (q (q (q (w 0x8541334dbb8b8e 0x37262e387629b83 0xc1271cc305038e 0x33045d84e418b8e) (w 0xc4c2dd8c849983 0x64408587210432 0x9545028367013a 0x6ec6fb87410f0a)) (q (w 0x36e472087a30386 0x172c19981130236 0x36e46fb4e43860a 0x26408581909bef) (w 0x11e449c85069c8b 0x3904408880d0e82 0x390c0ab806d00ce 0x22b438f86671c72))) (q (q (w 0x2ec41828cc10e2a 0x19e1828d5f060a 0x139471cc0b30351 0x14442ad897c9c83) (w 0x6a422680ca9c87 0xf0c2904e478166 0x4442474e498b0e 0x39362e388109c97)) (q (w 0x19e18280671b91 0x99a182c5610f7d 0x1b8c43b47bf8522 0x209a727c067038e) (w 0xc12727ce4f038e 0x23dc3e443058c52 0xda2728c5b90bba 0xb2c47988f712c2)))))))) (q (q (q (q (q (q (q (w 0x350418b85bf0b82 0x39442fd85f70502 0xc143f2820f0a0a 0x23cc6d18a468a0b) (w 0x17ec71885bb0a76 0x14445fd4e51841e 0xae45af4e5381e6 0x6ec3cb899b013e)) (q (w 0x1d4c7298d7f08ee 0x394e3f28e510386 0xc142828de31add 0xc140798e528a0b) (w 0x2576107895c9bc7 0x14146f181430a22 0x6c43da855d092e 0x2f9c7164505860a))) (q (q (w 0x16fc2e082cd11e6 0x378e18287e51b4a 0x104c24083d91b31 0xefc0438be7081e) (w 0x21e1828de31ade 0x140858d2912b9 0x1f5c7074d99841e 0xc5c72085030b7e)) (q (w 0x2c0403a8d410c76 0x83c5028d991096 0x1e5a502c6250fca 0x125c5028d998376) (w 0x281618281c30ea6 0x35bc4ae85bd17cd 0x125c0438a050286 0x3592043c3050c4a)))) (q (q (q (w 0x15740434a0599a2 0x33460d887b4810f 0x21e1828505010e 0x21c416856115d5) (w 0x19fa043c0671c9e 0x7b44f943058b8e 0x4f439085058a22 0xc140434de38286)) (q (w 0xecc1d788f2860b 0x383e7198cac8767 0x68421d81870925 0x332447982a112c2) (w 0x368c2df85c1116a 0x83c1b3899b1a82 0x38ce0dd8784841f 0x3cc3e08e51041e))) (q (q (w 0x393c2818bfa9c9f 0x33940e187410fae 0x35946d285c11796 0x115428880f31bc6) (w 0x20323ebccad1826 0x125c3eb4ce59796 0x6c43d147d78b8e 0x21c2e387d71acb)) (q (w 0x1a22182c30500ce 0x12ca344c34b06aa 0x157418247d7899e 0x139c52a430580ce) (w 0x12ca52ac5db0c4a 0x1b1435c84c102da 0x346423186690d96 0x17f42be8d690b6a))))) (q (q (q (q (w 0xd1c1a783490746 0xc146af416d8bd2 0x50c6d14087810e 0x2f2c24183b2860b) (w 0x304c1f085630a0a 0xece26d84bc869f 0xc5a259c0751111 0x2b72260c93d0596)) (q (w 0x37221d1c3470746 0x1b8c3bb4669810e 0x19c04387650cd2 0x2c7c2cd87de80cf) (w 0x199c46783d105fa 0x1c7c38a8c3d0d3e 0x47c17980df1856 0x88c292808786fa))) (q (q (w 0x204452a87a28b37 0x19a63e081c70362 0x166c365c5c7103a 0xef423c84128b37) (w 0x1740e188110e82 0x317c32f87df038e 0x171c406837d0ac6 0x166e033859b0d96)) (q (w 0x2072365c0f90e41 0x171c08f8669165e 0x19c2cd8cc10e2a 0x19a607c89f88b37) (w 0x84453c80f91095 0x355c282853f0416 0x127c2c883cb0a22 0x1ed457587e50c0a)))) (q (q (q (w 0x1ccc2ae8aeb0f2e 0xdf434e869f0dba 0x166c59c81b10376 0x36f24fcc067023e) (w 0x158430285910a22 0xdf434f88770e66 0x27e408f8b39038e 0x22524fcc0670b36)) (q (w 0x2b763f287b514aa 0x357e0d8855d15d6 0x1f643d78e0d10f5 0x6ec0e3879110ee) (w 0x71c43b4da58362 0x27e46af8da49bc7 0x157412349f98b36 0x198442f4d5f83b2))) (q (q (w 0x200434e866515a6 0x2ce44058adc8ccb 0x378c08f86651b4b 0x19c179832d14ca) (w 0x289a2cdc59b13f2 0x1470a46658796 0x11541f6855507fe 0x1564513853b0796)) (q (w 0x31624fcc3f50a22 0x1dda6f1cb3d1922 0x166c706c7630b8e 0x393e3148c649c2b) (w 0x1cb436c8bf7144d 0x1ccc34f896f03ee 0x3854727876f18e6 0x25ba5fbc0670b36)))))) (q (q (q (q (q (w 0x2db25bdcb3916f6 0x15844734e51872e 0x394c2ac8de89ca7 0x19c5fb877b05e6) (w 0x1502033c59b1c2a 0x16dc6c7459b8b46 0x363e00883ec97ef 0x83a502ca050f0d)) (q (w 0x1f942ae85051ade 0x2fea6f4c82d0f6a 0x1444609895d00ae 0x171c6f44bfb8aba) (w 0x14ec22a8d8e9bd3 0x124c05e83c30a7a 0x14442dc85df0bba 0x2fec3d54d8f8aba))) (q (q (w 0x21da70acbbb1046 0x2cd44f24e538b8e 0x233c4d285b70b76 0x170418b49a5915a) (w 0xd3c6c785fa93cb 0x35243c38781140a 0x304a1a7c55d0a22 0x37a42fd4a059952)) (q (w 0x14446a483f51b1e 0x1804074834f0aba 0x2cd624b806701ca 0x37a62dc8bcb1b1d) (w 0x1eac60984a5041d 0x38542ae88230fa2 0x1804074834f166a 0x14446a48de90bf6)))) (q (q (q (w 0x3945dd84970aba 0x1e5a107c30d00ce 0x83c729434f8b8e 0x1296074834e841f) (w 0x1ed46fe82550e55 0x12942e3882d0fca 0x1296199806709a6 0x330438a815112a1)) (q (w 0xeb259ac0e90f2e 0xf0c2158011002a 0x1cac6684d498792 0x20b43f28dfd04aa) (w 0xccc2528b350b8e 0x83e0e3820f00ce 0x37da252c2151bf9 0x25442fd811306ce))) (q (q (w 0x16f4479472b934a 0x158c3b4848f07c2 0x25466a4849491e7 0x25741f38b3589b6) (w 0x14442ae8c1317f6 0x1f944798601092e 0x171c4168cd101ca 0x83c300862f00ce)) (q (w 0x8640a1805a9bd3 0xeb404a83e7016e 0x124c051809d1a92 0x16e42ee81910cd2) (w 0x256642899b14f2 0x50c24983c90759 0x29bc35885c1059a 0x139459a4095812a))))) (q (q (q (q (w 0x3946688b35812a 0x198407487970fca 0x37a419985c7105a 0x19c10786010c5e) (w 0x28126f4ce33041f 0x22b45fd8a058986 0x23cc4068c2b0e2a 0x37de3e08601092e)) (q (w 0x1a0439581f70dad 0xacc38f87150986 0x33046ef8095101a 0x37dc19986610fde) (w 0x201c3e0806701ca 0x83c40c830d0f46 0x23cc5fd40959bd2 0x22b450280e50f82))) (q (q (w 0x23cc4068c2b0e2a 0x1f0430080e5092e 0x252a395c30d0f46 0x1da424782190286) (w 0x1e143958333166a 0x19c072862f0376 0x1e8c40387c10c02 0x2541078819061a)) (q (w 0x83e2408996812b 0x342c5f0472b8bba 0x32404f87c90b46 0x355c53c82b90162) (w 0x35f43f285110aba 0x18d43da84c30e56 0x1a7c399869d0dba 0x70c3a987971672)))) (q (q (q (w 0x34f41058877023e 0x18d43da81c30ea6 0x47c59c869f0e66 0x1b7424e87e50f2e) (w 0x326408f8b390d3a 0x171c59c869d0dba 0x7ec6fc48f3823e 0x267c16a8155044a)) (q (w 0x2ce4159869b169e 0x23cc2e388871002 0xbcc06f811f01ca 0x89607380eb01d2) (w 0x47c6158b2f0e29 0x265e5dd880c91e7 0xa479c0e511e6 0x2062001c02103f6))) (q (q (w 0x254033822511e6 0x3be0ed80ee812b 0x209a0fdcc2b132d 0x71c2b08aeb0dc6) (w 0x29b424f4225812a 0x34f410a848f0b7a 0x1e443ec81c30e9a 0x15640728e4f01d2)) (q (w 0x22b472786350f5e 0x7dc4fc4635919e 0x38da479c7fb1186 0x265e2ac88f31c7e) (w 0x265a0a8c15100cd 0x18d433b86bb02aa 0x209c3fd82b302a2 0x172c03384971c9e))))))) (q (q (q (q (q (q (w 0xeba0a8c225012a 0xee424184810856 0x123c1ec83e1077e 0x8962af84110826) (w 0x14f453f81d30761 0xb420385bd0906 0x157c112848f092a 0x5460e38150844b)) (q (w 0x181231ac6650801 0x16b431a45ab8b56 0x19a454245ab8b56 0x21cc1a38d191c8a) (w 0x2d3c0aa85aa8b5b 0x34f4143820b0b5a 0x3ac07281c30e9a 0x1f6417980df01ce))) (q (q (w 0x1a6c35f80e90f22 0x1a7c3998ac70f5e 0xdf459c869d0dba 0x113c66140e7823e) (w 0x12542de83b91b7a 0x39c42b8225091e 0x1ebc24e84c30e56 0x2ce434e86dd158e)) (q (w 0x1e4408f80e50ac2 0x1afc47940e781d2 0x2ce4159869b133e 0x47c24b87fb00da) (w 0x19c04a815101ce 0x215c2af898482ab 0x54417980e702aa 0x327c03380951c9e)))) (q (q (q (w 0xec2073c151023e 0x16f424184050f66 0x12542478225077e 0x2c1c04a41518abe) (w 0x3cc3be409581ce 0x2b72073c79b0f22 0x36bc6fe41558b8e 0x12542408d48877f)) (q (w 0x1e1a2d6c48f0b57 0x29543be40e781ce 0xbcc06f80ee8c6b 0x394c0d8815481df) (w 0x37cc6db4155812a 0xa8a332c5db1082 0x82c15c80b1072e 0x552479cd3d0b42))) (q (q (w 0x71c43d4155838e 0x2540aa8e4f130b 0x64c0e38e3a932f 0x19920c9ce4f01d2) (w 0x1df24fcc7910fb2 0x71c4fc4a058366 0x27e63118e4f01d2 0x1eba502ca050f21)) (q (w 0x3c3ce4a6d8362 0x16841968db7017a 0x14442ac8bc90ba6 0x17ec1af884118ae) (w 0x29b41afc5db0c46 0x265c4fc8193140a 0x19c07484971c9e 0x16f44cc40e982aa))))) (q (q (q (q (w 0x1f0452a867e82ab 0x35940748095103a 0x6cc3d1409581d2 0xcee19d83688327) (w 0xda6019802d0189 0x12723cec26f0df5 0x19cc5bd4997899e 0x72c07646738d0e)) (q (w 0x16cc2c18ca681db 0x1b2415684630b6a 0x160e04a8e0c855b 0x17c25080411379) (w 0x49c24e43d187a2 0x1554011801a824f 0x22b41e881268037 0xacc00d81b70992))) (q (q (w 0x1c1470187448037 0x1d842aa84650036 0xbcc727876f0dc6 0x25403385830ef6) (w 0x48c704875a8037 0x1dec24b8c9f0226 0x6c3b28e4f0ede 0x54200dc583012a)) (q (w 0x641d840238ebe 0x3b46a1848f1626 0x1d6c0e0808d0eb2 0x49409180d10e6a) (w 0xcb464f81c90226 0x157c2eb80230eca 0x1dbc3af801b0ed6 0x19c07285831c9e)))) (q (q (q (w 0x25ca00cc0950ef6 0x6e311875f0cca 0x6c24b835f12e5 0x160c00c8e4f0ede) (w 0x117c673401b812a 0x8e2fb850f0afa 0x2f8a033c0ad11a9 0x35f463e83010902)) (q (w 0x2b428381a30352 0x35044f241279096 0x31421e80a1091a 0x1cc0938d7f08ee) (w 0x1ed43a98ba7015a 0x1f9408081ad037e 0x3d442582190fea 0x4041a785c7020a))) (q (q (w 0x54618f8a52824f 0x49e00d81271ca5 0x141a1afc5c71979 0x150422f8d4908b2) (w 0x58402e804d0806 0x12541da81370432 0xb468688bc87a3 0x1c3c3a245838066)) (q (w 0x15044db84690b22 0x1cc02683d10ea6 0x20040b082190aaa 0x16f42e387f51096) (w 0x12041a7858306be 0xd3e24a848f0906 0x6b40b480830f51 0xd7e18f8719172e)))))) (q (q (q (q (q (w 0x11a615982b70e7d 0xe94355864f07a1 0x212c10c831706e6 0x200415985550fea) (w 0xd441af85c70792 0x16f42418481069e 0xd3e24784950b82 0x17ec6fe83911b61)) (q (w 0x5cc22c84f686bf 0x25e40d081a90a82 0xd9c4cd8d41016a 0x394a1afcd2906be) (w 0xd3e093801b069e 0x442c1c45b00b5 0x1ec09b82190a82 0x217c3b483e10772))) (q (q (w 0x16f424085c70fca 0xd3c093848f092a 0xf9c6a441278036 0x2f8c1a7c5dd159a) (w 0xee610c831706e6 0x160e1f385830a81 0x2a1c18080670e81 0x233c24683b50772)) (q (w 0x30ac38e89b70e2a 0x16342bc40679032 0x160c62c83731a82 0x17042de8481062e) (w 0x6b43d180670b72 0xbcc492815d0566 0x86448181010f82 0x6c07a81050e42)))) (q (q (q (w 0x2064615871f0d5e 0x1740398a4080cf 0x252c24683b502ce 0x30ac38e89b700ce) (w 0x1c8410c88190aa2 0x19e00d80f5020a 0x19c40681510cc1 0x1c82033c01b103a)) (q (w 0x125424784830792 0x207c1e8880c82a3 0x5445cb89250aa6 0x16f4240871d136e) (w 0x19c24781fb0b82 0x204400d881905e6 0x134c5394067824e 0x4cc08287a303f6))) (q (q (w 0x206403381131592 0x19e00d8127103a 0xfe423e83cb0965 0x2c2c283845f086a) (w 0x312093c3b507ea 0x158c6a14151815a 0xb5c1528d5e83f7 0xee6357864d074a)) (q (w 0x91c23e82b90205 0x392458585070a7e 0x130c2c885110aba 0xb5c0ec88fd0c0a) (w 0x22541be83b90e66 0xeca081c82d0422 0x35f40b585dd0902 0x94c05680cb066e))))) (q (q (q (q (w 0xadc15786710ea6 0xe941448203054a 0x1a4445986a912de 0x1494081868d125a) (w 0xdf401e88870446 0x1ed40fd8895105a 0xd441dc86df158e 0x20b432d821106fa)) (q (w 0x5742e388951096 0x39407a81050202 0x40e19782230036 0x171c0b080831b01) (w 0xcbc081848f0906 0x141a081c01b00ce 0x14447248b0b08fa 0x233c47e807b0986))) (q (q (w 0x1a9c0ec8ba702ce 0x6b41d288df0f6a 0xd4465d88010566 0x20b4425879706fa) (w 0x41408085c7112a 0x40c0b180e501ea 0x1232081c01b00ce 0x6a4093833f01c2)) (q (w 0xf2c5c580ad0346 0x6fc3a041278966 0x22b44db812702d7 0x30ac2a887150e3a) (w 0xcbc10881fb101a 0x414390810102ba 0x201c41c87a301ea 0x5aa093c81d1032)))) (q (q (q (w 0x1c844818127174e 0x1e8c00d80f5020a 0x40c40e88071072 0x320c390412780ce) (w 0x120c0b08163005a 0x40c093848f092a 0x212a081c01b00ce 0x6b43da41278b8e)) (q (w 0x49c09885c70f2e 0x49e07a81050202 0x12542e383c91095 0x6c093848f0906) (w 0x10d42278010824f 0x134c36e849c82bb 0x20b46d287b50d3a 0x49c09885c7112a))) (q (q (w 0x40c089801b00ce 0x4c46258720824f 0x201c41c87a30256 0x6c0818127103a) (w 0x394c408406780ce 0xeb4246406780ce 0x49e21581038762 0x440b5c00b002a)) (q (w 0x80e6d1826683f7 0x394116868f05ad 0x94e0b3816300ba 0x582144c5591421) (w 0x2a4513807300aa 0x1c4c6618ccd07ce 0x16e4019843d0bfa 0x31fc5898495190e))))))))) (q (q (q (q (q (q (q (q (w 0x1e44080818d0322 0x3082157c34706a2 0x15646df43378656 0x48c35387af1166) (w 0x209c1be8b4f074a 0xacc24b82af0512 0x204443d83370ff6 0x19e00d80671c9e)) (q (w 0x23542fe80b51b09 0x144418b8db10596 0x16ec2ef82028513 0x80e2ff85fb0b12) (w 0xabe3c0877d0266 0x17ec4d281d30949 0x123a157c4c9055e 0x1204246433f8902))) (q (q (w 0x6844bb81a88767 0xd121dcc0b11c8e 0x22cc405417b82f6 0x1d4c034885e87a3) (w 0x10f624085c280d3 0x12960ea81d70856 0x158e091811f0eb5 0x441d881110925)) (q (w 0x352421580150016 0x176c72845798b0e 0x16360fe89b48b07 0xe0c2494661879e) (w 0x20f40b546658a42 0x31fc19d468f89b2 0x24042408c8d11ba 0x7f41e786488677)))) (q (q (q (w 0x85c1f385408c93 0x154429146918b46 0x44606981108a47 0xeca354c4c31131) (w 0x2cca371c5dd1562 0x1c3e2ff85fb0a26 0x1da66a4857912f5 0x4440fc42b0761)) (q (w 0x2c4c3a885b91bfe 0x1da66a48769091a 0x2162387c70f15d5 0x1ff246ac5550a92) (w 0x237e46a87f70a8e 0x19224a5c4e31b21 0x2dc22e49778a9e 0x269644c87f692f7))) (q (q (w 0x26d63c981bd0ee1 0x123c0b084831741 0x4ac1d649f999b6 0x336c4fc84950262) (w 0x102a520c101140b 0x2ec2045c08b1952 0x704529c7830efe 0x2a161de83b294e7)) (q (w 0x17ea558c2730579 0xd7a563c3bd1666 0x2b1c411435f842a 0x2b362d28d26958f) (w 0x1fba56ec2970a75 0x2032583c5c702fe 0xefc50288131a42 0x1e8c48187c10f0a))))) (q (q (q (q (w 0x173438a85c7103a 0xf2437243bf8aa6 0x16dc2dc81310cca 0xa742fb80b10352) (w 0x1e6c3ab83671bfa 0x15f430f87ed0f72 0x13fc3a285b50b22 0x7040db83bf0986)) (q (w 0xdcc38d870b0392 0x173438f86af074a 0x37241a382b30aa6 0x11946b543bf838e) (w 0x7431c80710d0e 0x15341e982271086 0x36bc1ba879303fa 0x1df41338c6f050e))) (q (q (w 0xd743cd87590f02 0x6dc1df877f06c6 0x71c0e581c90382 0x1c5445686810d3e) (w 0xd1c38f86af074a 0x173438d870b15c2 0x26fa038c5530566 0x28144068cb906be)) (q (w 0x201c481899b0266 0x171c3d187c10f0a 0x180438d870b092e 0x1c7c3578071187e) (w 0x294c15985530b9a 0xd7e1a381b70382 0x4cc6d184b90f25 0x1df43c3898f058a)))) (q (q (q (w 0x1c541af877f0f02 0x1abc0388c3f0992 0xacc2a985cd0e3e 0xd1c0db81c114a6) (w 0x644d7877086bf 0x13241af87590efe 0x1c5446780710c02 0x70452985530b9a)) (q (w 0x1dfc5544019838e 0xd7e470880480e3 0x11940808a0510c5 0x339c3f687b90f36) (w 0x17fc2fd857d0bb6 0x6dc0e085fb1266 0x1c6c385835f038e 0x376a1afc0190b9a))) (q (q (w 0xd7e00c835f11c2 0x1f743d88a4110b1 0xabe56382af0f26 0x1dac3ac80710ee1) (w 0x339c47e8465055e 0x17fc1b8857d0b26 0x1c6c3858715119e 0x154c2e682b3036e)) (q (w 0x29cc0e081c70992 0x8fa00cc01906be 0x21c42e683cf03fa 0x263c0bf8daf10ae) (w 0x1ebc56f88271c9a 0x1f640dd81ad0ede 0x232c2c38e290ff6 0x3932038c01910f6)))))) (q (q (q (q (q (w 0x1c411fc7910efe 0xef433240718032 0x38142db85b90ada 0x14946d6857d0bee) (w 0x6472642af8b96 0x1dbc0998cce86bf 0x209c1c081bb0f5e 0x263c58e8c3f074a)) (q (w 0xd1c71487d906be 0x643fd82b300e2 0x21ea038c019047e 0x8fe00c807111c2) (w 0x21c438d870b1b59 0x330c38986910b9a 0x177407d810f15da 0x111c2be85890b0e))) (q (q (w 0x1f642ff85fb1c62 0x4cc54a435f9022 0x33621b8c1070636 0x171c1af43bf820e) (w 0xacc11f80711c52 0x12fa00cc0190ff6 0x32ac4fc40718d42 0xd7e039815e847f)) (q (w 0x2caa223c11d093d 0x12fe1de817f19b6 0x271c1fc8065076d 0x93c37d454d88ca) (w 0x15341e782a70b3a 0x1a0c34286b30dfe 0xa9e2328b9b0ae6 0xa9a2a6c55b0825)))) (q (q (q (w 0x1c2c38e89b717d6 0x2032153c5cd0e36 0x40424a45738b8e 0x17ee28884be8b6f) (w 0x19962a18dd91bc2 0x204a11fc101047d 0x11d404546838b8e 0x6a409886d08117)) (q (w 0x16541978ba68d0f 0x156c3be8737002e 0x5fc24a89710202 0x2f941de8cdb1796) (w 0x1a865578a788b2b 0x282c249807f0681 0x13b410b828f1a92 0x14445578a3319fe))) (q (q (w 0x192c1e583cf0ffa 0x97c058862f0bb6 0x281469e87f704aa 0x1e0c3d0873f0202) (w 0x13f400c85cb0f7a 0x7240e081b70b9a 0x1c651d80708683 0x94413782f50711)) (q (w 0x1c0c36386a3111a 0x127444c859d0dfe 0x1c41d28417051a 0x140467384330746) (w 0x6dc2f484651972 0xacc0e381cb0382 0x13d4045801080e3 0x336c2ca83b3002e))))) (q (q (q (q (w 0x1e3439b83bd17ca 0x22e2ed85cb0efa 0x9462fe83650ae5 0x1e540388ce70afa) (w 0x1c74375871b0e16 0x1abc3408715115a 0x1a1a146c5cd0e3e 0x17d42c386691bce)) (q (w 0xa3422f8a1f04a2 0x1d2469e80b1072e 0x7240db87d10f56 0x18bc30085db00e2) (w 0x1c2c3ca85cb09fa 0x22b438e86eb0e36 0x1c7c35786810e2a 0x4045dd81010b9a))) (q (q (w 0x7240e081b70116 0x18bc30085db00e2 0x1e5427e80190b96 0x1bac38d870b0682) (w 0x1a0438a88ad0e3a 0x22e2e6871f0d5e 0x30c2128c10d1b91 0x257c69e848119fe)) (q (w 0x94469285db0ebe 0x18042ed80710ed6 0x1dcc3ac87350c5e 0x172c045897f0ec2) (w 0x1a0435784fd0032 0x1bac38a88ad0e3e 0x173438d870b0e3a 0x1c60e481c1038e)))) (q (q (q (w 0x150431081f713d9 0x12641e787930a22 0x27d41fc87870796 0x339c15385910862) (w 0x1a7c3c1877d0e8a 0x1c2c38e89b70e3e 0x132426185cd0e36 0x1ff2045c4c5098e)) (q (w 0xe5c55781a9188a 0x1e8439f8d3d0162 0x94608085db0f7a 0x1d141d18aa50749) (w 0x17a404582510566 0x1c54456871f0d5e 0x176c261871b0e16 0x72403884ff0c5e))) (q (q (w 0x172c2e681b70382 0x1e32045c4fd0032 0x9462ed85cb0b2a 0x15b41b28d2b1819) (w 0x15f412a8aaf0bfa 0x1d146738d3d0b22 0x1fdc3e887ab0e92 0x22c12881010b2a)) (q (w 0x642e5862f0bb6 0x173438d870b09fa 0x130c0e481c1036e 0x3722045c07109fe) (w 0x339c2be85fd06ca 0x1d843ac877b0bb6 0x1c426484ff0116 0x1c6c38581c70382))))))) (q (q (q (q (q (q (w 0x151433240718b9a 0xb7c4af408b80e2 0x441d842518b86 0x375412884830902) (w 0x390c00d89991822 0x18bc6f085db0a22 0x172c04585451bb2 0x38ac2a184fd0032)) (q (w 0x1fac69e407180e2 0x8fc3be408b8202 0x208a11fc7ab0f3e 0xa363e287871482) (w 0x1d243c6810118a5 0xa3418f81330fe6 0x1d24045878c851b 0x4cc629408b8fa2))) (q (q (w 0xa9e3c387370efa 0x2ada16fc19718a5 0xc9460c42f5915a 0xc942ae89428683) (w 0x1cdc3c287930112 0x15744ca881c8713 0x1e8c3a0897511e6 0xf3c1c483410f82)) (q (w 0x7242e389030c96 0x1c5403881c105ea 0x1d3a17ac3f50b9a 0xb7c3a143a385be) (w 0x83400b42df8f4a 0xa9c63d810501ea 0x1e04493877d0e6e 0xee220bc2230f0e)))) (q (q (q (w 0x65c29f82b9053e 0x111447980891a7a 0x1e9441487430aba 0x1ec20cbc1010f8a) (w 0x65c18f8c130746 0x40432583cb079e 0x7040db81c9082e 0x1c427e849705ea)) (q (w 0x15a420941978b9a 0x351a17ac3bd011e 0xbd423a83b308de 0xe8e3c68737077a) (w 0x109409882090965 0x11342258099053a 0x2c415c8a0b0186 0x22c3a480891a7a))) (q (q (w 0xe8c0808bbb0fa2 0x70455b823f0392 0x1c54456807109fa 0x8fa045c1970b9a) (w 0x6dc0e081c9051a 0x1c5445681970116 0x208a045c0710b9a 0x2b8c3be419796ca)) (q (w 0x8263d181c1064a 0x18da11fc32515c5 0x7c0378653126e 0xf3c1e983f90802) (w 0x23cc409401f8396 0xe241a087c10e82 0x1c7445689b7003e 0x72448185cd0e2a))))) (q (q (q (q (w 0x88c2e382090382 0x13fc265814f00e2 0x7043cd401f8116 0x20741928ae300df) (w 0x1324038801f0b8e 0x23ac40e401f8116 0xa9c57182df0f46 0x24940e081c91206)) (q (w 0x1c4111801f0b8e 0x22c26584c90986 0x1f045208784803f 0x1e32146ca23064a) (w 0x240c146880d047e 0x1c42e382090382 0x7e00f808b0996 0x1252045c11f0fc5))) (q (q (w 0xd9408686571172 0x71c0e087630eb2 0x7e00f80710b8e 0x263a104c5690d81) (w 0xb1418c836316e6 0xc64571423f9a7e 0xa9e2b4897c851b 0x7a16fcd4118b9)) (q (w 0x6c3b843418a8a 0xef4716840e8713 0xe8e282808f17ca 0xe8a1dcc5c71c69) (w 0x20321e9ce4303a2 0x1f041d184178aa2 0xd041c486830b8e 0xd0600f854300e2)))) (q (q (q (w 0xd040a780950771 0xf4438a4095803e 0xe262a287708683 0xa9c0eb8ad9038e) (w 0x1c40f5801f0a46 0xb046b689428747 0x150c2a8876b064a 0xb1c45c85c287a3)) (q (w 0x10ce2ed8ddd06ba 0x32842a887d110c6 0x14147218a9d07a2 0x7ac1d18d330a22) (w 0xe8e00f854300e2 0x34cc2a883bd1045 0x1c404a83a31136 0x55447b4095803e))) (q (q (w 0x103c22583f30022 0xef404782f50766 0x5562a8878c811f 0x150c291808f0711) (w 0x120c07d848e8747 0x131600583b0888b 0x131e0e881d7054d 0x148c1de81e90771)) (q (w 0x25400f854300e2 0xee649e8e0e83d3 0x390c1e981eb0035 0x6c1dc892087a7) (w 0xfb402b8d55001e 0x144422a8d5707a6 0x2540f48cad1826 0x125c038801f0a86)))))) (q (q (q (q (q (w 0x1c61e789ce803f 0x37aa04ac01f1c99 0x18fc34441e9821a 0x132e4a487da8773) (w 0x1e4227fc3cf15e9 0x209c32a86a5035a 0x252400f876f09fe 0x13fe16985cd0e2a)) (q (w 0x13fc0f48a2b00e1 0x180438e89b7012a 0x1fec42b862f0b9a 0x376400f88710032) (w 0x164c3ed44ff8b96 0x132a29fc8050a03 0x173438a84cb8b26 0x2cf419d8d028b2b))) (q (q (w 0x167652888410b0e 0x2332325c5db0045 0x2cf428780231922 0x180c1348e0a8ca7) (w 0xf741578dad0e8a 0xacc32586530b26 0x1c2c38a88cf0bd2 0x72c5d885cd0e36)) (q (w 0x2f42157cdd90ae6 0x17a461e8d390236 0x1c544a4853f0e2a 0x7742144655879e) (w 0x230c116857b03fe 0x6c421682b30b2a 0x19240368071161e 0xf3c3e7865517d6)))) (q (q (q (w 0x1c7c340801f0bd2 0x1c744db8715115a 0x376427f82af0b9a 0x68c3d042af8ae6) (w 0x328c05c84c30226 0x22643f1817d1a92 0xd744c783c9075a 0x12542418481100a)) (q (w 0x41c46e859d1356 0x22b43bf87bd0ec2 0x1c2c32586528173 0x13543a2417d8e36) (w 0x2e40be8593130e 0x173438d870b0e2a 0x8b4301879c8173 0xacc23085931b5a))) (q (q (w 0x6c421681bb01ce 0x19240368071161e 0x1c2c05c865517d6 0x1c6c34088cf136e) (w 0x173438f87150e3a 0x1dfc00f85e9079e 0x120459e8d488173 0x15ce08388dd092a)) (q (w 0x1e342b981bb0ed5 0x3764157877f0172 0x252429f40b989fe 0x14fe2de848c855f) (w 0xfe42be83b50a36 0x94214457399ce 0x230c116846303fe 0x130c28341ff961e))))) (q (q (q (q (w 0xf3c2b9845f1132 0x1c744db8715115a 0x10a62e6871b0e16 0xaba2b9c10512e1) (w 0x37642e687150852 0x2fc11642af8c4a 0x1bec36a826f08d6 0x1d1421784430d0a)) (q (w 0x233c38586031b5a 0x1c5438d8681115a 0x164c15985cd0e3e 0x20cc42d8863017f) (w 0x2e431282af0fee 0x15b46ec801f0bd2 0x192a05cc4ff0b96 0x2e434142af8c4a))) (q (q (w 0xd94149818c8853 0x31406580ab057a 0x1d3c057807308e2 0x2a746a48a870eba) (w 0x12041da83c30792 0x41c46e84950b7a 0x172c2b687710852 0x1c744db87dd0ffa)) (q (w 0x13fc05c88590b9a 0xed455e40af9bb2 0xa4e6738a770afa 0x10a66738b9314ed) (w 0xdfc18a86b91955 0x1ffa235c37306ee 0x4740b6841b099e 0xb540ab8113022e)))) (q (q (q (w 0x20a423583a506a2 0x204c0ee81db192e 0x384c43e883f0666 0x1ff4036814f0566) (w 0x2c940dd8792822f 0x7642148463022e 0xc34461822d03ee 0x2214057814f00da)) (q (w 0x233c4db870b055e 0x1a7c3338681115a 0x1c7438d89450d5e 0xacc2e6871f0e2a) (w 0x13fc05c87fd10b2 0x7c2e58dd90ada 0x313a05ccb07015f 0x1fba08bc6250b06))) (q (q (w 0x298429085fd0482 0x47607285bd0b72 0x4742c38d971a05 0x2eec1d981b10f42) (w 0x1c7c32683bd1796 0x1fec05c87610b9a 0x2e62a280af003e 0x1dbc00f817f1c99)) (q (w 0x8b208ec01f015e 0x1a1413786d51406 0x16cc21784430df6 0x22b438f86811b5a) (w 0x164c301871b0e16 0x5b62e68715119e 0x1032120c48113a5 0x339c661805d08be)))))))) (q (q (q (q (q (q (q (w 0x120c24083b1045a 0x7cc28a857d0b0e 0x2c942fe895f03b2 0x6ec3c88365021a) (w 0x18bc2ed85c71022 0x643ec85cb0566 0x1c7c340814f003e 0x15142e6871b0e16)) (q (w 0x2e4057811d077a 0x1c6c3858022823b 0x2f2c2dc85450b9a 0x8e05780b9023a) (w 0x17f2137c9150ef5 0x161c16ace491b9e 0x2f0c20583db0022 0x336c0bf872100f6))) (q (q (w 0x16f42dc83bd0766 0x2fa03dcbcb0906 0x171c137807b0ee6 0xfd400f85e90396) (w 0xc5a05fcbbb0a8a 0x20dc0b6440d8286 0xf6c272897a82db 0x16c400884298b22)) (q (w 0x43c2be85870dca 0x1ee42e3881d14c2 0x1e54159816d19f2 0x1c6c4a4870b0362) (w 0x189405f85cd0e2a 0x2eec1d984830046 0x2e408e83bd1796 0xfd400f85e90a8a)))) (q (q (q (w 0x171c03d4023815e 0xe440a1831080f7 0x1e4c3a88c850762 0x325c0dd83331052) (w 0x16e43ee85cb05a6 0x1a7c5e584830b82 0xabc44281b10f62 0x173438f871b0e16)) (q (w 0x1ff4057807b0ee2 0x8c6f0801f10e2 0x34045e184288173 0x15f42c383b10b62) (w 0x2e44098a61021e 0x1c6c38581b10f62 0xacc03d87710b9a 0x2f2c5dd83b30906))) (q (q (w 0x37843fe87dd077a 0x7c057802310e2 0x1ee5e88c888047 0x30f2057c10f0e01) (w 0x1a7c08f837d0a4e 0x2e638a88cf0e3e 0x1c4c49d80fb0ce9 0xc643778c5d1aba)) (q (w 0xe446b040bf8fb2 0x23a05fc7d9017e 0xcec4a8411d8ad2 0x29442c48625167a) (w 0x414008812682db 0x5b459e833b01ea 0x29442c485870c4a 0x1c4c14a8d5a824f))))) (q (q (q (q (w 0x124c27683c90c42 0x5b61cb8cff1986 0x1ebc0b6850110f5 0x173438a8949035a) (w 0x19d43c885bb0b82 0x2a247248ae305da 0x7ac083832510ae 0x1dbc40882c1023a)) (q (w 0x8c1d185c70fb2 0x32ca0b6c497003e 0xabe24781eb064a 0xaba19dc26f103a) (w 0x1f1a157c80d1216 0x10be38a8429919e 0x165415744438b9a 0x171c08e81270676))) (q (q (w 0x8c0b684970746 0x16441d385ae823b 0x1d6c1cb84e70c3e 0x30ac38d870b035a) (w 0x2f2c2de82a6855f 0x15f41578aec8677 0x18cc528862511ca 0x1d7c00f85e90ef6)) (q (w 0x1c5426582af8ec6 0x7ac19d876b0b9a 0x171c0b6811d0ec6 0x47601184970746) (w 0x311a0b6c3cf14e1 0xa9c0dd8791021a 0x209c0b68857077a 0x20440f587d9047e)))) (q (q (q (w 0x209a0b6c01f0b8e 0x2e405fc7af017e 0x20440b6887b061a 0x151400f85cd0b8e) (w 0x8fe0f5833a82db 0x2c4c207807d0761 0xef42b48bcb0ea2 0xe8e3d5879f0efa)) (q (w 0x93c1548a591ad1 0x22e456808a849f 0x20c2154c11b0fc5 0x6ec073828d1056) (w 0x17a404582a90af6 0x173438a88ad003e 0x218c2ba878c8553 0x45c67c43a7901a))) (q (q (w 0x131c5e583b30812 0xe8c1d383bd0ad2 0x1c545e883cb0376 0x173415481b1023e) (w 0x65c406411782da 0x8fc32141979776 0xaa408b81b10af6 0x45e0b6801f0bd2)) (q (w 0x20343a084790411 0x43419d878c8413 0x1740e1820903d6 0x2f440dd81570796) (w 0x126425c420981ca 0x132c0cb82090a52 0x171c08b80b90b26 0x1c7c38a86671292)))))) (q (q (q (q (q (w 0x474011816d0b9a 0x45e5e184128173 0x295a05cc5450171 0x7ac46e83250b82) (w 0x8c3b885c71026 0xb7c37c411d8172 0x19d466980fb03c6 0x1bbc18c8d63131e)) (q (w 0x1f74089811f1052 0x204c0dd826082db 0x17a444286250b8e 0x47405c801f10e2) (w 0xa3459c8828832f 0x204c0b681bb0f26 0x65c18687b10b8e 0x4742e6871f0d3e))) (q (q (w 0x45a08ec0b90046 0x120c0f686f900fa 0xef45e5833b0766 0x21c408e85430a46) (w 0x8e00f80230172 0x22f205cc2b50845 0xdf462f41178902 0x1e845dc8da2823b)) (q (w 0x6ec537877c82db 0x12720cbc2c505c6 0x11c4eb420989aa 0x2012023c0cd0192) (w 0x1e6a11fc7a114aa 0x9860d881bb0c6a 0x982146c2b31a6d 0x5f2130cd2315c6)))) (q (q (q (w 0x2a4a0bec77b0c4a 0x1ef43f888050c4a 0x39e0dd80e68553 0x1d8216fc1bb0f19) (w 0x1ef411f417d82fa 0xcee56982de847f 0x5f40d8823f01ce 0x1c7c3338023003e)) (q (w 0x6ec3c140e78b9a 0x10321d1c10d047f 0x25743e243a78432 0x92a206c00f03ae) (w 0x245a125c24705c2 0xd541a584630fae 0x30fc2da81850306 0x35a438f86af128a))) (q (q (w 0x1e6a0c1c71b0e16 0x2df42fe41858376 0xbba211c5bb0b82 0x12662fe846b8a32) (w 0x7e60fc80650771 0x3841d881310341 0x392424981f30906 0x2d42768cc31a92)) (q (w 0x263c1cb8cff155e 0x1f64288849706ba 0x8c2ed801f012a 0x35445578d9c8773) (w 0x161c2c485b10b22 0x1ebc1dc85fd0afa 0x18bc15985db1016 0x643ec80230b96))))) (q (q (q (q (w 0x1c6c385871f0d3e 0x215c3fd85570b9a 0xec21dcc181003e 0x170c4ff8a9f026e) (w 0xb1418d85f1131e 0x144441383bf19ae 0x354435043bf8fb2 0x161c2c4880b0f5e)) (q (w 0xd9431785db0bfa 0x1f642e583b90f22 0x155c2e6871f0d3e 0x215c04a83bf0ff6) (w 0xee600f80230032 0x30fc11381f90459 0x146424a41f98aae 0x1e441b28b250bfa))) (q (q (w 0x1dbc24785b90376 0x7c04a85cb0772 0x41c0f4876e8773 0x7a600f80950772) (w 0xb044a180790e25 0x47405f42c1864a 0x1c54219887b061a 0x1544160876f0b9a)) (q (w 0x14146ab80951a66 0x1f6442b81e90aba 0x2560118511003e 0x2fe584842305d5) (w 0x38424e84c3034d 0x14820f4c3c90926 0xdcc5b1834f0bde 0x19a1a7c2e50583)))) (q (q (q (w 0x8c00f801b024e 0xeb4348898e8773 0xc6c61f87c4877f 0x1ef469187ed0566) (w 0x1abc24c8347077e 0x35246ec85cd0e3e 0x170424184810792 0x237409384950b72)) (q (w 0x1d82093c511020e 0xcc457183bf847e 0x8c09385cb05e6 0x30fa211c0950772) (w 0xabe157849d8566 0x108c157849d04c1 0x37642e6871f0d5e 0x172c179833105a6))) (q (q (w 0x2541dc8023024e 0xbcc19880bf068e 0x2541dc81270b96 0x7a438040bf8046) (w 0x368c089813d0286 0xe943ad8373016a 0x1d9415982c5035a 0x1abc28884970eb2)) (q (w 0xefc38a88ad0e3e 0x37642e683b9024e 0x1e1a0f4c023012a 0xee41b282618376) (w 0x44c10482928847 0x1df45378da305c2 0x6c421182c50376 0x26dc38583bf03d2))))))) (w 0x1c5438e871b115a 0x8c0938dd90b9a 0xd941ae8347017e 0x7a604a83b9131e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,402911603737111567610121651592037161672722),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,9445872499601592754263),(13,1139537711398584407),(15,139096341880919),(16,10920940892388331790341),(17,139103656943703),(19,62871669684270893469147278),(31,10847144912193109417993),(33,1612345848115683335),(35,515043509127709535219842424972),(41,963883583378350223),(51,9372085527155850346583),(52,9150485859658302169097),(55,139648446742625),(56,812120101642940573180854870041),(61,544992735355518998),(67,2576165631984087668302707970744340),(69,15237474523479364001817),(71,76473118415821072061767833),(74,1139533864449810519),(75,11879645328),(87,6678405983749633261592),(90,69823804974946434722029711),(92,10920940888539705581585),(94,1040433780048076967),(95,626458112368155758595244892215),(111,1491011),(112,116010960257179),(115,344403143918269091521109837545362177056788),(116,76473081297118850762317849),(118,1033125766064871882756),(119,421967749017621098016838501415330152333316),(121,1148557008301383839),(129,89070240841860),(136,6641530511650326749316),(138,1396149973036507155),(139,7785237654168151408780),(140,170427993546777),(142,1860056470931300377),(147,626467483646420816545646321785),(168,7674561686727914750087),(170,900805695502098460),(174,1076480171736342663),(181,119860593524870),(182,571983613073922168831363842078),(189,5071142200200959281524266887250066),(190,933483262481058874047276580888),(191,13490364569),(193,4203863351312146434951098835917715127180591133),(194,139648446742553),(201,810734800855269401),(203,4685704615093420498615401212788761),(229,548888),(230,16913375373),(231,1121500773102297223),(239,6198813155830516449320),(240,1315079681447600132),(244,42540427809980175463503659049725648969),(250,810742502202318980),(252,239479467456847790208514518341387019477847143927136262),(253,14631420108),(255,29964084217147472285745851478093096020008113422344),(256,1612345848115945519),(257,633901773195447865443597148310),(258,10847144912193109417990),(263,1126021967331451037),(269,819750800968704134),(270,1035927981531660455),(271,1035923583082487942),(272,574473698252265855907775185030),(274,1121523314768552084),(281,126455716831369),(282,631418941572030871145016451222),(284,118211594215559),(287,92369446043673),(288,140202430685341),(292,9297983259302731743356),(293,70124671222156655263531144),(294,31435871731116695655464968),(295,7464241208394552362775977872867375),(296,9224389965832772821157),(297,3732342222062484112931456928784420),(301,33551491928950896100589612),(304,100066027552793),(306,440756830163169145189180882972),(307,102266259734690),(309,89464532510089730620424200),(311,1143996227424518168),(324,23112570682655023815752872180952346860587352031382),(326,10920940906132227260441),(334,999886538988003475),(339,124258304204964),(340,626467483646335241003081318440),(342,539068416266701126643621672990807071080489),(343,29232854097165060503094711308163021327546144071704),(352,285869814427135670057797189853050798467651660959244415),(353,140204713124028),(360,837769598330101906),(362,626473226450009462441092907140),(367,109961632350233),(372,9334899279194196574317),(378,114362699554969),(383,31133049917342388060495894),(386,8523220018653901873287),(390,69824827088921),(411,136904701190297),(413,693306874046569679806527643668),(415,1794196),(416,207263780757535),(417,824258248953725061),(423,2341845519787095409113474619845967642053095306727412260991),(427,175930249560109),(431,6789090952341408063623),(436,936857034120347781),(437,1135011022027194523),(438,138551150149788),(439,623978001639660807331530440857),(440,9371770247692936274073),(444,1819512527802261548),(449,810742502202318997),(450,1855543526596149296),(451,1396185707164459033),(452,1035911485299957784),(454,9187550532977523703934),(455,1148522919883980959),(460,5192928284427907616650293788524700),(461,76774980719648479999344782),(464,1657384043480219711),(465,815243901530341401),(467,8523251546600273862791),(468,227059285286982),(469,38387490274247046858850308),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,1794244),(475,178125984538628),(476,1139534412863447127),(479,92369446961192),(486,4685941416917530648584),(488,626458112847865686153463930904),(489,9335097463417666347095),(490,77075699505508196780597405),(494,1860056470931497033),(501,1035945575865450695),(502,963883583378350214),(503,1035941177416278159),(504,1035945575462789254),(505,1035945575865442438),(507,111225234156656598360391689),(509,1761481),(510,38387195238940657974698025),(518,70126220897290828708601910),(522,14899929286),(523,900818889641631796),(524,170434436251703),(525,15053020595190753755202),(527,923326993851793540),(529,626465668929444723510718414873),(530,932334193106534532),(532,227057674805303),(533,119860593524899),(535,207266465505335),(537,42374274389747919354740931049700008098),(540,67707446857794294348103816),(542,137454121869490),(545,572023680109699127),(546,1482899),(547,123625283020393905364606980),(548,1761476),(564,11275468849),(565,8744644003431160627348),(588,76473782349974642909134996),(594,137452779569315),(601,59848063818106017361830023),(604,227057674805342),(607,9335097460668887269529),(608,77075920906969478210011286),(610,65894242622850079749456006),(613,15237582619218283257929),(636,8560329705975069728903),(640,13208440771110232580169),(642,127558852354181),(657,126457259958377),(661,1661888742619406374),(664,1076488417469587590),(666,9187550532977523703905),(671,1859780),(677,136902688039065),(678,1040445876622360712),(689,711652309847171095),(695,572013781686083625),(697,70125482946452091850399893),(699,100615985537171),(700,76473302829214214172934296),(705,9445881522745309937823),(706,1639378441399271468),(710,3800421130838347161622),(711,138554371571884),(715,37782953658532082238308398),(717,8523413689382341042342),(723,131407076245678),(724,139654017433774),(725,14161658004),(726,1687700),(731,13154623641),(748,140754200109240),(755,1144052860663316666),(765,9335097463417666338969),(769,1720444884026613847),(773,4685936899572397056022),(793,45943830283361617287807000),(795,1769950938648330244),(796,1787965337157812228),(797,549700692145365843257385468049),(798,1751958533056086060),(799,1823994134176776196),(800,3318039),(802,7748447747163028619411),(803,138553498271797),(807,3449161),(808,140754199961753),(811,14094344349),(812,3350805),(813,6825997952935096811548),(814,1134991228737126452),(816,3800421132487614603286),(817,14430011540),(819,3547417),(820,103364764606611),(822,1319612968828518444),(823,3186983),(825,51510160965159272984061864052852621352),(829,3449129),(830,1157565308677652533),(831,123157382332441),(832,3547433),(837,1842030525603495980),(839,1148541615004565708),(840,1040455772629491847),(842,828762948898234525),(843,163286000001062),(844,572013783363805215),(847,3547447),(852,1540353675020132425),(855,3547457),(856,8191183131675536384150),(858,3252549),(862,3023177),(863,3481929),(866,14942340130748496445506),(868,14610298737421724516418),(869,6641535013599545688116),(870,4848070369274782622717381442863238),(871,756685010740740136),(872,900800198816596040),(873,170978219360297),(875,89464347903039054343880729),(876,3449175),(878,3514711),(880,1134987379439861884),(881,140754468806875),(882,1143994578694602878),(883,1035946125218201747),(884,963850593599782998),(885,3514721),(886,819735405523927094),(887,100617462030469),(888,3449191),(889,3481959),(891,3837386676580274069542),(892,1035908187637710950),(893,37480722203628425615786028),(896,684627416702812184),(901,3481969),(902,569509848836932697064733999257),(903,1153060609539711164),(905,1008886589873487968),(907,3088753),(908,828762947421675668),(912,810728206269186100),(913,657604719426961424),(914,3416445),(915,6752323575429251383431),(916,38387453524886736060530736),(917,1139532766213562525),(925,170982581846078),(926,486428896494166033),(930,1657385142991847465),(931,75264155684704446714396840),(936,1286277),(942,815240603264663684),(947,9408979025199076122786),(948,9445872496305608491160),(954,1819524075560099884),(959,140754468380829),(964,900803498021822473),(965,138548934582325),(970,202318260559913),(979,4665476675153802595281603067560084),(980,711649014467035166),(985,8560329705973257527431),(989,1148557009174143198),(991,860289795288826018),(993,140752589496465),(995,210015244574775),(996,1117012568181407864),(998,7268841412844082880644),(999,12618036865012607426579),(1001,9187307307807158878372),(1007,10330568524683177787400),(1008,1661884893657489481),(1009,1540287703248609302),(1011,945865335302799494),(1018,9150409303414520447096),(1029,170430141227039),(1035,9297992278594801811480),(1039,65894242622850078675615876),(1040,3800421132488084480022),(1050,4685896380920115945497),(1052,69824827285535),(1054,1148541615004549255),(1056,140754603188397),(1057,1396163716931960851),(1058,716156463324733575),(1059,900789751375331395),(1061,1116972980930379896),(1063,101167217844371),(1064,98967322140813),(1065,77075810226508334890238102),(1070,24093073512),(1076,824258248752439446),(1082,1387137825308483604),(1087,7261558255355645797758816974585919),(1092,59847953106111429574983815),(1096,1035923583082487951),(1100,1540287703718486089),(1102,77078245372382394145038486),(1103,828761848849604741),(1104,855785096552554646),(1105,6936804533563372576901),(1106,756688860038086696),(1107,779213455781740692),(1108,6789226077373397647508),(1109,108313439240333),(1110,3383639),(1111,140204713124024),(1112,31133308234815862091358230),(1113,3383607),(1114,1071984270166614182),(1115,210015244574782),(1117,1153061708313116883),(1118,8043492071200085131404),(1119,188574767759422),(1120,8302039248048467902494),(1121,10920801280799883444249),(1122,2056340),(1123,140754468937876),(1124,77078171661973341225738360),(1127,3383679),(1128,572008835561537558),(1129,118210990350469),(1130,126457259827241),(1131,140204713124076),(1132,8707673920001390084148),(1133,136904768397481),(1134,14094344345),(1135,126457260343401),(1137,833250051756556328),(1139,140204713124072),(1140,6641503475754548494366),(1142,9408668240540568117398),(1143,1049422284114690072),(1144,1062973770363863209),(1146,828761847507329157),(1148,1148557009912430780),(1149,999917328266420359),(1150,210015244501047),(1151,572013781686124592),(1152,140204712927420),(1153,84122639171612),(1154,76169374120719644240347284),(1155,968375087102369939),(1156,756688860037414952),(1158,202868419051582),(1159,4685941425714630213670),(1160,136902687924377),(1161,1116976830227611700),(1162,1143998427991883828),(1164,896315842521899142),(1165,631407152995754114171500994708),(1166,86321931665544),(1167,1761428),(1169,8707881124070914588813),(1172,1044947826982305928),(1173,105015844151461),(1174,3416373),(1175,833258850064728118),(1176,210015244632123),(1178,104465954168995),(1180,188031454339094),(1182,1148522920622260386),(1183,13154803860),(1184,1148557009912398008),(1187,3088705),(1188,3383655),(1189,1148557008704381135),(1190,210015244632119),(1191,1153061707440586911),(1193,101166009729078),(1194,9371635123209427206198),(1195,13154689157),(1196,12101532526851584565256),(1197,7674638264415529607304),(1199,14094508180),(1200,68009604521225754697244822),(1201,170427993604127),(1202,14094073989),(1203,14899929238),(1204,1121498015665127448),(1205,1153061709319880926),(1206,1761485),(1207,170432825581606),(1208,8560239617486827618436),(1209,85772108308504),(1210,8486403092793753395252),(1211,3800421132487614603289),(1212,628941247698974383220349649038),(1214,127558517072036),(1215,10604445793),(1216,4685936918815998140441),(1217,10921215642752396894246),(1218,139653010145305),(1219,572013783833829449),(1220,69521425950599287018160262),(1221,572008835561480217),(1222,1135034664614461636),(1223,1139514621721690274),(1224,123709488234655),(1225,828762948898160788),(1227,1540300897656692758),(1228,1139538264241840329),(1229,1139514621251829917),(1230,38387195130844919390937096),(1231,3481897),(1232,1126024165750956215),(1233,136904768397465),(1234,103370537031341646814044200),(1235,75262642858011976906588310),(1236,75262642718388286111776792),(1238,1139534965237235890),(1239,210015244574814),(1240,139654889193525),(1241,1148555905367113890),(1242,1035913686403563617),(1243,3514697),(1244,139104932864208),(1245,257515709381291302889053274120),(1246,3578997151558109806600),(1247,1035926878865449012),(1248,846777897297813668),(1249,9297875169613139968124),(1250,188029844250711),(1252,1121496924677243028),(1253,127558515990565),(1254,12101532540045925859396),(1256,851279847053607069),(1258,1071984270166646959),(1259,7379454324941129851014),(1260,828761849185280148),(1261,67404108413587084887031944),(1262,1121499673590669476),(1263,756683907134595081),(1264,1121500773102297238),(1265,1139538264241578148),(1266,950363987262095510),(1267,9482770505096359821365),(1268,1396163716931960863),(1269,1153061709319880894),(1271,136904768413877),(1272,1724939137402593350),(1273,127558516768901),(1274,9408965508355497320607),(1275,138550679355445),(1277,7674638263315883761806),(1278,1212549),(1279,137454121574547),(1280,6567757048903082606739),(1282,905312596214882452),(1283,1148548761762881695),(1284,810733701343641625),(1285,554659404659050865896937603208),(1286,7674534665130284777605),(1287,9482770505089715798069),(1288,136904768413849),(1289,124258908332187),(1290,9372081014208897974367),(1291,1212563),(1292,136904768299161),(1293,986391683158745236),(1294,76774464183775224637931536),(1296,7010478906672111837326),(1298,1044959372391325892),(1299,136904701427878),(1300,127558517104804),(1302,15101190343),(1303,963857191877664901),(1304,846771848238760081),(1305,631419243840446821342454792354),(1306,1013428127752904902),(1307,118210789040275),(1308,14430027926),(1310,900799093062967305),(1311,9445881521098324426911),(1312,905312596214915225),(1313,16711753912),(1314,896317493198864519),(1315,139654017376430),(1316,846771848775704724),(1317,4058770142157374799920),(1318,1144031963700273247),(1319,1148541614467727510),(1320,140204713017569),(1323,828761849185206425),(1325,9408979024645091754056),(1326,38387453524891684802445374),(1327,14429888665),(1329,101165338640517),(1330,16711999672),(1331,846777897163571353),(1332,136904768413865),(1333,71937838568131166416920721),(1334,123155906297881),(1335,8523224525002509770911),(1338,123709957988497),(1340,76470978332271153245298836),(1341,101166278189191),(1342,175926021685289),(1343,1044962122310688903),(1344,855771350442295391),(1345,115461875736729),(1346,1794249),(1347,1477220814515675153),(1348,1022418282630906004),(1349,118210654806169),(1350,1067447680156934276),(1351,1139547610023387289),(1352,8523224525002509566087),(1355,1135011021691650204),(1356,828761849185075333),(1357,1076461478293684399),(1358,1139538264241643693),(1359,828762948898250902),(1360,9482775003198496850098),(1361,13577375654783514107952),(1363,77075810226509984157679766),(1365,69824827088918),(1366,792725353370058887),(1367,9408965504507206557855),(1368,103915728519336),(1369,1135007172124975158),(1370,1135017067729715261),(1372,1148518522441425049),(1373,9297978755151536250903),(1375,1720444882482872351),(1376,136902688039081),(1377,98966516506685),(1378,950367834143244420),(1380,6752319063033396625460),(1381,455617249381100916695742120071),(1382,9445881505703953555615),(1383,846777897163571333),(1384,12101532540045925842952),(1385,84628017435285879810891796),(1386,1657456061760471088),(1387,138553498476640),(1389,138003139313814),(1390,8781695141208057700527),(1393,139100570427549),(1394,1139531116677685405),(1395,7932901679850289528979),(1396,968373436358566035),(1397,139104932921569),(1399,8191210140077483237511),(1400,14429888669),(1401,572014334193360934),(1403,122060220809351),(1404,7674777890300112208007),(1405,9408663734191356371094),(1406,16040902799),(1407,1144034165945630846),(1408,6383334645262242160775),(1409,5679758047641222033877368202919940),(1410,122060489285782),(1412,74960337607122626161082516),(1413,8191286701271551254663),(1414,101167217803412),(1415,99135754491495030974652441),(1416,108312969494662),(1417,1286291),(1418,77078319285482020820205758),(1419,3088713),(1420,8523251546600273789063),(1421,118210654806173),(1423,1396163717401862163),(1424,1396146123605008409),(1425,65894390187793823386845316),(1426,76473708490929757775700120),(1427,981902380337037398),(1428,176480139853886),(1430,9335115446478148223133),(1432,122060220588185),(1435,12101960436988187844616),(1436,170432825581590),(1437,188570405363750),(1438,17181712591),(1439,7932928714642126086279),(1440,1008921229187940551),(1441,6789217068525882196125),(1442,8818584112558756847766),(1443,1130504673687797908),(1444,70126220933327874010955926),(1445,1040449725516660871),(1446,99515802632220),(1447,571990141716267030),(1448,70126220951332925597876358),(1449,115461875736723),(1450,9445881521098660233422),(1451,9445881522747927675086),(1452,31133418852228260298039304),(1453,1148557009912447198),(1454,923341288241266833),(1455,7674638264415529607308),(1456,9445881521099196719263),(1458,100617462030484),(1459,6493970066010503446663),(1460,139654017458350),(1461,170431214968879),(1462,9445872513896787853474),(1463,936845489248256133),(1464,9150566960191495512184),(1466,4685968444013389733913),(1467,140202431144134),(1468,9408961004756541432034),(1471,12987079838376689066057),(1472,101165338525829),(1473,2695489),(1474,139104932864184),(1475,140204444491960),(1476,6198822165229935296552),(1478,4685936917166730846270),(1479,828761847507263621),(1480,38387195193896963441565704),(1482,127558516547717),(1483,6789226075723727536263),(1484,999917328870596761),(1485,7464233776522854857858349510787138),(1486,175933739221052),(1487,7342560826347343609896),(1488,63778253305456582278062212),(1489,1035950523265114246),(1490,122060220211335),(1491,828749752879423623),(1492,1400689310013571134),(1493,101165338624135),(1494,77380661434355418943291554),(1495,13614192579538177277990),(1497,6789108968389319204997),(1498,136905037242564),(1499,6457112614357020278920),(1500,6752265023136403062824),(1501,1646740),(1502,815243901531111464),(1503,1121523314097315975),(1504,1013429776952729733),(1505,1013429776953188487),(1506,69520245219352135872135336),(1507,402924898390401051614844615763555439157284),(1508,136905171460193),(1509,1720521),(1510,38387195193896963441631249),(1511,12101532526851450413073),(1512,227054990180374),(1513,1035925232349929606),(1514,1135037410843009172),(1515,4685968447862754230310),(1516,828761849185149061),(1517,118210789040263),(1518,8227964015537009361036),(1519,16845930644),(1520,1540278906014588953),(1521,137454457340082),(1522,13490135187),(1523,1720453),(1524,17181909161),(1525,66525352976425),(1526,138003609215111),(1527,14899929223),(1528,8523395679379461947524),(1529,13614192579538177417289),(1530,76775608134141813517041800),(1531,115461677083684206663426110),(1532,127006747730084),(1534,9445881505701805940886),(1535,77078245444448234050519202),(1536,13490167941),(1537,923324245609709713),(1538,14430052500),(1539,139654017433777),(1540,716156463525953590),(1541,1148557009174118590),(1542,8707908162161353261224),(1543,1153045214564835473),(1546,8301967182757513912470),(1547,10604380257),(1549,42706601713193713310457339045624594600),(1550,1761413),(1551,1612420065218322502),(1552,136904701313193),(1553,140202162249881),(1554,689133216293068933),(1555,707149264204210309),(1556,65894021045722573658275973),(1557,25233924169),(1558,13909313446075121041416),(1559,123709018464415),(1560,981897982155882520),(1561,99516138307731),(1562,1139534415481462938),(1563,14430085321),(1564,9445881514501254660255),(1565,8560329699926145007752),(1566,1697904892972556313),(1567,1441221703773904944),(1568,17181909193),(1569,981889732597473426),(1570,1540314092601532489),(1571,15235317908),(1572,76775349875234927529214087),(1573,1253509),(1574,118211594543254),(1576,423386198426705951),(1578,1148557009912316094),(1580,981897982156111924),(1581,140204444549345),(1583,1860034479021023257),(1584,8191322758109539254407),(1585,16711606441),(1586,17181909223),(1587,140754199847065),(1588,8523395679382683246727),(1589,8744680027829260558468),(1590,586853704657659565798866616452),(1591,54709649410832983379918876),(1592,257517825001475639486164705288),(1593,1720444883154165815),(1594,716156463324659847),(1595,16711614633),(1596,16711491737),(1599,14094147737),(1600,14429692057),(1603,14698111124),(1605,9150292209824074612856),(1606,1148541614736162970),(1607,67103316034428948330987652),(1608,140754468610253),(1609,1017926228882333860),(1610,140754199945369),(1611,1396185709312139289),(1613,1657385142991790097),(1614,138554371571901),(1615,572010484828921878),(1616,572010484828921881),(1617,227057674674207),(1618,140754199961781),(1623,15571107973),(1624,828755250437603473),(1625,950360688592978068),(1626,140754602959007),(1627,314470019275885660304069607472),(1628,13577299091390355546160),(1631,127557510439076),(1633,1008926177124515936),(1634,28253823080),(1635,122060220588179),(1636,140754468831411),(1637,8818579617206003556506),(1638,130303739011220),(1639,824258249356419222),(1640,136350046027801),(1641,846777347407683748),(1642,8560329705974398263431),(1643,100617461899397),(1645,13490135173),(1646,115461875736709),(1647,855784546662424726),(1648,101165607100566),(1649,123709488029855),(1650,115460801101876),(1651,1657384043480219689),(1652,1076477972109123735),(1653,589329282504680839952236593287),(1654,981897982156128310),(1655,175934544527408),(1656,1135026966690889852),(1657,8486331031906617188505),(1658,9298172442926567202940),(1659,101165338615944),(1661,1396172513494884393),(1662,1035949974515990728),(1663,1148555357825917087),(1666,9371774752393350267028),(1667,99135754595085519656919108),(1668,13577299091389214728261),(1671,59243416400319521383055493),(1672,6051239202691822452869),(1673,129757540024453),(1674,7342691439533838475398),(1675,100617461989529),(1677,756690507694317608),(1678,85771570872345),(1679,140752589643935),(1681,101167217795220),(1682,1139523419156750481),(1684,626466273170921565242172555412),(1686,68010121075103512023670824),(1687,1396185710385881129),(1688,828755250437587089),(1689,127006747828393),(1690,6494042131301458346120),(1691,89464347903039054343864345),(1693,6420241645857945133211),(1694,76470978287233507569860753),(1695,103366375415977),(1696,860288145685758111),(1698,1144051210187161672),(1699,981897982155915292),(1700,14631420101),(1701,9445872513896116764834),(1702,6678405983748827086872),(1703,12102005421855090442248),(1705,13577290084191503253551),(1707,1139538264241578153),(1708,6641507992001781465140),(1710,8264965591174996852832),(1715,8302039248048468779060),(1716,1657394489109315631),(1719,9150409306713055330424),(1720,76775349875234925918404774),(1721,76170886807767536089759877),(1722,55314223014629288371585052),(1723,75263934130086690006532220),(1724,9150301217023463555192),(1725,999895335752163478),(1726,9150598490336890331256),(1727,9150598493085333971064),(1729,9408956492908697215096),(1731,9297920205609078169724),(1732,9298203972521199763620),(1733,55617266207344130883035289),(1734,1044962122310926447),(1735,626473528496942879416446689428),(1737,9408956494009484279928),(1738,911193995134991197654200680496),(1740,136349911810073),(1741,9371662145907978174590),(1743,60150848751903525773131908),(1744,572013784035156041),(1745,8523220018653901873302),(1747,10470228065),(1748,6789226075724599992467),(1749,76473782579674718257250424),(1750,13577375661930608123952),(1752,1130507972356915350),(1753,9372067512758616572001),(1754,4685936913317500166152),(1755,9445872513895646904477),(1756,101167352012950),(1757,139650057355385),(1760,8523233532201361793186),(1761,10920936388788704559140),(1762,1121524412534292534),(1763,1153061709319626942),(1765,15680227915793244430384),(1766,70125335395027397794472072),(1767,851279296895164548),(1768,6862963503626974257287),(1769,8560329705973861367943),(1771,8560329705973257265287),(1772,109962438058089),(1776,1035920281392980070),(1777,77380587521267341167329332),(1778,9371990951566763212966),(1781,123155772080153),(1782,810742502202318983),(1783,8707908162161353302184),(1784,139104060399804),(1786,9445881522747927412910),(1789,1121496923200757908),(1790,1153060604506030237),(1791,140754468946125),(1792,77077249176143169047486504),(1795,4685936917165052977193),(1800,8485984216246966100016),(1801,4685941416917530648624),(1803,1148545463831945391),(1804,74959046177398833338679416),(1805,8191340761509711290518),(1806,1121523314298577031),(1807,42540468493656437207782447438632296568),(1808,140204444541135),(1809,77380403053821106177958008),(1810,3023159),(1811,224857241894961),(1812,1008898683628757088),(1815,65894058146376852752597022),(1817,98966515908633),(1820,8191286718314182787217),(1822,9335097460668887367848),(1824,8301967182756440096913),(1825,15503794340),(1826,103364630290565),(1828,139103389196452),(1829,7748443244663047078020),(1831,139104932913377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543612 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b2104c1f31a25 0xaa43f8830d058a 0xc143ad416d8ec2 0x27fc0d687010527) (w 0x14443ac8765058a 0x1df224ec0230772 0x27fc0dd8017060a 0x12740d88423058a)) (q (w 0x7a42fa85f10412 0x49c2888365131e 0x2fc01180950772 0x27fc58c83b083d3) (w 0x177c1c589a11772 0xc3416282670f42 0x1d8415487f102da 0xa4a0b6c0230a22))) (q (q (w 0x18dc06787011946 0x1494143803f0ce2 0x14546ca403f8eca 0x99c2ef85fd0afa) (w 0x19402f81f7007e 0xacc162822d044e 0x8c288817d0eca 0x1c7c340871503b2)) (q (w 0x2fac2e6871b0e16 0xee40f881f302da 0x1a040b6828d007f 0x7c40f985cd0e3e) (w 0x7a45848dd903b2 0xee409385cb017e 0xaba02fc023012a 0x1c7c35786670676)))) (q (q (q (w 0xd1c1df85570b9a 0x394011812705a6 0x2541dc805f021a 0x33e1d18760817f) (w 0x7e40ec82e90305 0x1d6401e82b307ba 0x33c19d87950e02 0x199c340870b163e)) (q (w 0x1c5438d86af0d3e 0x39c2e6837d0e3e 0x37c19880bf1bb2 0x8c09385cb05e6) (w 0x43408780fb01ca 0xf604a83b900be 0x1c0410a8a9b19d5 0x65c3c340bf8eca))) (q (q (w 0x263c05f81b10376 0x8c28882dd05c6 0xee4086810f01f6 0x80c1608316817f) (w 0x8640d6875b0286 0xfc3808759058a 0x43c07d85110eca 0x233c08680e501ce)) (q (w 0x2fc6ec85cd0e2a 0xee4093805f007a 0xa2201fc0950046 0x8641628313069e) (w 0x2d343c3877d0406 0x1b40ab81bb0226 0x233c01f81b10746 0x173438f87150cce))))) (q (q (q (q (w 0xf405f8dd901ce 0x125c02f80e5021a 0x2541dc81270a22 0x6ec3c0403d8046) (w 0xf40e8875f164a 0x2541dc81270b96 0x2b8c16f403d8046 0x1dac2e582f30662)) (q (w 0xd9416f403f824e 0x4f40a186d080bf 0x89c6a081f7062e 0x1f440ec81f103e6) (w 0x2c9416f40bf858a 0x1c7c3d58681017e 0x218c2e682b3061a 0x208c02f89011bb2))) (q (q (w 0xf43fb876b007e 0x8c2e583b9024e 0xee404a403d812a 0x35241088dd2807f) (w 0x125424184810762 0x15742828511091e 0x2fe19281071a46 0x91a067c05d1a9d)) (q (w 0x99c53f88b5052a 0x33c01340df817a 0x1cd415280b10496 0x1abc4db81bf074a) (w 0x20e438f871d0eb6 0x1dec3ac85cd06fa 0x9e1b2834707a2 0x1c542e681bb02a9)))) (q (q (q (w 0xed40138185023a 0xd7405e83651a66 0x9e288855d1aae 0x9c067c2610ec9) (w 0xeb2013c365131e 0x37e16482c701be 0x2d946c780270931 0x10cc05f8e49092e)) (q (w 0xfc0f58d3301be 0xf42ae85051aae 0x170a013c0230a22 0x34cc06f851d0be6) (w 0x14442ae8d5703d6 0x1cd403a824681cf 0x1abc1d281bf054a 0x19ca093c5cd0e3e))) (q (q (w 0x35a409383550696 0x1c7c38d869f0e16 0x9bc3ac85cd06fa 0xb4c111877307a2) (w 0x21c0c2412783d6 0x15741118525024e 0x34fc067821101ca 0x43424583ad01ce)) (q (w 0x1414219802701f6 0x14742be8d331aae 0x2fc2ae851103d6 0x9e011803d007e) (w 0x1fb42ed894b0949 0x15442e68715023a 0x125c013875f081a 0x14440f58e490aba)))))) (q (q (q (q (q (w 0x25401e803f017e 0x17c24c40278046 0x141406f84971b1e 0x7ac3e880bf0ed6) (w 0xfc699855d1aae 0x9c0118511007a 0x17c08682de80bf 0xfc05f80270ed6)) (q (w 0x6a013c023007a 0x156c1e98511097e 0x17ea01ec0270046 0x9c011855b07a6) (w 0x330c1f08dcc807f 0x120c24083b114fe 0x1a0405c874d04a2 0x1dbc2f785cd0e3e))) (q (q (w 0x7c00c87fb1c52 0x26641e981d903a2 0x14442ad83bd0a36 0x9c721803d03e6) (w 0x102200cc03f0046 0x3ec1d88bc307c2 0x645dd8bcb0766 0x156c0e8803d03e6)) (q (w 0x8c0138e43077a 0x7e4c388048033 0x1fc2011c37d1c0d 0x5a2013c80506fa) (w 0x2b8c6cc403d80ba 0x14dc22a85a6807f 0x16e46d884af0536 0x259a02fc61d0c3e)))) (q (q (q (w 0x184c2e9408789be 0x2a6204ac8b5062a 0xc7452140b9821e 0x33e6a48448817f) (w 0x33a06fcd490919 0x292a073c4dd09ae 0x35ea093c2b30a92 0x16417e821b0226)) (q (w 0x144429c853b03ee 0x23f430284c30b22 0x204c35388b3119e 0xdf415988ff074a) (w 0x7044088627103a 0x25a41ac81ad0f46 0x53c3c2881b0fde 0xca419185cf0656))) (q (q (w 0xa7c1508a8082ab 0x14ec2c88a470c12 0x25bc08981f7144e 0x144431388971672) (w 0x172443c87b71106 0x22cc67d88cf0b9e 0x1e2c15983a50d4e 0x6b43cc416d82aa)) (q (w 0x5540b685c902fb 0x60e2e4880282db 0x5b60aa832b02da 0x173c0aa8c5b0c8d) (w 0x12542b9848c832f 0x7e62728a7483d3 0x5b41be81971361 0x55419189f702aa))))) (q (q (q (q (w 0x65e2aa8cb882db 0x14ec29c80590435 0x92e3128b568407 0x9460ea81d70b85) (w 0x9860e181b10e71 0x1422143c059062d 0x171c435428989ae 0x11fc60e8e4a851b)) (q (w 0x10546638c8e8527 0x11fc60e876909ba 0x147413d8c0c8553 0x63401780a8855f) (w 0x74c6e0402f831e 0x1fda160c5110a82 0x112216ec9df0f12 0x5421582df875a))) (q (q (w 0xba623b8bc10022 0x18ba182c5471a0d 0xcee2ff85fd0bb6 0xd2e28885590a71) (w 0xd3e0f98a8913e5 0xd561d783b1094d 0xe8e34586fd0b09 0xd1c1ac890305d5)) (q (w 0x156428f43b985a6 0x15245d7819687a3 0xf7615988fe87a7 0x31620a5c0d30295) (w 0x203a206c4ef09d2 0x164c37c44238032 0x10ce2e487208857 0x239c24cc5c90fd1)))) (q (q (q (w 0xca4390849d8aca 0x129600780090026 0x7440ea825706dd 0x1fa4219836f84c6) (w 0x12962528433915e 0x12fe00780090026 0xcac19187470855 0x75c00780090026)) (q (w 0x10ae25f87ed1486 0x1be41be873b19f5 0xc8c36787470dda 0x4c0eb8a430656) (w 0x1fb4215800f0012 0x3c0048013094a 0x88404482be8857 0x7440078257048a))) (q (q (w 0x10ca110c25d03a6 0xafe00780090026 0x1fa42ed847f04a1 0xafc19487210b92) (w 0xafe0098009001e 0x4c376832312a5 0x1bb409d800f0012 0x10ce00780090026)) (q (w 0x17243e0832906dd 0xca452b436f8bd2 0x1a6a252c1d103aa 0x33ec15985931b96) (w 0x159c53286cf0df2 0xdf400780090026 0x2e142eb87d90a86 0x2400786d10fda))))))) (q (q (q (q (q (q (w 0x289a25fc4330026 0x131e12e81d31b66 0x164c67d8e250e89 0x4c23284c70df2) (w 0x1fb41be800f0012 0xfdc29744c78aaa 0x267c379870b0456 0x164c0fe8cfb0d36)) (q (w 0x1f643148c650df2 0xdf42aa82b3098e 0xcac36784330fda 0x12fc009800f0012) (w 0x1b4415f836f0fd2 0x3c00480130856 0x36e4604839c857f 0x4c3768323126a))) (q (q (w 0x98c12e800f0012 0xcac2b3822086df 0xdbc17985250443 0x1b3a1cec7e50c02) (w 0xdbc1be839d0ade 0x4c004800f0c02 0xd4c1d2436f8fca 0x1fa43548b5a873b)) (q (w 0xf3c2978591073a 0x1b74353849d0da2 0x1a6c34e88b30de6 0x1b9415f87d519f6) (w 0x1f94252872106de 0x4c159854903fa 0x37d215fc00f0012 0xafc1b984990c46)))) (q (q (q (w 0xdbc372852504ba 0x1d7c3f284a50e42 0xafe00780090026 0xbcc15f82210f79) (w 0x8863f2875f0a4a 0x1bb424c8323115d 0x1c841b786e50442 0x2400787e5094a)) (q (w 0x35c2110c75f0026 0x1fa42ac8a2711ce 0x1c8411087dd0b92 0x75c0e987e5094a) (w 0x24009875f04ba 0x17143f44221801e 0xdbe3ea82bf8032 0x12aa15fc2bf0441))) (q (q (w 0x11fc09d8b311746 0x171c52f87c087ef 0x3c00480130dd2 0x10ce2c385fc8857) (w 0x1d7c11082bf0855 0xafe2e387208443 0x163c0eb81d11451 0x302c318442b8a3a)) (q (w 0x71c11044998c3e 0x7545a682ec893b 0x10aa252c1d1001e 0x95e0eb81d104ae) (w 0x10ae3e08b4d05dd 0x33f412884270bcd 0x95a25fc47f04c6 0xd6421544c78aca))))) (q (q (q (q (w 0x179a215c34706a6 0x94413184bf09ae 0x316c523425188fe 0x98e2ac8a270a76) (w 0x1f6412e81d703a6 0x75421541d3893a 0x1ea20e8c1d1001e 0x240098cb50362)) (q (w 0x1f643138221001e 0x165c09341d5893a 0xdfc70981d7899e 0x23fc1e7898706ee) (w 0x9443f687d50b26 0x1b3c15981d103aa 0x95c36885430ace 0x1f643e587e9098e))) (q (q (w 0x4c0e986f9093a 0x1da20e8c00f0012 0xc7457586e3167a 0xb8c38741d38c52) (w 0x2fa20eac629118e 0x12743ec81d10c52 0x9440e9832c84a3 0x2e14110814f03aa)) (q (w 0x74624e87d903a2 0x3c00b81bb0441 0xdbc57880090026 0x4c00481d11096) (w 0x74442582bf001e 0x7460098009001e 0xb7a0e9c1470c75 0x368c4cd41d583a2)))) (q (q (q (w 0x40a128ccc90bfe 0xa6c2d4425783a2 0x26ba12ec53d0a72 0x129a15fc69f0e66) (w 0x157c5a842df89be 0x10ae04e818886df 0x292224ec3271841 0x12fe666852104f2)) (q (w 0x6a263c5591319 0x139458544d5866e 0x149e26e8af689ff 0x5229bc4d715ed) (w 0x14441f185c30976 0x82464e8b088adf 0x15ce2888b6503e6 0x124c2dc84811b55))) (q (q (w 0x352400d82e505c2 0x177413382c10b46 0x17f22bac7e50bbe 0x212c10c853d0a2a) (w 0x7cc288857513fe 0x7ac19882e103e2 0x10f62f0843c8aeb 0x90e18c820d0485)) (q (w 0x26322bdc6250a11 0x16562048585944a 0x642cec5c50ef1 0x17ce09b87268be3) (w 0x17d609681370dd1 0x17ee03f80730dd1 0x95a31ac6271969 0x2f0c0b546378016)))))) (q (q (q (q (q (w 0x143c26c816b88e6 0x190e3138509167a 0x1242323c07702a1 0x192e17886498a2e) (w 0x1936238847715fd 0x44c6cd8a4d1161 0x195628b85d68ca7 0x24541948665892a)) (q (w 0x145c24a4671903a 0xb9c17086648ce7 0x25dc43142e7912a 0x19d60e3877a8ccb) (w 0x30ba341c8950ce2 0x6340b98d490c9a 0x1ee43ab810d092a 0x6ec0d881c30f36))) (q (q (w 0x1a1e1728bba8d0b 0xb9c341868510f5 0x225440e86710ef6 0x19c646389b085cf) (w 0x145413c85ff1361 0x1744338803503ea 0x2f2a28ac2d313ce 0x1594338c3bd12e2)) (q (w 0x2612341cbbb006a 0x145644a877b0a2a 0x25c2342c03912ad 0x11440614689877a) (w 0x1a244af4451819a 0x2552344c8631a8a 0x1922329c86f0ca6 0x2d644188a110f4e)))) (q (q (q (w 0xf3c329816500ba 0x299444287ed0d12 0x21bc16988050d0a 0x175c28b848c8d17) (w 0xd44129451788fe 0x194c08082b30f36 0x7642a18d450d16 0x1a1428b8a65110a)) (q (w 0x4a228bc5d7100a 0x3442968043079e 0x17fc44b404385ae 0x19242e840d186a6) (w 0x172444b85f90b72 0x3440ec82d701ca 0xb4c0fa827d04f2 0x4a61598dc281a3))) (q (q (w 0x7f40688693133e 0x20140ec8c65110a 0x10c072868881a3 0x20140fe82d305ae) (w 0x1e6c08081908087 0xde4320804306a2 0x252417b82fb12c6 0x19e433b892d1166)) (q (w 0x223c1598549044e 0x10e40281fd029e 0x16a216bc4eb1609 0x366c5e48323168a) (w 0x10c44281b70f72 0x954134827904f6 0x20c416981d903ea 0x10e34285170646))))) (q (q (q (q (w 0x21ec314868501a1 0x94a068c9b10086 0xd4c159868512aa 0x284419188970a86) (w 0x20140ec8831151e 0xe72021c04310f6 0x34402142538566 0x31e4021c8950a2a)) (q (w 0x8f42ea40d1912a 0x71c507423d8ba2 0xe401a849084f7 0x13ac06f403988fe) (w 0x9ec11e439d89e2 0x3443bd8043112a 0x4340c2404385ce 0x346021877b1b76))) (q (q (w 0x10c06885c71229 0x14e422c84a681a3 0x9ee2e28896847b 0xb9e22a84590959) (w 0x2d42068c0d1123d 0xf8c51a44919bae 0x34c06d81888a2b 0x14b62418b528a2f)) (q (w 0x9ea2fcc5571a6d 0x10c068886f0032 0x62c1b581908087 0x9ee21683b681a3) (w 0xf421b5c4d71609 0x13ac6a443b78a22 0x10b6080879a87a3 0xe322ffc32302c5)))) (q (q (q (w 0x15341f9438d8a22 0x7d21f9c005010a 0x2e1c43c454d914e 0x2e1444b4641915e) (w 0x128a329c64110f6 0x134c40181fd1676 0x220a33cc3cf0246 0x1bc4280468994ca)) (q (w 0x2cfc0b3468b8e5a 0x1cc0df87548d43 0x35dc080879902ce 0x2e1408280f50dc2) (w 0x299467d88828d47 0x1e62352c6a71166 0x6b43db46a9837e 0x1aa43aa8ba70d73))) (q (q (w 0x41408086e10f32 0xe92354cb8501ea 0x2b12352c2b30d4a 0x2eac0b4848f005a) (w 0x1e2c35246c18b6e 0xdf463b86c11006 0x1fa427e86530d52 0x1c6435c4653970a)) (q (w 0x20bc35186c10f32 0x194e5c287e90ca6 0x1a8609d86a107ed 0x123c2e0867314ad) (w 0x206c32e86738bae 0xdaa329cb850ca6 0x12142478be70222 0x187c2b285308cbb)))))))) (q (q (q (q (q (q (q (w 0x2fb452782df0612 0x2e1c26f86270b72 0x1874184896685bf 0x137c3138b8705be) (w 0xf5c00542df98b6 0x129c1d983d79646 0x1a8e23f8c37077a 0x23fa352c3c30929)) (q (w 0x32d440e46a986fa 0x319440982b30d52 0x1b1e6b385088d73 0x17a456181550d71) (w 0x378a35cc5cb11c6 0x1b4631489b91a3e 0x1ae408086a50d8d 0x1b4440d814f12d2))) (q (q (w 0xd3433681e08d73 0x17b400e826d16d6 0x1a04392822b044e 0x339c38887070d3e) (w 0x9b62a481fd0566 0x78433582010c79 0x25241158227003a 0xacc38887050d02)) (q (w 0x3162100c54903fa 0x33ea2f6c47708e2 0x8ac33b88b3073e 0x20342f6874100d6) (w 0x1d1412d84b11882 0x2054404834d0402 0x117c2a481fd0566 0x1e8c2c88c388403)))) (q (q (q (w 0xe940da874506e6 0x267c34086ad0e22 0x96e159806b0456 0x1d042f684d90a11) (w 0x2074620880d04b6 0x15fc2c082010d52 0xacc40a845f04da 0x3194409854903fa)) (q (w 0x80632888070a1e 0x19ac2f58d530c79 0x741a681e10402 0x8ac11383a506ae) (w 0x22cc4cf870b0d4e 0x201c0fe88150d36 0x150c63288130ca2 0x7663387ef0566))) (q (q (w 0x22ec29883e516a9 0x137c25484ad0b72 0x27a417e880f0226 0x1fbc0fe837b003a) (w 0x204c328880718ce 0x1e8a00ec56518ca 0x765c3801d0d72 0x243c0f0c4c30a11)) (q (w 0x7f400e881d06fa 0x19444038c670fde 0x762a18c651026 0x231c3d181ad1205) (w 0x174400e881b0da2 0x1fbc4718c76803b 0x22dc399869f1a5e 0x189c40e85cb06fa))))) (q (q (q (q (w 0x1a2c45b4201803a 0xc5409987a2844f 0x7dc11383730702 0xdfc1bb8596844f) (w 0x16c445b860308c2 0x1bcc382872f0e8a 0x25d4113852f1292 0x20342c985251012)) (q (w 0x1a8440742278566 0x150c2b387ef044e 0x201c4b48a110a96 0x20740a785250402) (w 0x74314881b0c4e 0x1abc67781908403 0x23f40488733013e 0x2fc407884c302c2))) (q (q (w 0x342113c37d03aa 0x29605283c7097e 0xdac62c822701fa 0x1fbc15985110f82) (w 0x96e2108c28844f 0xcc28e8c9d0321 0x75412d898d1622 0x89c09a812f02b2)) (q (w 0x13e43a38b5107c6 0x144419b8627103a 0x53c4b485591422 0x8044098a6502aa) (w 0x80a113c01d0c52 0x147422a858f04aa 0x26341e08b1107da 0x1c288849100ae)))) (q (q (q (w 0x145a052c511014a 0x147421d81cd193a 0x1c8406d854d076e 0x12440ac8057014a) (w 0x15645088511066e 0x8044098a6502aa 0x296113801d0c52 0x2d442038a2d07d9)) (q (w 0xcdc4c6891d14fe 0x5542ac8a110a22 0x18a4100881314ca 0x5660528227003a) (w 0x303402c825504c5 0x15641dd843b07da 0x2ed212dc41d0a22 0x107412e825b18da))) (q (q (w 0xcdc00e862702b2 0x80440985110ab2 0x2e540b04159844e 0x554052815901fa) (w 0x204c2ac851114ca 0x7600e86290402 0x29609c812f0e41 0x120c24880570e41)) (q (w 0x257c67440fd8b7a 0x156428880fd0922 0x204456480a51792 0x259407ec337003a) (w 0x115466d83ec82ab 0x16f423f84910a6a 0x744088a1102aa 0x156407e8005066e)))))) (q (q (q (q (q (w 0x5562b585d081fb 0x16443d1858313d5 0x7f415983d3036e 0x1594471880d12ea) (w 0x7447385d51022 0x319440987c10b96 0x1fba0acc81b0c46 0x204c406897717d2)) (q (w 0x31940ac87631882 0x37a0acc81b0c46 0xb7c33f420189d2 0x1e8a113c763065a) (w 0x746118811036e 0x17542e88567044e 0x203a113c81b0c46 0x20420acc22702b2))) (q (q (w 0x316426c84ed0326 0x161c49e8c551b8e 0x19443b188d91082 0x1f042e58159100e) (w 0x56640d86230c02 0x38f20c9c1350f45 0x206c2b283bd0a7e 0xafc17d4227901a)) (q (w 0x290c406425b83fa 0xafe5f3872084db 0xef41d983d7081d 0x20440e48741011a) (w 0x206c3e08c3715d6 0x23640682270ad6 0x89c2b58aeb1035 0x26043b142df901a)))) (q (q (q (w 0xbee11185cb11c6 0x26fc5ba808f0ec5 0x203c26a82df1022 0x2b042b58807011a) (w 0x207440d880d044e 0x2994409408d82b2 0x2340ac881d1b42 0x5646d0881c811f)) (q (w 0xacc65b4227811a 0x25a41be855505bf 0x6c5e4814f0b22 0x2343f782271026) (w 0x206c0ac881d0992 0xbec4094227811e 0x89c19084d5100e 0x56440e881b011e))) (q (q (w 0x13340c98966811f 0x4d465841938986 0x1d8c3d187410656 0x89e0e381b70392) (w 0x2fc40a2813f06a9 0x23c113880e85f7 0xcde5f380a4844f 0x28243b1834d88fe)) (q (w 0x1ca21abc08f101e 0x26fc16f439f8566 0x56440e87a30702 0x89c3f788130a9e) (w 0x1c841f483d1011a 0x247c2468be701ea 0xd5c4b384ab189a 0x56440e847f0326))))) (q (q (q (q (w 0x23c4078a090ec6 0x71c64087628327 0x23e0c9808f101e 0x261a0c9c37d100d) (w 0x56440e880f03c2 0x204440d8629011a 0xaa4196408d811e 0x2e142e885670512)) (q (w 0x206c31487c1011a 0x2360478811003a 0x2340accc651025 0x206c04788110c52) (w 0x23e0e18740811b 0x206a113c45f0a0d 0xfa45ed42a98b8a 0xd5e27883d085bf))) (q (q (w 0x20d21e8c173034d 0x108c15443d78992 0x6260b8818887cb 0x170a230c1811205) (w 0x34c06b84a9096a 0x144423f848f0957 0x105e1fd84168963 0x14dc2478be71ab1)) (q (w 0x11fc28a80df06d6 0x16a412f82d0897f 0x10342a08bdb0b86 0x8e457b83e9096a) (w 0x12c415f842108fe 0x11fc06f851108fe 0xcdc0d987628473 0xf8c25384f10f46)))) (q (q (q (w 0x12fc4088239189a 0x12c46a4423988fe 0xcde6658620857f 0x129e21384d719f9) (w 0x207225fc5c51031 0x151c67244cd8996 0x109c5e5847a89ab 0x133227cc4810842)) (q (w 0x6c446085090c4e 0x203c4ba83f90d76 0x117c5e5880d094e 0x743b185250842) (w 0x135424083b3076a 0x12fe25f848109f2 0x1f1a266c8cf116d 0x12b440383cb13e2))) (q (q (w 0xa4c2c980a51732 0x30d412580d5103a 0x1494240842709ae 0x11ea052c4230a8a) (w 0x356210842707f6 0x15f42e687170b5d 0x123c05281870bfa 0x164c06a8c1d186a)) (q (w 0x1774240845f103a 0x29640c84230a8a 0x11ec1d9840516ed 0x108c052840d0496) (w 0x12fc40d808d1032 0x29621084270a4a 0x3561a38e451585 0x92e27584f118b1))))))) (q (q (q (q (q (q (w 0x2aa149c0851741 0x157466a440584fe 0xf24331440d8a22 0x12a462682008847) (w 0x1e8a100c34d08fe 0x135c1258811035e 0x35241e18c810f0a 0x14a20d7c47f091a)) (q (w 0x8e44098417137e 0x6bc25683cb10ba 0x80440e8417069a 0x6be1a6847f189a) (w 0x23a2100cc790fdd 0x20441a68497036e 0x8e60d78819003a 0x201c471802302b1))) (q (q (w 0x17a431686510baa 0x741a689670986 0x206404682390c02 0x71c3b14159835e) (w 0x137406f41af82b2 0x42c365423989ae 0x259c06983ae8497 0x2b9a1a6c41517de)) (q (w 0x345425e417782ee 0x137462c4417891a 0x6ac3b144bd89ae 0x17b44c841ab82b2) (w 0x5643b181b90e82 0x6bc40881ab0f46 0x20440ac81810cba 0x2bdc1254159835e)))) (q (q (q (w 0x204425e81590f0a 0x11fc48f896d035e 0x6ae2f08b5482b3 0x18745b6829f12d5) (w 0xd3448f41af8bb6 0x16a225ec47f17ce 0x15746ab44bf853e 0xcac3bc44d58a22)) (q (w 0x101c1db44f99006 0x159411b823b0a7a 0x9cc3df42378a22 0x11d4323423b8672) (w 0x14562ab85cc880f 0x55a28bc9230881 0x17c43bb42dd85ba 0xf843d9452f8eda))) (q (q (w 0xbac185864487c3 0xa7c18b4531858a 0x153610a89d50a97 0x120c2e189b31bc9) (w 0x97c0098511058a 0x3ec298457f84b2 0x170c509833d0afe 0xcf616285110906)) (q (w 0xa04298c0fb05dd 0x85413381f10a3a 0xcf400982c50a22 0x170c30b84be8aff) (w 0xb1406980d9062e 0x15fc29d853d08aa 0xa0417740d38a22 0x1f9a06cc1f10a3a))))) (q (q (q (q (w 0x364133854d01ba 0xcf42bf853d01a6 0xb14288800d0026 0x147c4f983ac81a7) (w 0x8641d781f3067b 0x34c288853b0a72 0x7cc12b457f83a2 0x122c28f433d867a)) (q (w 0x24f42e181f101b2 0x153418b8a470c2e 0xcf410c853d00ae 0x74406982c50a22) (w 0x30b428a40d38afe 0x1eca29ec06d0aae 0x12144d6457f87d2 0x160e23b80ca8b03))) (q (q (w 0x9413d84470d6d 0x22b44db85f9161e 0x1c7c38a871d0d02 0x111e159853d0b9a) (w 0x335c18d8da91b3d 0x33443bb4597858a 0x68a301c5590bf3 0x215230bc17309b6)) (q (w 0x1fe43b6886b0a7a 0x15c09e83ae8c7b 0x7cc0f88d41062e 0x2afc4024647858a) (w 0x233c1d282b30f42 0x173438f87150d5e 0xdcc49e83910bf2 0x1ec2fc465d84aa)))) (q (q (q (w 0x165c1e585590a86 0x14cc18b811303a2 0xeba03dc2c501a6 0x15c03d813d13fa) (w 0x1974187831705c6 0x15742ac8543058a 0x34c0e885330b2e 0x4f403d465d868e)) (q (w 0xfb420e8573075e 0xc3c18b82e300ae 0x165c2ac855b058a 0x74432e898f0a66) (w 0x251c1d2407b81a6 0x2e0c1ff46638b9a 0x200442f806d074a 0xefa335c6630eee))) (q (q (w 0x14841da866b0566 0xce413381f10502 0x19744e8807b06e6 0x156c2a18511068e) (w 0x165c1e5855d0ab2 0x1ee06981d10a66 0xa0600c85c51005 0x15742ac82b31002)) (q (w 0x22b44e2433981a6 0x34c2a185cd0e2a 0x1de41ac8758877f 0x111e55a8beb088e) (w 0x191c11681530eb5 0x111c08682ef03b2 0x198c24f849b032a 0xa041df831706e6)))))) (q (q (q (q (q (w 0x1c7c38a8681115a 0x150c16280190b9a 0x165c1e5855d0ab6 0x1ec06981d10a66) (w 0x191c30141538672 0x34c0e885330b2e 0xbbc0868d98832b 0x54c3bb81950673)) (q (w 0x165c2ac82c500f6 0x1ee06981d10a66 0x402081bb1605 0x19642d8828b040a) (w 0x1acc35b857d0cde 0x764012827b0a42 0x1c2c4618d37161e 0x1c6c3338681136e))) (q (q (w 0xed42e6871f0e3a 0x215431e82b300da 0x1ec3fc876d10d6 0xb4c288852505e6) (w 0x15742ac855b0a86 0x74429985970796 0xf0c249400181a6 0xebc0a08c330ade)) (q (w 0xfa423f89190846 0x60e882c50002 0x185425f4025946e 0x12bc2a0831708b2) (w 0x108a020c1490432 0x940ea407b821e 0x11fc2e1804100f6 0x9600082c50a22)))) (q (q (q (w 0x1060f8836305dd 0x99c16082150a95 0x1ee00081d1058a 0x16a20a9c5f10ed9) (w 0x1de20cac5e7084e 0x8162e2886d061a 0xb0413385a30b55 0xa2e247800103a2)) (q (w 0x64160c5c50f6d 0xa043fc43bf8f5a 0x126e0f88c92888f 0xc3c1d382e302f5) (w 0x97c2d485e3127a 0x5ee10c81d1058a 0x9843ad82050ef5 0x1ed41868894840b))) (q (q (w 0x31c102886b0eee 0x14847248437087e 0x1240278a9b05ca 0x1ec1338c070286) (w 0x8642a0817b1466 0x43c083810d083e 0x7442ac82c50d4a 0x1114012800101a6)) (q (w 0xf0c24d8421083a 0x10f425f407b8a22 0x142c43d40c78022 0x643a2862b08ca) (w 0x1c2c437880510c6 0x18140bdc5cd0e36 0x8162e68715119e 0xfc2ba898f0671))))) (q (q (q (q (w 0x21ac0e88001058a 0xfe0698559004a 0x18ac0e3850b10ed 0x167c2278205007e) (w 0xdcc14f80c708b2 0x1ec2ae8543058a 0x144410c85410b22 0x156c2ac80250002)) (q (w 0xe041df403f81a6 0x2da422c817b040a 0x31e2c88cd10b52 0x6ec0bdc1b10ef9) (w 0x95412f828b021a 0x15042ae8543018e 0x156401280010a22 0xfc1d380d30ab6))) (q (q (w 0x4201fc2c50432 0x14ba063c59f087a 0x940698559007e 0x410c8541018e) (w 0x628882c500f6 0x418d81371521 0xd741454001858a 0x8242b982ef0b12)) (q (w 0x95c0878cd703e6 0xb14288807b0002 0x622280d30ab2 0xb144ec88531a09) (w 0x24f426a82d4804b 0x8640008511062e 0x224a01fc5870bb6 0x34e40c807b8b92)))) (q (q (q (w 0x99a102cd490a35 0x2fe470b81e70982 0x254522428b8aba 0x15c10c83230ab2) (w 0x34c2e382a8812b 0x2540e88001007e 0x123201fc25700ae 0xf0c01f80958b82)) (q (w 0x2ed201fc2570022 0x367c49e83330b16 0x46a48095062e 0x15c008821903a2) (w 0xa2a01fc03f04ae 0x74402b803f1a92 0xeda01fc2570432 0x14446a4820518d6))) (q (q (w 0x189c65240958ab2 0x3d4082842481a7 0x2be07d80ae8517 0x7d2154cab906e1) (w 0x15641c642d587e6 0xce6098835e861b 0x37821afc171034d 0x157428243718a8a)) (q (w 0xefe09d85f4871b 0x92a1f9c4d90af5 0xb3c0bb424b821a 0x2be08380ae82ef) (w 0x1c3a20fc629118d 0x43c1a744258c52 0x10f62428536869f 0xe8a174c47105d1))))))))) (q (q (q (q (q (q (q (q (w 0x42c68843a38ae2 0x8f61f1823c88b3 0x1402038c54f00e1 0x151c26544858a8e) (w 0x98e28882628937 0x9224fc5db0865 0x151c12640259a46 0xb760a782dc849b)) (q (w 0xab21b6c39906d9 0x154c40142ad8aaa 0x34413c81908733 0x333406844c190a2) (w 0x136c28544cb839a 0x14160e8893c8a03 0x14be0b9816f0c6d 0x1022299c255152d))) (q (q (w 0x14d41ec85a316d2 0x9e401d43d98abe 0x9e621a80d10322 0xbe229bc3650321) (w 0x27c2034335866a 0xca40838672880f 0x2bda2a1c80d0a83 0x1374283454b89be)) (q (w 0x311c28f456f88e2 0x100413d83fe8ae3 0xffe2768e1a84f7 0x10d40118bb51105) (w 0x139c6788897086e 0x347c2848b3d0986 0x53c27c8651105e 0x16dc0be45738ca6)))) (q (q (q (w 0x4040be4575886a 0x2cf46788481091e 0x5f63db85750f6e 0xe1c43684e10f6d) (w 0x1b7449c4575992e 0x1de42ba811f0d3a 0x13744b68cf08aeb 0x159c62d44d789ae)) (q (w 0x15ee3f484bc89bb 0xdf4410459789be 0x1bcc397894c8b57 0x17d663b88028bc7) (w 0x2fda26bc4d70af5 0xc145808883017a 0x2f9c1da85e50dc2 0x33c424083b3041e))) (q (q (w 0x11dc23c847110c2 0x141c58985cf08be 0x1ccc34d86bf0a12 0x1e640d887b70d3e) (w 0x325c0e187550376 0x135c436832b0aea 0x13e4190882f06fa 0x314205ec8030bea)) (q (w 0xf3c31a87b703c2 0x174443085611106 0x2f444b862702aa 0xc8441784d710da) (w 0x143a05ec8030bea 0x6c43bc817d82fa 0x78631384e70f6e 0x164425183cb0695))))) (q (q (q (q (w 0x22fc34f87330c12 0x19e4441837d1016 0x2f411187b71576 0x225c1be84c305e6) (w 0x15cc287420f83c2 0xf0c2db816d0947 0x136c2728cf10ca6 0x322107c4fd041e)) (q (w 0x6440cd8347173a 0x1e6423b809f1806 0x70c0dd8cf10eaa 0x2b4c26d84e501ca) (w 0x6c4353865f0f6e 0xdf4107877918be 0x78605e81e1112e 0x141c23b81c30ea9))) (q (q (w 0x194a107c77903c2 0x89a107c20f0652 0x25dc344457383c2 0x13f40b685088aeb) (w 0x132c28e457b83c2 0x130428485bd0b9e 0xca42bd8101091e 0x15ee0f080bd0446)) (q (w 0x2c7c17e800315a5 0x1b0c34f86670d02 0x1b408f84030376 0xed428884c68007) (w 0x155415985730006 0x25dc169820f1106 0x21342bd8779065a 0xdf417980bd0446)))) (q (q (q (w 0x83e53f8c748007 0xc32985750ef1 0x128c0be4003817a 0x100e0fe8af282fb) (w 0x16f428e44a38a92 0x40424784cb0982 0x194c194816d0b9e 0x2f411184fd02fa)) (q (w 0x123c2408cf482fb 0x6ec3cc4225844a 0xcb4112810d098f 0x1de405e822305e6) (w 0xe001886102fa 0x2f400184a31105 0x21b457884c68007 0xbcc19687790006))) (q (q (w 0xe05e822302fa 0x21b431381e10a11 0x78600188970b2e 0x225c0f0864310c1) (w 0x1a5c36b40038006 0x7840fe868883c3 0x290c43082b30aaa 0x2f40018b87112e)) (q (w 0x1eda001c17d0ef2 0x1de467181e18362 0x896001882f02fa 0x7dc24d86771185) (w 0x285412485738626 0x220c112886d130e 0xb1400088970172 0x5f43bc80d3063a)))))) (q (q (q (q (q (w 0xc41782b310c2 0xacc2b94225817a 0xd2421883a28ae7 0xe9403885b1049e) (w 0x126c35386bb0e0a 0x2b413481a906e6 0xb3416586e104ce 0x130c26786b10ae6)) (q (w 0xf342c989870eaa 0x299444b88831722 0x1b43f4884d170e 0x206c05e82b30aaa) (w 0x5f43bc8861044a 0x93e001882f0492 0x26742618aef0ea9 0x163a165c3cf130e))) (q (q (w 0x95460681f51452 0xb2c441855904c6 0xb3418083030dc2 0xacc03682230b7e) (w 0x1de44308225017a 0x20bc127824902fa 0x86413142258006 0xe12127c5590a9a)) (q (w 0x130c283849b08be 0x93c4418593130e 0x89426385770dc2 0x218405e82b30aaa) (w 0x20bc124817d0ef2 0x18d444b42258006 0x1d442634225844a 0x7840be8779044a)))) (q (q (q (w 0x21b20f0c17d0ef2 0x920f0c1e109ae 0x15245514225863a 0x123460089708493) (w 0x2f411183bd098e 0x1594169817d0ef2 0x2fc04640bd83c2 0x784001882f017a)) (q (w 0xfb402b89788007 0x291c22a80b5053e 0x2f61f68b50816b 0x2fe08f84c904b5) (w 0x5f62f08173066d 0x7862f084ed0c39 0x93e4418da110c1 0xc944278d8702d1))) (q (q (w 0x2eac5c7875c84b7 0x1b8214fc7e902d2 0xe0a165c07f00e6 0x1732180c95f0fce) (w 0x2a1a19bc3990682 0x281443085cd162e 0x6fc3cc85b7076a 0x224c1cc88030fd2)) (q (w 0xd061948107064a 0xe3c1a381f105dd 0x14341b9862b074a 0x352423884e51c82) (w 0xb24296864502f2 0xd043aa82cb0906 0x1fa41598cc50d56 0x58419283991006))))) (q (q (q (q (w 0x5e608383291126 0x5e41a0c9fd1385 0x20f43154179820e 0x27f4283850f0eba) (w 0xca408387e9083a 0xe0e24088dc8693 0xa7a1c2c1070d49 0x11c41a4429f820e)) (q (w 0xe1467881b50eaa 0xa7c0bc87b70706 0x7f437b417990f2 0x96e083825a8693) (w 0x21b21c2c1b70f6d 0x53c40b833714be 0xa7c194889304b6 0x1edc083834084b7))) (q (q (w 0x7243aa425b84b6 0x58450b82cb053f 0x5e60bc810704b6 0x1d8a12dc2c50625) (w 0x19c2165c01d0376 0x206456087851802 0x22d2165c8190596 0xe9c10c83150b9e)) (q (w 0x63c390819d0332 0x1e8a06ac34701aa 0x6660d8850909ce 0x88c0cec32d14c9) (w 0x201c4bb8813029e 0xd060fe8bd6866f 0x88c196833704d9 0x289c4094337829e)))) (q (q (q (w 0x185c052805700aa 0x15605685070bda 0x141c125833f0bd9 0x130c4c5405580aa) (w 0x1e1431a881d00aa 0x6c40dd87410f46 0x201c0e388110386 0xe661e28494814b)) (q (w 0xe921d1c24b0e42 0x301c4c3881301aa 0x101c064880d054a 0x1ccc35783a3015a) (w 0x11dc04f86070a1e 0x18d46b384e5103a 0x2c4c26180a5011a 0x13ec313850e814b))) (q (q (w 0x35620e842108ee 0x130c41e88d11039 0x29406a87a30236 0x26408b40d5892e) (w 0x3541258721091e 0x23e0478b13014a 0x6c43a080550f45 0x156719808f0386)) (q (w 0x7645138b37076d 0x19ec1158d3703ee 0x1d8a047c06d0c9e 0x207202ac01d00aa) (w 0x316c53480a58326 0x29206ac0550ace 0x2962e582cb18b6 0x14746f782af008d))))))) (q (q (q (q (q (q (w 0x16cc2be874108be 0x155415985b11936 0x2a6c5e240478fde 0x384c0eb8986822f) (w 0x15241598809079e 0xdfc04680d50fde 0x292046c05506ee 0x26fc046880d0aca)) (q (w 0x662046c81300aa 0x1d8c046881d0c4e 0x10744b0408d803a 0x14ec10c830b07da) (w 0x1e1402385910696 0x155404787090376 0xacc00e876307ea 0x11e3f785590a22))) (q (q (w 0x125c02380a51019 0x743b1833706e6 0x20741c087a314ca 0x1fbc046855918b6) (w 0x203a00ec05501aa 0x32fa00ec01d02b2 0x19fa023c48d0d06 0x24440f44055803a)) (q (w 0x1543b18565077a 0x1541008762811b 0x7044818168814b 0x1d8c00e881100ba) (w 0x198440940d580aa 0x240c0b0811301fa 0x29406a89690382 0x204402e808d101a)))) (q (q (q (w 0x1d8c0ac880f003a 0x25d45ac408d80aa 0x203c00e88111026 0x1d8c471808d02b2) (w 0xfd402a89690b96 0x8b44e58ad0814b 0x1c4438486810c9e 0x14445e48591032e)) (q (w 0x20442aa80a50ab2 0x238c159808d003a 0x29602a87630b96 0x165413e843705a9) (w 0x3561db8bb5131a 0xef402a85b70ec5 0x2963c280a5101a 0x31140b140fd84da))) (q (q (w 0x151c20086bb115a 0x74408808d08ca 0x29453289751026 0x3f41fa8159101e) (w 0x70402a87631206 0x1c2200ec01d1022 0x2f242c88745011e 0x1562aa82b308ca)) (q (w 0x23613389b31341 0x7440c815907c9 0x23e04f80c8803b 0x141a052c2831519) (w 0x109c0d540fd89ce 0x64e22b83ee82b3 0x2c9a0ccc5c90039 0xd020d5c4d909c6))))) (q (q (q (q (w 0x149c00841d786fa 0x18e41564201887a 0x9b62728c0e845b 0xfa46248491095d) (w 0x14440e8847f067a 0x9618d8024855b 0x95a157c01910a9 0x11fc2478c1d01ea)) (q (w 0xb5609c8b4a8597 0x95a19bcc950039 0x3e412b43418256 0x1bbc00e40f98216) (w 0xdfe2e3801c86ef 0xe8e0a4814104ad 0x219a1d3c1790ef1 0x6443243cd8032))) (q (q (w 0xfbe4fb801c87cb 0x15642888d5713ed 0x10065328327003a 0x15642888d89076d) (w 0x29941938198887b 0x15e410244af905e 0x335412b84b11626 0x1154257801b104a)) (q (w 0x14441178a270a76 0x2994193832b0ab2 0x35c2e144af871a 0x335423f891f04ae) (w 0x10f42f7801b104a 0x14441c684af0a3a 0xc9c1958c650ab2 0x10f206bc40114ca)))) (q (q (q (w 0x130428e440183ea 0x5b60b681010996 0x12be53286871c85 0x2dc27284910735) (w 0x120467683e70d22 0x1d44589848f0dda 0x1e943c3810d0d4a 0x209c31381b10376)) (q (w 0x31942ac851100aa 0x1fc453282d312d2 0xfbc257882301ae 0xfa42488b4a816f) (w 0x352429680948737 0x8f437684b119da 0x156406b847f0736 0xe44f943e98a22))) (q (q (w 0xfa62ac851107d2 0x1e1c5a88101041d 0xb4c71e81c1016a 0x144429a89690eca) (w 0x299406b81b70f4a 0x3194314882707d2 0x2d62ac80b711ce 0x26641ec83b319d9)) (q (w 0x15644738511077a 0x319405b8629104e 0x208c02a80b4841f 0x2dc3148827041e) (w 0x2d663280d70fe2 0x2de42a80550ff1 0x35e2ac8511195d 0x83e28889ff04ae)))))) (q (q (q (q (q (w 0x18b428885350c1a 0xf662ac84fd18ca 0x1c241da864f07f1 0x11942aa81970766) (w 0x2efc3b583cb007e 0xf64006800507c2 0x38840e387610566 0x318c5088c650c5a)) (q (w 0x144429a859109fa 0x12245f1403f8ab2 0x3744d343d98bc2 0x162c49e808d03ea) (w 0x541dd8bb5076e 0x14447108e1707b2 0x5616680010ab2 0x2da046c58f1819))) (q (q (w 0x318c71e40b798c6 0x27fc657825687b3 0x16a412a8c0d0bde 0x17442bf847f047a) (w 0x14442ac800118c6 0x6c05b876c87c3 0xf8205bc001007e 0x28441ec80b711ce)) (q (w 0x156428885350002 0x2f8a01fc0b5007e 0x15fc58882cd090e 0xa2205bc5590a22) (w 0xe40fa42898c52 0x45da83b704fa 0xf6612a808c8073 0xf8601c83c90745)))) (q (q (q (w 0xdae2c0836b0c59 0x35221e3c3c70015 0x3194532830306d6 0x2de429d83e10072) (w 0x14442ac853907c6 0x2b6c3068a468607 0x147460680b704aa 0x319400085590a22)) (q (w 0x330c16b8a6c816f 0x95452342d78ede 0x18a462d808d04ba 0xb9c05b843b05ae) (w 0xe41f0830318ca 0x42ac85111422 0x83a01cc0b5007e 0x9645238195177e))) (q (q (w 0x18a404680b784aa 0x319400085590a22 0xb5e00d862c832b 0x10ec0ca42e790ca) (w 0x65405b8c0c832b 0x319428882e70c52 0x2de00085591422 0x6c43c883ff0f5d)) (q (w 0x184c3b78d490376 0x284405b8e210c4e 0xf6205bcc650ab2 0x541738a470c52) (w 0xfb41dd83c1075e 0xc2c513845500ae 0x7440008511016e 0x299463285591422))))) (q (q (q (q (w 0x9f406b81f4802b 0x2de1db8001176a 0x65600d862910c9 0x23412c85e7041d) (w 0x14441f6841d084e 0x2dc1de85590002 0x14ec29c8b790432 0x31940ca80b7002a)) (q (w 0x42ac85111422 0x2360018878802b 0x2d401f80390029 0xe62e4808c802b) (w 0x5605a8c630029 0xfe722866904ad 0x2d66008b1304ad 0x2d2a05bc4770a1d))) (q (q (w 0x404360420f828a 0xc0e2be88f885cf 0x95a1b5c5c910d9 0x5a45d5812d00fe) (w 0x6421d7c1010bfe 0x29fc37243bb93a2 0xa6c0258bf48783 0x541798a2706de)) (q (w 0x15443d436f8a22 0xf660cc889680ab 0x390a1f0c2c90a61 0x15443143e98086) (w 0xb4c137805587d2 0xbcc0a7819c87df 0x1ba244c0150446 0xfbc244877b0202)))) (q (q (q (w 0x286433a406f90f6 0x21ec03788050ac2 0x127416b85d080df 0x2864037891f10de) (w 0xb41e042d78ac2 0xb5e16b88048783 0x58461380730761 0x1cf415e8a1c87df)) (q (w 0x5742be85a308b6 0x278c6a483c10d9a 0xf642ac830d0a3a 0x123c2de84830902) (w 0xed4021801505e6 0xfa4431806f123e 0x2c320aec2d70446 0x1543bd430d8652))) (q (q (w 0x1bc16b815d061a 0x306c28340558086 0xf2c3ab864d0a1e 0x1dec0368c710386) (w 0x21bc2de84811966 0xbcc48f848f061a 0x218c2aa8043002a 0x1be24e880507d2)) (q (w 0x1bc086818504dd 0x1be02a83b505a6 0x3194575816d0659 0x88c288855914ca) (w 0x15427e801505e6 0x2bac4d8415d80de 0x1540ae88050ac2 0xeda02ac06f003a)))))))) (q (q (q (q (q (q (w 0x2a02ac0550086 0xd040b1406f8732 0x369c07c891e82bb 0x11fc0db875b041e) (w 0xbea0b6c01b0eda 0x172427c418589e6 0xc9c00e832b02da 0x18a401c426f8446)) (q (w 0x74137876f0ba2 0x30842b0832b064e 0xb5e467894c84df 0xb3e2ef82cf17c5) (w 0x25bc08981f71691 0x4e412b42fb9672 0x7dc4c1843c861b 0x1644101853b04aa))) (q (q (w 0x1aac467867b0c0a 0x156428882f30d4e 0x312453a4203802a 0x352406c83e71156) (w 0x125419e8c870b82 0x2c4c0c6848f0322 0xd1c1ac8759021a 0x1dac2aa8203074a)) (q (w 0xcb402a84af06fa 0x14442ac8a6518b6 0xbcc1598e4f0ef2 0x9bc3b08221002a) (w 0x32540cc42038ede 0x541be80548733 0x741948a648783 0xfa6632867d07b3)))) (q (q (q (w 0x80a1e0c2030782 0x18b463243e987d2 0x124222dc3e90bd2 0x2a41d883ef00ae) (w 0x10ec0c88ccd0066 0x12542dc85bd0bfa 0x1e440808b1318fe 0x15644d1801d06a2)) (q (w 0xce1a3801505e6 0xf1c66185871769 0x10641f18b0517e2 0x2a62ac801505f6) (w 0xbee0fb8d8d0c11 0xf1e2ac89a300cd 0x2a426182fb12dd 0x14442ac83c710ca))) (q (q (w 0x1a9c46788b300aa 0x1fec01982b3074a 0xfa422d808d002a 0xf04101822104de) (w 0x2a623483a48067 0xce0198e4f0071 0x7217dc30d17e1 0x80c019830d8a82)) (q (w 0x80e31383988067 0x2f9c07a82d50759 0xe6623f891f0892 0x14442af89a301a9) (w 0xb4206ace21077a 0x162c6f6425984b2 0xedc4c680bd1346 0x14442ac8e21176a))))) (q (q (q (q (w 0x2fc21e0c01505e6 0x35c17dc2fb025e 0x12ac1d643c78c22 0x32bc1cd823d1a92) (w 0xbcc23f8449123e 0x1564288826f002a 0xbcc169819c8737 0x30c20cec26f002a)) (q (w 0x7c428e858b0482 0x1542cf85a107aa 0x1d643ad88cf18e6 0x32e40e081b70e0a) (w 0x54110876b0aaa 0x9bc3b082b30eda 0x2f242c885590a22 0x12bc0ce801d0066))) (q (q (w 0xf620cec19d003a 0x31a0cec19d0b92 0x1b345bc425984b2 0x721d6c01505e6) (w 0x23d40ae43d99346 0x41c00e415d974e 0x23d45d581d4820f 0x664194890701fe)) (q (w 0x6743ad877d182e 0x61207fc0330382 0xbcc2ac82ad01ae 0x674110826f002a) (w 0x6740198da715d2 0x61431641d58332 0x4d41948c9514c6 0xcc27e819903aa)))) (q (q (q (w 0x3fc0ce85e90442 0x319207fc033036e 0x8840198bc9078e 0xf0c0068258830b) (w 0x35c1e083ad0802 0xbcc4d188e701aa 0x1564288826f002a 0x3560c280331792)) (q (w 0x25042d08d4b0659 0x15645e485db0c46 0x5417980d50ef2 0x3fc110803304de) (w 0x10842c3820481ab 0x1de42ac8511083a 0xb6c2fe40d781fe 0x6162ee848117c6))) (q (q (w 0x30c46d385a31659 0x14640b68a9d030a 0x144407f87790442 0x5b60198bc90ab2) (w 0x11540c2c4911689 0x9bc00a82f3033b 0x2f240eac5590a22 0x130c1e842598066)) (q (w 0x11942aa87291b4e 0x25f43b542ad8566 0x16a425f82a1055a 0xdf40b682591862) (w 0x6dc3ad85590a22 0x5413780550ec2 0x35c0198bc90b22 0x3874240830082db)))))) (q (q (q (w 0x12fc15082ad0ed6 0x88421385a904ba 0x1d6c2ac851106fa 0x9bc02a8761036e) (w 0xcc5e48591002a 0x5b45da8589076e 0x30c20b6c0ff0ef2 0x1d6c06b816d033a)) (q (w 0x14442ac8bc9036e 0x354137803305e6 0x243465c40d7802a 0xcc159837d0aaa) (w 0x164400a80d500aa 0x14442ac818480ab 0xbcc0db80550f56 0x1154019801504de))) (q (q (w 0x5b60db87a080ab 0xcc137805503aa 0xe6a02ac0331792 0x268c04a41858442) (w 0x61405e80050022 0x35c137801505e6 0x1562ac851100aa 0x18b204ace3d19e1)) (q (w 0xdbc22a80951332 0x9bc2888bc918ca 0x157c07f803309fa 0x35402a855f1346) (w 0x38f44c6405581ae 0x9bc4d18421077a 0x1564288805501ae 0x12b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15503646901),(1,138555177050236),(5,119860593524869),(8,119860593524871),(10,16711999542),(11,702641815212294172),(12,16979533911),(13,1139537711398584407),(14,1474612),(15,76772988115460163507920936),(16,10920940892388331790341),(17,572013783833567273),(18,824258247879999636),(19,1144014372185038888),(23,7527118353371980054672),(25,136904700592152),(28,138555175993397),(30,101165338624009),(31,846764151657341062),(32,1139510223473844372),(33,17047003262),(35,9187523494334980063400),(41,963883583378350223),(42,136904701591576),(47,77380661294731186580938902),(51,9372085527155850346583),(52,9150485859658302169097),(55,119860593066117),(56,99135717629532080812924953),(61,138555109081141),(67,140202833797270),(69,15237474523479364001817),(70,138555176222816),(71,7674768869354344947854),(74,136904701452312),(75,11879645328),(82,130302598029444),(84,1441244249399476284),(87,99515802632216),(90,13490167942),(91,140752589529233),(92,101167217918085),(94,4706091024657542326584348369027206),(95,38387195238940656766623769),(99,77077839584555615481380999),(103,14631493838),(104,9297969755651077996684),(105,1148554809278128309),(106,140204444540952),(107,136904701050904),(108,8560307163234766790804),(111,14631452878),(112,116010960257179),(115,15101321431),(116,76473081297118850762317849),(118,1033125766064871882756),(119,421967749017621098016838501415330152333316),(121,1148557008301383839),(124,10537312390),(126,140202833739935),(129,89070240841860),(131,10268876852),(136,6641530511650326749316),(138,1396149973036507155),(139,72241804080033096134967464),(140,170427993546777),(142,1860056470931300377),(147,495455339551440937),(148,1333122117302272036),(165,7895918115861831000198),(168,7674561686727914750087),(169,117657945710616),(170,140754200109225),(172,1153061707776245979),(174,6789217058079112331409),(181,1013429776953229513),(182,92369580728360),(187,968376734893375635),(188,138550613057660),(189,86871887806489),(190,77077507502626042832740509),(191,13490364569),(193,138549739823144),(196,6936818032266821402764),(201,126457260597391),(202,636377653938295084474554318944),(203,13577299087540454031401),(204,1474685),(213,9408852910117939150934),(215,1153061709319749794),(229,548888),(230,16913375373),(231,1121500773102297223),(232,163),(233,549710363957796167558068674705),(235,4685968447862754172969),(239,6198813155830516449320),(240,1153061707037786271),(244,1044942877770449049),(250,810742502202318980),(252,123708950962321),(253,14631420108),(255,29964084217147472285745851478093096020008113422344),(256,1013428127752880263),(257,1148554809277882493),(258,1062977070576648398),(260,129757540163717),(263,1040449725516734599),(269,819750800968704134),(270,1035927981531660455),(271,1035923583082487942),(272,1335320),(274,1121496924677128340),(275,15101313105),(278,4103509997586127048937186982740211572628570116),(281,126455716831369),(282,631418941572030871145016451222),(283,9187518990734614405257),(284,123710025162962),(285,105016045478050),(286,8560329705974398599375),(287,92369446043673),(288,140202430685341),(289,55315034761450421757214855),(292,13577375654783446548521),(293,86321663098932),(294,3800421136337113104392),(295,76170813038785297184989271),(296,5192923327529852608222573328834710),(297,1441220604396478505),(299,9798992004),(301,828762948898177174),(302,9371990951566763475142),(304,10604380185),(305,1121523315909181606),(306,440756830163169145189180882972),(307,102266259734690),(309,89464532510089730620424200),(310,1153045213557809297),(311,136904701190168),(316,5111684741020732026052410554253445),(317,99143871166973854233985028),(320,92367097618472),(323,7342659925882862485639),(324,1139547610023682263),(325,932334193576419462),(326,136353803845685),(329,7785431311701242953865),(334,999886538988003475),(335,138548129792097),(339,124258304204964),(340,824258248484053145),(343,1139528366891671624),(351,1040449725248610451),(352,138549069291550),(353,140204713124028),(357,14429659270),(359,1139537713412137107),(360,837769598330101906),(362,1040449725516685447),(363,227057674862647),(366,84632186827337429963423764),(367,127008022913159),(371,101165942677657),(372,1013429777355907217),(378,114362699554969),(381,8523395679379461972100),(383,31133049917342388060495894),(385,1148557009912037485),(386,12101528030949210136644),(390,16711360564),(410,1396149423549374486),(411,140754199715892),(412,6789117975588439728263),(413,1139547061006106812),(414,8560307163233692827782),(415,1794196),(416,716156463525970052),(417,824258248953725061),(420,3837386676580274069545),(421,136905171460294),(422,999917325649092740),(423,127555698335877),(426,8191322731717166416004),(427,122609976516767),(431,8191210155471250104462),(436,936857034120347781),(437,138552827101237),(438,633902377621468687661844906140),(440,126455112474729),(443,100616656429108),(444,1819512527802261548),(447,1474681),(449,14698324121),(450,138549069316193),(451,1396185707164459033),(452,1035911485299957784),(454,15503532165),(455,1148522919883980959),(460,127008022741145),(462,122609976623263),(463,38387453524886736060530729),(464,1657384043480219711),(465,118209782145156),(467,138550612819992),(468,227059285286982),(469,38387490274247046858850308),(471,9187307311654644162705),(472,950348591616016516),(473,1794244),(475,136904701411492),(476,6789217068524472606781),(477,6678505070088999305356),(479,824242854582845526),(486,1139537163924217958),(488,8191340761509711290510),(489,272377942061635888737635606566),(490,77075699505508196780597405),(491,4685909891718998056985),(492,136904768167988),(494,572013781686124585),(496,103366241058963),(498,1139533865389334624),(501,1035945575865450695),(502,963883583378350214),(503,522459663867091640850098307217),(504,1035945575462789254),(505,140204712927451),(507,8486470657789723353222),(509,1761481),(510,38387195238940657974698025),(511,9408825870374541697174),(513,572014334193360937),(514,918838238302544004),(515,7564070381167729320071),(518,127008022798471),(522,14899929286),(523,619037123106298518987569537158),(525,15053020595190753755202),(527,139104932864148),(529,14429618309),(530,139104932864188),(532,227057674805303),(533,6936754980772325261457),(534,1143998427991883804),(535,207266465505335),(537,139104999809212),(540,67707446857794294348103816),(542,1135044010798579876),(545,572023680109699127),(546,1482899),(547,117659019452456),(548,1761476),(552,932341889620869256),(556,738676660283441285),(560,86321931657268),(565,8744644003431160627348),(578,1612358492499927113),(588,9408956501156377116862),(589,1860056472005304393),(591,140204712763580),(593,69825901027369),(594,101167217795100),(595,1035951624051941576),(601,59848063818106017361830023),(604,227057674805342),(606,14899929250),(610,65894242622850079749456006),(611,138548935098393),(614,227057674805310),(618,139103724478633),(622,140204444491945),(636,9298280511169976664088),(639,8301967165713808564359),(640,1153045214363517087),(642,140200551833772),(650,206716306792489),(651,71334962222445873614717096),(657,126457259958377),(659,1013428127752904839),(661,1661888742619406374),(662,13154820243),(663,7600977380114030616710),(665,138551150108828),(667,1139510222064353420),(670,4464440867097980248089),(671,1859780),(673,1121506268646277172),(677,1148541614467727495),(689,711652309847171095),(695,123709488226449),(696,127556503502996),(699,100615985537171),(705,8301958167859664371848),(706,1135034664614502596),(710,3800421130838347161622),(711,138554371571884),(717,8523413689382341042342),(718,138548666638360),(723,131407076245678),(724,139654017433774),(725,4685936913317500477462),(726,1687700),(731,13154623641),(748,140754200109240),(753,197370860912695),(760,83571004596248),(761,824258248953766023),(764,136350046290040),(765,7895895594564756512854),(767,1121496922798080148),(773,4685936899572397056022),(793,45943830283361617287807000),(794,140204444491935),(797,549700692145365843257385468049),(799,1823994134176776196),(800,1148554806526181472),(801,140204444491977),(804,128107198849172),(805,8597128597636841382036),(807,3449161),(808,140754199961753),(810,136902419611813),(811,14094344349),(813,6825997952935096811548),(816,3800421132487614603286),(818,628933990896997336276363714585),(819,3547417),(825,1121497474432966804),(826,139648178307169),(829,3449129),(832,3547433),(834,1351813),(839,1148541615004565708),(842,828762948898234525),(844,572013783363805215),(847,3547447),(849,122060220735650),(850,1679508),(852,572013781551865904),(855,3547457),(858,3252549),(862,3023177),(866,14942340130748496445506),(868,14610298737421724516418),(871,756685010740740136),(873,170978219360297),(875,89464347903039054343880729),(876,3449175),(878,3514711),(881,140754468806875),(883,1035946125218201747),(884,963850593599782998),(885,3514721),(888,3449191),(889,3481959),(893,37480722203628425615786028),(896,684627416702812184),(901,3481969),(902,569509848836932697064733999257),(905,1008886589873487968),(908,828762947421675668),(913,657604719426961424),(916,38387453524886736060530736),(917,1139532766213562525),(930,1657385142991847465),(936,1286277),(942,815240603264663684),(947,9408979025199076122786),(948,9445872496305608491160),(954,1819524075560099884),(959,140754468380829),(980,711649014467035166),(989,1148557009174143198),(993,140752589496465),(996,1117012568181407864),(998,7268841412844082880644),(999,12618036865012607426579),(1001,9187307307807158878372),(1007,10330568524683177787400),(1008,1661884893657489481),(1009,1540287703248609302),(1011,945865335302799494),(1018,9150409303414520447096),(1039,65894242622850078675615876),(1040,3800421132488084480022),(1052,69824827285535),(1054,1148541615004549255),(1056,140754603188397),(1057,1396163716931960851),(1058,716156463324733575),(1059,900789751375331395),(1061,1116972980930379896),(1065,77075810226508334890238102),(1076,824258248752439446),(1082,1387137825308483604),(1087,7261558255355645797758816974585919),(1092,59847953106111429574983815),(1096,1035923583082487951),(1100,1540287703718486089),(1102,77078245372382394145038486),(1103,828761848849604741),(1104,855785096552554646),(1105,6936804533563372576901),(1106,756688860038086696),(1108,6789226077373397647508),(1109,108313439240333),(1110,3383639),(1111,140204713124024),(1113,3383607),(1115,210015244574782),(1118,8043492071200085131404),(1122,2056340),(1123,140754468937876),(1124,77078171661973341225738360),(1129,118210990350469),(1130,126457259827241),(1131,140204713124076),(1133,136904768397481),(1134,14094344345),(1135,126457260343401),(1137,833250051756556328),(1139,140204713124072),(1142,9408668240540568117398),(1143,1049422284114690072),(1144,1062973770363863209),(1146,828761847507329157),(1149,999917328266420359),(1151,572013781686124592),(1153,84122639171612),(1154,76169374120719644240347284),(1156,756688860037414952),(1161,1116976830227611700),(1164,896315842521899142),(1165,631407152995754114171500994708),(1166,86321931665544),(1167,1761428),(1172,1044947826982305928),(1173,105015844151461),(1175,833258850064728118),(1176,210015244632123),(1178,104465954168995),(1182,1148522920622260386),(1183,13154803860),(1184,1148557009912398008),(1188,3383655),(1189,1148557008704381135),(1190,210015244632119),(1191,1153061707440586911),(1196,12101532526851584565256),(1197,7674638264415529607304),(1199,14094508180),(1204,1121498015665127448),(1207,170432825581606),(1208,8560239617486827618436),(1209,85772108308504),(1211,3800421132487614603289),(1212,628941247698974383220349649038),(1214,127558517072036),(1215,10604445793),(1216,4685936918815998140441),(1219,572013783833829449),(1220,69521425950599287018160262),(1221,572008835561480217),(1223,1139514621721690274),(1224,123709488234655),(1225,828762948898160788),(1227,1540300897656692758),(1228,1139538264241840329),(1229,1139514621251829917),(1231,3481897),(1233,136904768397465),(1234,103370537031341646814044200),(1236,75262642718388286111776792),(1239,210015244574814),(1240,139654889193525),(1241,1148555905367113890),(1242,1035913686403563617),(1243,3514697),(1245,257515709381291302889053274120),(1246,3578997151558109806600),(1248,846777897297813668),(1252,1121496924677243028),(1254,12101532540045925859396),(1256,851279847053607069),(1259,7379454324941129851014),(1260,828761849185280148),(1261,67404108413587084887031944),(1262,1121499673590669476),(1264,1121500773102297238),(1266,950363987262095510),(1268,1396163716931960863),(1269,1153061709319880894),(1271,136904768413877),(1273,127558516768901),(1274,9408965508355497320607),(1277,7674638263315883761806),(1278,1212549),(1280,6567757048903082606739),(1283,1148548761762881695),(1285,554659404659050865896937603208),(1286,7674534665130284777605),(1288,136904768413849),(1291,1212563),(1293,986391683158745236),(1296,7010478906672111837326),(1299,136904701427878),(1303,963857191877664901),(1304,846771848238760081),(1305,631419243840446821342454792354),(1308,14430027926),(1310,900799093062967305),(1311,9445881521098324426911),(1312,905312596214915225),(1313,16711753912),(1320,140204713017569),(1323,828761849185206425),(1325,9408979024645091754056),(1326,38387453524891684802445374),(1327,14429888665),(1330,16711999672),(1331,846777897163571353),(1333,71937838568131166416920721),(1335,8523224525002509770911),(1338,123709957988497),(1340,76470978332271153245298836),(1341,101166278189191),(1342,175926021685289),(1343,1044962122310688903),(1344,855771350442295391),(1345,115461875736729),(1346,1794249),(1349,118210654806169),(1351,1139547610023387289),(1352,8523224525002509566087),(1356,828761849185075333),(1359,828762948898250902),(1360,9482775003198496850098),(1363,77075810226509984157679766),(1365,69824827088918),(1366,792725353370058887),(1367,9408965504507206557855),(1368,103915728519336),(1369,1135007172124975158),(1372,1148518522441425049),(1381,455617249381100916695742120071),(1382,9445881505703953555615),(1383,846777897163571333),(1385,84628017435285879810891796),(1386,1657456061760471088),(1387,138553498476640),(1390,8781695141208057700527),(1393,139100570427549),(1394,1139531116677685405),(1397,139104932921569),(1400,14429888669),(1401,572014334193360934),(1403,122060220809351),(1404,7674777890300112208007),(1405,9408663734191356371094),(1406,16040902799),(1412,74960337607122626161082516),(1416,108312969494662),(1417,1286291),(1418,77078319285482020820205758),(1421,118210654806173),(1424,1396146123605008409),(1427,981902380337037398),(1428,176480139853886),(1432,122060220588185),(1438,17181712591),(1440,1008921229187940551),(1441,6789217068525882196125),(1443,1130504673687797908),(1446,99515802632220),(1447,571990141716267030),(1450,9445881521098660233422),(1454,923341288241266833),(1455,7674638264415529607308),(1456,9445881521099196719263),(1459,6493970066010503446663),(1461,170431214968879),(1463,936845489248256133),(1464,9150566960191495512184),(1471,12987079838376689066057),(1472,101165338525829),(1474,139104932864184),(1475,140204444491960),(1476,6198822165229935296552),(1478,4685936917166730846270),(1479,828761847507263621),(1480,38387195193896963441565704),(1483,6789226075723727536263),(1485,7464233776522854857858349510787138),(1487,7342560826347343609896),(1490,122060220211335),(1491,828749752879423623),(1492,1400689310013571134),(1493,101165338624135),(1494,77380661434355418943291554),(1497,6789108968389319204997),(1499,6457112614357020278920),(1501,1646740),(1502,815243901531111464),(1504,1013429776952729733),(1505,1013429776953188487),(1506,69520245219352135872135336),(1507,402924898390401051614844615763555439157284),(1508,136905171460193),(1509,1720521),(1510,38387195193896963441631249),(1511,12101532526851450413073),(1512,227054990180374),(1513,1035925232349929606),(1514,1135037410843009172),(1516,828761849185149061),(1517,118210789040263),(1518,8227964015537009361036),(1519,16845930644),(1520,1540278906014588953),(1521,137454457340082),(1522,13490135187),(1523,1720453),(1524,17181909161),(1527,14899929223),(1529,13614192579538177417289),(1534,9445881505701805940886),(1535,77078245444448234050519202),(1536,13490167941),(1537,923324245609709713),(1538,14430052500),(1540,716156463525953590),(1546,8301967182757513912470),(1550,1761413),(1551,1612420065218322502),(1553,140202162249881),(1554,689133216293068933),(1557,25233924169),(1560,981897982155882520),(1563,14430085321),(1564,9445881514501254660255),(1565,8560329699926145007752),(1566,1697904892972556313),(1567,1441221703773904944),(1568,17181909193),(1569,981889732597473426),(1571,15235317908),(1572,76775349875234927529214087),(1573,1253509),(1581,140204444549345),(1584,8191322758109539254407),(1586,17181909223),(1588,8523395679382683246727),(1591,54709649410832983379918876),(1593,1720444883154165815),(1595,16711614633),(1596,16711491737),(1599,14094147737),(1600,14429692057),(1605,9150292209824074612856),(1606,1148541614736162970),(1608,140754468610253),(1611,1396185709312139289),(1613,1657385142991790097),(1614,138554371571901),(1615,572010484828921878),(1616,572010484828921881),(1623,15571107973),(1625,950360688592978068),(1633,1008926177124515936),(1636,140754468831411),(1638,130303739011220),(1639,824258249356419222),(1641,846777347407683748),(1643,100617461899397),(1646,115461875736709),(1647,855784546662424726),(1648,101165607100566),(1649,123709488029855),(1651,1657384043480219689),(1657,8486331031906617188505),(1659,101165338615944),(1661,1396172513494884393),(1663,1148555357825917087),(1666,9371774752393350267028),(1668,13577299091389214728261),(1671,59243416400319521383055493),(1675,100617461989529),(1677,756690507694317608),(1678,85771570872345),(1679,140752589643935),(1682,1139523419156750481),(1684,626466273170921565242172555412),(1686,68010121075103512023670824),(1688,828755250437587089),(1690,6494042131301458346120),(1691,89464347903039054343864345),(1693,6420241645857945133211),(1694,76470978287233507569860753),(1695,103366375415977),(1696,860288145685758111),(1699,981897982155915292),(1700,14631420101),(1702,6678405983748827086872),(1710,8264965591174996852832),(1719,9150409306713055330424),(1721,76170886807767536089759877),(1722,55314223014629288371585052),(1724,9150301217023463555192),(1726,9150598490336890331256),(1727,9150598493085333971064),(1729,9408956492908697215096),(1733,55617266207344130883035289),(1737,9408956494009484279928),(1740,136349911810073),(1744,572013784035156041),(1747,10470228065),(1750,13577375661930608123952),(1752,1130507972356915350),(1754,4685936913317500166152),(1755,9445872513895646904477),(1756,101167352012950),(1762,1121524412534292534),(1763,1153061709319626942),(1767,851279296895164548),(1768,6862963503626974257287),(1772,109962438058089),(1778,9371990951566763212966),(1781,123155772080153),(1782,810742502202318983),(1784,139104060399804),(1789,1121496923200757908),(1790,1153060604506030237),(1791,140754468946125),(1792,77077249176143169047486504),(1800,8485984216246966100016),(1801,4685941416917530648624),(1804,74959046177398833338679416),(1807,42540468493656437207782447438632296568),(1809,77380403053821106177958008),(1811,224857241894961),(1815,65894058146376852752597022),(1820,8191286718314182787217),(1824,8301967182756440096913),(1825,15503794340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543612 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120412f82d117c5 0x5417985dd0b52 0x31944d1862d084e 0x2f2406b80d509fa) (w 0x25405e800d0066 0x15421385110ab2 0xce00a82f304de 0x35c01982210731)) (q (w 0x15610b8a328067 0x69a04ac623035d 0x10aa05ec0b1072e 0x5bc05e83d513a2) (w 0x2f0c26240bd81ee 0x207a06ac47308da 0x346c40140d78016 0x61619f801081ff))) (q (q (w 0x111412b810f13f9 0xd841ad8054821f 0x18b202ac00f13a2 0x2a845f1851d0bde) (w 0x174424782d905ca 0x11aa0cec5110bae 0xeda0eac5c10916 0x17f212cc49505ca)) (q (w 0x99c316835d03aa 0x122c1e180d9018e 0x6742dc85c104b2 0x14441a58a27042e) (w 0x3c2ac85d70ba2 0x352412c40c7821e 0x31c1f3848114ca 0x67429d40d9821e)))) (q (q (q (w 0x16406c85110ab2 0x10f2063c10f018e 0x120412a848f05ca 0xf9c02c8d4904c6) (w 0x7442228511067a 0x15645758a6504b2 0x3124227850680b3 0x316c02c825d0696)) (q (w 0x11142888559067a 0x2a202cc0c703a2 0x25341be87330d5e 0x31e1598b4e8153) (w 0x7206cc3590f1d 0x9d4055405980b2 0x141a055c0cb018a 0x26423e410f88ee))) (q (q (w 0x676002852f0316 0x35a10bc10d0039 0x161c0d540d78022 0x18a43ea88d7035e) (w 0x8bc6f6821a8357 0xbcc22a85a3144e 0x86e02c82d3002a 0x8be24085dd17c5)) (q (w 0x8bc1028587164d 0x120c167420585a2 0x112415f8712845f 0x8f4196840d071a) (w 0x11fc288855914ca 0xbcc6328629032a 0xb4c019814f002a 0x30ec593419580b2))))) (q (q (q (q (w 0x266411b821b0766 0xb4c0748e43077a 0x1444019814f00b2 0x86e26a8a650ab2) (w 0xfb412f800d0409 0x816288825d0b52 0x99c108822f0dd1 0xbcc10285a31bca)) (q (w 0x16416980e9002a 0x14440e88033029e 0x86c1c684d50ab2 0x95c15f844881d3) (w 0x3a423f823d081a 0x29945e4832d071a 0x319431185110ab2 0x53c00a82f3032a))) (q (q (w 0x5602c82d30066 0x1a3a02cc5c900b1 0x2de05b8509167a 0x16404681c70065) (w 0x236c00e4015802a 0x72019c5670b92 0xcc0014059864e 0x6564f7819881d3)) (q (w 0x325c3d584e110a9 0x1824399869f070e 0xcac411876b06fa 0x218c2c98b850642) (w 0x130c26e801510b2 0x2ea464b419981d2 0x5540cc420586fa 0x1422074c0e90c52)))) (q (q (q (w 0x66604681558c52 0x4fe243813f0951 0x66210dc1bb1a39 0xce07484fd0066) (w 0x2422074c1fd0251 0x6c43d041298b92 0x2c455881908333 0xdc0168369019a)) (q (w 0x139c00f402d8132 0x105c247401f8986 0x13640ac40378bba 0x36844024159802a) (w 0x8de27a8e00845f 0x227211ecacf0039 0x13d471c425989ea 0x18c075815684bb))) (q (q (w 0x3ae52f837e80c7 0x97e0658b6f0125 0x2e7a0efc10b03bd 0x16f42048413195e) (w 0x98e1de848d0906 0xf0c283833f1a59 0x1e0c3b085b70202 0x6d40d681b10e7e)) (q (w 0x7a61de81e884df 0x247a13ac2d70e29 0x2bc400e42a18252 0x4a40d88760855b) (w 0x3fc1a982168253 0xa8440142bf8bd2 0xa840e387608543 0x24240868da68543)))))) (q (q (q (q (q (w 0x8943f842cf803a 0x19ca112c113023e 0x71c3b082d191c6 0x1724167801d0b96) (w 0x278400e42cf9006 0xb26164801c85af 0xb4600e85cb05a1 0x123c24a86551965)) (q (w 0xb6e1918b9685b3 0x5a40b18b8f1711 0xeea180c01d11c6 0xa0c2fe410d821a) (w 0x6442dc83ef1156 0x40414e8c7f0b6e 0xc9e1b0801c8507 0x720f7c1ef0039))) (q (q (w 0xca400e41e383c6 0xbb6176801c8653 0x721a5c89f0039 0xbac00e435b9142) (w 0xc7618e801c85d7 0x72177c2ef0039 0x228c00e42f185e2 0x426084801c86bb)) (q (w 0x7207bc0f70039 0xb8c00e40fb81f6 0xb96172801c85c7 0x72192c3250039) (w 0xc6c00e43198632 0xb16162801c8637 0x72163c2c70039 0x7c400e41eb83d6)))) (q (q (q (w 0x7ce0f9801c83e3 0xcb2199c2d30665 0xb4c197432d85a6 0x7d616981f4865f) (w 0x72170c2e10039 0xd8c00e436186ca 0xd9646e801c86c7 0x721b4c9c10039)) (q (w 0x22a400e436f93ba 0xe1e4e8801c86ff 0x721c6c9c90039 0x2a0c00e43999572) (w 0xeb6545801c8737 0x721dbc9d90039 0x263c00e43bb920a 0xf1e553801c8783))) (q (q (w 0x721f1ca9f0039 0x195c00e43e79532 0xd0e1a1801c87d3 0x721f6c75d0039) (w 0x2c2400e44019636 0x105e5de801c881b 0x7220ccb430039 0x73c00e4427969a)) (q (w 0x10ae3b3801c839f 0x720bfc17f0039 0x2f6400e443d8d2a 0x116e52f801c888b) (w 0x25c2234ca570039 0x234c00e446b85a6 0x121e4c9801c88e7 0x72244c7e70039))))) (q (q (q (q (w 0x1dfc00e448b91ea 0x127648c801c8923 0x72254ccdd0039 0x333c00e44ab99a6) (w 0x12c666b801c895f 0x7225fccdf0039 0x341400e44c190d2 0x132e6a6801c898b)) (q (w 0x721eac3d50039 0x246c00e44d59a7e 0x1376637801c89af 0x72276cd8b0039) (w 0x387c00e44fb95c6 0xdb6169836c8a1b 0x1da2033c2d300cd 0x82400e451985a6))) (q (q (w 0xee61dc801c8413 0x721a7c34f0039 0xb4c00d44a5894a 0x44616981108037) (w 0x342297ca670039 0x192c00e40d185a6 0x14d61698dce8a63 0x7229cc5f30039)) (q (w 0x14b400e42438486 0x6000801c8a5b 0x72069c0d30039 0xcf400e42a98552) (w 0x145e1698516867b 0x9e2020c0410039 0x2bc00e427985a6 0x2e605c801c815f)))) (q (q (q (w 0x721c1c3830039 0x96c00e45378a6e 0x5e60bc801c84b7 0x11a29dcb470039) (w 0x32cc00e404785a6 0x15365c7801c8a83 0x722accd170039 0xe9c00e455f93de)) (q (w 0x96012801c874f 0x721f0c3e10039 0x2f400e415d82ba 0x15602a801c817b) (w 0x7a20eac1d50039 0x89400e41e985a6 0xb4e16c801c844b 0x1ba200ec10d0039))) (q (q (w 0xcb2086c143027a 0x53c1798b8517d2 0x219414685c910da 0x21b4432828d0c52) (w 0x29ec374428d8b92 0x440058e2e85b3 0x5ae236816a8ac3 0x11b61c38a3107a9)) (q (w 0x127419e85bd12bd 0x14b42048413009a 0x14b60248a388813 0x16f408285350a41) (w 0x1ea290c48d092a 0x5bc12b45358b8e 0x59c07885fa8ae7 0x76c135457582c6))))))) (q (q (q (q (q (q (w 0xbbc2e083e884d7 0xb9429f897c8af3 0xef42b28bbb1486 0x1c640da87ac85cb) (w 0x80c437453f8646 0x8ac33b88b312de 0x21b429f882503fa 0x5443382b1083e)) (q (w 0x1d2c2a787f900ba 0x2142fd87f910aa 0x219c43280290106 0x5a2003c007002a) (w 0x107c43685c90652 0x1e27e8007020a 0x176446a8af310dd 0x194441281fd170e))) (q (q (w 0x21ba014c01510ce 0x7f42a48af30356 0x21600a88670ff2 0x2094014832906d6) (w 0x1312014c7f90ca2 0x3661a980d908c2 0xc4418a82cd05b1 0xc8c06c88ff06e6)) (q (w 0x164c0eb8825077e 0x21b443785490566 0x1fe401486290c4e 0x21ac003801510ce) (w 0x21aa003c86b18f2 0x310442a402998f2 0x1eb4099857481b3 0x7240db878f0e96)))) (q (q (q (w 0xc8c00388650382 0x36443541ab90d6 0x364295819681b3 0x219c0fe800710ca) (w 0x188c0d58825002a 0x1fe4159886b10de 0xc0c2da41978052 0x36453e8465068e)) (q (w 0x1a6c459870b0d4e 0x16444f5837319f6 0x5443382b3032e 0xa43fc800710ca) (w 0x21bc31181ab104a 0x20940fe8af310d6 0x21ac00a88670356 0x15241b580290ff2))) (q (q (w 0x1fe4435801510ce 0x7043c740078052 0x21ac003830c8053 0xfb206cc5c5000f) (w 0x65e0838bab1896 0x65a0d5c2c91401 0xa2c5dd41978faa 0x744149840b07b6)) (q (w 0x14d20ebc3bd17ca 0x35c0bf85170b0e 0xbd4209856503ae 0xa4c24085bd077a) (w 0x1ea0ebcbe503a2 0x163a0f4c1e90aca 0xa9c47881e7086e 0x7a40eb85bd077a))))) (q (q (q (q (w 0x80e225800a83d3 0x35a0f4c5c703d1 0x23c420784370896 0x12042de83bd0ad2) (w 0x75c5f281d10526 0x11ac4cc82028457 0x17f2101c5bd081e 0x16e406b84370a42)) (q (w 0x7243a9428b8902 0xa2c23785c710ee 0xef40f482030aca 0x7440eb80d50526) (w 0x5fc1158be50902 0x11bc57c417f9796 0x7a62e2875483af 0x35e241848101ad))) (q (q (w 0xc5a101c3e515ad 0x15c143422b8092 0xa2e49e861a850f 0x18aa149c8390f69) (w 0x7e407e81fb1a4a 0x1ed4542816b0f86 0x6c443b87970ea6 0x1ddc0e381bb0386)) (q (w 0x1dc0eb42a782fe 0x75e235848c80ef 0x11cc166c0fb04ad 0x11bc0fd42d9980a) (w 0xc0e3118c4085eb 0x123c4768333042d 0x3762186c5b90b76 0xdc0c1431187f6)))) (q (q (q (w 0x7ec20a8af7093a 0x1ef416e899108ee 0x138407283fb08fe 0xed411383f8806f) (w 0x44c25683cb091a 0x1fdc23f84e1006e 0x1c7c333819907f6 0xc442e6871d136e)) (q (w 0x11fc24780eb0ec2 0x2f3c2b7873e806f 0x26dc01b8449076a 0x1d8418885cd0e3a) (w 0x111c1fd87f701d6 0x60e0f782ee806f 0x9e20f7c1f105dd 0x1fe2113c09f00fe))) (q (q (w 0x9e62e38281055a 0x1fec13c81bd0f05 0x116c3b04037806e 0x171c14087f9006e) (w 0x12f423f839c806f 0x44437342798f7a 0x77c20b88a50d9e 0x11fc00a848f183a)) (q (w 0x4461fd80371002 0x37a0b6c27902d9 0x5b43fd82890a4e 0x44401b880108fe) (w 0x8e43de84bc81bf 0x37c15087fb08fe 0xdc0ca880081bf 0x43c0fc80d68223)))))) (q (q (q (q (q (w 0x1fc419680a907d2 0x164c2eb823f0222 0xdc40080150ffa 0x41c18040a98ec2) (w 0x2a605480370b92 0x1fda06bc10705a1 0x1cb43788565090a 0x37c3fc87f1129a)) (q (w 0x200400a87fd0b26 0x85c11f410f806e 0xdc400831d05a6 0x17243de82a90ec2) (w 0x2082054c0a9021e 0x1fdc11287f1004e 0x141c06a8761063a 0x2c4c1f480d705a6))) (q (q (w 0xafc07f8353067e 0x1ff43de86010152 0x200406f87f9002a 0x1422054c5e9006e) (w 0x200405488050c4e 0x55400140a9806e 0x2a601b88010152 0x2a6054826f0f41)) (q (w 0x35605481c10ff5 0x1a643fb8a410f41 0x231c31188051b42 0x543fe87bd0202) (w 0xb3c06a87830fe2 0x37c3fc80a90ff6 0x1d8207fc0371002 0x1ff43f880ff1302)))) (q (q (q (w 0x201406f87f9002a 0x2a43fd82cf012a 0x3fe3de80371002 0x15941de81d70abd) (w 0x3fc6d087f71802 0x3543c18095100a 0x1ef405487fb059e 0xdc40080150ffa)) (q (w 0x157a054c0df0ff2 0x20042b283bd008e 0x8143f84047806e 0x239c3b08805008e) (w 0x543fe856502fe 0x2a426180df0ff2 0x8da023c0371002 0x176c31181991bfe))) (q (q (w 0x543fe8987100a 0x2a426180371002 0x37c3fc80470fee 0x1fec311822e81ab) (w 0x3543b08a8f0ca2 0xdc40080150ffa 0x11c3fb80df0ff2 0x20140138b8c81ab)) (q (w 0x11c3fb80a90986 0x543fe80df0ff2 0x9e06a80371002 0x1094273810106d9) (w 0x3fe3118015083e 0x1e8446b8587046d 0xcdc07f87fb036e 0xdc40080270c46))))) (q (q (q (q (w 0x1fea013c0d50152 0x1d840cc801f038e 0x1ff402387f7004e 0x1fe401b8801002a) (w 0x269200fc0a901be 0x26bc39686d91882 0x37c3fc80150ffa 0xdc40080a90986)) (q (w 0x4a424a4027900a 0x138c26c87a11a92 0x200c054802709ce 0x200400f82cf0ff6) (w 0x15941314027806e 0xb3c3fd80270a06 0x2a401b8801003e 0x11c4c387f6808f))) (q (q (w 0x1fec0138627100a 0x2a4261801f059e 0x543fe80df0ff2 0xdba00fc0371002) (w 0xf04133802783e2 0x129a01bc31d07c6 0x7cc1774047802a 0x35608f85aa8153)) (q (w 0x29442c38d93035d 0x1f3401240df8c4a 0x15640838685092a 0x1d4c4978d3081ff) (w 0x43e15982b7003e 0x35f420280a51be1 0x29606580c308ee 0x19c11883eb0965)))) (q (q (q (w 0x2b406f832f014a 0x1d4c27f8073174e 0xfd40e081bf10ee 0xbcc07a884b0fca) (w 0x244c0d687b51af2 0x125c08281010f2e 0xc1c54089868223 0x19c1f5805b1102)) (q (w 0x1cc0568ba7112a 0x1ed43a980f309fe 0x7040d681bf10ee 0x212c088882d0fea) (w 0x41408080f50f2e 0x16e24b83f51226 0x117c2d986bd0609 0x164c2a384c30a0e))) (q (q (w 0x43c0338881130e 0x13f43f282f301fe 0x225402d8495076a 0x1e4197836080e7) (w 0x35fc27f81610506 0x2eac41c87b51af2 0x312c3528d490762 0x1f9444a8073105a)) (q (w 0x123c2408483092a 0x1ce3f280df00b6 0x2c4c4228c4b1095 0x3fe14e884a81bf) (w 0x1e5c3da80df0ea5 0x21dc0e081b70392 0x4d4435805b00e6 0x16c520885e80b7)))))))) (q (q (q (q (q (q (q (w 0x135c187405b8fca 0x41c44073858a 0xdcc2c98a5c81bf 0xf2c14387710986) (w 0x2bc5ed82df15ee 0x123c06f847f058a 0x17c43b6877b08fe 0x43e2e2877681bf)) (q (w 0x7a088ca430ed5 0x261c440412989aa 0x219a09ac86b112a 0x1db20aac0150946) (w 0x5862e58007038e 0x18ec1e88bc10219 0x2c412a87d50a16 0x8ac049410d8722))) (q (q (w 0x314064802d0466 0x27c23b8cc90882 0x43426d81fb0b0e 0x31046fe80b10722) (w 0x1e3c13680150faa 0x1d2c0d887ad0376 0x172c003876d0386 0xb60b088650c52)) (q (w 0xb601680851049 0x1db401681c710c9 0x7ea016c5cb000e 0x176c6e381e11bfe) (w 0xc845c240858c46 0x4360f587d28127 0xb5c12b813d0295 0x16463b416d839e)))) (q (q (q (w 0x24c4124195805a 0x6540b08865051a 0x172c003876d005a 0x11b43188acc805b) (w 0x1360268a388127 0x212a0b0c1eb003d 0xd120cac12f0272 0x16ec1754199858e)) (q (w 0x75e63b801e835f 0x2eac0b4802b04ad 0x1d3415a8b9083bf 0x78643d887110ae) (w 0x7a0f5c5c50f2d 0x7f44dd407980f2 0x5409786e683e3 0x8966d08828825f))) (q (q (w 0x12aa115c17f1045 0x13ac661422f83c6 0x30dc16c88fb09e2 0x2202118c3e50b8e) (w 0xe1a119c5470aa2 0xb1449a830f040e 0x1fc06142378632 0x4b414c87a90132)) (q (w 0x8dc386830f026e 0xc9c1c38505078e 0x14bc18d8399058a 0xe6439c831b058a) (w 0x88430082f309ba 0x2640158bb68473 0xe341db870107aa 0xb5c18784cb027a))))) (q (q (q (q (w 0xe54162831d039e 0x4f422287008057 0x8fe16288ed0286 0x6a412a80ad043d) (w 0x74e1ca84f303a6 0x7414d86310c35 0x1db400c8263861a 0x974618809f03a6)) (q (w 0x884162831707fe 0x1ba137c777072a 0x9e61208a6b0b4a 0x9045ee809300dd) (w 0x132c38080990032 0x51c0a1813d0eda 0x1ddc11f831904de 0x25fc39a8da70056))) (q (q (w 0x7040db81c90472 0x2f12015c22109fa 0x1be162823d0a66 0x3cc1d380d3021d) (w 0x23a049c02b0ede 0x26a4087408f88ee 0xc74189423985e6 0xe4c2e2821f0eee)) (q (w 0x2b2a11cc2c50472 0x1ddc1b7831d04e2 0x24f42e28327013a 0x12ec310423f858a) (w 0x169c008883d031e 0x274062847108ee 0x42137c0510096 0xaf42c180cb08e2)))) (q (q (q (w 0x26cc133819902ea 0x144109838704de 0x8e411f83170096 0x5d63ac8221058a) (w 0x160c06584710309 0xa5425d8bfe830b 0x62c45e883d04aa 0x340608477003a)) (q (w 0x178400840c1842e 0xaf414a845d17fe 0x31404e809f107a 0x4610b81850182) (w 0x30602780570092 0x1cd40ba87590442 0x6b43008633036a 0xac3b780930eb6))) (q (q (w 0x8e61938a30830b 0x28ba11fcb130e01 0x5d40c2823f055a 0xac30086330ede) (w 0x6d439a81ad0eb2 0x662015c0930eb6 0x6bc133870101b6 0x8dc103823906ba)) (q (w 0x132c26b807306b6 0x90a0bac3190eb2 0xc3c49e82bb03c6 0xc640ba820d00ea) (w 0x6b40da87350056 0x88416280930eb6 0xb140f184688057 0xddc12b40938636)))))) (q (q (q (q (q (w 0x88404983c7025a 0x24e01585390636 0x5d62578cf30981 0x122c3d441858636) (w 0x1ce40c28137025a 0xc6c1cc81bf035a 0x16da0c2c0930056 0x4b409b80170f9a)) (q (w 0x240c0b481998a9a 0xac0c282210636 0xac18d809302ea 0x12fc05888908057) (w 0x99427383950352 0xb14179821b0efa 0xac0dd81b10c02 0x5d63dd82c08127))) (q (q (w 0x1364271808f0ac1 0xa6c16b87b502ea 0x87c5e983930532 0x72047c2c5046a) (w 0x1e7c49e809d0726 0xc5c13081b102eb 0x24c11a8261011e 0x23e01581b1058a)) (q (w 0x5d6162823502e9 0xa1c02580510021 0x1e7c0478175062e 0x6c4162823504c2) (w 0x1ea2008c0930056 0x135c106834b01ee 0x23b46dc8313078e 0x24c0088319097e)))) (q (q (q (w 0x4601581b1058a 0x330c1f2809f04c5 0x97425f81d310ee 0xe5457d83ff05ae) (w 0x1e443ec874d0f5e 0x70c0a782c50022 0xac0dd81b1038e 0xb1418584448023)) (q (w 0x18c430f40519aba 0xc740848279052a 0x23e1ca82c5061e 0x24e1ea83870305) (w 0x21dc1f28bdd011e 0xb14028830f063a 0x26408483950fb2 0x1d343d781471aba))) (q (q (w 0x8bc1ea40518f22 0x8dc49a830f040e 0x23e1ca82c50632 0x2c28584350951) (w 0x5d42d2809282eb 0x139c51f8c390b72 0x2a2049c1090012 0x7e404b40a98212)) (q (w 0x2a41c380bb0546 0x64204bc0090c1a 0x33fc1ea83870146 0x24c0848009012e) (w 0xcf2049c4e702fa 0x42400483c5188e 0x5ac28340098ada 0xc2c049800b0012))))) (q (q (q (q (w 0x5f404782c5063a 0x139c0a1813d04ae 0x6c40dd801100a2 0xe5401581c3038e) (w 0x14ec58884a88013 0x2408b89f50b72 0x4f404782570212 0xb1427383950286)) (q (w 0x6c40dd801100a2 0x2601581c3038e 0x32342b084e314e9 0x52c06d80dd1806) (w 0x1e7c0608a2f0f52 0x106410380728017 0xb140058319042e 0x2413082ad0f3e))) (q (q (w 0x6c40dd801100a2 0xac0a781c3038e 0x1e6406981ea8013 0x144004877d01e6) (w 0x71c0d881bb0022 0xe9a004c02b0386 0x4004400b8b8a 0x6ec0d6875a8013)) (q (w 0x440bd87588023 0x1ebc0d8876e8023 0x6dc3be402b92fe 0x37ac3b740518382) (w 0x1fc39c40739b4e 0x23e3be87a9037e 0x6d400b807f0e6d 0x5a4096808f035a)))) (q (q (q (w 0xc6c08381631756 0x5c0838718802f 0x118401240178636 0x88418d8199002e) (w 0x5a400b8181029e 0x5e18d801708c2 0x1db2012c31b0989 0x5c0d885f1055a)) (q (w 0x171427d87b6811f 0x28f4114408f811e 0x1c7c01886810186 0xa3c24985cd0762) (w 0xdc44eb81f70532 0xc3c588801f1776 0xe440ec8143046e 0xbb41bf82eb14de))) (q (q (w 0x85c25284190aee 0x60400b82c502a6 0x1d32047c2ad011e 0x1dba049c735038e) (w 0x2ab204bc1c30392 0x274389836f1256 0xe2c08480f7070e 0x131418983e31a82)) (q (w 0xb143ec887705ae 0xb5c21e8d408147 0x28c0e382210eee 0x24c015808f0012) (w 0x1c02051c017012e 0xb14054c4cb07ce 0x11146ae40bb8302 0x50c09e80bb038e))))))) (q (q (q (q (q (q (w 0x5c162802b0146 0x11dc23c819c8147 0x2c40848b6f08e2 0x4f40a1828f04ae) (w 0x2ee1628391061e 0x744060c2c50831 0x6c43cf40bb8176 0x2ec06080d38ebe)) (q (w 0xbaa060c0170146 0x7a06dc2c5042e 0xa5c148810d07ba 0x1ec400487b906e6) (w 0x117c12640dd802a 0x290c3d5825f00da 0x44c3d481410f5a 0x3ce00f80150f62))) (q (q (w 0x28bc23c80471781 0xa3c14c80f316de 0x3740e7830f046e 0x6c406d8347070e) (w 0x2ec2fc80d3058a 0x11e00b808f0146 0x132c175834707b9 0x543b88181058a)) (q (w 0xe7a069c01f0702 0x117c23c88df0b26 0x36e00f87710ef6 0x134c06d82910195) (w 0x1240e780c10eda 0x540698149009e 0x1d6c3bd83810bf2 0x23c05180bb008e)))) (q (q (q (w 0x261a027c009002e 0x30600a877109a6 0x5241d184cb0685 0x13c01980c10eda) (w 0x17e4023875b0ef6 0x60400b80090176 0x2a2019c0a3011e 0x6d43ad8143027a)) (q (w 0x60400b82c50e6a 0x111439140478066 0x70c1308143027a 0xce1628033008e) (w 0xcc00482170989 0x1e5c0dd87768067 0x3244958368808f 0x68c2728d470142))) (q (q (w 0x35040a1800d1886 0x36056838b001e 0x1084055804b0625 0x50c00282c5001a) (w 0x133438a4005815a 0x3623c878d1856 0x14139827f0191 0x1e6c3c980ad001a)) (q (w 0xdcc03981bb0436 0x2a44004800f1a82 0xcc0088143058a 0x338c0a94005802e) (w 0x440398005001b 0xf72002c0170066 0x1dec3ac877106b2 0xf741a380268097))))) (q (q (q (q (w 0x12c0dd879b0f26 0x8345c2801f0006 0x350400280470626 0x3c039800906e6) (w 0x440a182c51522 0x50c1ad80170066 0x1600b80330022 0xd6a007c0190f1d)) (q (w 0x17143cc800f028e 0x6ec00b80330022 0x3c21383ba804f 0xb140dd802719c6) (w 0x5c01980730022 0x1cc008800d000a 0x1312013c0170066 0xeec037404b815e))) (q (q (w 0x5416280af170a 0x12c09e870106ee 0x1403980110012 0x5c0198027008e) (w 0xd1c1b983dc8097 0x1e4c162823d00de 0xf8c10f404f803e 0x13a037c2c50626)) (q (w 0x540378d75002a 0x6ec3cd8b8518ee 0x1401380470096 0x24019801100e6) (w 0x17140234005802e 0x9e00b8005063a 0x9c3cc8ce3001d 0xc7402380730376)))) (q (q (q (w 0x11c0068017000a 0x1418e801700e6 0x2406f8776801b 0x9e002831d002e) (w 0x3416282170081 0x7ec6d884328067 0x286c53c8c150426 0x35040a18361042e)) (q (w 0x63401885728083 0xd841258537081a 0xc6400b80330082 0x7440068005063a) (w 0x69c18481a28063 0x3504053801c8067 0xa3c18b40418722 0x745ee819b0192))) (q (q (w 0x7ec04f8c030082 0x744162850b0a02 0x18ac006826d042e 0x1418e80090062) (w 0x136c0568032803b 0x6740fd825702e6 0x1f0c136801d08ee 0x18ac00682170aee)) (q (w 0x240188005063a 0x740f48752803b 0x70c002831d0062 0x4438401d804e) (w 0x215c11888788003 0xcea018cc2b0b8a 0x342be8ad706c2 0x71c00e831d10ee)))))) (q (q (q (q (q (w 0x2006c005004e 0x1c6c385800d1b5a 0xc6400f82b30062 0x7443b800910f6) (w 0x9c0e38005063a 0x42e285f88003 0x2600b8005063a 0x1edc00c82ad0f59)) (q (w 0x17e401381b10012 0x1418e80010022 0x30741aa4001802e 0x2092002c47f15ee) (w 0x13bc0fd40098032 0x189c0ac400d89d2 0x9e04b8092803b 0xeba018c15b0a99))) (q (q (w 0x74417d40338646 0x12e00a8b148083 0xcf2027c3530771 0x4c05e406f83a2) (w 0x23e00a84988027 0x7a049c1dd01dd 0xaec00f40978656 0x28e0f2801e8143)) (q (w 0x7a053c1e3003d 0x15ac00f40a98ace 0x2ee2ae801e8157 0x7a05ec569003d) (w 0xae400f40c18642 0x226044801e8193 0x7a041c083003d 0x1d400f40818102)))) (q (q (q (w 0x1f603e801e80eb 0x7a069c31f003d 0x81c00f40db8632 0x37e105801e81bb) (w 0x7a077c211003d 0x7b400f40f383ce 0x426106801e81ef 0x7a086c325003d)) (q (w 0x91400f405980b2 0x7e123801e822f 0x87a096c2230439 0x88c0fa413d8446) (w 0x52e11183308283 0x2420a9c2230ad9 0x88c19640918446 0x5ce111832e82b3))) (q (q (w 0x5020bac1610a3d 0x50628d851f04fa 0x14ba0bdc0970bad 0x40a0bec2c50636) (w 0x175a081c14f0442 0x204066418380b2 0x23a0c2c09b0142 0x2562047c3970b42)) (q (w 0x1a642f875300d2 0x1b6433d87cf03fd 0x193c038806d079e 0x6360e1875280e3) (w 0x20b426181130c75 0x1f945f088990fc6 0x3245af4199879e 0x59c09b82568337))))) (q (q (q (q (w 0x4c41a0413799ee 0x676085834c8263 0x175a0d3c05903ad 0x74e04b81cf8156) (w 0x239c46b85130929 0x776080808d03af 0x242049c3750125 0x5745d581690a9a)) (q (w 0x27a2048c1010f5e 0x78e0fe837b0da6 0xd1c02785c10a61 0x95a0f2c1e3009f) (w 0x79e2e0848305b6 0x210c5b5809301d1 0x1a4c459899f05ee 0x33ea049c1fd0d1a))) (q (q (w 0x1ebc04283730da6 0x544388351035a 0x5740df874c81d3 0xd6408381e30f5e) (w 0x14cc09e830e83d3 0xb140be82db0776 0x247c43281e9104e 0xca443886230c82)) (q (w 0x41c3c88015066e 0x144407b89f2827b 0xf7c296417d8176 0x60e055818283d3) (w 0x284209bcb81026d 0x79c32441eb8152 0x12c42af81070ab2 0x7d606081ce83db)))) (q (q (q (w 0x1320a0c5bd0281 0x164c2f140498092 0x1724320887b090a 0x209c04b801510e2) (w 0x13606b885703d6 0x5bc0b88dd104ad 0x13206bc1a50352 0x794048404d83a6)) (q (w 0x41c09e83d90c82 0x5fc00a88710652 0x17243204091809a 0x7740748790827b) (w 0x13404885c910f2 0xc8c09e81ec8123 0x2aaa048c091104e 0xaa401287af0226))) (q (q (w 0x24443d87d9020e 0x58c0898660804b 0xca40128827020e 0x21c40bf8857009a) (w 0xdf41a44025802a 0x5443883cf0a9e 0x76c1558bc681d3 0x1724012413d84d2)) (q (w 0x16cc23186fa82e3 0x6962c9854f0492 0x164c4a4887f0999 0x1c1409e81a483b7) (w 0x1ebc09981db0cee 0x261c70984d3099e 0x209c19181710566 0x24443d802501d2))))))))) (q (q (q (q (q (q (q (q (w 0x5fc42b854f079e 0x20ec00a8871009a 0x58424340258fb2 0x21dc24b8202809b) (w 0x42c0394025804a 0xf2462340e9804a 0x3a407b80a913e6 0x42e054894081d3)) (q (w 0x27409ec07516cd 0x15dc31d82570142 0x70c6ae874d00e6 0x261c26184d30f5e) (w 0x215c074810b10f6 0x943b787d9039e 0x45a074c01510e2 0x3a2085c30f0476))) (q (q (w 0x50424640e98182 0x262208bc565077a 0x7ea0a0c4df0a96 0xa120b8cd1f09ca) (w 0x3ce079809d0142 0x1e603c808304ad 0x96a041c0a706d1 0x42606d81090292)) (q (w 0x20e06d83630105 0x17a0a4c02510c9 0x17e2798395028e 0x1d920a3ce270835) (w 0x65a0edc1c70002 0x9740fd4197821a 0x162407941dd87fe 0x8f406e83c081e7)))) (q (q (q (w 0x214c28283a3061e 0x20e16280db0106 0x1144142843708f5 0x1dba06ec09d019a) (w 0x4ac03c41e58292 0x28406641eb82d2 0x92c69e40cd813a 0x7e621d8c9c83ef)) (q (w 0x7ba0ffc58714a1 0x18642dd81ef864e 0x18401087de8407 0x18612980008043) (w 0x1a8a0eec13303b9 0x360e88c37001a 0x266c01f814518c1 0xfe2ed847f19fe))) (q (q (w 0x171c07581db104d 0x90401f8d48828b 0x1cc015803f8802 0x81e0e881c90e6a) (w 0x172c31885c7038e 0x71c3b5420b81d6 0x82c279802a841b 0xfc013420b81d6)) (q (w 0x4643d784f300e6 0x1c7c34f820b0ede 0x148c07581d10b9a 0x172c31881450b8e) (w 0x171c2488da6807f 0x27ea0a2c0eb007e 0x2cc227838f0142 0x7445aa861d0c32))))) (q (q (q (q (w 0x1d404082568417 0x3ac0a2859c80eb 0x176c56b4081838e 0x13cc03980270416) (w 0x209c3b781190f5e 0x173438f869f0102 0x3401f852301d6 0x7442e38082807f)) (q (w 0x20601f85cb0c62 0x34c09d804902cd 0x20402f802b07ee 0x2a006c00d007e) (w 0x105422a87bb0b8e 0xfe23f800d0282 0x171c15685c5098d 0x50420a84550f76))) (q (q (w 0x3601f847f001a 0x3457b85c705b1 0x2f9c020400d88fe 0x7dc039403f88fe) (w 0x1cd4015808f18d2 0x11fc01f876f0392 0x2c0e885c7001a 0x53c015400b8b8e)) (q (w 0x29c133403f8016 0x74407d817707c2 0x1040be82568083 0xfc0478c690782) (w 0x7442e3800d08fe 0x2c0e38ad6801b 0x122420a400b801a 0x2c0e8847f0a96)))) (q (q (q (w 0xed44e6400b8b8e 0x155c20a83ad0796 0x2c28a871d136e 0x71c2e383a7040e) (w 0x52c27d8072801b 0x308c6408050807f 0xb62006c00d041a 0x171c23f800d15ee)) (q (w 0x172c01f400d8b8a 0x2b5c2e3800b08b6 0x2e2e38001001a 0x247a006c5c90f31) (w 0x10542a585c7093a 0x2e0e8800b08fe 0x40a01fc10116b9 0x137c0154041820a))) (q (q (w 0x171c22d800b09e6 0x1260e882508017 0x26404e838f01ad 0x74c3b2405f83a2) (w 0x71c3bb40819046 0x29e0e087968107 0x8cc06bc2a710bd 0x40e05d851c81d7)) (q (w 0x73a082c0a90ba5 0x4043b8413b89f2 0x10b43bd41418f26 0x5de0e38778828b) (w 0x6dc1ab81c70eb5 0x74425e84491902 0xd5c0e0877c82fb 0x74422484bd036e)))))) (q (q (q (q (q (w 0xa3c096417d82fa 0x33c2298bda839f 0x17442ea86e302b2 0x18a41ab802a83a7) (w 0x112448f80f903a6 0x74e64081d1097a 0x2a41ab8aeb0055 0x32040e884bd0892)) (q (w 0x74e0be803903a6 0x372079c36701e5 0x5bc03a8257006a 0x95469e818f027a) (w 0x74404e80a106ce 0x11c423b81fa806b 0x1aa41c087a4831f 0x1eba0fbc2b307ba))) (q (q (w 0x11243c88357035a 0x1e1a103c1d1097a 0xa24067420b8946 0x81c01c8629167a) (w 0xba2067c17d03a6 0x1d4c2fc899115ca 0x5f443b87770386 0x3204067807b019e)) (q (w 0x81e067804703a7 0x326c15280a50ea5 0x164c3538705074a 0x3ac1be84290326) (w 0xb5441684ad1102 0x307442f8139174a 0x11fc1fd82cb1662 0x74c3cb80e706a2)))) (q (q (q (w 0x5f40678877040e 0x652052c0cf00f6 0x29444a80871896 0x5f40678877040e) (w 0x2960648d34810f 0x12f2067c0a915d5 0xba09cc0e703a2 0x99a017c1d11a76)) (q (w 0x7444cd417d83a2 0x6560e883868327 0x2eb20e9c1d10781 0x7446a0420783a2) (w 0x8460e883d4841b 0x37f2109c1d109d9 0x74453c421b83a2 0x87e0e8863a843b))) (q (q (w 0x34f2110c1d11b6d 0x744520422383a2 0x8be0e8842a8453 0xfba118c1d1071d) (w 0x7441f6423583a2 0x8e60e88408846f 0x11b211dc1d105cd 0x744145423d83a2)) (q (w 0x2560e88094847f 0x1201bc1d1006d 0x7440ce400583a2 0x42e0e8810a833b) (w 0x59c0b180f100f1 0xce45d9884a81e3 0x64c0c4817c82cf 0x28c06e4189814a))))) (q (q (q (q (w 0x2940c481930142 0x89c07f40dd8132 0x17c066845108f6 0x1c02066cc8b0142) (w 0x4fc5f7819d0846 0x13f4039897f09e6 0x64e0e0878c81ff 0x9a436e8199008d)) (q (w 0x22dc24287750dea 0x1ddc043886b110e 0xf2407b8d0e8333 0x1d40a18d6f01f2) (w 0x3cc10f40f78aee 0x6643a940f381ee 0x164c4988147179a 0x134436284d30f6a))) (q (q (w 0x22043bb885f130e 0x21c43588930036 0x3de4248887112a 0x193c03480f3008d) (w 0x130c1e780f70e5a 0x1ed407580d5105a 0x1ddc42f898709a6 0x21ac449801b1102)) (q (w 0x19da034c895010e 0x9a4135821f0752 0x1c240d28249008e 0xacc6da80710ea6) (w 0x130c1e7884900da 0x3ac06a882d09a2 0x217c4c384d30f6a 0x224c00d88810eee)))) (q (q (q (w 0x2254034808710d6 0x1c14684830480d3 0x118c37a8949136e 0x1d14038870881e7) (w 0x3cc29440718566 0x3ac1e7859300d2 0x224c00d888110be 0xa9c043886b112a)) (q (w 0x133c4c380d680d3 0x224c00d888100d2 0x1724043886b112a 0x1a628881028037) (w 0x232206bc16b01f9 0x1e5c10d81ff0482 0x21041188c390376 0x1ec0d887b50c4a))) (q (q (w 0x20c43b801b0eee 0x25e422b80528037 0x222414e825680a7 0x32c21c844b089a) (w 0x22406e80c901be 0x2b72041c2230162 0x6842df8cc90a26 0x120c0b780e30926)) (q (w 0x5cc39481670b22 0x2c404182b30aaa 0x7043cb81010446 0x22043da81130ea6) (w 0x11940db8c9f0392 0x132400d885f1b42 0x224c44a837d05e6 0x13f4317808710d6))))))) (q (q (q (q (q (q (w 0x13da041c5c9054e 0x34a40d084b70b36 0x14c10a80b1043e 0x724106821d0ea6) (w 0x22043178049199a 0x6dc3da81331b42 0x217c27e886b112a 0x2ca403040498202)) (q (w 0x1724024889280a7 0x20b400d81c10f2e 0x102024c0870106 0x1fc70c404181ea) (w 0x126153804880c3 0x114401d83c508f5 0x2840c2809b0146 0x40402f81888077))) (q (q (w 0x1fe044805b006a 0xec04c80a502f9 0x2241af81a91af2 0xf1412b403b8202) (w 0x1f24025829d17be 0xec05680b315fa 0x18c430f82410202 0x67c066403b80fe)) (q (w 0x274050813d0186 0x27c0c4404b8462 0x1fc01a81011b06 0xec3a940358112) (w 0x1e5c0db87b50392 0x6c27e80490382 0x1d4c01a80890096 0x1e5c0db87b50392)))) (q (q (q (w 0x6c27e80490382 0x34413989da8077 0x27c080803f0316 0x22401a803b1b06) (w 0x6dc3da81c90ea6 0x1e5c27e80490036 0x2c451040358382 0x16c1118167072e)) (q (w 0x6dc3da81c90ea6 0x40401a804902e6 0xd600d81c10f2e 0x31457d8435127d) (w 0x774505809f051e 0xe5412c80b100c2 0x1ed402d82230aee 0xd40e481b70ea6))) (q (q (w 0x12400d85db0202 0x1ec0e0879709fa 0x1040b44035854e 0x35f423e403b974e) (w 0x1262878b3d1922 0x6b43da8d1f00f6 0xd443b87970097 0x16bc2188b9a80ff)) (q (w 0x1c14283845f060a 0x130c26784d10d76 0x4d411985930936 0x18ac2f480671102) (w 0x21ac424885f00fe 0x225401a8877010e 0x1fc0bf801a80ff 0xd402588768107))))) (q (q (q (q (w 0x266312807a8097 0x20c3cb804b8096 0x1ea04dc03510ee 0x20c04d83f514b6) (w 0x2cf45b84083806a 0x247204dcd1f0a1e 0x2c4c3a880791af2 0x2254149801b0106)) (q (w 0x276043882d10d6 0x142428784351b25 0x20c2db809d0132 0x20e00d803510ee) (w 0x20c00d80d3026d 0x1e407a8a168107 0x7c2041c01b0106 0x8ec03f4099879e))) (q (q (w 0x12c04181730036 0x1e5a025c03510ee 0x5cc00d804b0476 0x153c04c404b8106) (w 0x117c5f9874480ff 0x4d42c984c30a0e 0x155443580671102 0x21c01a88770106)) (q (w 0x279204cc85f112a 0x104246821906e6 0x130c24a813500a6 0x224c31585090136) (w 0x21dc02580830132 0x2254043801b006a 0x6b43da813310be 0x220204cc04b0036)))) (q (q (q (w 0x18ac3a98db500ce 0x21ac2bb809b00c2 0x12c2db889510be 0x21c00d803510ee) (w 0x19c449406180ba 0xe04269813500a6 0x12c42f80350106 0x14e043886b112a)) (q (w 0x1ed409980611239 0x6c04c879700a6 0xfcc024404b8096 0x21dc025807b0c4a) (w 0x6e00d817f006a 0x1e4c3cd8da10f19 0x1d346d08748806b 0x1263a5874f0eae))) (q (q (w 0x21c4025c0d5104d 0x542e4824e80a7 0x26c4043836b0036 0xb46d089b480c3) (w 0x19e00d8015010e 0xd403381bd0ed5 0x6c00a8087005a 0x37ac0f240678cea)) (q (w 0x19e043806700f7 0x6c033803900c2 0x1c0e0803480c3 0x9400d8015010e) (w 0x1860438061000e 0x8c2033c1bd0f19 0x14404280839082 0x1ec00d80610c46)))))) (q (q (q (q (q (w 0x25c01d4051810e 0x704006403b8112 0x14401c400d80a2 0x1d5a006c00d0036) (w 0xe63bd87b90076 0x174201dc22b0ec9 0x239c09d40518156 0x5fc3bc40618156)) (q (w 0x71c0bf8758810b 0x21c03d800d0382 0x1ee0c7894e801b 0x11f2044c0070ed9) (w 0x143c59e8c91031e 0x540d687b11a3e 0x1ee204cc01b0c52 0x339c0d687050972))) (q (q (w 0x7ec25a85f70afa 0x32442618171107a 0x143c2848b3d08be 0x2e1420f81590082) (w 0x33c46a80990c52 0x13f400d8015011a 0x146204cc00d0b92 0x174404dc6e3167a)) (q (w 0x13f40468629151e 0x3404c85c90036 0x2343148c408133 0x264006801b09fa) (w 0x239c3cd40998b92 0x1e4c3c780d50152 0x2e140608787002a 0x274028878c813b)))) (q (q (q (w 0x2e14314865b0eb2 0x143a028c4fd011a 0x1cdc57586e3031e 0x20f204ec6290386) (w 0x143c284879b1922 0x1e4c54780410416 0x10620f8629002a 0x144020809d0eb1)) (q (w 0x6c04384fd011a 0x362e48099001a 0x7ea016c02d10d9 0x1061de83b300ee) (w 0x5a2028cc01022d 0x25c589807780f2 0x21c40e387710282 0x12a03cc181002a))) (q (q (w 0x1e40e3885701d2 0x1bcc60f89ea8097 0x12843d786db0462 0x209c261811f0362) (w 0x151c31180951082 0x215c43d80e9079e 0x3403c804b038e 0x12e043801b005a)) (q (w 0x6c02581c70119 0x10620380408097 0x1d34208892905e9 0x1b745f081c30796) (w 0x1ebc261869d0e56 0x209c34c8205192e 0x2d403e81c710f6 0x2ac043802d11ce))))) (q (q (q (q (w 0x161204cc01b03ea 0xef4209848d0b7a 0x26405580b500fa 0x6c00680790096) (w 0x25c14e80768097 0x2543bd81450f72 0x15f41d040998302 0x1a7c38588d705f2)) (q (w 0x72436f86db0072 0x6dc04c84c30942 0x11946d08547079e 0x8fc11887a4813b) (w 0x1c142d7859113d6 0x235c5e888410afa 0x72401c85db0c46 0x3684232809d036e))) (q (q (w 0x1da04ec3cf0a8e 0x1dac58980970202 0x1de025801b001a 0x9c0c3809702c5) (w 0x10fc57e819b0342 0x8c40fd89eb086e 0xb0c00a824109ea 0x188c110884111ae)) (q (w 0x25c67040278bb6 0x26401c80270056 0x27408981b70392 0x10439a40279b42) (w 0x1dec34c875b0392 0x7d405a808102f6 0x9c03b80610156 0x6c006802d00f2)))) (q (q (q (w 0x9e043804b03ca 0x4041c281eb01e1 0x794013877909f2 0x21c00d800d0096) (w 0x18c35a827a804f 0x118c32f86bb0d92 0x384c1268bd1099e 0x1b41e78549130e)) (q (w 0x81c3828ad48057 0x235c4208bd10afa 0x209c015887b0c46 0x21cc41d83cf12ee) (w 0xae00a88710a92 0xac01cc05110ad 0x234043802d0566 0x1c140d2402b8036))) (q (q (w 0x133c10f82690936 0x261c70981e10986 0x152441d82b30c02 0x10603683f510e2) (w 0x15f44f58591024d 0x21ec31188d7072a 0x5443883cf0082 0x209c3d78039011a)) (q (w 0xac089811f0236 0x21c016800d038e 0x20a2015c0270036 0x6dc64f87b11bf6) (w 0x6dc3d84039802a 0x122020c0150452 0xe408982350392 0x2c4c31188850082)))))))) (q (q (q (q (q (q (w 0x1dc40a08c7f118e 0x7940c0801b002a 0x79a01cc00d010e 0x5144188c7f1896) (w 0x1060c0801b0ef6 0x2f442be87050b69 0x11942c6804111ae 0xacc00d83cf1b42)) (q (w 0x4046fd40498a92 0x1443b588230f56 0x128c04381e5036e 0x9c01c801b001a) (w 0xac043801b005a 0x218c08081d68097 0x3402580510ed6 0x12e00d80270056))) (q (q (w 0x18fc43a83790691 0x484049806501da 0x72c159812500fe 0x14623283cf0a92) (w 0x130c2be87e10b69 0x144020809511ae 0x36842328e110092 0x5401c85490096)) (q (w 0x6c016800d0302 0xac0f280270566 0xcc14f4039810e 0x220c1e7858d105e) (w 0x17fc4174033802a 0x604019811300a2 0x40444580151106 0x21443040338ef2)))) (q (q (q (w 0xac0f280390066 0x6c016800d004e 0x18a404d4027810e 0xc20f810115d6) (w 0x1724006801b004e 0x3633288848007 0x141c22f884700e1 0x6e2c989870986)) (q (w 0x220a013c64310dd 0x3c3cc402b879a 0x44c1e58a388067 0x3941da81570a7a) (w 0xe6036891f0892 0x95a004c009105d 0x90406b40418402 0x12e23a82f48093))) (q (q (w 0x1e3a028c0c912b5 0xa030c79b0016 0x5fc3d540038b8e 0x286c5ae81fa80c7) (w 0x1b6001845a80cb 0x180431784910051 0x17f2038c00309fa 0xa403bc00306c2)) (q (w 0x15f4038886f0bb6 0x173438d870b19ce 0xabc2ab85cb08ca 0xd840ea40298032) (w 0x1eb2038c00300ee 0x1c43c784ff035a 0x231424a82370b5a 0xa40a483651896))))) (q (q (q (q (w 0x5e40838019032e 0xa6001806d02fe 0x43403cc54106c9 0x206001810702c2) (w 0x13f43178491014d 0x2162042c0030c02 0x5743a740878046 0xff441c87b10392)) (q (w 0x21e00184c9010e 0x8aa049c00303d9 0xca40438093044a 0x5fc0838085002a) (w 0x17a042c0030102 0x2d740c8805b1b06 0x16e001810706c2 0x1f242c48cff005d))) (q (q (w 0x1dc1b0849f00b6 0x29c00185db0482 0x21444a81b70f6a 0x10c03c402f800e) (w 0x2140178329115e 0xbe0018007020e 0x225417f894b1101 0x1ed441c812306f6)) (q (w 0x217c038882d09fe 0x23146258237002e 0x107c2d68495091e 0x41c040802f0292) (w 0xa4001800702fe 0x1e001817900da 0xab4263401782ee 0xc003877910da)))) (q (q (q (w 0xbe2a284428053 0x47443087151855 0x125c017802b1c86 0x58400387790052) (w 0x124430402f8006 0x6ec04587b70066 0x1c7c38a869f0232 0x125c43c85450b9a)) (q (w 0x29fc00f4043912e 0x9dc1f0806f01de 0x5d421d858f193a 0xac28880bb00d2) (w 0x1de40b0802f0086 0xa424b8017000e 0x8b41d5401f8006 0xbf42cc8335008a))) (q (q (w 0x30fc4cb8c3d022a 0x1abc08f837d04ea 0x1c2c38a88ad0d3e 0xacc34080210e36) (w 0x154c2e6871f0cce 0x156c2c282388043 0xbe0018511077a 0xbc40198aaf0329)) (q (w 0x76407281bb0a76 0xbc4308d3715a6 0x225c02184e70056 0x1a040d887b70042) (w 0x154c2e6871f0cce 0xbcc00f814b0566 0x21e4445884d0b96 0x1de40148497002e)))))) (q (q (q (q (q (w 0x2200fc003000e 0x125c00f80098002 0x84200fc0030052 0x862e08cff03de) (w 0x2f41ef807d081d 0xa600183bd05b2 0x172c317849100e5 0xc00c876d0016)) (q (w 0x2bc0738af68057 0x1db423f802b123e 0x1c00f80030032 0x18bc24881928057) (w 0xa400585cb10ae 0x39c002400b8006 0x2c002c91f01f6 0x1e4a005c01f0006))) (q (q (w 0x109c3be820f085e 0x6ec08c891f055a 0x11fc2e6871f0d3e 0x6ec03040298006) (w 0x154400c8029055a 0xc015800b003e 0x13405c82cc8017 0xc16280db0212)) (q (w 0xbe00181da8053 0x112407d83c30081 0xbc413891f183a 0x2c014800308fe) (w 0xd842bc400b800e 0x3c014c003042e 0x7c00181610376 0x1e32005c00b0056)))) (q (q (q (w 0x172c0e0814b09f6 0x3e1fd800305e6 0x3c1fd800510ad 0xc005801f000e) (w 0x3e0018000800b 0x1600283fb1046 0x173438f86670071 0xc156402f8aae)) (q (w 0x14017802a8067 0x6ec3c740058016 0x172c179814b09f6 0x7c00c80070eda) (w 0x24001800b000a 0x69a002c003000a 0x7a420740098006 0xef416c83df0aca))) (q (q (w 0x5c046400b8006 0x1ca00bc0051126 0x11fc00383e90272 0xa402340198006) (w 0x5840028893000e 0x75424a401f8006 0x85c1b0848f00ee 0x13ec02340298006)) (q (w 0x1c449800f0296 0x3e0018005003e 0xc10b88c50051 0x1dec6d08110803f) (w 0x2a45c2894103ca 0xc00a877100b2 0x23bc2af803a8053 0x1dc42648da10046))))) (q (q (q (w 0x1092015c003002a 0xc20f8b8505c6 0xa4002802a805f 0xbc0f28007005a) (w 0xae00c8017001e 0x186a01cc8ef11cd 0xf4c3ad85910106 0xacc01c83cf036e)) (q (w 0x176c117876503fa 0x794015877b0c46 0x1400387710052 0xbc00c802d002a) (w 0x160018017001e 0x42a014c0030305 0x1340b681d3052e 0x1640b082c50252))) (q (w 0x208a015c0030152 0x5442c88571302 0xd60de80348073 0xac01c80530c02) (w 0x2a427d834f0052 0x1400a800700b2 0x3c0178019005a 0x14c003002e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1499188),(1,53),(2,1015832),(3,1253500),(4,2039848),(5,16711868617),(6,628943060570866151695617171481),(7,2031740),(8,10604478616),(9,77077212070959999209316404),(10,2040039),(11,2064508),(12,1761404),(13,4564037375224572156948494346952729),(14,140204444491995),(15,2072733),(16,631424985684728186171980677172),(17,572013783833567273),(18,123155570753623),(19,9187491976284749152342),(20,8523841576),(22,136903559970902),(23,16980582625),(24,689133765310586932),(25,1761437),(26,76775275948608552878923801),(27,9335173999871111905332),(30,101165338624009),(31,923341288241307793),(35,136349912072312),(37,119860794826897),(39,70426718083503389778878516),(40,7674633752018869616680),(42,631419243840446822990715346996),(44,136901613223976),(47,77077212070959999410643085),(49,86871686840350),(50,7600905322519992631441),(51,900805693891215385),(52,129757875568680),(54,1761433),(58,80274080735272),(61,9445881507353959063697),(63,255041945181172799619887079432),(64,1253416),(68,117655797940248),(71,9408879932265995821215),(72,9408960997054657331287),(91,140754602958993),(92,101167016222772),(93,15638257704),(95,38387195238940656766623769),(99,571990141716209686),(106,4685936913317500477465),(108,117658012852310),(112,116010960257179),(115,15101321431),(127,1148536112680804376),(130,140754199969832),(131,10268876852),(135,136349643415576),(150,1035927981531652137),(151,1121514518138265747),(152,87421443301508),(159,122060220391571),(164,123159664861280),(165,1116994424628510761),(168,7674561686727914750087),(169,1117020816129196073),(170,9187442388852374167593),(174,6789117975588439728180),(176,11073388584),(181,123709689569481),(191,1646745),(198,136349106503705),(199,123709689569425),(202,103915527053364),(213,5866771763054439981108),(215,1130506872912248884),(230,16913375373),(231,1035927981732978729),(239,828753051414331538),(241,3800421125340789022751),(242,123159664394264),(249,11074052148),(251,6715326481397302394921),(252,138554371514557),(253,14631420108),(257,633902377916765206679555047476),(260,129757539770420),(265,6789185535630768283700),(267,10537312308),(279,1148557009911996468),(284,1044949476249731124),(285,12349317273),(286,77075441183528923159470132),(288,140202430685341),(299,9798992004),(302,9408771827179013193873),(304,10604380185),(339,16644644984),(342,14429691956),(354,12282388532),(356,12013690932),(363,1121500773102043188),(368,103916265316404),(370,16711753780),(385,140204713124041),(398,136901614297140),(404,136901614051380),(411,140754199715892),(415,1794196),(434,14094114868),(449,14698094644),(461,115461875507252),(473,1794244),(491,4685909891718998056985),(504,1035945575462789254),(513,572014334193360937),(552,932341889620869256),(556,738676660283441285),(557,14429659188),(584,140754468184116),(637,139100570230836),(639,8301967165713808564359),(646,42540468493656437207741907895025860660),(669,1130504672546816052),(672,950360687451996212),(673,1121506268646277172),(687,136904768413748),(689,711652309847171095),(696,127556503502996),(764,136350046290040),(773,4685936899572397056022),(794,140204444491935),(816,3800421132487614603286),(850,1679508),(855,3547457),(875,89464347903039054343880729),(885,3514721),(901,3481969),(996,1117012568181407864),(1092,59847953106111429574983815),(1113,3383607),(1122,2056340),(1130,126457259827241),(1139,140204713124072),(1191,1153061707440586911),(1204,1121498015665127448),(1209,85772108308504),(1211,3800421132487614603289),(1219,572013783833829449),(1221,572008835561480217),(1242,1035913686403563617),(1246,3578997151558109806600),(1283,1148548761762881695),(1286,7674534665130284777605),(1293,986391683158745236),(1342,175926021685289),(1346,1794249),(1367,9408965504507206557855),(1369,1135007172124975158),(1424,1396146123605008409),(1438,17181712591),(1440,1008921229187940551),(1454,923341288241266833),(1456,9445881521099196719263),(1471,12987079838376689066057),(1475,140204444491960),(1514,1135037410843009172),(1519,16845930644),(1521,137454457340082),(1527,14899929223),(1534,9445881505701805940886),(1540,716156463525953590),(1550,1761413),(1554,689133216293068933),(1593,1720444883154165815),(1616,572010484828921881),(1651,1657384043480219689),(1663,1148555357825917087),(1700,14631420101),(1710,8264965591174996852832),(1721,76170886807767536089759877),(1724,9150301217023463555192),(1726,9150598490336890331256),(1727,9150598493085333971064),(1729,9408956492908697215096),(1737,9408956494009484279928),(1740,136349911810073),(1762,1121524412534292534),(1809,77380403053821106177958008),(1824,8301967182756440096913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2543612 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x157c00f81bd0f0d 0xd2015c003017e 0x37142b2831d09f6 0x180400a80bf0056) (w 0x7143a7402b8006 0x159411c83b30096 0x540158859077a 0x6e43a6402b8006)) (q (w 0x7c1d987910096 0x215c1de85650472 0xae001802f0056 0x357416b838b006d) (w 0x1ebc162831d0172 0x261c4bb84d3104e 0xa401581c710e2 0x640168005002a))) (q (q (w 0xc00b800f005e 0x239c0de879a8053 0x19a00fc565003e 0x7c43186230922) (w 0xc0c42b401f8006 0x7e00f802f10f6 0x412015c1c70009 0x8bc413897700b2)) (q (w 0xbc015887b0c46 0x5c0028029003e 0xc0078019005a 0x188c24889b4800b) (w 0xa4002888510e2 0x3c00a8017005e 0x43a002c003000e 0x12003c0050102)))) (q (q (q (w 0x1b406c400f8b8a 0xc0d54017800a 0xc0f984588033 0x29f42f58ce6803f) (w 0x1bac2aa846516fe 0x1cc442f86af0e16 0x31cc2e287330e5e 0xa6002817f06fa)) (q (w 0x18042f4862b1679 0x1a941c181fb000a 0xc0148025020e 0x140878007002e) (w 0x1a40fc851e800f 0x58400285e90176 0x35241cd40178006 0x1504120821319fe))) (q (q (w 0x9600181070a76 0x6545ef85a116c1 0xc12080651a92 0xae1e48d728053) (w 0x2f8a016c18f0a0d 0x95c30780e10592 0x41c612825d0346 0xc2cf8a070166)) (q (w 0xc22d8088805f 0x125c0db8148806b 0x1d4c6be8506806f 0x364c0018383036a) (w 0x41c01b86a5112a 0xac403f40378006 0x222201cc46700d6 0x5445ae803b9682))))) (q (q (q (q (w 0x2ff402f8195025a 0xb842b840418006 0x1046c1803f0786 0x35e400c815f04ae) (w 0x54c3a9805d003e 0xbcc292803900fe 0x1e5c2f48631020e 0x5fc42f84650382)) (q (w 0xacc00284970292 0x80c286403f8006 0xa420e84f50b3e 0xfc44081c90ea6) (w 0x52431881c10f2e 0x225408380050bd2 0xc01b87b5092e 0xd9446280208053))) (q (q (w 0xaa010c003020e 0x39046bc815b03e6 0x2cc4a7845d0c26 0x6fc3a98d7d02ba) (w 0x17a4292815307e2 0x1e5c6bf817f000a 0x1a943e4802109fe 0xae0018383020e)) (q (w 0x35e410481cd1419 0x35f4059894f005e 0x220428881bf0ea6 0x843cb84ff0056) (w 0xe0c3528d7f0f92 0x125c01b87b50052 0x2040078895006a 0x1c00285e9020e)))) (q (q (q (w 0x1d402840078006 0x139c10b8013047a 0x15c02a40218006 0x2abc0d481af029a) (w 0x4c11e83970162 0x4e00184e7042e 0x1e0028007021d 0x1444034801717a9)) (q (w 0x85c0b080050bd2 0x71c00340178006 0x1a014c00f10ee 0xc15687970376) (w 0x82015c00f10d6 0x35444a82411afa 0x11c3a980171102 0x217c0a781c30bf2))) (q (q (w 0x1c00782a70056 0x328400340178052 0x8f43a940218056 0x1ed427e81c9011e) (w 0x25dc44088950366 0x8444a8d830006 0xac35281b30f6a 0xa9c42f8017000e)) (q (w 0x860018217001e 0x31c6be83471435 0x18ac0e18e230ea6 0x85c08f85e90c02) (w 0xa600181b10f6a 0xa444a80130319 0xbcc0a581b10f6a 0x25dc4408497029e)))))) (q (q (q (q (q (w 0x85c01088770d4a 0x25dc4408511000a 0x217c00b80070056 0x3664001800f054e) (w 0x20b2003c007001e 0xc00780070002 0x1c2a1876a800f 0x3e003800b0006)) (q (w 0xc3bd862d066d 0x1d9420187708027 0x2400a855508b6 0x3e001800f000e) (w 0x4c03680ff0edd 0x1c00780050bd2 0x4609f8010801f 0x39c5f78257025e))) (q (q (w 0x3074005800f055a 0xc00385cb0112 0x6ec01987908017 0x4412b400f838e) (w 0x3c15680e717de 0x3e0018c1d029e 0x1a004c009000d 0x1eb2008c00305ca)) (q (w 0x19dc4598b210c6a 0x219401388550dae 0xacc2a4886f038e 0x209400481fd02aa) (w 0x54005800f10ce 0x1324011400b800e 0x8e4542816a801f 0xc00383bd0aca)))) (q (q (q (w 0x4c46a84028027 0x1c00a800f03ca 0x3e004800b092e 0x58c0b480310261) (w 0x8ec3c981ad0f62 0x3c3b881070652 0x3e0018007002a 0xb200bc11f0c15)) (q (w 0x1e4c3a78217067e 0x262c0dd81c30986 0x1c00a801710e2 0x3c001837d07ae) (w 0x1d22007c0090016 0x78c031815d0392 0x41c19485d7009e 0x26f200bc0030ed6))) (q (q (w 0xf3c0fe8329007a 0x73c01d40218006 0x5402f8451018a 0x7c12b80b309ea) (w 0x158c4de801900ba 0x840fd877b0e6a 0x7f410b86a5067e 0x44c01c83cf09fa)) (q (w 0x4400280170cc2 0x2c0038009001e 0x1744de40198006 0x7f4083832902ca) (w 0x644b98003079e 0x4400b86610226 0x24003800b000a 0x1d5c0ae87b8802f))))) (q (q (q (q (w 0x1e6c1ac81bf03c6 0x41c1948b870476 0x660018007000a 0x85c3528b3d03f5) (w 0xc003801d0c4e 0x1cd403d875a803f 0x1d641ac81bf03c6 0x1dec313801d003e)) (q (w 0x1400b81e50032 0x240058497000e 0x4ac0ef4017801e 0x7043c9802502c6) (w 0x2e1c04881b70f62 0x1dc444281070652 0x2c0038015002e 0x71c00bc003001e))) (q (q (w 0x18d405b82608033 0x4400688570c4e 0x3c00380150032 0x24005801712ee) (w 0x6c431a87b0801b 0x221400b801910e2 0x1c00a800d001e 0x30240f98024801b)) (q (w 0x1e1c0b181b70f4a 0x17a427e862d0382 0xcdc0838969000a 0xc00680070eca) (w 0x5a40188c08801f 0x20c455981f702c6 0x3c0f28b870476 0x17a43b28969020e)))) (q (q (w 0x240058497000a 0x1c00a800d1052 0x3e0e380058006 0x1e9431a801b1061) (w 0x209c00988230362 0x20a40028549001e 0x1c00a8009001a 0x180010016)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h56 h58 h59 h64 h96 h106 h108 h110 h114 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543612 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4031,(R u1 Z9 1),(R u1 Z9 1)⟩,Z954,(R Z1843 u44 44),Z3211⟩,⟨⟨Z179,Z4151,Z179,Z179⟩,(R u85 Z1111 85),(R u121 (R u106 Z2096 106) 121),Z3515⟩,⟨(R u106 Z498 106),Z1368,(R (R Z2456 u44 44) u64 64),Z3823⟩,⟨Z671,(R u32 Z1563 32),(R u56 Z2768 56),Z3942⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4052,(R u1 Z43 1),(R u1 Z43 1)⟩,Z988,(R u101 Z1891 101),(R Z3263 u123 123)⟩,⟨Z289,(R u85 Z1171 85),(R (R Z2195 u44 44) u59 59),Z3593⟩,⟨Z528,Z1429,(R (R u114 Z2592 114) u122 122),Z3866⟩,⟨(R Z771 u80 80),(R u32 (R u16 Z1614 16) 32),Z2850,Z3963⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4090,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1034,(R Z1957 u110 110),Z3326⟩,⟨Z395,(R (R Z1233 u96 96) u120 120),(R Z2355 u42 42),Z3658⟩,⟨Z554,(R u85 Z1490 85),(R Z2646 u123 123),Z3901⟩,⟨(R u32 (R u16 Z793 16) 32),(R u114 Z1754 114),(R u121 Z2944 121),Z3984⟩⟩,⟨⟨⟨Z155,Z4112,Z155,Z155⟩,(R u85 Z1068 85),(R u56 Z2017 56),Z3433⟩,⟨(R u65 Z450 65),Z1325,Z2415,Z3737⟩,⟨(R (R Z613 u80 80) u108 108),Z1543,Z2682,Z3922⟩,⟨(R Z908 u50 50),Z1801,(R u121 Z3143 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,(R Z1865 u108 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z184,Z4157,Z184,Z184⟩,(R u21 Z1130 21),(R u121 Z2109 121),Z3524⟩,⟨Z502,Z1373,(R (R (R Z2484 u80 80) u108 108) u110 110),Z3828⟩,⟨(R Z718 u80 80),Z1579,(R u114 Z2797 114),Z3947⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4058,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1013 u28 28),(R u101 Z1896 101),Z3302⟩,⟨(R Z296 u69 69),(R u56 (R u32 Z1191 32) 56),(R (R Z2219 u108 108) u123 123),Z3615⟩,⟨Z534,Z1436,(R (R Z2615 u49 49) u59 59),Z3880⟩,⟨(R Z775 u80 80),(R u37 (R u1 Z1666 1) 37),(R Z2856 u120 120),Z3968⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4097,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,Z1983,Z3335⟩,⟨(R Z403 u80 80),(R u121 Z1271 121),Z2388,Z3665⟩,⟨Z558,(R u32 Z1501 32),(R u56 Z2654 56),Z3906⟩,⟨(R u32 (R u16 Z797 16) 32),(R u114 (R u106 Z1758 106) 114),(R u58 (R u57 Z2953 57) 58),Z3990⟩⟩,⟨⟨⟨Z159,Z4128,Z159,Z159⟩,Z1076,(R u56 Z2030 56),Z3447⟩,⟨Z471,(R Z1336 u122 122),Z2420,Z3756⟩,⟨(R (R Z617 u80 80) u108 108),(R Z1547 u96 96),(R u114 Z2689 114),Z3927⟩,⟨Z923,Z1811,Z3158,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,(R Z1869 u108 108),Z3245⟩,⟨⟨Z190,Z4161,Z190,Z190⟩,(R u85 Z1157 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3566⟩,⟨Z506,(R Z1390 u123 123),(R u121 (R u114 Z2516 114) 121),Z3832⟩,⟨(R (R Z723 u80 80) u110 110),Z1596,Z2806,Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1020,(R u37 Z1911 37),(R (R Z3316 u96 96) u120 120)⟩,⟨Z334,(R u32 Z1199 32),Z2276,Z3620⟩,⟨Z543,(R Z1445 u96 96),Z2626,Z3885⟩,⟨(R u32 (R u16 Z783 16) 32),(R u101 (R u65 Z1703 65) 101),(R (R u56 Z2881 56) u64 64),Z3974⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4101,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1046 21),(R u101 Z1988 101),Z3351⟩,⟨(R u1 Z408 1),Z1282,Z2399,Z3680⟩,⟨(R u16 Z566 16),(R u32 Z1512 32),(R u56 Z2664 56),Z3913⟩,⟨(R u85 (R u65 Z862 65) 85),Z1774,(R (R (R Z3099 u108 108) u122 122) u123 123),Z3994⟩⟩,⟨⟨⟨Z163,Z4134,Z163,Z163⟩,(R u85 Z1103 85),Z2046,Z3500⟩,⟨Z486,(R Z1340 u122 122),Z2426,Z3787⟩,⟨Z647,(R Z1552 u96 96),(R u37 (R u21 Z2710 21) 37),Z3933⟩,⟨(R u114 Z927 114),Z1815,Z3188,Z4018⟩⟩⟩,⟨⟨⟨⟨Z35,Z4047,Z35,Z35⟩,Z982,(R u37 Z1882 37),(R Z3258 u123 123)⟩,⟨Z284,(R u85 Z1167 85),Z2188,Z3575⟩,⟨Z518,Z1422,(R u114 Z2586 114),Z3861⟩,⟨Z763,(R Z1600 u96 96),(R u56 Z2814 56),Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1026,(R u101 Z1935 101),Z3321⟩,⟨Z345,Z1214,(R u101 Z2320 101),Z3651⟩,⟨Z547,(R u85 Z1475 85),(R Z2641 u123 123),Z3897⟩,⟨(R u16 Z788 16),(R u106 Z1749 106),(R u121 Z2940 121),Z3980⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4107,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1998 101),Z3420⟩,⟨(R u65 Z441 65),Z1317,Z2411,Z3719⟩,⟨Z594,(R u32 Z1516 32),(R u114 Z2675 114),Z3918⟩,⟨Z883,Z1797,(R (R Z3104 u108 108) u122 122),Z4000⟩⟩,⟨⟨⟨Z175,Z4139,Z175,Z175⟩,(R u85 Z1107 85),Z2055,Z3509⟩,⟨(R u106 Z492 106),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2432,Z3811⟩,⟨Z657,(R u32 Z1558 32),(R u101 (R u85 Z2745 85) 101),Z3938⟩,⟨Z941,(R Z1839 u44 44),(R Z3206 u122 122),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4032,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z959,(R Z1844 u44 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z181,Z4152,Z181,Z181⟩,(R u85 Z1112 85),(R u121 (R u106 Z2100 106) 121),Z3517⟩,⟨Z499,Z1369,Z2469,Z3825⟩,⟨(R u16 Z674 16),Z1566,(R u56 Z2769 56),Z3943⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4053,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,(R u101 Z1892 101),Z3291⟩,⟨Z290,Z1180,(R (R Z2196 u41 41) u59 59),Z3612⟩,⟨Z531,Z1430,(R (R u114 Z2593 114) u122 122),Z3868⟩,⟨(R Z772 u80 80),(R u32 (R u16 Z1620 16) 32),Z2851,Z3964⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4091,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1036,(R u37 Z1959 37),Z3327⟩,⟨(R Z400 u80 80),(R (R Z1234 u96 96) u120 120),Z2382,Z3660⟩,⟨Z555,(R u85 Z1493 85),Z2647,Z3902⟩,⟨(R u32 (R u16 Z794 16) 32),(R u114 (R u106 Z1755 106) 114),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3985⟩⟩,⟨⟨⟨Z156,Z4113,Z156,Z156⟩,(R u85 Z1069 85),(R u56 Z2023 56),Z3436⟩,⟨Z455,Z1326,Z2416,Z3746⟩,⟨(R (R Z614 u80 80) u108 108),Z1544,Z2683,Z3923⟩,⟨Z920,Z1808,(R u121 Z3144 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R Z1866 u108 108),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z185,Z4158,Z185,Z185⟩,(R u21 Z1142 21),(R u106 Z2152 106),Z3525⟩,⟨(R u106 Z503 106),Z1375,(R (R Z2485 u80 80) u110 110),Z3829⟩,⟨(R (R Z719 u80 80) u110 110),Z1591,(R u114 Z2798 114),Z3948⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1014 u28 28),(R u101 (R Z1904 u69 69) 101),(R (R Z3312 u96 96) u120 120)⟩,⟨(R Z298 u69 69),(R u32 Z1193 32),(R (R Z2220 u108 108) u123 123),Z3616⟩,⟨Z539,Z1440,(R (R Z2616 u49 49) u59 59),Z3881⟩,⟨(R u16 Z778 16),(R u37 (R u1 Z1672 1) 37),(R u56 Z2866 56),Z3969⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4098,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1040,(R u101 Z1985 101),Z3337⟩,⟨(R Z404 u80 80),(R u121 Z1274 121),Z2389,Z3666⟩,⟨Z560,(R u32 Z1503 32),Z2655,Z3908⟩,⟨Z830,Z1765,Z3052,Z3991⟩⟩,⟨⟨⟨Z160,Z4130,Z160,Z160⟩,(R u21 Z1080 21),Z2033,Z3488⟩,⟨Z473,(R Z1337 u122 122),Z2421,Z3762⟩,⟨Z618,(R Z1548 u96 96),Z2693,Z3928⟩,⟨(R u114 Z924 114),Z1812,Z3178,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,Z979,(R Z1870 u108 108),Z3246⟩,⟨⟨Z191,Z4165,Z191,Z191⟩,(R u85 Z1158 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3568⟩,⟨Z512,(R Z1391 u123 123),(R u114 Z2579 114),Z3854⟩,⟨Z724,Z1597,(R u56 Z2811 56),Z3954⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,(R u37 Z1913 37),Z3317⟩,⟨Z335,(R u56 (R u32 Z1200 32) 56),(R (R Z2299 u41 41) u61 61),Z3632⟩,⟨Z544,(R Z1446 u96 96),Z2630,Z3886⟩,⟨(R u16 Z784 16),(R u101 (R u65 Z1704 65) 101),(R (R u56 Z2884 56) u64 64),Z3976⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4102,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z3352⟩,⟨(R u65 Z434 65),Z1288,Z2401,Z3689⟩,⟨(R u16 Z570 16),(R u32 Z1513 32),(R u56 Z2665 56),Z3915⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,(R (R Z3100 u122 122) u123 123),Z3997⟩⟩,⟨⟨⟨Z172,Z4135,Z172,Z172⟩,(R u85 Z1104 85),Z2048,Z3501⟩,⟨Z488,Z1341,Z2427,Z3789⟩,⟨Z648,Z1553,(R u37 (R u21 Z2716 21) 37),Z3934⟩,⟨(R u114 Z929 114),Z1817,Z3193,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4048,(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,(R u37 (R Z1888 u5 5) 37),(R Z3259 u123 123)⟩,⟨Z285,(R u85 Z1168 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3577⟩,⟨Z519,Z1423,(R (R u114 Z2588 114) u122 122),Z3862⟩,⟨Z765,(R Z1601 u96 96),(R u56 Z2815 56),Z3960⟩⟩,⟨⟨⟨Z87,Z4085,Z87,Z87⟩,Z1029,(R u101 Z1937 101),Z3322⟩,⟨Z346,Z1220,(R u101 Z2322 101),Z3652⟩,⟨Z548,(R u85 Z1481 85),(R Z2642 u123 123),Z3898⟩,⟨(R u32 (R u16 Z789 16) 32),(R u114 Z1750 114),(R u121 Z2941 121),Z3981⟩⟩,⟨⟨⟨Z139,Z4108,Z139,Z139⟩,(R u85 Z1064 85),(R u101 Z2000 101),Z3424⟩,⟨(R u65 Z443 65),Z1319,Z2412,Z3721⟩,⟨Z599,Z1532,(R u114 Z2676 114),Z3919⟩,⟨Z894,Z1798,(R u121 Z3132 121),Z4003⟩⟩,⟨⟨⟨Z176,Z4140,Z176,Z176⟩,(R u85 Z1108 85),(R Z2058 u120 120),Z3510⟩,⟨(R u106 Z495 106),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2434,Z3816⟩,⟨(R Z666 u69 69),(R u32 Z1559 32),(R u101 (R u85 Z2746 85) 101),Z3939⟩,⟨Z944,(R Z1840 u44 44),(R (R Z3207 u110 110) u122 122),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4033,(R u65 Z19 65),(R u65 Z19 65)⟩,Z962,Z1845,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z182,Z4153,Z182,Z182⟩,Z1128,(R u121 Z2102 121),Z3519⟩,⟨(R u106 Z500 106),Z1370,(R (R Z2482 u108 108) u110 110),Z3826⟩,⟨(R u16 Z687 16),Z1571,(R Z2778 u50 50),Z3944⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1010 u28 28),(R u101 Z1894 101),Z3293⟩,⟨Z291,Z1182,Z2214,Z3613⟩,⟨Z532,Z1434,Z2594,Z3874⟩,⟨(R Z773 u80 80),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2852,Z3965⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4092,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,(R u37 Z1960 37),Z3328⟩,⟨(R Z401 u80 80),(R u121 Z1265 121),Z2383,Z3661⟩,⟨Z556,Z1496,(R u56 Z2652 56),Z3904⟩,⟨(R u16 Z795 16),(R u106 Z1756 106),(R u58 (R u57 Z2947 57) 58),Z3986⟩⟩,⟨⟨⟨Z157,Z4124,Z157,Z157⟩,(R u85 Z1073 85),(R u56 Z2028 56),Z3437⟩,⟨Z459,Z1328,Z2417,Z3747⟩,⟨(R Z615 u108 108),Z1545,(R u114 Z2687 114),Z3924⟩,⟨Z921,Z1809,(R u121 Z3150 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1867,Z3239⟩,⟨⟨Z186,Z4159,Z186,Z186⟩,(R u21 Z1144 21),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3563⟩,⟨(R u106 Z504 106),Z1384,(R (R Z2486 u80 80) u108 108),Z3830⟩,⟨(R (R Z720 u80 80) u110 110),Z1592,Z2799,Z3949⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1015 u28 28),(R u37 Z1906 37),(R (R Z3314 u96 96) u120 120)⟩,⟨Z331,(R u56 Z1195 56),(R (R Z2221 u108 108) u123 123),Z3617⟩,⟨Z541,(R Z1441 u96 96),(R (R Z2618 u49 49) u59 59),Z3883⟩,⟨(R u32 (R u16 Z780 16) 32),(R u101 (R u65 Z1692 65) 101),(R u56 Z2869 56),Z3971⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1041,(R u101 Z1986 101),Z3339⟩,⟨(R Z405 u80 80),(R u121 Z1277 121),Z2392,Z3668⟩,⟨Z562,(R u32 Z1504 32),Z2656,Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),Z1770,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3992⟩⟩,⟨⟨⟨Z161,Z4131,Z161,Z161⟩,(R u21 Z1081 21),Z2042,Z3491⟩,⟨(R Z481 u42 42),(R Z1338 u122 122),Z2424,Z3763⟩,⟨(R Z639 u5 5),(R Z1549 u96 96),(R Z2698 u120 120),Z3930⟩,⟨(R u114 Z925 114),Z1813,(R (R Z3182 u61 61) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,(R u37 Z1878 37),Z3251⟩,⟨⟨Z192,Z4166,Z192,Z192⟩,(R u85 Z1159 85),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3570⟩,⟨Z515,(R Z1392 u123 123),(R u114 Z2580 114),Z3858⟩,⟨(R u16 Z731 16),Z1598,(R u56 Z2812 56),Z3956⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1022,(R u101 Z1932 101),Z3318⟩,⟨Z343,(R u56 Z1201 56),(R u101 Z2316 101),Z3635⟩,⟨Z545,(R u21 Z1449 21),Z2636,Z3895⟩,⟨(R u32 (R u16 Z785 16) 32),Z1712,(R (R u56 Z2885 56) u64 64),Z3978⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4104,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u101 Z1996 101),Z3412⟩,⟨(R u65 Z437 65),Z1305,Z2404,Z3690⟩,⟨(R u16 Z576 16),(R u32 Z1514 32),(R u56 Z2666 56),Z3916⟩,⟨(R u85 (R u65 Z873 65) 85),Z1788,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3998⟩⟩,⟨⟨⟨Z173,Z4136,Z173,Z173⟩,(R u85 Z1105 85),Z2050,Z3505⟩,⟨(R u106 Z489 106),Z1358,Z2428,Z3791⟩,⟨Z654,(R u32 Z1554 32),(R u101 (R u85 Z2736 85) 101),Z3935⟩,⟨Z930,Z1818,Z3199,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4049,(R u1 Z38 1),(R u1 Z38 1)⟩,Z984,(R u101 Z1889 101),(R Z3260 u123 123)⟩,⟨Z287,(R u85 Z1169 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3578⟩,⟨Z521,Z1424,(R (R u114 Z2589 114) u122 122),Z3863⟩,⟨Z766,(R Z1603 u96 96),Z2832,Z3961⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,Z1030,(R u101 Z1938 101),Z3323⟩,⟨Z353,(R (R Z1230 u96 96) u120 120),(R Z2325 u110 110),Z3654⟩,⟨Z550,(R u85 Z1482 85),(R Z2644 u123 123),Z3899⟩,⟨(R u16 Z790 16),(R u114 (R u106 Z1752 106) 114),(R u121 Z2942 121),Z3982⟩⟩,⟨⟨⟨Z141,Z4109,Z141,Z141⟩,(R u85 Z1065 85),Z2009,Z3428⟩,⟨(R u65 Z447 65),Z1320,Z2413,Z3722⟩,⟨Z605,Z1533,(R u114 Z2677 114),Z3920⟩,⟨Z897,Z1799,(R u121 Z3137 121),Z4004⟩⟩,⟨⟨⟨Z177,Z4148,Z177,Z177⟩,(R u85 Z1109 85),(R Z2060 u120 120),Z3512⟩,⟨Z496,(R (R Z1366 u28 28) u59 59),Z2435,Z3817⟩,⟨(R Z669 u69 69),(R u32 Z1560 32),Z2753,Z3940⟩,⟨Z945,Z1841,(R (R Z3209 u110 110) u122 122),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,Z967,Z1848,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z183,Z4156,Z183,Z183⟩,Z1129,(R u121 Z2106 121),Z3521⟩,⟨(R u106 Z501 106),Z1372,(R (R (R Z2483 u80 80) u108 108) u110 110),Z3827⟩,⟨Z703,Z1572,(R u114 Z2796 114),Z3945⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1011 u28 28),(R u101 Z1895 101),Z3296⟩,⟨Z293,(R u56 Z1189 56),(R (R Z2217 u108 108) u123 123),Z3614⟩,⟨Z533,Z1435,Z2613,Z3875⟩,⟨(R Z774 u80 80),Z1659,(R Z2855 u120 120),Z3967⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4094,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R u37 Z1971 37),Z3333⟩,⟨Z402,(R u121 Z1268 121),Z2387,Z3663⟩,⟨Z557,Z1500,(R u56 Z2653 56),Z3905⟩,⟨(R u32 (R u16 Z796 16) 32),(R u114 Z1757 114),(R u58 (R u57 Z2950 57) 58),Z3989⟩⟩,⟨⟨⟨Z158,Z4126,Z158,Z158⟩,(R u85 (R Z1075 u69 69) 85),Z2029,Z3439⟩,⟨Z462,Z1331,Z2418,Z3752⟩,⟨(R (R Z616 u80 80) u108 108),Z1546,(R u114 Z2688 114),Z3926⟩,⟨(R u114 Z922 114),Z1810,Z3155,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,Z971,(R Z1868 u108 108),Z3241⟩,⟨⟨Z187,Z4160,Z187,Z187⟩,(R u85 Z1156 85),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3564⟩,⟨(R u106 Z505 106),(R Z1389 u123 123),(R (R (R Z2487 u80 80) u108 108) u110 110),Z3831⟩,⟨(R (R Z721 u80 80) u110 110),Z1595,(R Z2803 u120 120),Z3951⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4063,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1017,(R u37 Z1908 37),(R (R Z3315 u96 96) u120 120)⟩,⟨Z333,(R u56 (R u32 Z1197 32) 56),(R Z2222 u123 123),Z3619⟩,⟨Z542,(R Z1442 u96 96),(R Z2619 u59 59),Z3884⟩,⟨(R u16 Z781 16),(R u101 (R u65 Z1698 65) 101),(R (R u56 Z2880 56) u64 64),Z3972⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1044 21),(R u101 Z1987 101),Z3341⟩,⟨Z406,(R u121 Z1280 121),Z2394,Z3670⟩,⟨Z565,(R u32 Z1511 32),Z2657,Z3911⟩,⟨(R u21 (R u1 Z842 1) 21),Z1773,Z3096,Z3993⟩⟩,⟨⟨⟨Z162,Z4132,Z162,Z162⟩,(R u21 Z1083 21),Z2044,Z3498⟩,⟨(R Z484 u42 42),(R Z1339 u122 122),Z2425,Z3784⟩,⟨Z645,(R Z1550 u96 96),Z2700,Z3931⟩,⟨Z926,Z1814,Z3186,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z981,(R u37 Z1879 37),Z3252⟩,⟨⟨Z193,Z4167,Z193,Z193⟩,(R u85 Z1166 85),Z2170,Z3572⟩,⟨Z516,(R Z1393 u123 123),(R u114 Z2583 114),Z3860⟩,⟨Z761,Z1599,(R u56 Z2813 56),Z3958⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R u101 Z1934 101),Z3319⟩,⟨Z344,(R u56 (R u32 Z1202 32) 56),(R u101 Z2317 101),Z3641⟩,⟨Z546,(R (R Z1470 u25 25) u61 61),Z2639,Z3896⟩,⟨(R u32 (R u16 Z787 16) 32),(R (R Z1737 u42 42) u50 50),(R u121 Z2939 121),Z3979⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4105,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1061 85),(R u101 Z1997 101),Z3417⟩,⟨(R u65 Z440 65),(R (R Z1309 u25 25) u28 28),Z2409,Z3716⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1515 32),Z2667,Z3917⟩,⟨(R u85 (R u65 Z875 65) 85),Z1796,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3999⟩⟩,⟨⟨⟨Z174,Z4138,Z174,Z174⟩,(R u85 Z1106 85),Z2052,Z3508⟩,⟨Z491,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2429,Z3792⟩,⟨Z656,(R u32 Z1557 32),(R u101 (R u85 Z2742 85) 101),Z3937⟩,⟨Z936,Z1825,(R (R Z3205 u110 110) u122 122),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4051,(R u1 Z39 1),(R u1 Z39 1)⟩,Z985,(R u101 Z1890 101),(R Z3262 u123 123)⟩,⟨Z288,(R u85 Z1170 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3579⟩,⟨Z522,Z1428,(R (R u114 Z2591 114) u122 122),Z3864⟩,⟨Z767,(R u32 (R u16 Z1609 16) 32),Z2849,Z3962⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4089,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1033,(R u101 Z1941 101),Z3325⟩,⟨(R u16 Z371 16),(R (R Z1232 u96 96) u120 120),(R Z2354 u42 42),Z3656⟩,⟨Z551,(R u85 Z1487 85),(R Z2645 u123 123),Z3900⟩,⟨(R u32 (R u16 Z791 16) 32),(R u106 Z1753 106),(R u121 Z2943 121),Z3983⟩⟩,⟨⟨⟨Z151,Z4111,Z151,Z151⟩,(R u85 Z1066 85),Z2011,Z3432⟩,⟨(R u65 Z449 65),Z1322,Z2414,Z3724⟩,⟨(R Z612 u80 80),Z1536,Z2681,Z3921⟩,⟨(R Z906 u50 50),Z1800,(R u121 Z3138 121),Z4006⟩⟩,⟨⟨⟨Z178,Z4149,Z178,Z178⟩,(R u85 Z1110 85),(R u121 (R u106 Z2093 106) 121),Z3514⟩,⟨Z497,(R (R Z1367 u25 25) u59 59),(R u16 Z2444 16),Z3820⟩,⟨(R Z670 u69 69),(R u32 Z1562 32),(R u56 Z2767 56),Z3941⟩,⟨Z946,(R Z1842 u44 44),(R (R Z3210 u110 110) u122 122),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
