import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2725780 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457381) (lf 155655) (lf 155655)) (lf 10805780625) (lf 1564735) (lf 106993846205060452603936802)) (node (node (lf 110511187370119) (lf 126454038577176) (lf 110511187370119) (lf 110511187370119)) (lf 26940786663461) (lf 1630279) (lf 140753462198448)) (node (node (lf 29139004465171) (lf 138549740404776) (lf 29139004465171) (lf 29139004465171)) (lf 16040452239) (lf 7449731143) (lf 3162371)) (node (node (lf 828750302635278472) (lf 15772221512) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614297241) (lf 53332555816989) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3506547) (lf 4630585349) (lf 4630585349)) (lf 303139) (lf 12953575599) (lf 13208364209366475784230)) (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (lf 1433773) (lf 8486466157489772093634) (lf 2089143)) (node (node (lf 10268876933) (lf 105565330604086) (lf 10268876933) (lf 10268876933)) (lf 11879686313) (lf 53331750412305) (lf 3227913)) (node (node (lf 85835946946058649289785356) (lf 16644833376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9150449853405299277976) (lf 15101304989) (lf 3375425))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (lf 125905692598437) (lf 106115691421881) (lf 68726792429613)) (node (node (lf 96216999387271) (lf 1335363) (lf 96216999387271) (lf 96216999387271)) (lf 3020201997) (lf 12175328519692063703106) (lf 14020088513050138345532)) (node (node (lf 10256777027746147745798) (lf 117660629778496) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 11363464594523139899412) (lf 14027432081) (lf 3424537)) (node (node (lf 8117414157133615890572) (lf 16913358972) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221977629) (lf 12913153249393756520526) (lf 3244363))) (node (node (node (lf 13745036271623) (lf 16644177936) (lf 13745036271623) (lf 13745036271623)) (lf 56628540137479) (lf 680003) (lf 17114718439)) (node (node (lf 6493974569610265067656) (lf 16912769148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228259887) (lf 7315628109) (lf 141304359002305)) (node (node (lf 18143619768341) (lf 15302418532) (lf 18143619768341) (lf 18143619768341)) (lf 34638307581975) (lf 1540282755446358086) (lf 3227943)) (node (lf 1318945) (lf 106115557138605) (lf 53332690051105) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 15100813457) (lf 69823350956087) (lf 130307497435301)) (node (node (lf 110510650499205) (lf 138548666662936) (lf 110510650499205) (lf 110510650499205)) (lf 101716705222793) (lf 56630687948871) (lf 140753327751344)) (node (node (lf 29139004465157) (lf 12080144436) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622097) (lf 14966989007) (lf 3252619)) (node (node (lf 1270064574820999186) (lf 123159664394326) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 101716973658265) (lf 68725987057693) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (lf 1351843) (lf 17114325179) (lf 6912811049)) (node (node (lf 112709673787525) (lf 16644276252) (lf 112709673787525) (lf 112709673787525)) (lf 1433763) (lf 1646665) (lf 17249018041)) (node (node (lf 12147990677) (lf 117659958689846) (lf 12147990677) (lf 12147990677)) (lf 106114751733905) (lf 53331750363153) (lf 3457297)) (node (node (lf 121506840682651) (lf 15772450916) (lf 121506840682651) (lf 121506840682651)) (lf 94905178124558541550665754) (lf 16980353229) (lf 3506497))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 99517413499013) (lf 106115557171361) (lf 15906676941)) (node (node (lf 13892706439) (lf 14362001443) (lf 13892706439) (lf 13892706439)) (lf 12685025453) (lf 1695939) (lf 140754468831452)) (node (node (lf 118207768879251) (lf 12885778496) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 15101206673) (lf 3195163)) (node (node (lf 12819112087) (lf 17047683198) (lf 12819112087) (lf 12819112087)) (lf 68723839311901) (lf 123710025162959) (lf 3391821))) (node (node (node (lf 22541666164741) (lf 10200834072) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 1613893) (lf 17114718383)) (node (node (lf 7674638256168252850312) (lf 100066832859176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 15906513101) (lf 17249067201)) (node (node (lf 1261021641035644936) (lf 1925187) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1396149973036613654) (lf 12617996332616565440534) (lf 3195179)) (node (lf 35736342732817) (lf 139101174472877) (lf 1585320401457250336) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (lf 123705863938201) (lf 11732417495893935570990) (lf 129757741613220)) (node (node (lf 92919001391241) (lf 92369446043676) (lf 92919001391241) (lf 92919001391241)) (lf 828755251310133384) (lf 127007486189767) (lf 679987)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 11215841098488869093392) (lf 16040714439) (lf 3350935)) (node (node (lf 14698127515) (lf 15772336214) (lf 14698127515) (lf 14698127515)) (lf 136902151184553) (lf 15101305051) (lf 3506487))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 9371810785588751548590) (lf 893035)) (node (node (lf 95118293049477) (lf 11275624488) (lf 95118293049477) (lf 95118293049477)) (lf 1925307) (lf 114362699792580) (lf 8389615675)) (node (node (lf 30238247673875) (lf 12214689846) (lf 30238247673875) (lf 30238247673875)) (lf 7084346957107568115856) (lf 114912858284177) (lf 3227925)) (node (node (lf 121508719730843) (lf 15435915366) (lf 121508719730843) (lf 121508719730843)) (lf 104466222637210) (lf 1826911) (lf 3342661))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (lf 8412490009117514285188) (lf 9445602264933595545776) (lf 139104127590573)) (node (node (lf 44532435656713) (lf 15301640227) (lf 44532435656713) (lf 44532435656713)) (lf 11611185293) (lf 1053962173398220994) (lf 1153060608667254972)) (node (node (lf 100615582834823) (lf 139650862661696) (lf 100615582834823) (lf 100615582834823)) (lf 101716973625493) (lf 14832672917) (lf 3440925)) (node (lf 12819062927) (lf 68723570745373) (lf 17114603743) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 100065759117336) (lf 40133852274697) (lf 40133852274697)) (lf 127005875364007) (lf 125907840344261) (lf 140203773255855)) (node (node (lf 82814444134824463330082835) (lf 109962437656616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702695) (lf 15906611405) (lf 17249050849)) (node (node (lf 84122774184073) (lf 16913031292) (lf 84122774184073) (lf 84122774184073)) (lf 101717107974313) (lf 8255135771) (lf 3326251)) (node (lf 53328528744465) (lf 139100905971869) (lf 141302345375905) (lf 3473761)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 106113677861009) (lf 12953575611) (lf 7449927751)) (node (node (lf 6198790635083801870468) (lf 10469531676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 483373) (lf 127008023109831) (lf 2040023)) (node (node (lf 12147925139) (lf 15772057652) (lf 12147925139) (lf 12147925139)) (lf 106114751783057) (lf 16040714383) (lf 3547567)) (node (node (lf 14698373275) (lf 125359358771296) (lf 14698373275) (lf 14698373275)) (lf 9150449853405433594024) (lf 14832853149) (lf 3162431))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (lf 88253503491431971867082756) (lf 1441187619047702560) (lf 1941739)) (node (node (lf 918828892453732493) (lf 12215148598) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094042157) (lf 114362699776136) (lf 68726792364093)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 123709085556937) (lf 3211543)) (node (node (lf 6936696433977169445004) (lf 139653412798566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311931) (lf 69825498701911) (lf 3457353))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 30239724216359) (lf 9445602263833815416992) (lf 69826438291503)) (node (node (lf 82209907429036952849072140) (lf 1925283) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906218125) (lf 7315529805) (lf 1720444884831944766)) (node (node (lf 12282159239) (lf 14362894422) (lf 12282159239) (lf 12282159239)) (lf 101167217803412) (lf 14765555860) (lf 3178789)) (node (lf 999903581619568790) (lf 139101174472891) (lf 17114587343) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 109961363914776) (lf 84122371432583) (lf 84122371432583)) (lf 8486285992611741450374) (lf 15369609413) (lf 17248919761)) (node (node (lf 84672462880915) (lf 126455112319016) (lf 84672462880915) (lf 84672462880915)) (lf 11745419407) (lf 1695823) (lf 17249018049)) (node (node (lf 6789122479188201341064) (lf 123158724870216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719513) (lf 14967070875) (lf 3244337)) (node (lf 10805813401) (lf 9298023808194401697948) (lf 9445746397716005126304) (lf 3309923))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12953329817) (lf 35738356244535) (lf 1876069)) (node (node (lf 110512261111943) (lf 10201423896) (lf 110512261111943) (lf 110512261111943)) (lf 3288670217) (lf 47834058006599) (lf 130857723101360)) (node (node (lf 15944596496389) (lf 139649252048936) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715618958) (lf 7449862223) (lf 3187075)) (node (node (lf 828750302635262088) (lf 16644636744) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115288703145) (lf 68725718605853) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (lf 319523) (lf 140200686117039) (lf 130857387475110)) (node (node (lf 42333143965709) (lf 125354795368476) (lf 42333143965709) (lf 42333143965709)) (lf 1417379) (lf 7896134315035445444742) (lf 1892567)) (node (node (lf 12147957909) (lf 12214362166) (lf 12147957909) (lf 12147957909)) (lf 106114751766673) (lf 53331750395977) (lf 3211535)) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228358203) (lf 139103322218701) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (lf 99517145063557) (lf 106115691389105) (lf 68726792233005)) (node (node (lf 11745239183) (lf 1597603) (lf 11745239183) (lf 11745239183)) (lf 7315234853) (lf 1695949) (lf 1711436585126035516)) (node (node (lf 10256777044238822162438) (lf 123158187999296) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1387141674136125476) (lf 15101206729) (lf 3473689)) (node (node (lf 12819112091) (lf 17046683755) (lf 12819112091) (lf 12819112091)) (lf 68723839311925) (lf 123710025195735) (lf 3260747))) (node (node (node (lf 22541666164743) (lf 138548129792016) (lf 22541666164743) (lf 22541666164743)) (lf 88859811084653856798556166) (lf 811075) (lf 16040911055)) (node (node (lf 7674566190327676371080) (lf 17046683683) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449485359) (lf 100344827939109294114897932) (lf 17249067257)) (node (node (lf 10330320810210796666888) (lf 15435874371) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396149973036711974) (lf 1540282755446358038) (lf 3309863)) (node (lf 18143888220177) (lf 106115557138589) (lf 1585320401457348688) (lf 3293533)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (lf 15101075617) (lf 69823350956079) (lf 15839568068)) (node (node (lf 92919001325701) (lf 139648178307096) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 56630687883271) (lf 1007699)) (node (node (lf 10182728842672787832836) (lf 13087703092) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416605737) (lf 16040730831) (lf 3260675)) (node (node (lf 1270064576834265106) (lf 125358687682646) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 136901614280873) (lf 68725718491165) (lf 3408183))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (lf 1368227) (lf 12819292335) (lf 6778593321)) (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 5436416009) (lf 17181909176)) (node (node (lf 12147925125) (lf 123157516910646) (lf 12147925125) (lf 12147925125)) (lf 12953460905) (lf 12396576851988690042896) (lf 3522833)) (node (node (lf 121506572230805) (lf 16644866148) (lf 121506572230805) (lf 121506572230805)) (lf 12819341499) (lf 14832738461) (lf 3522881))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 125906229502117) (lf 141300197728441) (lf 15906676909)) (node (node (lf 13892968591) (lf 14362632278) (lf 13892968591) (lf 13892968591)) (lf 11879686285) (lf 1794255) (lf 140754468831420)) (node (node (lf 10268893319) (lf 15772155968) (lf 10268893319) (lf 10268893319)) (lf 1387141674136010772) (lf 6107619411) (lf 3293467)) (node (node (lf 14966841505) (lf 139654889193596) (lf 14966841505) (lf 14966841505)) (lf 33538661785629) (lf 15101321431) (lf 3178833))) (node (node (node (lf 40133852209157) (lf 10939990040) (lf 40133852209157) (lf 40133852209157)) (lf 100616656707719) (lf 55530505183301) (lf 16040714415)) (node (node (lf 7674638256168252833928) (lf 105564391079976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243471) (lf 14832738501) (lf 17249050873)) (node (node (lf 1261025489527685128) (lf 2031683) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11437260579116744491030) (lf 122060220711062) (lf 3244331)) (node (lf 53328528777233) (lf 139101174472861) (lf 1585320401323032608) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 11732696719620923932718) (lf 129757741613220)) (node (node (lf 110511187435657) (lf 98966515908636) (lf 110511187435657) (lf 110511187435657)) (lf 828759099802173576) (lf 113812943986823) (lf 1666398938913718322)) (node (node (lf 10268876947) (lf 125356405981236) (lf 10268876947) (lf 10268876947)) (lf 106114751783081) (lf 13893165199) (lf 3416479)) (node (node (lf 120409073885339) (lf 16644751446) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 139103322218715) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (lf 55528894308389) (lf 1581121) (lf 909419)) (node (node (lf 112710479093893) (lf 12080021539) (lf 112710479093893) (lf 112710479093893)) (lf 1053944579064430754) (lf 936859236700815496) (lf 8523833435)) (node (node (lf 47830433718291) (lf 15772074038) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 15101206735) (lf 3277077)) (node (node (lf 103914654638229) (lf 15772467302) (lf 103914654638229) (lf 103914654638229)) (lf 1548349) (lf 53332690034775) (lf 3227975))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (lf 8412526037914533249156) (lf 9445602264933595545760) (lf 9298226494919463764140)) (node (node (lf 44533509398537) (lf 15302156388) (lf 44533509398537) (lf 44533509398537)) (lf 15906218149) (lf 1679437) (lf 2089087)) (node (node (lf 118207768879239) (lf 13422362691) (lf 118207768879239) (lf 118207768879239)) (lf 103915996881045) (lf 1802436) (lf 3490077)) (node (lf 14966513807) (lf 95509714830349899919622172) (lf 14967070935) (lf 3408215))) (node (node (node (lf 40134926016521) (lf 105563317338136) (lf 40134926016521) (lf 40134926016521)) (lf 127005338427527) (lf 15369576645) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 14832738445) (lf 17249050817)) (node (node (lf 88520954929289) (lf 17046683715) (lf 88520954929289) (lf 88520954929289)) (lf 101717107974297) (lf 104576584825608357357961242) (lf 3457327)) (node (lf 53330676293657) (lf 139100905906333) (lf 1153045214564942032) (lf 3490145)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (lf 123705863905425) (lf 140200686117051) (lf 6912794663)) (node (node (lf 7379382255801213173892) (lf 13087506460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 876591) (lf 118211393151111) (lf 2039991)) (node (node (lf 86321931657349) (lf 16644472884) (lf 86321931657349) (lf 86321931657349)) (lf 12953460911) (lf 8781650092566125265038) (lf 3383707)) (node (node (lf 981886983818403986) (lf 126458870415456) (lf 981886983818403986) (lf 981886983818403986)) (lf 9150449853405433594008) (lf 139103053766813) (lf 3211583))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 88255274378863047984037892) (lf 11806208975238779502624) (lf 1958123)) (node (node (lf 918828892453707908) (lf 12885426211) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288702989) (lf 647245) (lf 1711436586065690716)) (node (node (lf 47832446984211) (lf 12885450816) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 14027432137) (lf 3277079)) (node (node (lf 8117288054694580748428) (lf 2031723) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33539064504349) (lf 69825498701903) (lf 3539273))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 30239321546759) (lf 1597507) (lf 69826438094895)) (node (node (lf 82209907429036952849072136) (lf 2031651) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8707709976289488437388) (lf 5436448781) (lf 1720444884026638398)) (node (node (lf 14429642887) (lf 15033172035) (lf 14429642887) (lf 14429642887)) (lf 103366241058964) (lf 14765555860) (lf 3227941)) (node (lf 999903581619568782) (lf 103916399665309) (lf 9371954918371161194702) (lf 3539287))) (node (node (node (lf 92918464454791) (lf 117657945423896) (lf 92918464454791) (lf 92918464454791)) (lf 8486322021408760414342) (lf 13758931077) (lf 17248919729)) (node (node (lf 1220629) (lf 11275165736) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 5436465223) (lf 141303956119745)) (node (node (lf 720660063086346376) (lf 125357748158536) (lf 720660063086346376) (lf 720660063086346376)) (lf 136902151184567) (lf 122060556427418) (lf 3326257)) (node (lf 10805813393) (lf 9298023808194401632412) (lf 1153045214564843680) (lf 3375461))))) (node (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (lf 15100813465) (lf 69823350956091) (lf 7315693605)) (node (node (lf 84122371432581) (lf 15771828248) (lf 84122371432581) (lf 84122371432581)) (lf 97318121808009) (lf 56630687899719) (lf 1153052362329948336)) (node (node (lf 29139004497941) (lf 100067638165556) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 7449731087) (lf 3195139)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 68725987057741) (lf 3506485))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (lf 417827) (lf 17114341567) (lf 6913040457)) (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 8486430125394151096454) (lf 1892535)) (node (node (lf 99516339626117) (lf 13087719478) (lf 99516339626117) (lf 99516339626117)) (lf 12953460909) (lf 44535388905489) (lf 3293455)) (node (node (lf 85837127663781805736280076) (lf 139653010145376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4228341787) (lf 123709890863261) (lf 3440961))) (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (lf 125906229469349) (lf 141300197744825) (lf 13429720636300764741676)) (node (node (lf 13892722831) (lf 13422362659) (lf 13892722831) (lf 13892722831)) (lf 7315365933) (lf 1679555) (lf 141304224522429)) (node (node (lf 10268893331) (lf 125357211287616) (lf 10268893331) (lf 10268893331)) (lf 1387141674136125460) (lf 123709085524113) (lf 3490073)) (node (node (lf 14966595739) (lf 17047576702) (lf 14966595739) (lf 14966595739)) (lf 35738221912093) (lf 140202833862875) (lf 3293515))) (node (node (node (lf 40133852209159) (lf 139647641436176) (lf 40133852209159) (lf 40133852209159)) (lf 100617059377319) (lf 1614019) (lf 16040911023)) (node (node (lf 7674638247921714299016) (lf 17046986878) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243495) (lf 14027432133) (lf 141304358969569)) (node (node (lf 10330320810210796666888) (lf 15436636262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396149973036711958) (lf 1540278906820018198) (lf 3326247)) (node (lf 35736342732825) (lf 139101174472885) (lf 1585320401457348640) (lf 3342685)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 69823216705591) (lf 15839568036)) (node (node (lf 110511187370117) (lf 10469269532) (lf 110511187370117) (lf 110511187370117)) (lf 828759099802173604) (lf 98531217785703672605851654) (lf 1007667)) (node (node (lf 10182836931262867980292) (lf 109963242962996) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 35737416605713) (lf 14027448463) (lf 3293443)) (node (node (lf 10537361555) (lf 126458199326806) (lf 10537361555) (lf 10537361555)) (lf 136901614280857) (lf 12839366271999406604316) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 17114325175) (lf 197918938923048)) (node (node (lf 112710479126669) (lf 139648446742556) (lf 112710479126669) (lf 112710479126669)) (lf 1925295) (lf 12101424440460528091144) (lf 8523849851)) (node (node (lf 6641530511650192507012) (lf 125356540198966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879653521) (lf 123709085573321) (lf 3490067)) (node (node (lf 103914386186381) (lf 138553766936676) (lf 103914386186381) (lf 103914386186381)) (lf 12685107355) (lf 16980353181) (lf 3547567))) (node (node (node (lf 10134560903) (lf 98965710602256) (lf 10134560903) (lf 10134560903)) (lf 125906229436549) (lf 141300197728433) (lf 16980484301)) (node (node (lf 927837190414786694) (lf 15033172003) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 1925327) (lf 140754468700348)) (node (node (lf 12282175639) (lf 16644571200) (lf 12282175639) (lf 12282175639)) (lf 103916265447589) (lf 5839151123) (lf 3326235)) (node (lf 10403111055) (lf 68723570810925) (lf 140202833862863) (lf 3211601))) (node (node (node (lf 40134925950981) (lf 92369177608216) (lf 40134925950981) (lf 40134925950981)) (lf 127004935774343) (lf 11953832472922519257092) (lf 140203773452495)) (node (node (lf 1543675923) (lf 11274838056) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 15906480325) (lf 141304224751841)) (node (node (lf 1261025489527668744) (lf 2031811) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 855785096552431766) (lf 1794139) (lf 3260715)) (node (lf 53330676293661) (lf 103915996946589) (lf 123710025113761) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 11732696719070832541742) (lf 1892455)) (node (node (lf 110512261177481) (lf 100066027552796) (lf 110512261177481) (lf 110512261177481)) (lf 828759099802157192) (lf 118210990497927) (lf 2089209)) (node (node (lf 99516339626131) (lf 126455917625396) (lf 99516339626131) (lf 99516339626131)) (lf 97318524493969) (lf 16040845519) (lf 3449251)) (node (node (lf 12550627475) (lf 138552827412566) (lf 12550627475) (lf 12550627475)) (lf 136901614182553) (lf 123709890977949) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 35738356260913) (lf 876643)) (node (node (lf 112711552966797) (lf 12080930868) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 110514207752328) (lf 8523833403)) (node (node (lf 30238247673863) (lf 16644489270) (lf 30238247673863) (lf 30238247673863)) (lf 3959857203) (lf 123709085573265) (lf 3293461)) (node (node (lf 121508719763613) (lf 16644882534) (lf 121508719763613) (lf 121508719763613)) (lf 35738222026805) (lf 69825498701915) (lf 3375433))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 8412526040113556504708) (lf 9445602264933595480224) (lf 1957999)) (node (node (lf 82208726765350394861289480) (lf 15435874339) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12684992653) (lf 5436448837) (lf 1720444884832075870)) (node (node (lf 12282159251) (lf 13423370312) (lf 12282159251) (lf 12282159251)) (lf 103366442524836) (lf 1802388) (lf 3522845)) (node (lf 855771900466610318) (lf 106115557187765) (lf 17114587355) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 10201096216) (lf 40134926082057) (lf 40134926082057)) (lf 127005875298439) (lf 13490495621) (lf 17248936173)) (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 15906480269) (lf 141304224555201)) (node (node (lf 101715631349909) (lf 17047249022) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297269) (lf 14967087323) (lf 3178801)) (node (lf 53330676293649) (lf 7084401006900703232156) (lf 1013431976714698912) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (lf 123708011454617) (lf 106115691372719) (lf 61029808365607)) (node (node (lf 7379454313395251101828) (lf 109961632350236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 876603) (lf 127007486173319) (lf 2089191)) (node (node (lf 10537345173) (lf 138550545711156) (lf 10537345173) (lf 10537345173)) (lf 11879702673) (lf 1712209) (lf 3178761)) (node (node (lf 1286173) (lf 15033262176) (lf 1286173) (lf 1286173)) (lf 9150418326558640242840) (lf 15101305037) (lf 3277119))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 1441187619047604256) (lf 1941613)) (node (node (lf 1216014783430647814) (lf 12886237248) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7315267629) (lf 745549) (lf 1711436586065690684)) (node (node (lf 47832446984199) (lf 13087801408) (lf 47832446984199) (lf 47832446984199)) (lf 92484965266054652776169490) (lf 114912724066449) (lf 3375385)) (node (node (lf 8117414157133615939732) (lf 2031851) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 69825364451415) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 125353990062096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540153895) (lf 565315) (lf 13503516619794991923246)) (node (node (lf 82209907429036952849055752) (lf 2031779) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1433647) (lf 6241755205) (lf 1153061708313116862)) (node (node (lf 14429905047) (lf 15033983072) (lf 14429905047) (lf 14429905047)) (lf 846777897163456660) (lf 1761367) (lf 3309861)) (node (lf 999903581619536014) (lf 139100906021045) (lf 1843297) (lf 3359067))) (node (node (node (lf 110510650499207) (lf 123155503644696) (lf 110510650499207) (lf 110510650499207)) (lf 8486322024707295297670) (lf 15369543813) (lf 17248690353)) (node (node (lf 15944596496403) (lf 15771959336) (lf 15944596496403) (lf 15944596496403)) (lf 12819226767) (lf 6376005711) (lf 17248821441)) (node (node (lf 828750302635278484) (lf 126457259802696) (lf 828750302635278484) (lf 828750302635278484)) (lf 101717107875993) (lf 1810525) (lf 3309875)) (node (lf 12953329821) (lf 9298010295745849426076) (lf 1153045214430625952) (lf 3391845))))) (node (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 12953329809) (lf 35738356211759) (lf 13134568224772871192612)) (node (node (lf 92918464454789) (lf 16644243480) (lf 92918464454789) (lf 92918464454789)) (lf 101716168319113) (lf 47833655336967) (lf 140753461969072)) (node (node (lf 29138736029701) (lf 105565196386356) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622121) (lf 14027448519) (lf 3227907)) (node (node (lf 1270046982634954770) (lf 139651399532616) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 136902151184565) (lf 53332555702301) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (lf 811043) (lf 12819325111) (lf 6913040425)) (node (node (lf 95117487743109) (lf 15771861020) (lf 95117487743109) (lf 95117487743109)) (lf 1925293) (lf 8486466157489704943750) (lf 1761463)) (node (node (lf 10537312389) (lf 109963377180726) (lf 10537312389) (lf 10537312389)) (lf 11879686289) (lf 53331750395921) (lf 3326223)) (node (node (lf 85837127663781805736230924) (lf 126459138850916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8254873627) (lf 139103322218653) (lf 3473729))) (node (node (node (lf 2617434119) (lf 85771570872336) (lf 2617434119) (lf 2617434119)) (lf 125905424130181) (lf 106115557171377) (lf 16980484325)) (node (node (lf 11745222791) (lf 13423108168) (lf 11745222791) (lf 11745222791)) (lf 11879686309) (lf 1794253) (lf 139104127525053)) (node (node (lf 100615582834835) (lf 126456722931776) (lf 100615582834835) (lf 100615582834835)) (lf 1387137825643986964) (lf 14027399313) (lf 3522841)) (node (node (lf 10805764239) (lf 16913465468) (lf 10805764239) (lf 10805764239)) (lf 68723839311917) (lf 15101321435) (lf 3342667))) (node (node (node (lf 13745036271621) (lf 85772107743256) (lf 13745036271621) (lf 13745036271621)) (lf 96218610196615) (lf 1630403) (lf 17114718415)) (node (node (lf 7674638256168252850316) (lf 98967321215016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3154436111) (lf 14832771277) (lf 17249067233)) (node (node (lf 1261025489527685140) (lf 876611) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1396146124410372118) (lf 1540282755446259734) (lf 3162411)) (node (lf 53328528777241) (lf 106115557073053) (lf 12986944728738600452128) (lf 3211615)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 106113677893785) (lf 69823216672815) (lf 15369535652)) (node (node (lf 110512261111941) (lf 10940022812) (lf 110512261111941) (lf 110512261111941)) (lf 792726454291169416) (lf 118211393167559) (lf 811091)) (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 14966972615) (lf 3326211)) (node (node (lf 12550643867) (lf 14362173526) (lf 12550643867) (lf 12550643867)) (lf 106115288604825) (lf 12839492372788972978204) (lf 3473719))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 17114325167) (lf 1925227)) (node (node (lf 112711552868493) (lf 11274616867) (lf 112711552868493) (lf 112711552868493)) (lf 1532067) (lf 114912455614601) (lf 8389615707)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 14027448521) (lf 3178773)) (node (node (lf 121506572230797) (lf 139653278580836) (lf 121506572230797) (lf 121506572230797)) (lf 12819325083) (lf 9298167940976811278492) (lf 3227973))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 6641602578041397330052) (lf 7121298999747529801888) (lf 16980484269)) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (lf 12684992677) (lf 1794243) (lf 139104060407996)) (node (node (lf 14429659287) (lf 138551351017536) (lf 14429659287) (lf 14429659287)) (lf 103916265447573) (lf 12470404365078690807826) (lf 3391773)) (node (lf 12819062935) (lf 68723570810909) (lf 15101321423) (lf 3342675))) (node (node (node (lf 22541666230281) (lf 98966247473176) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360903) (lf 13758963909) (lf 131407143362735)) (node (node (lf 1812127763) (lf 13087604776) (lf 1812127763) (lf 1812127763)) (lf 91277957943850287122137102) (lf 13758931085) (lf 141304224751809)) (node (node (lf 88520954929301) (lf 16912449603) (lf 88520954929301) (lf 88520954929301)) (lf 106115288719541) (lf 6376104027) (lf 3309867)) (node (lf 35736342700049) (lf 139100905971885) (lf 141302345474209) (lf 3440993)))) (node (node (node (node (lf 873787397950718084) (lf 3309935) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454621) (lf 106115691405495) (lf 7449927779)) (node (node (lf 110512261243017) (lf 105563585773596) (lf 110512261243017) (lf 110512261243017)) (lf 385069) (lf 127007083520135) (lf 2040039)) (node (node (lf 10537312403) (lf 12080472116) (lf 10537312403) (lf 10537312403)) (lf 11879702697) (lf 14966972559) (lf 3514795)) (node (node (lf 14698111123) (lf 139652339056726) (lf 14698111123) (lf 14698111123)) (lf 7084382990303170461848) (lf 16980353243) (lf 3277117))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (lf 55528894275589) (lf 1441187619047702576) (lf 1007723)) (node (node (lf 918828891648401540) (lf 12214255651) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288703013) (lf 114362699792520) (lf 2072701)) (node (node (lf 47830433718279) (lf 138550679928886) (lf 47830433718279) (lf 47830433718279)) (lf 3557187603) (lf 14027448465) (lf 3326229)) (node (node (lf 121508719730829) (lf 138553901154406) (lf 121508719730829) (lf 121508719730829)) (lf 35738222026781) (lf 53332690001999) (lf 3424585))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 9445602264933327044768) (lf 69826438291535)) (node (node (lf 82209907356971112272592904) (lf 15436374118) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906349229) (lf 6241787981) (lf 1720444884832075838)) (node (node (lf 14429642899) (lf 14362001475) (lf 14429642899) (lf 14429642899)) (lf 103366442524820) (lf 1605780) (lf 3293473)) (node (lf 999887088542466190) (lf 106115557187741) (lf 14967038159) (lf 3473751))) (node (node (node (lf 79791760605864921497911300) (lf 13087473688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6715398561535624495238) (lf 125907571875973) (lf 16040960209)) (node (node (lf 10403111059) (lf 125355600674856) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 8707854109071898083468) (lf 17249018081)) (node (node (lf 101715094446217) (lf 117661166649416) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719529) (lf 14832853147) (lf 3211569)) (node (lf 10625612834976674545680) (lf 9298023808194401697964) (lf 1153045214564941984) (lf 3539297)))) (node (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (lf 123708011454609) (lf 12953575607) (lf 61029808136231)) (node (node (lf 7379454317793297612932) (lf 117658213859356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10994736881380318609442) (lf 127008023044231) (lf 2089175)) (node (node (lf 99516071190661) (lf 139650057355316) (lf 99516071190661) (lf 99516071190661)) (lf 97318390276241) (lf 53331750412361) (lf 3211529)) (node (node (lf 51129505521685) (lf 15772418144) (lf 51129505521685) (lf 51129505521685)) (lf 9150449853405433495704) (lf 16980386013) (lf 3350935))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 1441187618913386528) (lf 68726792429645)) (node (node (lf 9731956871) (lf 548899) (lf 9731956871) (lf 9731956871)) (lf 4094009381) (lf 745551) (lf 1711436586065559612)) (node (node (lf 10256632912558071889926) (lf 109964048269376) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1482805) (lf 15101206733) (lf 3408153)) (node (node (lf 8117414157133615939724) (lf 16912449643) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221977645) (lf 69825364418639) (lf 3195211))) (node (node (node (lf 1122313) (lf 126453501706256) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 581699) (lf 13503584176538449985582)) (node (node (lf 97317584773257) (lf 16912449571) (lf 97317584773257) (lf 97317584773257)) (lf 3288719399) (lf 5167947789) (lf 17249067261)) (node (node (lf 1253401) (lf 15301640259) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 47834326425623) (lf 3211559)) (node (lf 999903581216882830) (lf 139100906021021) (lf 53332690051153) (lf 3178845))) (node (node (node (lf 92919001325703) (lf 125354526933016) (lf 92919001325703) (lf 92919001325703)) (lf 1384489) (lf 8412634141899923931268) (lf 140753462198480)) (node (node (lf 29138736029715) (lf 16644374568) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 7449747535) (lf 9482770506747171569856)) (node (node (lf 828746454143238280) (lf 13422649416) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614297257) (lf 68725987057755) (lf 3375413)) (node (lf 15100813469) (lf 9298023808193998979228) (lf 6913040483) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15824e6c4850ac1 0x22a24e7c4890b6e 0xecc1e086cf0b5a 0x1d0441287ee93a3) (w 0xd724eac5e513a7 0x926092824907da 0xaca4ebc6ad0db1 0x1b6220dc41b0846)) (q (w 0x20bc3fe49d98d16 0x1c6c3e885668ffb 0x27760b589db8e7a 0x1f42277c4ef016d) (w 0x20ec3c449df9076 0xd944f1c73d13c3 0x20b24f2c33302ce 0x27a63f689e7905e))) (q (q (w 0x16144f5c5e50d76 0x9641b149ed8c7e 0x1dac11d829f081e 0x1c1c38187090eb2) (w 0x11fa4f7c0030e02 0x154c2aa86470072 0x277c39e49f18d92 0xd924fac56313e7)) (q (w 0x1e444fbc6d90d1a 0x1f6438a8717107e 0xc3c47f49f98faa 0x27ee03c807f10c2) (w 0x27f62e785c709a1 0xd924ffc6910ac5 0x20ec41c4a018666 0x5a502c82b1407)))) (q (q (q (w 0x15aa503c1450296 0x155a504c5c9091e 0x28360958a0b88ea 0xf04507c1050689) (w 0xe544754a118d22 0x10841594a13929a 0x80c0c04a158832 0x1d3a50cc38f142f)) (q (w 0x28763f68a1b905e 0x1552370c6e10d99 0x82c4a64a1f8246 0x20943a84a219342) (w 0x20bc3d147518f06 0x284a3a7c74f1447 0xe443554a258726 0x28a641487be944f))) (q (q (w 0x284c512838f11fd 0x28962a185f29427 0x20e4515c83b0fd5 0x1a4a517c5e9145b) (w 0x23fa40ec71b103a 0x1e0a518c389071a 0x28644a14783904a 0x28660c0820511ea)) (q (w 0x182a519c9e10efd 0x1f4251ac4730c8e 0x28ae2b087d19456 0x1ea43f9c7f50fe5) (w 0x10ec51cc5e9146f 0x28f651187809477 0xe9e2b883a70315 0x21b44398391110d))))) (q (q (q (q (w 0x1a2c36a45719426 0x29062378552947f 0x28c447383951235 0x290e24a856a9463) (w 0x1aaa522c4090db1 0x167c2f94a478716 0x292e41d87a09493 0x4fa3a4c8290e91)) (q (w 0x27843d0413f8e72 0x293e0fc81d4949b 0x502528c1231125 0xb9c1b147398e72) (w 0x11bc2ad42e785d6 0x29560fc81d694a7 0xd0252bc5430bf9 0x1b5420a43418666))) (q (q (w 0x265a52cc68d066a 0x297634a8a5b8d32 0x246a52fc12311cd 0x191c3684a618246) (w 0x1d4e38b875294c7 0xa52532c123123d 0x1fa43e24a67848a 0x29a614f84c10ede)) (q (w 0x5a535c11906ad 0x125400b4a6d8232 0x80c212845694df 0xa7c388877094e3) (w 0x29ce4ec85608ee3 0x5ea53ac3f10d99 0x4745284a7783f2 0x29e62d6855494a3)))) (q (q (q (w 0x29ee25a84e5096d 0x5a53ec82f0f01 0x1e124b6c8dd12da 0x45c2ad4a7f8fea) (w 0x17a2540c46f0b56 0x9941b64a838b72 0x292e5258838950b 0x29ba543ca3d087d)) (q (w 0xcac14a4a6f88ce 0x8a411582909513 0x2a36108817a9517 0x15aa547c2cd0565) (w 0x20ec4034a918b96 0x2a4e35986d8900f 0x17ca54ac0f503a9 0x1dbc14f4a978b46))) (q (q (w 0x8142e885fa8edf 0x2a6e276867e9533 0x143c2ba84eb09a1 0x158a54ec5fb0bfa) (w 0x25645034a9f93b2 0x69a503c14f1196 0x1a9c45c4aa18b12 0x2a9619582929547)) (q (w 0xd9a553ca4d0871 0x20c2554c71b0f12 0x1afc1a287838f06 0x2aae0828589079e) (w 0x29b2556c7830d7d 0x162435f4a6d8256 0x2ac62d58a52955f 0x10fa559c09302f5)))))) (q (q (q (q (q (w 0x20aa55ac30503c2 0x102435f836313c2 0xdd44384ab78d5a 0xe344824ab990de) (w 0xd8a55ccab90702 0x1e8421c4abb8812 0x10245538362957b 0x288e511882c957f)) (q (w 0x46c0c14ac18872 0x2b162bc85da9587 0x2b1e0ee81d50a1e 0x20da564c4730c1d) (w 0x12e2565c6bf0e32 0xd0a566c46f0a76 0x2b3e1e78589155a 0x19742608a291021))) (q (q (w 0x20fc3ec8a7295a3 0x1e343c887150e2e 0x1c5620485b906c6 0x20fc38bc8250fa9) (w 0x1a4452285610fab 0x1c562dc87150d1a 0x1fbc3dbc8250f6d 0x20fc412878c8fdf)) (q (w 0x29ce36c83630f1b 0x1c1a422c0731089 0x2b4e001876b1046 0xf761ee83ef0565) (w 0x2b56389882d0d7d 0x17ac56bc9e90d7d 0x2b6e199834295b3 0x15ea56ec5b90ac1)))) (q (q (q (w 0x10f256fc1910b36 0xccc1b14ae18812 0xf7c1f982b295c7 0xfce51686d887bf) (w 0x7740eb83af0861 0x1c3e388870e8863 0x914306867b0529 0x1fcc2f147118716)) (q (w 0x1f663fa87d895cb 0x4541ab4ae78f22 0x2bae2048ae295d3 0x1afa576c40914e5) (w 0x27a42f54aef8d5a 0x2bc620b845293d3 0x10e2579c82b0d7d 0x2bde2f28af5946e))) (q (q (w 0x1152515ca2b0bc9 0x2b0435f4af98766 0x2bf651e843895f7 0x2b5c2f24aff868a) (w 0x1a1c166867e9603 0x2c0e3e885e4859b 0x2c1633f82cd0ca5 0x10fc583ca230d79)) (q (w 0x2b9c1b34b098786 0x4e419985671617 0x1d1e38c8746961b 0x116422b83e71429) (w 0x1c1c0014b0f83fa 0x13a432947078e12 0x762384c6810d0e 0x1bc0b54b11831e))))) (q (q (q (q (w 0x2c5631e86829627 0x12b23c9c7190f25 0x6fa3f7c5eb0fde 0x1c643c34b17831e) (w 0x1e1e569829e8e33 0xa7a569c5290fdd 0x1f04260476b8ed6 0x2c661ea82b28f83)) (q (w 0xfb61f683db0565 0x271258dca230d85 0x1bac4e54b1d8dc6 0x6442bd4b1f8dc6) (w 0x1cfa591c5d51643 0xd5a592c781105e 0x206c3dc4b27859e 0x29123a1c7430f73))) (q (q (w 0x20e455d8b298d1a 0x17a43f5871b0f12 0x1e9421e471b83e6 0x1d4038884a8f13) (w 0x2cae4e985ea9073 0x79c44b4b2d82da 0x1a3436c4b2f83e6 0x278e4f1816a9663)) (q (w 0x1c0638187010005 0x1792381c18d03b1 0x2c2c2b24b3383ce 0x10e259ac1390666) (w 0x20943a04b378792 0x59c59cc7a50e83 0x16e45818adc9677 0x2cfe035816c967b)))) (q (q (q (w 0x15525a0c33306cd 0x2d1607d8b438afa 0x183a5a3c7eb0bc9 0x1a442b24b4988fa) (w 0x10fc59c816a9697 0x2d3e03a816a969b 0x2bea565cacb0f55 0x5b25a8c6ad0812)) (q (w 0x2a9c5714b53820e 0x2d5e37c894e96ab 0x39a5acc18d0379 0x1a3435f4b5b8156) (w 0x1e044168b5d868a 0x1e063f687138e26 0x2c52416c3c316a9 0x29fc1a24b55860a))) (q (q (w 0x2c40e04a7f8e8a 0x159c3e885e88163 0x2d8619380e696bf 0x240a5b1c47d0ab5) (w 0x3e25b2c8f30b72 0x2da608b8b67831a 0x2d7641a878516b9 0x38a5b5ca370bd5)) (q (w 0x6440de4b6d810a 0x2dc61ca86aa96df 0x178a57ecafd0685 0x28a43f34b738a46) (w 0x2945b647e78982 0xfde1d683f69453 0x3325b6c1bb0592 0x25c0c14b7585f2))))))) (q (q (q (q (q (q (w 0x75a5bcc39516ef 0xc3c21f4b7b831a 0xdac573856496fb 0x2b9e1f08b1886d7) (w 0xffa58cc2cf07f5 0xd121fcc3f9054a 0x29341b443ff9466 0x172c2fa4b7f887a)) (q (w 0x2e0e30689ae9703 0x17d25c2c5a11159 0x1bdc4d24b878a0e 0x2cee59d843e9713) (w 0x2e2e1e481e5087d 0x1a025bcc1f916f1 0x2b9a274c68709d2 0x2e3622b84530632))) (q (q (w 0x7025c7c0c301d1 0x1bc42b4b918156 0xf9c1594b9380ea 0x9441aa4b9587ae) (w 0x1bec3554b97854a 0x195c32c8a689733 0x29b62338a6c9737 0xd625cec04f0301)) (q (w 0x2e7e08f8183005e 0x115a5d0c6910ad1 0x10745ca4ba38636 0x2bc25d2c45708b2) (w 0xc9418d82b3172a 0x48c1ac4af1974a 0x2e9e29c85fc974b 0x20943ff4ba98b46)))) (q (q (q (w 0x242c48c89fc8fff 0x11641928a14904b 0x206c40449fd88a6 0x2eae29985fa9013) (w 0x17ea5d6c5cb0bf5 0x17f25d7c5330b92 0x2345614bb18b4a 0x200640d88009767)) (q (w 0x2ed60c0802d02f9 0x60c5dbc0310aad 0x15f42ad4bb98242 0x2ef6018855a9777) (w 0x2c625dfc6f70d55 0x2c661ac83570756 0x2b9c50a82f108ad 0xc8c50a4bc187c2))) (q (q (w 0xc0a5e1c45308b2 0x2f0450a83190186 0x2f065e183e115ce 0x105c20e83250565) (w 0xec220bc45308b2 0x167c3684bc5831e 0x2f260c781bc978f 0x1b2a5cec0571739)) (q (w 0x48c2ab4bcb8c8e 0x2f3e41e86d6979b 0xa5e8c5430d0d 0x170c2b5470f8e1e) (w 0x2f5606181dc97a7 0xfea5ebc0bf01d1 0x9341ac4bd98556 0x2f7652586da97b7))))) (q (q (q (q (w 0x1eaa593cb2706b1 0x152407547ab8f5a 0xce01981c097bf 0xd642ab847304a1) (w 0x2f8e2a184b697c3 0x2f961058a1508ad 0x15525f3c2291749 0x11c43054be98b3e)) (q (w 0x16c42fb44718c92 0xfa41ec82b297d7 0xa8415583fc97db 0x2fbe0a6817c87fb) (w 0x22525f8c6ad0dad 0x22925f9c9370792 0x22725fac9b70792 0x11625fbc9850792))) (q (q (w 0x13ba5fcc3e1064a 0x14c5ba44ef806a 0x9ee115827a80a7 0x129a339c63b0ce5) (w 0x119c25044a788ce 0x129623384a48943 0x11fa251c4670945 0x8ac13b447f88ca)) (q (w 0x9f6115827c84ef 0x194a13cc22b04f1 0x8a412846538c72 0x93e114824e84a3) (w 0x952129c22904a5 0x18c432242558452 0x98e11182628c8b 0x153a19ec2250679)))) (q (q (q (w 0x117c246454f88c2 0x8e61108238891b 0x11b232fc6330cbd 0x18cc32e446d88ba) (w 0x180631a86008cbb 0x28a211dc2210475 0x119454e4a29841a 0x2dd61578b96953b)) (q (w 0x27c25cbc2071785 0x18cc5cd49f1899e 0x2f061038bc09737 0x27ba52cc33314b1) (w 0x1c3400149ef8442 0x1c1638280028e1b 0x3c2001c70b0005 0x1d9c14f40f18e5a))) (q (q (w 0x1cb63b4829e8e17 0xbba14fc76d053d 0x1df419e42ef8ee6 0xea63ca83a8867b) (w 0x13023b3c7bd0981 0x1f0c26047698f7e 0x1dce3e284c08edb 0x138a260c7c70981)) (q (w 0x1f3c2a744e38f92 0x15ce3ee85728a9f 0x1a4a300c7f90c01 0x2084349477d903e) (w 0x15ce41d85728d27 0x138a1d4c82f0751 0x20bc3be44e3905e 0x1ca640d87288efb)))))) (q (q (q (q (q (w 0x1d12177c81b05dd 0x1fd407847458fea 0x1d563d6875481e3 0x1e62395c7ad0e55) (w 0x209c3854795904e 0x1d9e41387668e17 0x1cb2382c8290e09 0x20a43b4472d9052)) (q (w 0x1c8641187208ed3 0x1d6a398c8230e61 0x208c3b0475b9046 0x1e6641187ae8ec3) (w 0xa3d6c8230f65 0x205414f4003902a 0x1db640a876c853f 0x1cd2392c7e90e49))) (q (q (w 0x1fa43a547358fd2 0x1d5e3f487568e97 0x1c323d7c7e90fc5 0x1fa43b9470d8fd2) (w 0x1c9e3cf87268ee7 0x1d923a6c79f0e99 0x1e7c39b47658f3e 0x1dee3cf877a8e6f)) (q (w 0x5a264c4c9002d 0x116c00b446588ca 0x119e233801688b7 0x5a262c4c5002d) (w 0x23bc00b44cf899e 0x1ece4b080168f3f 0x5a3dec955002d 0x25c400b47bf927a)))) (q (q (q (w 0x1f164ba80168f87 0x5a3e3c959002d 0x259400b47c9924a 0x1f7643b80168f9f) (w 0x5a3f1c95d002d 0x215400b47e99216 0x5e44d80168feb 0x134200ac01509a1)) (q (w 0x2c26847f99186 0x4600884d08017 0x116a268c8d90ff1 0x89c300445b9182) (w 0x1806458879e844f 0x1ef23cfc8d30f65 0x22f43df47b3918e 0x1efe47087c28f7b))) (q (q (w 0x1f1a3e1c8e50f89 0x22e43e447c59196 0x1f2646b87ce8f8f 0x1f8a3e7c86b0fb9) (w 0x22d43f447dd919e 0x1fa642487f48fc7 0x27c200bc88f002d 0xcd43c347f5898e)) (q (w 0x11cc25c4787866e 0xbc12847f98a86 0x25b240ac359164e 0x26f40058011002a) (w 0x210c3c983649037 0x20861228358903f 0x208e2e285cd0021 0x1c1a413c2d70d99))))) (q (q (q (q (w 0x158c2b3854d090e 0x28c29284e29053 0x11ae31f858b08d6 0x224a271c24306b1) (w 0x17ca292c3c30792 0x51c300482f8a66 0x108c22b483b82a2 0x215654383429093)) (q (w 0x1b3220ec41d08ad 0xdc1aa48778b5a 0x230e1ab8b751137 0xc8e19183190565) (w 0x2a4a46cc1310e0d 0x3bc0c448ef8b6a 0x2496081816c9217 0x3e249ec5d315bd))) (q (q (w 0x4544aac18d02ae 0x26f4191886092b3 0xc39d495d91ba 0x28b42f241438286) (w 0x259619d836492c3 0x1a9c49a49718262 0x27c62da85e492eb 0x1cca543c69106c9)) (q (w 0x16044f847338006 0x2a4e094855493e3 0x4ac22d4b758b5a 0x16a45204bc38232) (w 0x175c2e9881a97f7 0x2ffe07e870c97fb 0x2c00880150f79 0x300e34683629803)))) (q (q (q (w 0x1f0a602c25b06cd 0x301e4e2800b0022 0x226052808901d5 0x11525ebc07d17ad) (w 0x2ac0704c09884a 0x236609a88d89817 0x27da521c15b1485 0x1fdc3f587931406)) (q (w 0x18dc35e89be93ef 0xa7c3ce4c0d8c62 0x1552209c3a30826 0x18dc35d4c0f81f6) (w 0x304e2eb856a9823 0x12e260ac6b10d7d 0x2f5c4b64c1788ea 0x56c4b64c198112))) (q (q (w 0xb8c36b4c1b82ae 0xb7c6018c1d85c2 0x1ba46044c0385c2 0x307e38587749813) (w 0x1f2e29587670f95 0xa4236870f0f61 0xdbc1ab47b188ba 0x1dee3bd84c09843)) (q (w 0x1b0a608c6311821 0xee460a4c238572 0x436399810c982b 0x1de2399c1fd1811) (w 0x147c3e047798e0e 0x309e3278a14984b 0x30a620286b50db1 0x1b52615c6610db9)))))))) (q (q (q (q (q (q (q (w 0x30b62dd85e909fe 0x432617c4050871 0xec2324c3181da 0x54008879e9867) (w 0xaf46114c358016 0x30de09587be9847 0x3002619c2291865 0x204c32e4c019296)) (q (w 0x30e635a86d69027 0x30ee2ab84eb0b5d 0xfbc61ec64f0d95 0x31429b80e6987f) (w 0x198c24c851a9883 0x12662eb80c50a6e 0x119a28dc6df0d99 0x203c3224c43802a))) (q (q (w 0x206432e4c458ee6 0x11546138688988f 0x30be1dc8c2e984f 0x3126183830b0edd) (w 0x1f12625c6df187d 0x264400a800b0022 0xdbc20f8450989b 0x1e8450186d8989f)) (q (w 0x30660fd8c1898a3 0x22a220ac79d0829 0x1a8c4da479d8792 0x31564d5862718a7) (w 0x2c9c5f04c579326 0x10e25f0ca0d0232 0x314421c4c598f56 0x29a262dc3b718a3)))) (q (q (q (w 0x1e9421c4c299852 0x18ac4c14c5d8e82 0x5b2630c9ab18bf 0x280c36d4b399672) (w 0x2f765ee843c98c7 0x319660d8bfd0ad5 0x27845018b2906c9 0xf8c0948c209653)) (q (w 0x319e2d4881a9843 0x26d24f1c9e306d1 0x81c22a4c698c4e 0x1bcc3664c6b865e) (w 0x151c1038c2698db 0x1b52613c6f3065e 0x392637c6870caa 0x206a0e3c0eb038e))) (q (q (w 0x11fa638c52f0a76 0x31ce2aa855709d6 0x38a63ac0070232 0x31429b85af03f6) (w 0x2b045774c778996 0x25864b089d69583 0x11fa63cc6ad1601 0xf2457d4c7b8016)) (q (w 0x2c1c21c4afb8b12 0x16ec2da8772960f 0x16ec2da87c098fb 0x271400a8c0698ff) (w 0x318e63187ea980f 0x1792640c8430db5 0x15f42f24c83946e 0x2e3417f8ae6990b))))) (q (q (q (q (w 0xbfe1038b971782 0x17925c6c5270bd5 0xc6c1594bc18b12 0x8a41aa4325864a) (w 0x30fe61f841a990f 0x32260b689d30bd1 0x322e094812b002d 0x310e24784951885)) (q (w 0xd92646c31d01cd 0x1a34647c7a113c2 0xf2457d8c918872 0x3256511843e9927) (w 0x2ca2645c1191915 0x1d043c44b298812 0x1f42a384b68f13 0x32663138946992f))) (q (q (w 0xc42584c9b928a 0x1e8421e4c9d896e 0x155a64fc4091652 0x226c1ab4ca18232) (w 0x179451686d49137 0x329635686d49947 0x2c12653c69918ad 0x2b40e04ca98cce)) (q (w 0x19342d486c89957 0xc7406180e6995b 0x4a41f68356995f 0x32ce34d89289963) (w 0x263265ac0bf01c1 0xd3c2aa4cb78c4e 0x32da65cc6ab0d9a 0x32f64c58cbb8d2e)))) (q (q (q (w 0x11fa62bcca718ae 0x12042564ca789da 0x307e60f8310997f 0x3306203825f06c5) (w 0x2364661c26106cd 0x33163b7876b0e1a 0x331e074802b01cd 0xa4a664c30d087d)) (q (w 0xf0c35e4ccb84ae 0x333e2398250999b 0x17a2668c6f90d55 0x33560f88cd38a52) (w 0x39c074802b0175 0x23409081828057 0x173c29685fa99af 0x75c17e80cc99b3))) (q (q (w 0x1df441e40cd83b2 0x3376089817c99b7 0x60a66fc50f094d 0x1802670c08d023e) (w 0x1b22671c1450296 0x167c2ad4ce58de2 0x33a632386c899cf 0xf645f683250839)) (q (w 0x18fc3604417882e 0x33ae02884a4883b 0x158a676c6490d11 0x1f442b14cef8d16) (w 0x2b5441e47d18bca 0x16241e789d70d5a 0x33c63458b0095ab 0x60a20bc6f3082d)))))) (q (q (q (q (q (w 0x30c0ea4cf3810a 0x20ee042883a99eb 0x180267bc6e30d55 0x33e60a2814b010a) (w 0x80467dc14b0301 0x1340c14cfd80f2 0x1a2c3e84cff82fa 0x333a681cb011a03)) (q (w 0x1ba45384ccf88ea 0x27a64f486c294e3 0x34161ac8b2704a1 0x92e325824b0c19) (w 0x341e08d808502f1 0x34260aa81590c01 0x2c3a685c4850acd 0x1b821ebc3d70646))) (q (q (w 0x1792370c3eb0b5a 0x4dc38743f387e6 0x1f0426088290266 0xf5e1eb8b969a1b) (w 0x1a22687c4730aa5 0x152c3e84d118a86 0x34562bf85b31a27 0xf1c68bcc23087d)) (q (w 0x346e2a185fa9a33 0x214a68ec1390ac9 0x17da68fc16b00e2 0xe42aa4d218df6) (w 0x22c5614d238aa6 0x34960f385ea9587 0x1c4149832910a5 0x64444c4d2780be)))) (q (q (q (w 0x4140b34d29820a 0x34b60f981669a57 0xe2c0b5807511d9 0x34c64fc85689a5f) (w 0x1554699c0f508b5 0x27e269ac5771a46 0x1b7269bc5b90812 0x4846994d398cd2)) (q (w 0x34ee4ef8adc9a67 0x34f609384750ab5 0x1bc469fc5490bf1 0x102440e8abc9a83) (w 0x78437389730d5a 0x118c23085f50be6 0x5ea6a1c3c30666 0x32c0ee4d45810a))) (q (q (w 0x351608d8d448197 0xccc1e1881d15e5 0x2e1a579c46308c2 0x173436e4b878b92) (w 0x2c22d4d478cce 0x352e2998d49802a 0x2bba6a6c6e71531 0x80c0be4d4f8792)) (q (w 0x354e169824e9aa3 0x22626aac09702fd 0x14fc6a54d57831a 0x356623985569a97) (w 0x1b72065c5cf0195 0x176436e4d5b8ba2 0x16b43674d5d8cce 0x3d4093845a9abf))))) (q (q (q (q (w 0x2b742dc89f89ac3 0x358e230845f0272 0x358c6b2c69912ad 0x359e34a89730812) (w 0x116c6b4c59f1a45 0x35b631588ec9ad7 0x7e46b7c183072a 0x11d4018895f12a6)) (q (w 0x4842d6855b08fa 0x23b41ca817e9ae3 0x27841b2862b025e 0xccc1e084390f42) (w 0x257c4a9835b1212 0x11f423a80311866 0x10242ab845b0242 0x1a540f683ad12e6))) (q (q (w 0x4846b888990336 0x35ac4ad8d6710ea 0x25ac69a892308b6 0x1c45694d679276) (w 0x226a569c45d08be 0x1bbc3664d6b870e 0x25ac6b385ad07d6 0xd1c38c88049ae3)) (q (w 0x118c22e82330c0e 0x289c4768bcb12be 0x35ce37786cb0c7a 0x34744f9c9f302cd) (w 0x35de4ab81391aeb 0x35ce19981051ae5 0x21d41c9820308a5 0xebc6b589091ae6)))) (q (q (q (w 0x35c444c819b075a 0x248c22d8d670dde 0x1aaa6b3c96b1a6a 0xbcc5474d6b8726) (w 0x25a4460845308b2 0x35c61c98203151f 0x226408286991aed 0x2a3c48481e10352)) (q (w 0x21d4230845f06ae 0x27cc2b24a8f9ae2 0x27ce230845f03ce 0x27cc6b9c59f12b5) (w 0x22624f9c139020a 0x24246b289f30b5a 0x35c443a8a8f070e 0x1bbc36686cb032a))) (q (q (w 0x80455949f381ea 0x2ace34a8972951f 0x2cf6230845f167a 0x15f459e81ed1aad) (w 0xd143a881a2967b 0x155459e8d728ea3 0x24ec34c895701ea 0x256a4f9c9f3167b)) (q (w 0xe4c6a84d5797d2 0x3de07b80f5167a 0x1eac21c84091565 0x34743ed81e50766) (w 0x2cf6230845f1132 0x255c59e81b10aa9 0x35d259ec0f50d32 0x4e4230845f03ce))))))) (q (q (q (q (q (q (w 0x24246b281051aae 0x24ec1f583e51132 0x27cc07b8875167a 0x25ac4918d6701ea) (w 0xf3c082875081ef 0x13ac2ab49f38666 0x2cf661d855489d7 0x2cf2275c4eb0aa9)) (q (w 0x6144f989091786 0x256c0f3896f0b12 0x19943414bc39132 0x21d46998b3c9877) (w 0x35bc4a94bc39786 0x11f423a803112be 0x25ac2aa85570352 0x2aca699c45b1ac2))) (q (q (w 0xd0c38c883715de 0xcb40754d578786 0x2b4c42985eb0a3a 0x101c60f4d6783e6) (w 0x279c21c843f182a 0x359c3fb87ed0f56 0xe5c13f8d57046a 0x22fc19f83330786)) (q (w 0x2b4c491843312ce 0x35b2569c87503e6 0x6bc56989090716 0x11f44af80310352) (w 0x34cc4b785550afa 0x35842ab847512a6 0x248c69a80f71786 0x2b4e4ad845b12d6)))) (q (q (q (w 0x1eac21f83050529 0x8cc4768d670fee 0x242419983c31aae 0x257c4a98ad306ba) (w 0x11f423a80311866 0x15f40d881af0352 0x116c6b085550aae 0x34cc43a81f312de)) (q (w 0x34d44b580f71786 0xa3a569c95b1246 0x10fc12b822d060a 0xccc1e18b350686) (w 0x242412b8b349aaf 0x23b41c883570522 0x3594230845f0c56 0x254c2aa81b112be))) (q (q (w 0x11f423a80311866 0x3584569893b0aae 0x2f0c699887508b6 0x248c69a896b01ee) (w 0x1c643d58d5688b7 0x1f6c3a3816b00be 0x4e422f84611a3a 0x2f0c0c6845a95a7)) (q (w 0x116e07b8d351246 0x10e25e1c1f31275 0xc3c21e4d33991e 0x352e4b48d4a9aaf) (w 0x16842fb4a999532 0x29163568a449ac3 0x2bcc2be8d4b1a85 0x359e356838d1212))))) (q (q (q (q (w 0x2a625ccc3931731 0x291254cc9730dca 0x25cc6b6c6ad19b6 0x118c23085b10ba2) (w 0x359c54c4d6f8666 0x2efc1c689091ade 0x25ac07b896f08b6 0x24ea54cc9231a6a)) (q (w 0x116c4b58a991732 0x24ec1e48b509533 0x22644f98909070e 0x17cc0f081a90afa) (w 0x27ce37b81850bf6 0x258a6b3c1390ad1 0x117c6b34d718d2e 0x172c4ab4d6788c2))) (q (q (w 0x1f646bacd671ae7 0x118c23083330d26 0x35926bbc5b10d5a 0xe1c3554d799ace) (w 0x2104522893b1af7 0x35dc4848d790fb2 0x1a4a6bcc5b10dee 0x1ab423184610666)) (q (w 0x35f66a589f28d27 0x35f26bfc59d0ab5 0x34d407b896f1af2 0x248c22d8a9910ea) (w 0x25ac22d8bbf12d6 0x15aa07bc96b1566 0x242222dc15b0936 0x191c306449b870e)))) (q (q (q (w 0x34d60ff85f69533 0x2f0e69783871785 0x1aac366834f17d1 0x35e637b8d2f8b3e) (w 0x35f6323864d08fd 0x15e4284853f0021 0x7726c0c5f70bfa 0x5aa6c1c2050296)) (q (w 0x82468f4d8580e2 0x1d1c5d58d1f83c2 0x118422f8d1d0fb6 0x360c43a81390b9e) (w 0x66c2e780c9075e 0x15dc2ce85a10022 0x256c37b800d12d2 0x1d1c68f8d808337))) (q (q (w 0x117c09c8d1d0fb6 0x360268fc46112d2 0x25a468f8875040a 0x255c4ad86f70336) (w 0x27cc2d88d308337 0x2efc1c688750272 0x1024230845f0a86 0x15f42a18d4293e7)) (q (w 0x27cc4848d6f15e6 0x35dc43a49f38d5a 0x347e2a18b990bf6 0x82c68f8d7b1211) (w 0x12e24f9c9f31276 0x20410284b7153a 0x2a740e28a489a3f 0xe5c0418be30972)))))) (q (q (q (q (q (w 0x3dc4b485431a3e 0x25bc3558d2f0866 0x66c4a986f713e6 0x3dc34c895712b6) (w 0x15dc69041c59246 0x33645d480110af2 0x71449d4a498416 0x25a44f9896f1492)) (q (w 0x256c0cd89530dee 0x248c07b869912ae 0x126c49d419b9566 0x358c3ec84090d26) (w 0x716230845f1a3a 0x1024199825d14e5 0xe5449d890911da 0x71443a8393071a))) (q (q (w 0x1aac55985b90d5a 0x97459a449b92de 0xe44484887511da 0x118422f83870726) (w 0x189c51a895e8d27 0x358c43a839511da 0x25cc349893b0812 0x34724f9c6ab0d2a)) (q (w 0x126a51ac46108be 0x248c34c895713e6 0x126e0cd869712c6 0x118422f8add1565) (w 0x7cc09c816a9493 0x1a4c1ca893b10ea 0x195431082570526 0x214c196807b0d0e)))) (q (q (q (w 0x117c28e84ab0a52 0x20243ed874708c6 0x2b4a68fca490fae 0x24ec484887503e6) (w 0xa4c349838b072a 0x191c310896f04ae 0x117c34386890caa 0x2a0c4b9469388c6)) (q (w 0x214c49d81f50d2a 0x24ea541c32d0656 0xeb41d78aeb08a2 0x91412082b31212) (w 0xa544b9825704ce 0x23041ca86950526 0x2b4e312895f12d2 0x95c1228b351211))) (q (q (w 0x117c1c88d27052a 0x299a698c05f08c2 0x34b469489091786 0x14dc0088d311276) (w 0x4e403888530a82 0x2a0c3498ad310ea 0x257c68f84ad00be 0x1ee440487eb0c4a)) (q (w 0x1f5c4ef87930e8e 0x18a44768a490fb6 0x25a422f849b12a6 0x1a644ab80f708ba) (w 0x66c34b89631246 0x11762dc8a4481ef 0x1b8c37c89731276 0x25cc4b78add0faa))))) (q (q (q (q (w 0x118422f86e30dd6 0x1a4e19983448937 0x255c0cd849b01ed 0x29e207bc9230d32) (w 0x2854227419b823a 0x1f5624b84b48f73 0xf243ebc1e50871 0x257e2e58a4290a7)) (q (w 0x25aa524c5a10aa9 0x16842fc40f781ee 0x85c1f181bc94cf 0x2b4e0088d4a9507) (w 0x2b4a5e1c0111a91 0x2f0a569c53312d2 0x173c2fa4bc392d2 0x34a62e2857a9a3f))) (q (q (w 0x173c5e1c5c71785 0x2bce3568af29a63 0x154a6a1c097096d 0x8742fd4d4989ca) (w 0x1bdc10285fc9a97 0x3ec2754d638b3a 0x17f40f081671adf 0x4e43ed87470b3a)) (q (w 0x35cc6b188751ace 0x1c5c6ba4d678b62 0x25bc49d8a45107e 0x1b9437686fb12e6) (w 0x358c43a85b11ace 0x358e37b896a8dcb 0x1b946b1859d0be5 0xd92372c96b1246)))) (q (q (q (w 0x359e1998d638812 0x4e46b14d738272 0xe541c888751276 0xf240ff88989aeb) (w 0x25cc697896f16a2 0x7841c3893b0d2a 0x34be10583969133 0x1a544b78af312e5)) (q (w 0x2bce49d857d0b3e 0x24244b58d2f0722 0xe4c5794d2f9246 0x248c484896b1a5e) (w 0x17cc2fd857d1132 0x248c4b586e51a62 0x25ac37b896b0d56 0x22662c8857a8dcb))) (q (q (w 0x2b4a579c5091785 0x2bcc37280f71132 0x139c6a440f78dca 0x1b9429f80f69133) (w 0x1b961e1834281ef 0x1b6a569c7931901 0x16e46b64af3945e 0x3dc4ad846308c2)) (q (w 0x255c55989230666 0x25c40a4bc38d32 0x48c0bf8d59102b 0x15a443a812f071a) (w 0x291441f8717146a 0x242434a89730b72 0x256c230845f1786 0x248c34c895701ee))))))))) (q (q (q (q (q (q (q (q (w 0x248c4f98d709787 0x1a644ab80f712b6 0x2f0c4b7c96f0dd6 0x248c0e286aa93e7) (w 0x1a644ab80f712b6 0x25cc4f9893b0df2 0x21d20e2c96f0d2a 0x24ec37c81c51ad6)) (q (w 0x1be46b541c593e6 0x27ce08e855492df 0x248c34c849b12ad 0x1c525e1c0f712b6) (w 0x25cc4b18c8184ba 0x248c22f86950d2e 0x25bc49d80f712b6 0x2f0c355839511da))) (q (q (w 0x7844ee49639aca 0x24ec1958d2708ae 0x1a544b985b91a6e 0x117c2308b3504ae) (w 0x1e4c19983650802 0x28d452389090fb6 0x256c0e289530936 0x21d4491813901ee)) (q (w 0x2b40754b3592c6 0x2aca693c5411787 0x24241998b351aea 0x1f6c3c9849b148e) (w 0x256c4b18875146a 0x35c207bc92301ee 0x254c07b88ed0c52 0x1a1a07bcd65038a)))) (q (q (q (w 0x142c34041c58a5e 0x22fc60f449b8d12 0x3dc4b5487592ce 0x22fe23984b081ef) (w 0x12da491c48f0a5e 0x7b421c495b8922 0x259e090817e92c7 0x28d63078d530c15)) (q (w 0x3562559c5430971 0x1bc45314b358226 0x191c36f86c894c7 0x25ac34d80f6983f) (w 0x34c62cf85529a5f 0x354e122811106b1 0xec240ac81502fd 0xf0c21c4d65832a))) (q (q (w 0x248409c85709adb 0x130c2998ca89ae3 0x27fc1b34ca98dce 0x35de2148bc49aeb) (w 0x2afc55b85e114e5 0x1a026c0c4090d5a 0x1b441ef8665062e 0x144402884a69b07)) (q (w 0x13026c3c4b10972 0x29a26c4c4e10ade 0x93a6c5c40d081e 0x182c1678d8d8076) (w 0x1bac6744d8f8c1a 0x364e1bf86aa9b23 0x2c00880150f9d 0x46407c4d95910a))))) (q (q (q (q (w 0x4e44ff83649b2f 0xaca6ccc9df13c2 0x1b2416b8d9b8756 0x1c3c6c44d9d8d9a) (w 0x1afc1a286bd004e 0x5341b64d9f8686 0xd126d0c05306f2 0x52c53b47878f0e)) (q (w 0x368e089855694ef 0x2abe35683cf155d 0x29026d2c3cd0d7d 0x301411d4a418b3a) (w 0x1dac386875b027a 0xb0c3614da78ede 0x279c53e83cd0686 0x10242dc8a9e9b53))) (q (q (w 0x1a5c31388d49b57 0x36be1c588af1b5b 0x1b9611082250dc9 0x36c62c483c91601) (w 0x231262ecc5d02cd 0x4ac2714db38c52 0x36de34d88da9b6b 0x36e62a4821b01d1)) (q (w 0x5b251fca3f0ac5 0x1bb43554dbb80de 0x36bc5e588d09b7b 0x36fe46d86f10d56) (w 0xd346d78a9911a1 0x1bc446d86ab1b7e 0x370609c83669b7f 0x1d140b380fb1ab1)))) (q (q (q (w 0x88c09c83670f22 0xe1c45d81f3044a 0x36bc468838d10d2 0x22dc6df88cd0d56) (w 0x1a644644daf9b6e 0x23546d98daf1b7f 0x236c34b8a47115e 0x36bc37588da9b5f)) (q (w 0x36ce3c686d69b5f 0x1a5c46a4dc38812 0x2b241a88d589b8b 0x18a431388c511a2) (w 0xe2c457869711aa 0x88c6e048d5977e 0x16e436a4dc7844a 0x1e4c1b34dc98d5a))) (q (q (w 0x1ab42dc8aec9b97 0x894111869511c6 0x1a644648db7116e 0x36bc46f88d5119a) (w 0x23361c38cd09193 0x17aa464c8c91176 0x198438448d58a52 0x80c3dc4aed8dd2)) (q (w 0x36be0f1816c8f73 0x5f2464c8c911b5 0x334446d4dcd825e 0xe4c46d4dcf9176) (w 0x1b9445d8dcf1ba3 0x373e46488b314fa 0x1b9646486e51165 0x1be419581fd08b1)))))) (q (q (q (q (q (w 0x236a6e9c8db0722 0x374c45786291b8a 0x35646d688d09b8b 0xe4466848d191b6) (w 0x234445788db1b5b 0xecc4468dc5118a 0xd1c1a180fb020a 0x373c43486e51176)) (q (w 0x23244598221044a 0x199c0e246e594fa 0x238c34a88da838b 0x36dc6e088b6915f) (w 0x1b943c582250446 0x22ec57588ae918b 0x1e2c45b88c91166 0x21a46e882230dca))) (q (q (w 0xe0446d48af918a 0x22be4628869115e 0x238c57586f91175 0x1aac34d8695116e) (w 0x1b943c588af11b6 0x1b9646488b30446 0x223636685ad1119 0xd0c1a383b3020a)) (q (w 0x23244598221044a 0x1e2c53e86e511be 0xe4c45b88691b8e 0x1b9446f86ef06f6) (w 0x1b9446f86ef0d56 0xecc1e0888c90d3 0x2aec3c58a7d0686 0x1a6c34a88b711c6)))) (q (q (q (w 0x22cc11082250446 0x22ec37288df1192 0x1b9446f86eb10d2 0x88e0ca80f88443) (w 0x17f2112c09702f5 0x88446d46e58a12 0x13ec3458adc8443 0x2ad42fe4869985a)) (q (w 0x8846df488d9a22 0x1a2428586728443 0x14fc34448af8d02 0x88446d48b38c9a) (w 0x89e23182268443 0x3622271c37109c5 0xe246a948b78c62 0x23161c68ba49177))) (q (q (w 0x2f823fac5970fe9 0x133465448c98026 0x23460f68afa899b 0x31da46dc6e9187d) (w 0x25443048df8986 0x20c4b648e391fe 0x40c5ff4ab591fe 0x16b453a41038442)) (q (w 0x2e4c422887894eb 0x2bee11b8346908b 0x1a225c9c6e71a7d 0x25425f0c64f064e) (w 0xd9a5ffc5b90d2a 0x1bac53a4c2d84ba 0x18a434b8946987f 0x27844ef8d7498ef))))) (q (q (q (q (w 0x944363835a9953 0x14445f0867f1ab2 0x1bc07d84b710a2 0x1cf40b5816700be) (w 0x251c297825d1952 0x165c34b8c01141a 0x31dc49f8cb90b52 0x2ffc61f8b2f11d6)) (q (w 0x250409c8d791286 0x1a6c49088730d32 0x2f863758a470dd6 0x2f845ffc38d0d55) (w 0x21d43bc4be18dd6 0x5a23bcc2210622 0x26a461a48758272 0x5ac07687b0986b))) (q (q (w 0x158a3d8c22102da 0x12142b24c3f8266 0x4ec19d836698ef 0x33ce08f8cf29973) (w 0x17269fc21d0305 0xc06180866b0942 0x12860a581450fb9 0xe146a9c12306ad)) (q (w 0xccc1e18d809af3 0x1b9637285f69b03 0x362629f85a50bf1 0x10da664c1ef1991) (w 0x10241998c8f991e 0xbf416a8d9a9b6f 0x76452a81bb037a 0xd8c023814085fb)))) (q (q (q (w 0x208463a414186ca 0x1442b543638232 0x16f436a4d9b809a 0x16fc5344dbf8d66) (w 0x17926e0c2210b7a 0x2e6a6e2c5e909ae 0x8843804b9b8442 0xe11080028e03)) (q (w 0x1c3a382c2210e09 0x884383470f8442 0x1c36110870c8e0f 0x1dc23b7c2210edd) (w 0x8843b547718442 0x1c2e110870a8ed7 0xa7a396c2210e59 0x884414429f8442))) (q (q (w 0x50e11081429053 0x29a2614c2211851 0x8846244a698442 0x436110810c9893) (w 0x104a618c2211861 0x88446c44138442 0x33161108cc491b3 0x362a686c2211a19)) (q (w 0x8843c34d8b8442 0x367e1108d9e8f0f 0x23ca110c2211b4d 0x1a5c4974da78d32) (w 0x1bac6c94dc78d36 0x43c08d896c9b9f 0x374e6e284c09ba3 0x1d8e386876304c5))))))) (q (q (q (q (q (q (w 0x1dba3b6c76d0fc1 0xc3453447e18e1a 0x8cc4794dd58f96 0x14a44314dd79316) (w 0x31644214dd9930a 0xb4c163868298b3 0x1dc380871c9bb7 0x8ec386875c9bbb)) (q (w 0x1a5434b89b89bbf 0x2c00887dc9bc3 0x13026f1c99f002a 0x100c6244de58e1e) (w 0x2f026f3c439087e 0x189c4404bc183da 0x103c6d98ae29bd3 0xd1a6d9c25f0cb2))) (q (q (w 0xbc1464deb8466 0xb5c0e04ded8526 0x1f7c2c642d785b2 0x12942b547678ece) (w 0x9c6ef4def8d46 0x4fa6efc343068a 0xaac1fa413f8e0a 0xdc41aa43f58542)) (q (w 0x16dc2d987c09be3 0x11d4090855a9be7 0xccc09c83649beb 0x1f043d6848c9bef) (w 0x6040798182891b 0x37e612e8ae28f5b 0x182c3068d7b1b19 0x26f431c82a70df2)))) (q (q (q (w 0x189c47e4d7b9352 0x48469f4d7b9af6 0x35ee1958d7a9a7f 0x26ca6fdc21f0bf9) (w 0x32a26bdcd7b0d2e 0x4e42b34dfd8272 0x27046af88a69bff 0x35ee6bd89bc914f)) (q (w 0x3472700c22d0c19 0x182a701c3670d22 0x18e4153860d1b1a 0x38162a6877c9b1b) (w 0xf2703c18503b1 0x1842704c0a508fa 0x4ec2b14e0b88fa 0x383e2d085f49c1b))) (q (q (w 0x119a708c6971379 0x327a01cc03901ea 0x327e2dc81f30272 0x384e2dc8d370acd) (w 0x34725d2c3731749 0xf044534d1d950e 0x229e1d986390786 0x29a211cc0270471)) (q (w 0x1a544de4e1585da 0xed41df87709c2f 0x280c4ec89cc9c33 0x28f421b4e1b93be) (w 0x4e434c89909c3b 0xc1448c88a71b6e 0x387e6bd894b1266 0x327c710c6f7133d))))) (q (q (q (q (w 0xe2c35586991322 0xc1434d89331c3e 0x26f470b89c51296 0x6d41fd4e1f9af6) (w 0xa140c183570d8a 0xa9c4628123143e 0xe543558d7b0562 0x29142df8d9e8563)) (q (w 0xccc4b4862f0d5a 0x18bc37589c08c5f 0x4f45018a7d13ce 0x36dc3d087a30276) (w 0xac448c88a7086e 0x1a6c4c889330812 0x35ec4a583050d32 0x387c44283950d56))) (q (q (w 0xac670b89c5137a 0x12da317c69b1265 0x121444289810126 0x264438a8c9f0902) (w 0x1bdc33e8699133e 0x35ec4a583050d56 0x1c6a38ace111366 0x14742a4899f0b72)) (q (w 0x1a6435489910cfe 0x26cc31389a88e37 0x1c6a453c8fd1c22 0xe3444286390c76) (w 0x9744538d8d0e2a 0x23f470889b31296 0xab46bd82a70662 0x29a2153c2b10c5e)))) (q (q (q (w 0x1ce2156c3b9078e 0xa9c4de42b18e0a 0xa9c70b89c4854f 0xcc60f9843c854f) (w 0x18ec31c82a70d01 0x1c6e5538df68e2b 0x1c5239cc6f90e29 0x207c36d48a78dd6)) (q (w 0x4e42048d3713fe 0x15f457249698b72 0x24cc52285551082 0x27044a5869b0246) (w 0x1ce445386830a3a 0x16e431c863b054e 0x33dc4e286991322 0xd0c116828c8c73))) (q (q (w 0x95c12e871911fa 0x29141998d811086 0x16e431783c3054e 0x1ce44a586991322) (w 0x1a5c4d988a71382 0x18e448c8cf7138a 0x9746c08b1c854f 0xe3449988fd1232)) (q (w 0x26cc1538381072a 0x1ce44a587150d2e 0x1c5471088a71382 0x18be4ef8c76854f) (w 0x384c4ff861f14e5 0x10244b485b91a6e 0x264471086398272 0x1a6c34c89b31266)))))) (q (q (q (q (q (w 0x33dc4e286ad0d2e 0x270439c894b0e2a 0xa9e1538885114e 0xa9a31dc57f1735) (w 0xd2a153c7150d52 0x16e42f14715845a 0x155c08e85ae8e73 0x4740be48858aa6)) (q (w 0x23f6641843e914f 0x207a48ccb39087d 0x291440fc9f913fe 0xd0a499c4090272) (w 0x8cc1a1494b9466 0x264602a84a49303 0xd124cfc06b11b1 0x16e46ff49a98766))) (q (q (w 0x270619a83429367 0x27162dd86570da9 0x2032519c5a11701 0x1c34624480d8e16) (w 0x2b960aa8b68954f 0x1c1a58ec4051871 0x1c3a5b4c76b04b6 0x1af25c0c133026e)) (q (w 0x1daa641c6b1077a 0x35b2390c0770e42 0x16245994d7b83e6 0x1140218e029667) (w 0x1cb43af40458272 0x363620084388ebf 0x1dba3afc75f04c5 0x2d8a6cfc40b080a)))) (q (q (q (w 0x1e453b4dff824e 0x380e15b834294ef 0x2e32708c57d0379 0x4f43834b8d8b0a) (w 0x385e201876a9c27 0x1c06380872f0215 0x10dc57182810685 0xa063d587930e32)) (q (w 0xe0a080030e75 0x355a0a0c20f114d 0x1540eb472f83ea 0xa9e15389bc8e77) (w 0x1b72453c5d11725 0x19842e8842d0dce 0x1b7632086bc8cc3 0x26f611983c10695))) (q (q (w 0xf4e1e9829f0f2d 0xd2a19ec70d0679 0x1b723cbc3bf046a 0x150c25846dd878e) (w 0x355e04087be9727 0x207631b86351039 0x8cc199822f13dd 0x387e05f805c93df)) (q (w 0x120c2428773044d 0x38861088a56844f 0x2702711c37902f9 0xbac05e49c1877a) (w 0x389634686ba85d7 0x3c2710c5a71c41 0x144433f40f18276 0x259609d89649c4f))))) (q (q (q (q (w 0x106a714c651049d 0xa9c159441b854e 0x2a761538a9c8567 0x2c3a50ac2a71429) (w 0xa9c3844b0f854e 0xf7e15383de8e13 0x2b9a1f6c2a707d9 0xa9c5ca4ae7854e)) (q (w 0x2c161538b04972b 0x2e5a4fec2a713f9 0xa9c5f24b97854e 0x2fb61538bec97cb) (w 0x2a1eec2a707b9 0xa9c191400b854e 0x4615380108647 0x208a00ac2a70029))) (q (q (w 0xa9c6134823854e 0x31ee1538c7a984f 0xbfa658c2a71961 0xa9c19242ff854e) (w 0x236e15388da864b 0x2bc220bc2a7082d 0xa9c6214af1854e 0xf5e15383d69887)) (q (w 0x360a6cec2a71b39 0xa9c17e4d83854e 0x1ee615387b885fb 0x4fa153c2a715d9) (w 0x362a09fcd2f01da 0x5143df42c5858a 0x38ae00587e295db 0x1dba716c15906d9)))) (q (q (q (w 0x4443de4e2f880e 0x2c00a87c69c63 0x38d600a87be9c67 0x38de29c852d180d) (w 0x2c00a80110f91 0x7f410588a09c73 0x540088e2a9c77 0x2c00a86009c57)) (q (w 0x38fe2178d389c7b 0x10bc1594e4187ba 0x3916052803c9c87 0xd0a723c3c30d85) (w 0x4471a4e498d1a 0xadc21b4e358016 0x1dba725c3431bbe 0x2242726c3b5077e))) (q (q (w 0x392435f4e4f8792 0x39460f788469c93 0x2282729c22906b1 0x211a72ac1f9040a) (w 0x224272bc1f90402 0x390428d4e5983f2 0xcb41494e418dbe 0x397606180e09cb7)) (q (w 0xaca72fc06102d5 0xa3c730c3170642 0x2ac0c782b29cc7 0x39961ef81c1037a) (w 0x37c2733c7590475 0x109c1594df1848a 0x63417e4e698856 0x45409287ce85fb)))))))) (q (q (q (q (q (q (q (w 0x8d41a14e6b90ce 0x4471e4e6d877e 0x38ce0088e329c7b 0x32e44b282e504c5) (w 0xcac6c38bd09cdf 0x39ce1358e2c9ce3 0xbf6009814505f9 0xd0a542c42b1509)) (q (w 0x14cc2fc4e758586 0x2bc637e8af09cef 0x39e67348b110565 0x115260ecc1d086d) (w 0x8140be4e7b864a 0x5544b64e7d829a 0x19f41494e7f82b2 0xd5c1ee8b189d03))) (q (q (w 0x5140a5896c9d07 0x3a1e2ca881a9d0b 0x23526bbcd770565 0x4e40b348d583ea) (w 0x3a2e2a485fc9d13 0x206a746c5cf1035 0x7c44304e8f8baa 0x3a4e027896c9d23)) (q (w 0x77274ac6f119d1 0x277c2b44e9785e6 0x3a660a287c68ad3 0x254274dc07f0f85) (w 0x1efa74ec6f90792 0xd9274fc08b00fe 0x1bac3554ea18f16 0xce466d8c389d47)))) (q (q (q (w 0x12245af4c398d6a 0x3a960a287e299b7 0x82c5f282cf08b1 0x3aa63208dc09d4f) (w 0x1b5a39dc0590e75 0x188c4da4eab85d2 0x1e263c4816a9d5b 0x206a743c5a51d0d)) (q (w 0x3a3a2e2c5c50b9a 0x19a43844e8f8bb2 0x38aa757cb9507ce 0x3072758c5930b46) (w 0x1940b44c1d8816 0x2bb60a58aec9d67 0x12d425c8507094d 0x3ade32a86229d6b))) (q (q (w 0x25b275cc1ef10c1 0x52c74c4ebb831a 0x52c0a287c29d33 0x17ac51b843e9d7b) (w 0x3b0659281669d7f 0xa44761c2f104f9 0x73c0de4ec5852a 0x3b1e28984b2839f)) (q (w 0x37dc1b382e50825 0x203640686449d93 0x2c42765c6551b91 0x14cc40d4b118852) (w 0x2bbc502845c9d9b 0x3b3e29f85fc940b 0x2efa768cb390871 0x6440dd4ed3872a))))) (q (q (q (q (w 0x83c5ca84589dab 0x8a4115828c9daf 0x122c2448de49db3 0x3ade2408eb69db7) (w 0x1f8276ec0c501d1 0x1c346cf47e1846e 0xc245ee4edf80ce 0x164c2d1881a9dc3)) (q (w 0x3b8e285881a8b47 0x2722717c4031c5d 0x100457c4ee58d42 0xe8c15f83d295f3) (w 0x5140a587bc857f 0x3b9e39e816687a7 0x2a62774c3df0d99 0x8c44f74eeb8452))) (q (q (w 0x2c2e585856293df 0x10c2776c0550945 0x146633785150a32 0x6040be80811c61) (w 0x2c4a1e9cce107a6 0x7c46dd466f83e2 0x36ee2e38e329627 0x209466c8eb11a41)) (q (w 0x336610586ef1752 0x38c61c3837b1209 0xd1a719c6630c45 0x2c940b44eb193de) (w 0x1f8611a87e09ddf 0x241a778cbbf1221 0x198c3434be197c2 0x3bd606382b29de7)))) (q (q (q (w 0x38a63058e290c1d 0x25b277bc62b1355 0x9343074ef98102 0x25c545447788ee) (w 0x443d94a8b918e 0xd2a77dc0150016 0x12447194efd964a 0x3bce2978ef29c67)) (q (w 0x2e3a77fc4290565 0x120469d4f01863a 0x64405a881a9a77 0x3be205ac1bd0382) (w 0x19ac33f4ef9811a 0x2cc65258b309e07 0x3c162048abf0872 0x1bac3238d8f1795))) (q (q (w 0x3c260f288a09e0f 0x3ada2cdc59b0d9d 0x10a47214f0b84ae 0x390e2428c808853) (w 0x17ca786c6271371 0x3c462968f0f8b9e 0x2fba789c14d0301 0xb745344bef8702)) (q (w 0x3c5e031816a9e2b 0x246278cc33514d1 0x13da48cc07503ca 0x8bc1a14f1b815a) (w 0x2cc65988afe9e3b 0xccc2048e1d0689 0x3c8603c896c9e3f 0x22ca74cc14d1d31)))))) (q (q (q (q (q (w 0x1bc471048b38de2 0x229e10488a69c43 0x346a519c1ff1465 0xcec0784f238dee) (w 0xcee1f68d7681e3 0x3a9a578c21715e1 0x117c2464d778452 0x89e2318226891b)) (q (w 0x3b6a231c66d0a31 0x1994180451988be 0x19b67298e828603 0x30e2729c0011cdd) (w 0x1ba47574c39881a 0x3a0e09483569cdf 0x15340784ea787e2 0x89e31a822681e3))) (q (q (w 0xc0217ec10f05f9 0xfac73742fb85f6 0x18d603a88748603 0x60a43acb1f0d55) (w 0x36ec2f94e6f841a 0x7845f54dbb9e22 0x171c2c985f297d7 0xe541bf88709d5f)) (q (w 0x7bc038816c9db7 0x3c9634b89149e23 0x3a32793c0a51cfd 0x38fc7744e8d8b8e) (w 0x3cae04084b69e53 0x2f567348bd51cf1 0x59a796c5d11c81 0x2aa439e4f2f83ca)))) (q (q (q (w 0x3cc601f896c9553 0x10e220bc379082d 0x7cc4334b319662 0x7bc3c44f3383da) (w 0x14d42fc478980de 0x3a5e74b84308a6b 0x3cd60ff8e8d0bf1 0x277c3a0804502d5)) (q (w 0x3cde3d087a513c2 0x102432c8ad31981 0x14b62968d1e95a7 0x3bac32385a71b05) (w 0x18642b045a78de2 0x3bae1ee86cc9a3f 0x23fa752c14b1d49 0x1a5c49a4c6198c2))) (q (q (w 0x27d40b34f398d4a 0x3cee760834693eb 0x27d62a6813313e9 0x1e1a4edc9db02cd) (w 0x1e1e3cb834b046e 0x339a79ecd9f0871 0x11cc5648e29006e 0x191c6c78a6299cf)) (q (w 0x165c2d48e3c94c7 0x38a634b891a9b1f 0x387a79fc11714f1 0x9d424b815900fa) (w 0x9d64e9816680fb 0x24d27a0c6650d0d 0x3a342fb4f438d4a 0x268437a8a211752))))) (q (q (q (q (w 0x209c3644ba9929a 0x7740618bec904f 0x21a643485e89e8b 0x38527a3c87710cd) (w 0x49c0e04e158a02 0x3140ee4f49814a 0x3a27a6c5cf1e97 0x3140ee8f4f8a12)) (q (w 0x37b416982549ea3 0xa7c20a4ded851a 0x10562cb8c66853f 0x2682179c2f30565) (w 0x128c3114c678d36 0x2ce602f8b389ea7 0x3ba419685491e81 0xf143b74f418de2))) (q (q (w 0xf2c3b74f55876e 0xcd41a24f578776 0x3d6e34d88869eb3 0x28fa7aec54d0ec5) (w 0x26cc6548f5f9e16 0x2d6608b8b589ec3 0x1a5c46e859f1e81 0x3cbc34b88611152)) (q (w 0x25327a0cf390272 0x1c47a08f638d2e 0x3d0679c813902d2 0x1cf44f08d671ec5) (w 0x3d0679c81391e82 0x3d96136832d051d 0x8b47a48b590fba 0x16b41a283470766)))) (q (q (q (w 0x1e2c42d88a114fa 0xccc6b38d2d1e5e 0x59c0f0816900be 0x3d943de4f678272) (w 0xecc1168f4916b2 0x3d962d68345068e 0x32a42b1840f1eb9 0xd7c07b89df1b32)) (q (w 0x1dfc7b24f5d8272 0x21442dc8b2f1eba 0x9fc30a8f671286 0x7840b4805f0666) (w 0x1ac038813902ce 0x3d9609c816900ca 0x16e44d98eb7147d 0xd9c6b382571286))) (q (q (w 0x1cf44f089df1406 0xccc09c8f411eca 0x1a744e44eb79e72 0x3d027b2c6971e83) (w 0xadc21f4eb79d6e 0x3ada7b4c3bf0696 0x11bc7464eb78d2e 0x21842a285f50972)) (q (w 0x3d9c34b859f1306 0x7840b4805f1d6e 0x3ce409c816703de 0x359c7a04eb79eca) (w 0x3d9e39e89e11ecb 0x1a5c79c81391d6e 0x277c5018f609d6f 0x3d8a7b0c5b90272))))))) (q (q (q (q (q (q (w 0x1bd43664eb79d6e 0x210c36c4f638b3e 0x6140784f6b8f26 0x2854061876303b6) (w 0x27847ae83670b62 0x26a416e877f0f0a 0x21847b183e917da 0xd7c07b861511ba)) (q (w 0x59c0f0833304fe 0x19403580710272 0x3c634b813902d2 0x1cfc53e89a90d99) (w 0x1bd42cf833301e2 0x3c45d4898281e3 0x10cc2ee86970b3e 0xfac2d68c6c81e3))) (q (q (w 0x79c636c8a91753 0x3c44d0813902ce 0x3d8c7b0873c9ec7 0x1a5c7a080f11342) (w 0x247a078cf391d6e 0x3c47144eb78d2a 0x339c6f589aa81e3 0x29f43a286351306)) (q (w 0x23fc199878b0f22 0x3d8e09c8f6519cf 0x3d8c4d08f671a59 0x3ce434b8139129a) (w 0xf641924f6381e2 0x288436684571ecb 0x10cc6738df70802 0x23742cf86f50bba)))) (q (q (q (w 0x158c2a68eb099cf 0xd7c07b85b9081a 0x96e199836704b6 0x27844ef8df71e82) (w 0x4e439f873d14fa 0x1bcc1eb4eb19376 0x19bc0f388611152 0x339c4d08eb102ce)) (q (w 0xd7c46e88ff073a 0x3d8c79c80f10272 0x3c64438e290d2e 0x3d1a025c04b0acd) (w 0x3c2673c3b30782 0x16b477440f18d2e 0x3ac60ff88969c53 0x11926a0c2091a81))) (q (q (w 0x11e42688011002a 0x31ec2ac4f3988fa 0x37b618b8dec98f7 0x117e22f84610ac1) (w 0x28fc41485011025 0x121c4ee44618ace 0xfac43b481380ca 0x3c5e09b8f169e8f)) (q (w 0x2762409c1371025 0x118451f856305da 0x360c1348dec88c3 0x169e37885a71dd2) (w 0x3cd24ecc1391b55 0xecc3664d839d9a 0x26ac11983431b57 0x1bc42d388ff14c6))))) (q (q (q (q (w 0x1f6442189d91342 0x1e2c3c8879314fa 0x22a44a685ad1ace 0x4e4199810511ba) (w 0xd7c078839b1236 0x29e4450439b9e86 0x8cc11782208b4f 0x3c40828c6c8443)) (q (w 0x12c7ae40f18736 0x12e4ef81391952 0x2d1a078c0f11235 0x1e3454f439b8b72) (w 0x10246b38d3714c7 0x280c2304b478b72 0x1a5c078446193be 0x110c5ad8a1481e3))) (q (q (w 0x7bc6c24c6d8426 0x10e42028c489bdb 0xccc1104f5d887e 0x3d02110c35f01ee) (w 0x38a078c69701e2 0x3d8e23f80350062 0x16f47b3c54b0ac5 0x1c0669787009edb)) (q (w 0x15347064f6f803a 0x39960fd8e649c1b 0x37142f489f11849 0x3dc60788886984b) (w 0x1c0409f854d0ac5 0x103c12c8ae2827f 0x3dc634b8f709ee7 0x3dd608981210fb9)))) (q (q (q (w 0x30127bbc0bf01c5 0x11946984c05827a 0x44005801509a2 0x17f437287f50a7e) (w 0x3de6378859f14ae 0x3df67b88f7b840a 0x105a623c771188d 0x3df44d044178406)) (q (w 0x38744c04f7d8d2e 0x3dfe19989809c3b 0x2bea7c0c2730c45 0x165c2a94f838212) (w 0x3e1e2bd881a9f0b 0x3e260b38b250d25 0x277c654861b0acd 0x3e3653f81669f17))) (q (q (w 0xccc09c81e7020a 0x277c4ff83449f1f 0x3e4639f873d14fa 0x26aa7c9c6291305) (w 0x3e440b34f958c4e 0x7727cbc1051f23 0x30c7a881d5158a 0x3d4631488e6958b)) (q (w 0x260a7ccc1390cdd 0x21fa7cdc86100e2 0x154a7cec86d0c4e 0x3e7e3648d23194e) (w 0x37aa7d0c69115b9 0x3b0608281e71d82 0x27844ef825b1b31 0x96e39f873d14fa)))))) (q (q (q (q (q (w 0xf040828efd02d9 0x3b9e6548ee69dfb 0x34b27d1c3951d45 0xccc1e0810514fe) (w 0x16e412d86349f4b 0x189447b425b8272 0x112452b8ca68c6b 0x33943668d311a46)) (q (w 0x176471f4fa78b3e 0x3eae5f686cc9f53 0x3e227d6c4251ab9 0x16a46f14faf8272) (w 0x78c6c24de38b2e 0x3ece079812c9f63 0x37da29cc5390be5 0x362c1b243ff87fe))) (q (q (w 0x3ede31388f09f6b 0x3c3a7dcc5b11f21 0x167c6744f0f8a66 0x3ef62cf86cc9f77) (w 0x3efe29985cf0bf5 0x34727e0c69118ed 0x188c4f089df0902 0x278c0b582570e7a)) (q (w 0x3ea477f49e38272 0x79c4404d1d9aba 0x3d546f34eff914a 0x148c2c385ea9f87) (w 0x3f1e183843c9f8b 0xaa7e1cfc3080e 0x79c4494fc9818a 0x3f1a7e5c86f1e8e)))) (q (q (q (w 0xb540154fc78816 0x3ce4305402b81ce 0xc7415942d58c8e 0x3a260f38e889f9b) (w 0x12e27e7ce0d0e01 0x321c45a4fd18126 0x2245eb8600990f 0x1db42c74fd383f6)) (q (w 0x3f5603c81788edb 0x24927ebc0691701 0x1a45a9492580d2 0x280c4ef88689fb3) (w 0x30ee18e8c3a90d3 0x3f6e1e2830b087d 0x3f7636a82ed0cb9 0x15842b180490919))) (q (q (w 0x14f42988e3c8093 0x3f8604287b29fbf 0x13027f1c1e108ad 0x9c3804fe58a46) (w 0x384e09d8e129fcf 0x34aa7f4c0430e0d 0x3fc3874d2b8272 0x14c476e4feb820e)) (q (w 0x3ca636f8f289fdb 0x10fa7f7cf711101 0x186456e4e039c06 0x36fa56ec54b1b7e) (w 0x155268fc54b1a3e 0x8a45644dbf8232 0x3fce10588ea9fe3 0x3d527fac2090bf1))))) (q (q (q (q (w 0x1442584f558206 0x82c52b4ff78972 0x2a1e5438c769ff3 0x1dac3868e131985) (w 0x1f3a661c4031c5e 0x44c74d4ffb8256 0x14bc29d800a9d37 0x4dc24585669ffb)) (q (w 0x30fe2a68c3e9fff 0x1c3274ac59f1d29 0x3baa59fc103167e 0x1dba800c2af0556) (w 0x3b43805003967e 0x382e1268e0a81db 0x401637586f31299 0x2bf2803c627135d))) (q (q (w 0x25ea804c3c103da 0x249a7dbc97d1f6e 0x4e45a3500b8c52 0xc443858774a01b) (w 0x403e31a88f88eeb 0x403c314862b134d 0x18944d54fb79f6e 0x4046312887ea01f)) (q (w 0x4e431c8d3719dd 0x1a5c7db46398b72 0x7d44234c6198c2 0x28f44c04cef83da) (w 0x28f60f683c1087e 0x3ede481840911d1 0x404e35a840d0db1 0x2f6a80ac2150bf1)))) (q (q (q (w 0x2344b350178256 0x348610b8d20a033 0x406e2c483cf1601 0x192c127501d83ce) (w 0x2da280fc60b006e 0x160c3804b6984b2 0x1c0669787070f82 0x2bba810c6f71345)) (q (w 0x280c41b8a450bc2 0x2612811c77f0e32 0x40964d189ad0ff2 0x36e41d783270565) (w 0x3c047a680c503ae 0x17a21d7c21b0a66 0xf54192502783ea 0x2f965fc89fd17ca))) (q (q (w 0x164c2f985430fe9 0x193c1f486d08b27 0x40a62e1859297f3 0x2e4a815c6251305) (w 0x5400584651886 0x442524b938022 0xf44209502d8a0e 0x16e426d81a70792)) (q (w 0x286c3fb85e50bd6 0x161c0b3873f0e8e 0x1664591441383ce 0x40be1e78f8e9647) (w 0x760b5801d02cd 0x27843a089710e1e 0x17a2818c7a10f4a 0x1cf43f5816b01a6)))))))))) (q (q (q (q (q (q (w 0x5aa819c1391b32 0x25c41b4801d1fd2 0x2e343fb87930e8e 0x1dc481985b70982) (w 0xf1c1dc83090ed6 0x4e468a8439087a 0x2e340218de49fd3 0xda42db801d02d6)) (q (w 0x36643a087f312e2 0x1e843d287a913c2 0x10e09c8d151fd2 0x24324b8ce2f191d) (w 0x1fa2647c84d0126 0x3fa6049808d028a 0x3fa442b81451fc1 0x3f860c1817d19fe))) (q (q (w 0x35927f4c3e91429 0x16742a94d6587b2 0x3c72819cefb1e72 0x3f3c09f4f1d879a) (w 0x3f3e1268b48827f 0x130281ac19507f5 0xc243e550378afe 0xf245288356a073)) (q (w 0x2df281dc33f0766 0xccc1ff503d83de 0x277c5088c7687ff 0x3cbc39f873d14fa) (w 0x408c57e503f820a 0xccc11983c31302 0xcac76c50238812 0x4106313879e9db3)))) (q (q (q (w 0x1a6c3e350438c02 0x3c0048013208b 0x180481188e0a08f 0x2efc54586eb119e) (w 0x3c00480130d56 0xe543138600919f 0x240098625119e 0x8a446248cf801e)) (q (w 0x239446790469517 0x3c54587e30f7a 0x233e34a80130012 0x233c46b869711b9) (w 0x98472548cf91ba 0x1c6457589651bf2 0x1af441b87ab0f26 0x411c20486ad0666))) (q (q (w 0x1a5c3e4869511ca 0x18f432388e10786 0x8a446788d30c1a 0x1a6446587bd1182) (w 0x3c46e8a8b0fc6 0x1f8e43580130012 0x1702460c4e10ecd 0x8a430645c18fce)) (q (w 0x233e275847e8fcf 0x1842469c6df1795 0xe62308c2290c8e 0x75a112c17d044a) (w 0x3362b580cd0a26 0x2372545c1eb19a5 0x334e3f1886b12de 0x2e9a252c5070949))))) (q (q (q (q (w 0xe145f34ba78b3a 0xf946434be7916a 0x31f46cf4c87916a 0x267e4cf816c9bf3) (w 0x120c2b34e4b82ce 0x22d4645835aa047 0xd9452683309917 0x1bee37d8a26a08f)) (q (w 0x2eb2824c5a10ab5 0x139c2fb504b8416 0xf240ff888ea09b 0x322a447c1e1087e) (w 0x3c1d983c30792 0x16442fb42298452 0x413e2d08a929917 0x34ca548c14f1521))) (q (q (w 0x2e52828c3330786 0x16842a950538186 0x15fc2db8a68a0ab 0x1a2c2b250578b0a) (w 0xa8421183fa8acb 0x15246fd44238756 0x4842ab4dfb8dfa 0x44408f87c4a0b3)) (q (w 0x1fc04587c48223 0x416e07f8704823f 0x2df282ecd59200d 0x279c7244b7d83ea) (w 0x100c82b4e4994fa 0x10e42f585e905c2 0xec2ab5057887e 0x34161c68d0520bf)))) (q (q (q (w 0x3564830c629130d 0x240c68286971372 0x11fc75e8d549a0b 0x418e1c68bcd09d6) (w 0x418a467c8cf1799 0x299468282450486 0x18fc6ea4a65923e 0x16dc3618c15080e)) (q (w 0x346421c843f20ae 0x1eac7c587f31066 0x20143fd88031002 0xda413090308ff7) (w 0x1dcc2608e2f0872 0x4e44f08f8b0b6e 0x13f46ea480183e6 0x415c60a85e5080e))) (q (q (w 0x20ac3f58439087e 0x190431f88010f42 0x7cc68a87fb0c0e 0x2efc37c89a512a2) (w 0x1b1423484a91396 0x31cc1d981390afa 0xd5c49c85550aae 0x270c355869b14ba)) (q (w 0x1a5c4dc85ff12e6 0x20023fdc9af0716 0xb8420989e71846 0x2cec62e873f0e7a) (w 0x162479783c91a2a 0x4e44d2895103e6 0x297449c8bbf0df2 0x270c355869b163e)))))) (q (q (q (q (q (w 0x104e34b89b912e6 0x22b2400c58b14d1 0x1fec07d81290826 0x914121838b045a) (w 0x1fee31289ae8827 0x247a401c6f912a1 0x2724532888b0826 0x201634b89c88827)) (q (w 0x155c419cccf20c1 0x26e416783531206 0x16142f54353900a 0xb4c45748058a46) (w 0x20cc59dc2a1058e 0x1a5c6f086a90aae 0x20ce48f83511206 0x1a342c48e9d0d7d))) (q (q (w 0x9741b386ab10ea 0x1cf44f389e11bc2 0x4a40b388ad0e7e 0x247c09c835701f6) (w 0x24e243ac9031392 0x296c43a8c238d36 0x104c1a988331116 0x20ce4e4891f14ca)) (q (w 0x254445683871d05 0x222c41981f303ce 0x247c532841306a6 0x41746f043539392) (w 0x20ce5df83511206 0x21d64c386291bc1 0x240c1a989a51066 0xd4e4e4891f0826)))) (q (q (q (w 0x296a209c1e51df9 0x9741b388338272 0x1a5c49c89b90666 0x26ba532c9030d36) (w 0xd1c07d8f0d1ab2 0x24e43c5833314fa 0x8b434d869714ca 0x2d02532c88b1206)) (q (w 0x299443a4b4184ba 0x26e243ac9c91206 0x14340704a658c52 0x1fb2286c21301d6) (w 0x2c940b54c5d9c92 0x417a667c13915b6 0x11cc8304d058242 0x26e412782d30c16))) (q (q (w 0x240c68282530d2e 0xf0c57e4253867e 0x14a45b58b7c9d07 0x3a767fe84b896d7) (w 0x94e4e4825310e9 0x3af40c08e9b02f9 0x484017818290eb 0x3a6e1ca820510ea)) (q (w 0x1fba77ec6f916e1 0x155423484850afa 0x368c0f08a5d0a52 0x21d443289870226) (w 0xbc04880970f86 0x1a5c4dc805f00fe 0xec75e402f872a 0x38ba3f7c17f0aae))))) (q (q (q (q (w 0xe9c0d14875861a 0x2c7c3a58589159e 0x1d4c199830d1c5e 0x1e8c21c843f0f0a) (w 0xe9e1e0834b14fa 0xe9c1828ccb1971 0x33f44328cef087e 0x1dfc53e89e10f46)) (q (w 0x285c4a883c10696 0x1f0c08e8ebd115a 0x1fbc07d81130242 0x270c34d893914ba) (w 0x26940178395045a 0x94c4e48b711d36 0xe9e07d8f3a805f 0x277c41b85650d75))) (q (q (w 0x330a3f7c77f0e32 0x34640b3801d01fe 0x1e8c3c5873f106e 0x2b6c72484070e32) (w 0x29e44e583c31d06 0xccc11689731386 0x332e2aa857d0272 0x261c6ac8b3b04a9)) (q (w 0xec66588ad207e 0xe9c09c833f0aae 0x4e4355839112a2 0x29746f089390666) (w 0x222c11686970d36 0x16dc28f8b5e9677 0x984554816a9997 0xb8c3104aa980ca)))) (q (q (w 0x1e3c823868f1012 0x97c660840706d6 0xe441eb436b8272 0x7c44a888ad10ca) (w 0xf5e47281f303ce 0x1b942e38d49180d 0x26940f085f70bfa 0xca46bb478f87ae)) (q (w 0x78c4a888650722 0x1e3c2d088ad03ca 0x222c59d83d7134a 0x94c017880307af) (w 0x78f9392 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509329287318229683920247373133037572),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,1261025489527685125),(21,515044718533180521813973803150),(23,1144005025330085941),(25,66497856797758229383905413),(28,7342691439533838475398),(33,170158797699022534937725346074527881437201),(34,103374594950219900188172295),(36,56826647007791321735487001621160362056),(37,8376949633909195151582347344945156),(41,113260906021007),(62,1040442027123286151),(68,62871559003799854209179781),(88,66497856833787026402869381),(90,614084758006532751171349880980),(101,8301967182757513920662),(102,67103315809224227145515142),(118,1033125767164584837124),(120,9335092931777203462169),(123,1491011),(129,14942159953224739758086),(134,19949194611137382822494212),(136,7896021699202881994838),(143,7895967656007152246870),(159,846779399837820634627183788036),(160,869295893689606294),(161,25994340335139282386731012),(205,16979828889),(226,1153061706232570032),(227,7674638251220450508936),(231,66497967581805463070761108),(272,421967749017621098016838501415330152333316),(273,102814404739219),(274,5030535291636561755090362555351188),(275,30226798351064124178899015),(276,89618586804285),(284,10773132750418941878293),(285,10773348923201055662084),(292,828761848849604741),(293,15369412781),(295,810742502202318980),(296,1026915284316102788),(297,1144006675402833973),(298,1026919682631049348),(301,21103644608690191010825628886476464148),(305,10847144907794660253702),(314,1589788262325731348),(315,819750800968704134),(316,1035923583082487942),(317,1035927981128999046),(318,1035927981531652230),(320,1072075721353374567144484126761),(335,38085074311363111413989420),(339,77078319199902630703136940),(342,2535563670948496279326200072478766),(344,25994340200031293565616132),(345,102266259734690),(351,307041168638461097597651427356),(354,21103705478202829551900480125868154935),(358,140753461969069),(362,139103590629582),(363,8744747577974843482260),(371,1396146124410445839),(373,1216014784571498502),(375,128452426897000134244352014),(377,860289795288826018),(381,72241213829253783685759111),(382,8191345248616529993875),(383,9445602261634590720145),(384,77077433585028865186873501),(401,869296994543485073),(402,106115355779234),(408,11806353092076257017881),(413,9408654724793481052317),(414,163425616602537183589726994436),(416,11363464595622852853780),(425,139649050722356),(433,900821092691943571),(437,2089328375840462830992616904319001),(461,15200689127221835259936),(467,45034442360716524695789590),(468,126035017979635242799349786),(471,557140120699091449401897525384),(489,60755606814121268473962560),(491,633902076090899977465238634549),(494,1139514621721690274),(495,1139514621251829917),(502,851279847053607069),(505,38387896215219308503482400),(506,864795044384989340),(507,9298023808193998979227),(508,1135012671898681500),(510,1135011022027219100),(511,26296424243129542303227924),(521,2398315440155648008200),(522,139104865722574),(523,1139516820879065241),(525,1148524020670759074),(526,114852565098902885036040252),(529,9408974489714014150812),(532,140200551743650),(536,628940642424331266672850813070),(557,122060220784775),(558,115457101809195093984813111),(559,188022797295683),(560,8376949633909195151592244694401028),(561,72241841050086835198623894),(562,887298196832829572),(563,896305396087570564),(565,126035128835749417312296977),(566,1459208065542299652),(568,15369609417),(571,125907571744901),(575,1026932878649892996),(582,262474119257666047147497807878),(588,127008023109777),(589,140753327743152),(592,1008890439305035872),(593,963883583378350214),(594,1035942826683719814),(595,1035945575865442438),(608,15053020595190753755202),(610,923326993851793540),(612,932334193106534532),(614,1148556458747240655),(615,986377388634980484),(616,119860593524899),(625,824258248953725061),(628,140753461944496),(629,1679508),(631,108313439240333),(646,62569032400989367489888392),(652,262474421489161483201370275844),(653,140204712886460),(658,810733703222796349),(662,1013430876330598560),(666,77379554490089513927573649),(668,9445746397716005101769),(679,1837518131762454546),(690,1540298698364862486),(692,15237433991083321770006),(696,101709120864280),(697,124826092304153396034289690),(713,1153060607929073883),(717,1139540462795194525),(721,1139547060267884750),(723,1139533860959944732),(736,262472306053458114634320543810),(738,1148554259522642124),(768,756685010740740136),(776,139103590449315),(791,15237474523479968129046),(794,1026913080930017320),(796,38387195238940657437827097),(797,21104030009139818081447655068085469228),(802,1639370194458083372),(809,1135037413527748780),(814,1648378493358686254),(815,1648386740299874350),(816,140203236532407),(822,58035486826500206351319188),(823,10330613552982870114321),(825,1144045712428351662),(841,1387141674270367764),(878,14020088513049668362285),(880,140204712665245),(882,1153045214430617760),(893,136904298733737),(896,20771337599837721755763337266649415684),(897,8191210140627708854419),(898,1769950938648330244),(899,1787965337157812228),(900,9445868003702573760684),(901,1751958533056086060),(902,1823994134176776196),(903,1842008532686258180),(904,9482747976100154253448),(905,15385147558008749203476),(906,1387199398966370324),(907,3449175),(908,3547445),(909,215421214167891416914290016281),(912,17613731421256547063769279142847102980),(914,3318031),(915,3350799),(916,3481873),(917,3547409),(918,1769972931565568044),(919,11806353092076256960529),(920,3252501),(921,1148524020469465245),(922,3318037),(923,3350805),(924,12987079838376689066064),(925,999908529421893767),(928,3449113),(929,2695449),(930,3514649),(931,3547417),(932,3219739),(933,3318043),(934,3350811),(935,2629917),(936,227799103071384259407772860436),(937,3514653),(938,3547421),(939,3318049),(941,3252517),(943,262474118076930293647676858374),(944,3252519),(945,252559716987521837668862312452),(946,3350823),(947,262472305979671133941301526556),(948,14499618272979467206722),(949,1783483730447679532),(950,307041169708493860410606764060),(951,1819512527466643500),(952,1842030525603495980),(953,14942340130748496445506),(954,32038674262801896899411984),(956,1176501089039917271056484411686916),(957,11252991316006586122306),(958,1878068121400131634),(960,13023964316573926596628),(961,3121461),(963,51177428023221085793878941840464576518),(964,19647332181198187853430801),(966,3137847),(967,1144005023517638709),(969,3547447),(970,3187007),(971,11363649248705133256724),(972,3252549),(974,1116978477883990077),(975,1026900988382969956),(981,3547457),(982,828750302635253896),(983,3318109),(984,693269394247027544480156811270),(985,900800198816596040),(987,3449161),(988,58337607600936672474448025),(990,864771401797632064),(991,1134987379439861884),(992,14610298737421724516418),(993,1143994578694602878),(994,963850593599782998),(995,819735405523927094),(996,1035908187637710950),(997,262470492148165809933201719312),(999,684627416702812184),(1000,29319919527919614859411478),(1002,1040442027995627655),(1003,11806208975238779346969),(1004,3514711),(1006,1008886589873487968),(1008,2150185501824428796423941451300870),(1009,12886237208),(1011,15839568035),(1012,657604719426961424),(1015,93394131737687874263891990),(1017,3514721),(1018,140754468692168),(1020,125909182521480),(1021,1144039658134233161),(1022,3416421),(1023,3449189),(1024,20771337599841348607198328976205774877),(1026,12987070831176427577376),(1027,3383655),(1030,32947139744644019507281964),(1033,3468379739159299039239),(1034,68916188137913341705371796),(1037,136354073264332),(1038,227056332455986),(1039,115759333124481663594061846),(1040,1031425481885687956),(1041,1148541615004549255),(1042,1013432525396541492),(1043,140754468700333),(1044,983027757818548728225922727940),(1046,37781330218940160975093792),(1047,1153045214564942031),(1049,9372067455024591216663),(1052,756683907134595081),(1053,55314555042511816999641128),(1058,900803498021822473),(1060,77380661164109754017374368),(1065,11806479192865823236121),(1066,19647258416744840498020384),(1076,1022644862607760090003017424928),(1082,122105418783589787157012497),(1083,140754468438173),(1090,9298167939326604247193),(1094,6491004969803574033366440089231420),(1095,96722367338178761611288624),(1100,1712333),(1101,103366442524805),(1107,140202833838225),(1111,9445877009802451091630),(1113,139103322087600),(1115,15053034108739421585474),(1117,1031423831812808851),(1119,125908041670854),(1120,269902968640626434001976442908),(1121,8412562077158187901096),(1122,136901345706137),(1124,905324692319305875),(1126,16711688373),(1127,8412616117053100818564),(1128,4612235510912603635741),(1129,140204712960188),(1130,12986944727637813633041),(1132,14647012062339038109700),(1133,9408978994413287415970),(1135,76170591772475986719899784),(1137,1117003217700716560),(1143,1720444883154198590),(1150,29319919527907518755242016),(1157,1270064574820999191),(1164,180758892994059742028555821076),(1169,125908511482057),(1170,10330361346456203501573),(1177,38388006882169101775986713),(1182,139102919516317),(1189,1400652473018236964),(1194,118208037290131),(1196,118209647976595),(1197,1040445877025054856),(1198,1116998822943662096),(1199,123709488177287),(1200,38388006895683750760792096),(1201,11806353092076257116189),(1202,1396163717401862163),(1203,828746454143139973),(1204,38387453493357689371549721),(1206,136349240836228),(1207,16711688345),(1208,8194355942810861777645007886712854),(1210,16644759606),(1216,11363649245956354228265),(1224,1035941177416278159),(1231,8052809881137044397161287738646548),(1236,1387212592636117012),(1241,103367843486942513972305945),(1246,93091014645392451370721300),(1248,1387177408666705956),(1250,14093884496543895789647),(1254,12618036868861838114889),(1255,12618036870511105556559),(1256,9335169523751355654197),(1257,2892057),(1258,1265564827914043424),(1259,1720444885033271358),(1260,945889557857517472536567668761),(1261,28412966809682178847457300),(1262,28412966809682178847457288),(1263,3383639),(1264,3383607),(1265,589329277375936477927898816520),(1266,18740379584583234373206036),(1267,3416445),(1268,37782916796576829731733536),(1269,37783433354953239219109920),(1270,37783433323428041827393568),(1271,421971238626495623837783361260723659489286),(1272,12987079838376621506589),(1273,14765236377),(1274,3468379716618840866835),(1275,13023973324872827199510),(1276,12655038443398636167190),(1277,9150274186628532019249),(1278,9445602263833815302304),(1279,1540282755446104086),(1280,1396149973036736534),(1281,3383679),(1282,314474552489432276284576596023),(1283,84122774044758),(1284,1013428127551529110),(1285,13490094213),(1286,13490364549),(1287,11363464594523139842073),(1288,11363568183911840456729),(1289,101715093749800),(1290,106115691282594),(1291,869295893421146248),(1292,55616233081574214498517032),(1293,3416349),(1294,2892061),(1295,14765432985),(1296,136350247157824),(1297,3121473),(1298,1153045214564942025),(1299,140754200043689),(1300,7674552683927042113669),(1301,29319919527919614859722784),(1302,3137889),(1303,1724931989905735712),(1304,101715093651496),(1305,123709488234653),(1306,1031432078888337540),(1307,2892097),(1308,1445708813008764960),(1309,240188780329896536974230421536),(1310,250093206785087918140614320157),(1311,115465033918161135642271766),(1312,15101173961),(1313,122060220735623),(1314,14093884498192558989367),(1315,140754199945385),(1316,15100780692),(1317,3137857),(1318,2629943),(1319,7010469897823791005838),(1320,84122639171612),(1321,120960038019220),(1322,8191061518541202309262),(1323,1153045214430568608),(1324,945882303675396962261567692846),(1325,139654687866966),(1326,16711139414),(1327,756688860037414952),(1328,136349710721076),(1329,103374632023873477340020758),(1330,1144040757645615145),(1331,9445746397715199426717),(1332,262470492037476332793191841836),(1333,103366442524819),(1334,896315842521899142),(1335,7933005284632488460420),(1336,1148524020201029785),(1337,38387896201690914952200230),(1338,140754468380829),(1339,707149264069992583),(1340,16979828884),(1341,112713432350856),(1342,3416373),(1343,1265544484197122068),(1344,112713432014995),(1345,68010194790009567702106260),(1346,828762948495548566),(1347,846844682422641374280125177878),(1348,869295894495002760),(1349,12986944728737324965905),(1350,8301741982433502462088),(1351,905307647808536721),(1352,123709488152729),(1353,14765432989),(1354,7010483406423381401742),(1355,9445872500154973159629),(1356,16980418724),(1357,1153052360450875589),(1358,9445746390018014355616),(1359,115465033918152339079282710),(1360,703187724824897537175839735820),(1361,14429741110),(1362,869295894495019144),(1363,2150098845719447346883892655210500),(1364,255037713018363349294941126663),(1365,37783433305389451108917273),(1366,1391681012522254396),(1367,14020097521897922011165),(1368,112713432014996),(1369,123708548612232),(1370,9150490364358582894632),(1371,314474552304843223513463930918),(1372,1121498015665127448),(1373,11437553318590417354790),(1374,1855518784765788192),(1375,38385793119740276106379296),(1376,38388006873149807692054560),(1377,6789163015433608175749),(1378,42207532655818064223487422742362464392),(1379,628941247698974383220416757902),(1380,15369576612),(1381,1445724208050700348),(1382,13758963848),(1383,37783433305389451108974621),(1384,274854729019115366590001463342),(1385,38387195225417763256680495),(1386,38388006895683748747452445),(1387,1589839396126556220),(1388,37783433305410893599178784),(1389,1387141674270367780),(1390,115465033918157287552933975),(1391,139103120875677),(1392,11806488200064608370720),(1393,1396149973036736550),(1394,12282208403),(1395,869298644079460514),(1396,846777897163399315),(1397,11437553318590417379366),(1398,1134991228871409788),(1399,1711437685778513980),(1400,8301904129064732737693),(1401,38387453493361538668937248),(1402,1589806406750928928),(1403,29319919527907518889558048),(1404,9445602257235134111805),(1405,11363649242107861958661),(1406,19647332235247982129479712),(1407,19647332235247982129446932),(1408,37783433305411993916112928),(1409,1544788004811014176),(1410,9445868003702574022860),(1411,37783433354935644885319712),(1412,37783433354935644281241632),(1413,28412966863738020437475350),(1414,28412966809694825110355993),(1415,9445602261634255175837),(1416,9408839379524223475862),(1417,10330613552982870097937),(1418,130855843790957),(1419,8117414171977224265868),(1420,76169411045734638519812244),(1421,1445724207111176252),(1422,1720444884026400827),(1423,141303955308668),(1424,122060556427421),(1425,17114554525),(1426,2531609),(1427,101167217877140),(1428,15237582613718174720022),(1429,1265564827779727392),(1430,29319845686869884097691656),(1431,864776896871931929),(1432,314465182133603519358027694100),(1433,12987070831177568067609),(1434,125907571515539),(1435,11806479192865823260701),(1436,1445730799080120340),(1438,1135030266030686356),(1439,8215069157966257656968425051930630),(1440,11437445226701668032534),(1441,1212509),(1442,761877),(1443,38386973832963681350492182),(1444,15369273477),(1445,1540278906014556182),(1446,19647258394216945212899336),(1447,10330505466592283009046),(1448,38388006873149807557795872),(1449,10330415389651463372805),(1450,130855843242033),(1451,1157563659410440256),(1452,990895282853224595),(1453,62870636653085369849487502),(1454,15790975927630359339028),(1455,29319919505397767626555414),(1456,7674624745369370738828),(1457,125908846542981),(1458,9371909852130196578344),(1459,86321730322579),(1460,2150098843603716459575852614696964),(1461,240188175608732311526922518545),(1462,41875144472763756836151099224833032332),(1463,8117553784115428565140),(1464,140754199847065),(1465,12986944728738600427593),(1466,16980025501),(1467,7416419872882147139732),(1468,9187383865151728066708),(1469,8191075030989150511246),(1470,11806353092076122742801),(1471,19647332212727234408218646),(1472,15089828501747556081668),(1473,1144044058731069540),(1474,1144038015242321948),(1475,8302025743298712887456),(1476,1157564758922084448),(1477,11806479192864883712025),(1478,12987070831176427241489),(1479,7674638264415596716168),(1480,66497856833787026402869393),(1481,68010121102126211715899554),(1482,869298643609600157),(1483,9445602263833815302289),(1484,136904298733721),(1485,314470321470415540720478142508),(1486,828754151395762311),(1487,828761847977156741),(1488,12617996332615759978518),(1489,9445602264933327036576),(1490,100617461989529),(1491,1153045213423935648),(1492,16980123805),(1493,1153045214564835488),(1494,1153045214095081632),(1495,1153045214095073440),(1496,9445746390018416705693),(1497,7416419867934143488133),(1498,828750302635278469),(1499,9933234309),(1500,101165808427141),(1501,13154549853),(1502,120956212289669),(1503,16711950520),(1504,12987070831177568362525),(1505,62871706577752443885592712),(1506,104466222637213),(1507,1153060608667295932),(1508,8117414171977224265876),(1509,140754468774076),(1510,13154820249),(1511,1873567272162672702),(1512,1153052361591693488),(1513,1013430327111630998),(1514,549700692145365843807141281937),(1515,7674750854956036792455),(1516,9298023808193663434908),(1517,1031425481885515909),(1518,38387453479834795660148768),(1519,8301827554674377588872),(1520,1139547607807819828),(1521,123708548628616),(1522,77379554359465331779715232),(1523,106113812078644),(1524,16980385940),(1525,1153045214429700129),(1526,1139516821281816738),(1527,1121496923267866772),(1528,1720444885033402430),(1529,9297978754048064987190),(1530,9298194926832661831741),(1531,9298059818841827450941),(1532,1153060607593291949),(1533,16980222153),(1534,136354408882380),(1535,140754199945369),(1536,981897982156210240),(1537,14094708658021262041135),(1538,11437373169107428777991),(1539,1144034165945630846),(1540,1148524020469465248),(1541,53199119357155448965939336),(1542,208924121587772),(1543,1802261),(1544,208915598762076),(1545,118211393142934),(1546,1711436584052072507),(1547,114362699284613),(1548,74961075566961964667256977),(1549,136353871487108),(1550,115464222261428487545389103),(1551,140204712960220),(1552,106115154485405),(1553,139654687866934),(1554,65803925514002631188525785215066701853),(1555,9334957830937624461457),(1556,519972560299795235629690440237428496515116),(1557,1153061707843354814),(1558,11437445226701466705942),(1559,11806488233050628382752),(1560,19949194611138482535448580),(1561,108312969494662),(1562,1026940575633997924),(1563,9297974246605583335548),(1564,4685968444562810036279),(1565,1062976519612522641),(1566,140754468438189),(1567,1540282755445891091),(1568,932341890627543180),(1569,65894390187793823386845316),(1570,269902968788186869195566759980),(1571,33551602663459632861003820),(1572,14905446628855839596585),(1573,140204712566957),(1574,981902380337037398),(1575,9445602263833748349104),(1576,38387896201692564689485856),(1577,16644759654),(1578,136354744426537),(1579,15301525545),(1580,1724914395572043808),(1581,314473645684265489936201023517),(1582,13023964316573926596644),(1583,136352864444457),(1584,15302459560),(1585,1589840494832894014),(1586,1117010918779699332),(1587,15033884768),(1588,136354877710377),(1589,1153027620231151761),(1590,515041394061004091374806638734),(1591,115461861443008313514999902),(1592,136354073288905),(1593,125357748551812),(1594,125357748822163),(1595,12618036865013211799574),(1596,38388006895683750760775712),(1597,68916889267324277317238932),(1598,122408425186410819356295234),(1599,119688342092277903713206338),(1600,314467903397401868480129982505),(1601,1711436585125765173),(1602,1585388571379613728),(1603,1139516820946182196),(1604,29319919473846178935898120),(1605,1153045214564933792),(1606,7674633752568625479820),(1607,6641516992599805034512),(1608,37176867309135595300978710),(1609,309514328670826706480123846678),(1610,1715907196182986784),(1611,110514207334535),(1612,1035933474190000169),(1613,1035953271506206761),(1614,114362699792517),(1615,38386973832963681350451225),(1616,13154820243),(1617,38387896273767753061204000),(1618,1720444885033402462),(1619,1067478469435760772),(1620,15237433991081509568534),(1621,66498484090639526938181777),(1622,17181941965),(1623,936844940499099788),(1624,828761848916754589),(1625,136903559659574),(1626,6493974569610130817159),(1627,1035945568818085929),(1628,1396163716931960851),(1629,1121513961738125353),(1630,1121521665902821417),(1631,12101960372664677203976),(1632,11437445232199360462895),(1633,28317776302992558027903688022702974432708674076676),(1634,3456759802610970293228846808983953707041439748),(1635,7674638256168252850309),(1636,11806208974138261053457),(1637,29319661214948090383171606),(1638,14020088513050138124341),(1639,215419702752330945951726510088),(1640,16711688376),(1641,1335320),(1642,12986944728737324933137),(1643,905324690909896837),(1644,76473745582594432687308852),(1645,255044968012293734397450125334),(1646,828750302635278483),(1647,1035950524204638342),(1648,7416419879479216906373),(1649,756688860172288040),(1650,139104060448988),(1651,77380587192420445796605976),(1652,140754468774108),(1653,1035941177416278153),(1654,1153047412648550576),(1656,37782510954696409440813088),(1657,6789217058628868120709),(1658,7010550965915685666961),(1659,17114800312),(1660,6198795142532256833576),(1661,828750302635163783),(1662,101165338599559),(1663,828750302635262087),(1664,37178048044889095121666070),(1665,309514329740872988338164072470),(1666,11074216069),(1667,55616491367525793297211525),(1668,824251100920053800),(1669,12618036868861838041110),(1670,465523892125557326400555437718122614956036),(1671,15369732297),(1672,1153051262080065712),(1673,29319919527921814218211350),(1674,4612122917624860639254),(1675,940931148534558564588571697184),(1676,114859759342597481028755488),(1677,1153045214564786336),(1678,1153061706232332450),(1679,115465033918157287351607383),(1680,9187491980684071280797),(1681,1802373),(1682,12986944727638283100185),(1683,7563957791726800871560),(1684,1148541614803345562),(1685,84628017354219986402648089),(1686,10330613566177009647636),(1687,67),(1688,16980385988),(1689,19647332235249081641074710),(1690,1153045214564941981),(1691,103670074941846170930438166),(1692,1153061707239112879),(1693,15237906891035434999890),(1694,120959769223301),(1695,8301904129062719258757),(1696,1139534415682830481),(1697,936859236700594329),(1698,5903665252851260727429),(1699,1153061707440578750),(1701,9445746397715199697049),(1702,140202833739929),(1703,14020097521897586565149),(1704,869295893421146260),(1705,103366442524825),(1706,7416419872881677353108),(1707,76169742915970285777748092),(1708,15369576596),(1709,1153061708313141438),(1710,140754602811582),(1711,139104060145821),(1712,1153045214564450461),(1713,11437553318590417354774),(1714,1139516821349032083),(1715,11437553318590417379350),(1716,16980385925),(1717,140754200043673),(1718,11806479192865823432736),(1719,1679381),(1720,58035265456512438152527895),(1721,93696436884977388666396697),(1722,103374594981762691779313686),(1724,106115490029721),(1725,96718677692073663508422681),(1726,1139541011276013700),(1727,123708817047700),(1728,38388006895667805359087654),(1729,77380403053827704187617437),(1730,10330505461644010897425),(1731,8818579612809165349060),(1732,9445746397714998100125),(1733,2576128490155799620174094440783916),(1734,1441256888481579040),(1735,1139532215585407016),(1736,139104932896988),(1737,140754199961769),(1738,981897982155882520),(1739,99516138307731),(1740,15237433991081979469849),(1741,122060220211335),(1742,9445872497404113436834),(1743,14905541226988472623148),(1744,62266801009150399167463567),(1746,14020088513049064284205),(1747,136900472651816),(1748,15385147558008279416877),(1749,140754468700221),(1750,16711688361),(1751,10330307299411780313096),(1752,37783433305411992103944221),(1753,4686022490505305563183),(1754,101167217844357),(1755,38385793119740276307787798),(1756,8301827550826086908040),(1757,633893310308972276957801005110),(1758,139104932864184),(1759,14765432979),(1760,2576128491667288936085707345477676),(1761,11474446838077608960055),(1762,1585320401457225760),(1763,16710942774),(1764,14093884498193632993367),(1765,1950088878576943126),(1766,828750302635261975),(1767,139104932520105),(1768,1116979029519540358),(1769,8276094660117651752209828521984032),(1770,144294679032498808326202026140991415001134),(1771,8412679160296561352741),(1772,9298059812248247607377),(1773,130855843766437),(1774,178283314408939000453610389508),(1775,51177306242105847302383458256748167174),(1776,16711139430),(1777,1139533865859792992),(1778,262470492037476332790507159556),(1779,1000352269719158943043713048608),(1780,1035911483957256216),(1781,11363649242107862130708),(1782,10330505479785952755729),(1783,8191322755910046236806),(1784,1031427681043259561),(1785,119687567288493311217205314),(1786,120959769190533),(1787,11437373172956055117849),(1788,2576128492272046993798201755557932),(1789,123709823656081),(1790,15237433991081509568537),(1791,125908846616709),(1792,15839567909),(1793,792374714829100677082189766688),(1794,15385134050510213890067),(1795,999903581619535899),(1796,69217054412140212074381445),(1797,129757741490309),(1798,1540282755446136851),(1799,1013431975908999325),(1800,6936696433977169444957),(1801,14647106643980540108804),(1802,2251609936497299083896645445173292),(1803,119687567144360528807575596),(1804,15089914069593136472110),(1805,124826276812127629019258942),(1806,250083535267882063511752671273),(1807,7305658333200229924999),(1808,1139534414273028249),(1809,7121267459154894831764),(1810,1711436585126035507),(1811,1153051260939264199),(1812,1153060604506030237),(1813,981897982156111924),(1814,855785096552431751),(1815,14905446628856175190060),(1816,1121502422502916148),(1817,127007486189734),(1818,1135026966690889852),(1819,9371959419221405409406),(1820,1035947774888738918),(1821,106113677393948),(1822,981897982156013608),(1823,140754602934447),(1824,9408979010358152175778),(1825,314467903397401870129397424169),(1826,59243416400319521383055493),(1827,14020088505352482988085),(1828,15385147558008749203492),(1829,983009018693486864887852507156),(1830,14905446628856040955950),(1831,6198808639032118452264),(1832,5756032705080064180249),(1833,93702598165064096694992915),(1834,88520954478620),(1835,88520953921552),(1836,756693258352263196),(1837,828755251309977736),(1838,6494042131851214160008),(1839,10330320810210796642311),(1840,102266461036706),(1841,6862949995027451101320),(1842,76472675441733133644497041),(1843,14315123785353289572356),(1844,105015642783906),(1845,6678405983748827086872),(1846,11363649248705133297709),(1847,6789108968389184987272),(1848,5192866378962872400102625258250409),(1849,855785096552456327),(1850,11363685274753373192237),(1851,9445746397716005118112),(1852,549700692219197857197966205078),(1853,77378373754336014845100192),(1854,1013411083510292628),(1855,136351724003460),(1856,9482567807375242477704),(1857,37781330218939061262123040),(1858,136349710737540),(1859,1117016417478754461),(1860,84628386433217747979804692),(1861,1153045214430232721),(1862,136354543165644),(1863,140204377366732),(1864,1116971878934913049),(1865,1116984526607818884),(1866,16980418785),(1867,628940642424331268322118254734),(1868,84122774044726),(1870,981895232839811205),(1871,9297920205609078169724),(1872,1873531533537984534),(1873,16980582584),(1874,810732055700734004),(1875,139100570427549),(1876,172884213794315999365151217887529065201710),(1877,14093884496541143916583),(1878,1117023562760503398),(1879,1153060607929049296),(1880,1013415480079679516),(1881,10330505457795518857223),(1882,8486466154740724072582),(1883,136901278285876),(1884,1116971876787429401),(1885,1116979029653635204),(1887,29319845686888028388589600),(1888,250093206342352544623625445398),(1889,1035927981732978822),(1890,69520023849408354581545094),(1891,7674777890300112265352),(1892,3456787025699210412184038061023333265229160470),(1893,14094388902452416749655),(1894,1117016417277452492),(1895,1153045214430601376),(1896,19647332235236435579535368),(1897,136904298537113),(1898,8117553768722064375948),(1899,633883637574105654933947916441),(1900,106115221495971),(1901,1121498023382663192),(1902,7674777876553801015432),(1903,172881056005580874663032708443925809012742),(1904,314470018906806646047871598609),(1905,1117024113858846924),(1906,16644497534),(1907,232759023551541112353339916308),(1908,9445872497402972487837),(1909,9445872497403442348194),(1910,963883583378350223),(1911,1391626030229389320),(1912,1121497474365390900),(1913,1153048512093036720),(1914,837764099563708551),(1915,136354743263273),(1916,1117003218775326857),(1917,981897982156275784),(1918,136902151053465),(1919,8486204919017993150497),(1920,936844940499099784),(1921,1153051260939264175),(1922,38386863053417298511839264),(1923,1139547610291798184),(1924,8264843959344669401113),(1925,127001042673703),(1926,1144040757645844521),(1927,140752589652175),(1928,10330505479785952739345),(1929,828762947488784520),(1930,433311053604868139712348897324),(1931,10330568516987066195975),(1932,2150158270771006118239079124811820),(1933,71334740861516989099909265),(1934,11363757328498919055401),(1935,38385793119740276307787796),(1936,9150274191577006022788),(1937,1121520017173192864),(1938,136901278089268),(1939,9150409305613543809165),(1940,9408979010358152020125),(1941,936859236700463239),(1942,9408979012007419617442),(1943,10330469431197724491796),(1944,136349240819719),(1945,702645111263600673),(1946,77380403053827703516528797),(1947,97019507005258390101475335),(1948,125908712800453),(1950,1000352270494106844473351045152),(1951,16979828883),(1952,16644890750),(1953,16644890678),(1954,5131999333438996736523977849225361),(1955,140754468479133),(1956,8117414157133615865989),(1957,8191286718314249896081),(1958,8301967182756507205777),(1959,67405252188283597323616392),(1960,810740298816233524),(1961,71939609626716073085943942),(1962,2150098845719558013830939430526982),(1963,14905446626656480772125),(1964,1387141674538803220),(1965,12282167320),(1966,1000352270494106844473351020576),(1967,7748727289401961281181636551303190),(1968,124830113842983000930181145),(1969,564563529583925776382690467982),(1970,1139516821281841314),(1971,1540282755714834454),(1972,96725429056282854917668884),(1973,1400689311288639550),(1974,1540300897656692758),(1975,1033125766064871907334),(1976,1139537711398584407),(1977,11437553313092724973609),(1978,1008890439170834528),(1979,7674566190327542120583),(1980,16980385952),(1981,16980385945),(1982,1139537711398125655),(1983,11363649245956488470569),(1984,1071983718196174983),(1985,11363649242107862032389),(1986,16980336836),(1987,9150584980637319004314),(1988,18135916674775919785852948),(1989,15237474527328594223126),(1990,18135842874288826065534996),(1991,29319661129369800717606937),(1992,232759023736076107084845989908),(1993,136352864460841),(1994,136354743509033),(1995,232759023736076107085114449942),(1996,84628386433217748785111057),(1997,1117002668414541833),(1998,1026913084218597400),(1999,1153060608130384072),(2000,12618144956902162350131),(2001,139104932405401),(2002,29318849450111458238210070),(2003,9445872501804441804985),(2004,140754602811567),(2005,9445872497404247654562),(2006,140754602811585),(2007,26296350433634148407255060),(2008,10330505459994743455761),(2009,6641530511650326749316),(2010,421971238626555051005072979392653101989910),(2011,9371765736939972976680),(2012,552147553871704218008820039700),(2013,140754468774113),(2014,140754468741308),(2015,140752589545632),(2016,12618036865012607639574),(2017,1000352269719158940293994381341),(2018,12986944719391476154397),(2019,11806488200064071442464),(2020,515045625780947561594479673489),(2021,633901771793459269997859078177),(2022,837766849014022289),(2023,15369412741),(2024,936859236566245521),(2025,515043811359164434478686937128),(2026,55616491349509745386070151),(2027,123615875086324775648419849),(2028,10330415394599735599109),(2029,11806208965891655467037),(2030,945896811412547758550583722047),(2031,8043721778971679006760),(2032,6789122479188066500624),(2033,9445602264933327044641),(2034,1010191112170163810792387452994),(2035,1365185175439622160390),(2036,1139516821416157346),(2037,15089733919008555704326),(2038,7637857366808617689224),(2039,9334863232799689334808),(2040,15369576611),(2041,1013402285940146216),(2042,9445746397716005126289),(2043,114362699776135),(2044,1153045214430568641),(2045,6678405983749633261592),(2047,12618036868861837647879),(2048,1153060607593242805),(2049,3122248619648405961909656206986831367122337798),(2050,17249050688),(2051,1144039658134233129),(2052,29318849481636657039179805),(2053,900819987944882217),(2054,38386973832963681350492185),(2055,136354743509065),(2056,1026904284836995096),(2057,1720444882952609847),(2058,77379554490089513994657937),(2059,125906430894213),(2060,905324690440110213),(2061,37783433305411991298637853),(2062,37783433305411991298613273),(2063,8449491590253261398165),(2064,1157563659410440288),(2065,12617996332616364138518),(2066,9297771570875368996936),(2067,12986944728737795022865),(2068,1153060607929049303),(2069,136352864460901),(2070,8486484173537817460935),(2071,37782510923150869070585881),(2072,8296300305348318085153005750108166),(2073,8449622215535726493768),(2074,76169411036720840517574803),(2075,1010196854899879905402200621122),(2076,17614096561584327188257083269163917359),(2077,6789217054778697719869),(2078,11806208974137992618001),(2079,255041944922882352690147565590),(2080,8412372896833289904169),(2081,8412471982622296277095),(2082,1121476580557750326),(2084,123708212748436),(2085,1153045214095081665),(2086,9445746397715266904224),(2087,15100977309),(2088,37781330218940160975044630),(2089,7121294481852439077007),(2090,15101100189),(2092,13154590853),(2093,118779396986059571631013892),(2096,1144024264971444265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2725780,get4 s2725780 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2725780 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155a401c1f31711 0x31da404c03b006e 0x2c7c03b8ccd0d16 0x330c38f8cc9057a) (w 0x3fc02287630e0a 0xd9c0b3816b003a 0x277c4f083330272 0x20dc3c287450efe)) (q (w 0x10e421f82e10e32 0x270c56d8a7d0f46 0x8b452d888b12e6 0x222c1eb880304fe) (w 0x1a6c49c802f0f1e 0x1164e4835304a6 0xccc11683a70aa9 0x1a644cb81390b5a))) (q (q (w 0x272c456869b1272 0x200c02283c30782 0x94c4e483d70f1e 0xbe1a9802f1116) (w 0x1162d585990015 0x3b3a129c6531a21 0xf3c1a543538b3a 0xef45b443a7820a)) (q (w 0x4dc72f831087af 0x1dbc396870d0eee 0x1c1621f843905c2 0x70217ec1f905f9) (w 0x10fa1fbc1bb07ee 0x3ce238fc3c903d2 0x11d482c47638ba6 0x200e08e88ac8f1f)))) (q (q (q (w 0x41224b9c5990aa9 0xbc470f4a5b823a 0xbc605f8ac7158a 0xd2a59dc38102f9) (w 0x2bfa5b4c2b9056e 0x2e2619981e5020a 0x1c0452285030dad 0x9c08080471406)) (q (w 0x2bfc699858b0f42 0x2afc5a884391d06 0x10245c486ad0666 0x132c2d747018792) (w 0x16e463c4cef8986 0x34066808ca298f3 0x310e621848f0015 0x15f42c48a510aa9))) (q (q (w 0x35de23c8d7e9a93 0x17dc29985911c55 0x8141a988250bf6 0x46c0bd4d7f8dee) (w 0x244c3138a309b47 0x32466488b069d37 0x2342988ec71451 0x3b1e2048eb69d7b)) (q (w 0x3ec3f58c850aa9 0x224c0f38ee71952 0x247c7a389110b72 0x239c12e86951f4e) (w 0x1bac76389070722 0x189448a4c858272 0x3b3e34d83969d8f 0x247448a8f071d35))))) (q (q (q (q (w 0x26ca74dc6971d9e 0x224c07e85810a32 0x742f28dc513f2 0x3c1c6428f471dce) (w 0x37f439e87eb1f96 0x245c66c89110b72 0x245412e8695123e 0x239c48686ef0d2e)) (q (w 0x1a644878139123a 0x3a6c1c9886f1c62 0x33663138912990b 0x321648e8c851d45) (w 0x167c5fd88251449 0x3a6e486891d0dda 0xe444378639120d 0x247c7518fa31d9f))) (q (q (w 0x245434d89050d2a 0x247434c890f0d2e 0x321674d8911190a 0x3a6e13f8a311d9d) (w 0x3212767cea31239 0x2452773cf251ea2 0xdfc34b89051d36 0x1a5448f8ecf1dce)) (q (w 0x3b3e62086729d37 0x243a773c0050259 0x3a6e74d8f3b8d32 0x3d46299853f1c55) (w 0x12a4301859f1f3d 0x244448e86ed190a 0x1bb47dd4c859d36 0x3a6c488891d1f4f)))) (q (q (q (w 0x2092642cc851226 0x24341058f2308e2 0x1bec48a88e70c52 0x245437d88e719b2) (w 0x209656b85e288e3 0x3b5a66cc6951235 0x35d2424c20f1092 0x210c41f87930e2e)) (q (w 0x151c34386551b92 0x1cf4337884d065e 0x1a5c48a825d1bfa 0x16e41c888e7190a) (w 0x38c409c8cd9123e 0x1be448d839310de 0x18a479243939236 0x239c1c9890d122b))) (q (q (w 0x246c79d891b0722 0x31e21c9c91b19a2 0x19943844d758766 0x275a718cb9507ce) (w 0x6440ed481f903e 0x27f418d8b949d37 0x3c9658781fd1daf 0x3f2e2dc8139103d)) (q (w 0xe4c488869708e1 0x2fb45e543939236 0x63c0dc44718636 0x411e0ce8a509ffb) (w 0x412679c86490c15 0x1c1a13ac2750bd5 0x76a82bc06b00ca 0x3d42829c44f20a6)))))) (q (q (q (q (q (w 0x2fc0eb4f518b22 0x3d467a88910a0b3 0x1b5a021c1f30085 0x1a6448d505d8812) (w 0x35c011816ca0bf 0x1a6c482402380ce 0x1fac5018c8508ba 0x418e2f58f3b01af)) (q (w 0x418c0f685991125 0x15f428e8cd9123e 0xe4c483891b1ea2 0x418c29b8e2aa0c7) (w 0x35c75b506389ce 0x246c7a88393120e 0x15f428e81f50bd6 0x35e7a88393120e))) (q (q (w 0x3cec06b90631099 0x117448240d79236 0x321434a869b123e 0x418e0fd81da9ea3) (w 0x11c2832c9cf14d1 0x30c01544718de6 0x13da833c319040e 0x3f7436c50698166)) (q (w 0x32b636f8cac8db3 0x3f762dd851f0bc5 0x17da835ca5116ed 0x19ca836c5fb01ae) (w 0x41be34186890dd2 0x2eda7d5c6f31f55 0x4845de50718242 0x2ede0b88bb6977b)))) (q (q (q (w 0x3aa763c6971d8d 0x339210cc219065e 0x4745464ce5994e 0x41ce75b891a951b) (w 0xd4a174c2e90edd 0x166459050758dfa 0x3b9e0068ee69643 0x15ea83bc8d90f81)) (q (w 0x3b5201cc5530072 0x7c46c24ed58b32 0x41e663f8c249b0b 0x2c5a073c0bf01cd) (w 0xc6618c8323172a 0x1cba58bc6e91855 0x1ab480d4c2b8812 0x24041ca8888a037))) (q (q (w 0x416e083905aa0f7 0x21a283ec14f142d 0xb2417948698b72 0x41444f42f38756) (w 0x7b46d843ab90f6 0x2441ca8e5a9b63 0x86010846c9cb7 0x11b623d80a909ed)) (q (w 0x22fc2498a6d1ab1 0x29b6313890089ef 0x17bc5238697136e 0x253c37d8a6ca0ff) (w 0x41420483fe94db 0x1a6483d89cb132a 0x364c35589370d2a 0x29b431383c11202))))) (q (q (q (q (w 0x1a5c83f89b7123a 0x17be2d088ab0bde 0x38f2536c11906b5 0x3fea83fc5910b3a) (w 0xc3c38f4ffb8232 0x44c090896ca103 0xb8426c8a68a107 0x305421f84390d86)) (q (w 0x4146d74c159a32 0x130c26385da9b5f 0x249478b8706a10b 0x3f560a58fd4a10f) (w 0x329280ac5492029 0x206a844c9d705da 0x2bba845c5910b3a 0x10241e484371446))) (q (q (w 0x423e0c781daa11b 0x378a7d6c6e91f59 0x48c7fd4de38b3e 0x3d361048f4c9ff7) (w 0x3ef229cc59d0a71 0x1b7c61e50918dda 0x2a261c88a88987b 0x2f2a20cc4191ac9)) (q (w 0x49c7044d658de6 0x311e3198c469c13 0x3e7a5eac1fb17a9 0x1bcc67446a98d52) (w 0x2f9637e8be4a127 0x233a268c4d11725 0x120c66548cf8246 0xc6610983189727)))) (q (q (q (w 0x1e2222fc45f1051 0x173c1d74789861e 0xa6e14d9038875f 0x2daa414c1351551) (w 0xa6c6ea4aa983ea 0x2dae6088c148537 0x304637e821d1a35 0x30562ee8e550be9)) (q (w 0x1302665c3c71991 0x4e45c0833d103a 0xa7466681370266 0x2e0426086310c6e) (w 0xcf654d8b04853b 0x1afa31bc2a117b1 0x3a2a40ec6af0ade 0x1a6c4964a9b8dee))) (q (q (w 0x283a6eac13917b3 0x18a44bc4a0f879e 0x243437b8bfe9d17 0x2f1e3788bc6a073) (w 0x7942048c5920b9 0x425608b855498b3 0x2eb62e5904d1759 0x20ba646c5491919)) (q (w 0x164471a482f8b92 0x322e2e38c8a9c6b 0x41366b985cb1329 0x1e443ec85b114c5) (w 0x194c150867294c7 0xa245828d110a2a 0x150c34b8be3117e 0x10245314d119482))))))) (q (q (q (q (q (q (w 0x222448e904d0272 0x22ac2d08d3494c7 0xa1c5644d35a07e 0x28942f789ad204a) (w 0x298c69a89851e46 0x1a5434b89cb136e 0x24741c8894f072a 0x1a644ca81390716)) (q (w 0x2efc1bf893720f6 0x17be48085dd2042 0x18a448ec697136d 0x34d631489b694c7) (w 0x3562531ca630bdd 0x26144d6902502ee 0x298c34b89b70c4e 0x40865df85ef0bba))) (q (q (w 0x26126d1c08d1b45 0x38d4687504d8c52 0x290431389ad09ee 0x238434b8543136e) (w 0x298c4c28bbf072e 0x9fc810835f0866 0x18a42f744f78bde 0x11cc0168a3494c7)) (q (w 0x26b44c290251ab2 0x17745df83870c4e 0x13dc4a785ef04fe 0x24da27bc91d14c6) (w 0x13de27b85ef8d36 0x15ea48ec5a11a79 0x343a2cac1910b2a 0x187c51f4a638b22)))) (q (q (q (w 0xd8e1b18e9e9c6b 0x21a274fc5ab0375 0x408639e87470fee 0x355a661ccc11985) (w 0x1a544e54d57811a 0x233c5768814a04b 0xe2441088c50486 0x1541814821938e)) (q (w 0x1efa84bc2730c46 0x42664648ce119fe 0x426e4db8697138d 0x287a84ec38d138d) (w 0x13dc4e3509f8b22 0xd8c0c150a19346 0xd8e091838916ee 0x42644c286292135))) (q (q (w 0xd8e1b189010246 0x3e40cb818d1679 0xd8e84e836281f3 0x5fc6aa88c91aad) (w 0x1c9417543898246 0x1cac3978fc301b6 0x17a424387f70f56 0x1cc5c9830f16be)) (q (w 0x1cc2dc8b1e80e7 0x22ac4df89851bb2 0x2ffc5058863129e 0x4bc10081e12142) (w 0x24040a6893715da 0x48c0a789951042 0x271c1b1820303f2 0x26dc721902480e7))))) (q (q (q (q (w 0xe244c289c70d2e 0x80c4a780732142 0xd8c09188211202 0x1a6c4e34073a13a) (w 0x271a039c073126e 0x1cc4ca83638d32 0xe263d5872e80e7 0x5b2397c2011fa9)) (q (w 0x3532410c1671fae 0x4740c148c98a86 0xb6427a865295db 0x13d62dc908885b3) (w 0x24ca5bbc6e71449 0x24147788d578b72 0x57c13f8397120e 0x247a6eccc850726))) (q (q (w 0x9fc1cb8dd919ee 0x34ca6ecc39302be 0x3cda778c3b90672 0x2d2c1b24f378272) (w 0x156a5a5c9e113be 0x2e841b24fc388f6 0x40c42c584c09743 0x149421c8b511e6e)) (q (w 0x41b40ff81e11126 0x24cc2d885bf0b7a 0x241448f81390812 0x242448b8d930d2a) (w 0x21bc1c98907190a 0x2c72484c6f71afe 0x18f4501867f0caa 0x1ab421c8b070f42)))) (q (q (q (w 0x3f3248bc4050772 0x1a6c6ec4b1d864e 0x24244738d7f10de 0x2ec60ff8bb09213) (w 0x3cea6bfc5111609 0x1eac61549099212 0xe243fb4dd99086 0x24146ab8eb68713)) (q (w 0x24244888393120e 0x1a6c642905f121e 0xc2c64a86dc9d6f 0x292c7e34c95878e) (w 0x1ea43f988689e77 0x4bc5d04fcd8f42 0x83425b817b0902 0x2944615884d0a8e))) (q (q (w 0x1eac3c987171126 0x1024421883f11a2 0x247c35685b908ba 0x244434d8cd9120a) (w 0x243c1c989071212 0x321475b886f20be 0x224c5288e6e9743 0xf242c48ebe99b3)) (q (w 0x376422e4e6f83da 0x244464790731bb3 0x2ae41c989071212 0x21bc518905f121e) (w 0x24345d08c851d6e 0x2e8675b886f1462 0x3adc43789151461 0x323c66c49159742)))))) (q (q (q (q (q (w 0x1a6c4828dd9109a 0x24441c98907190a 0x247c75b886f1212 0x417c487891519ee) (w 0x14447308b14909b 0x12dc71583b10d76 0x6d40d489e70d5a 0x247c0e480d70b32)) (q (w 0x35546a48555107a 0x2ac47a8869520d6 0x21344738097023a 0x242448888b5121a) (w 0x243c1c98907190a 0x224c75b886f20be 0x35e4898ec7122a 0x11f40f08ea502f9))) (q (q (w 0x10246a4855707e6 0x247c48286ad0b72 0x35c5288cf70d36 0x32144848911122a) (w 0x417c4878393120e 0x2f0206bceb710de 0x210448f87f30b72 0x241c6428f510d2a)) (q (w 0x243c48489110726 0x258a06bc0d720be 0x152c51541a98812 0x1bf47fc41b58b66) (w 0xe4e0558b608393 0x349201ec4750079 0x2dac2f5484d8b12 0x3ad2437c5890792)))) (q (q (q (w 0x1aea449c00508ea 0x13662c285e309b2 0x2f5a35dc6f31cf5 0x246a45ac32f0a8e) (w 0x101c38540d781ae 0x24160c681ba91cf 0x9f2437c1ed10dd 0x4d47594907809e)) (q (w 0x17440ff8e0e9213 0x2e2c1828cc6921b 0x24462898990921f 0xf9423888c30649) (w 0x173473b48c38656 0x244e57380d68b9b 0x35a48ac5431ce1 0x46461b43e587ca))) (q (q (w 0xce420683a89237 0x6b4657491f8d6a 0x264606181fb03b6 0xe62528c6f1152d) (w 0x2a5e0bd817d0122 0x42c4b284071c2d 0x8ec3ae875b0e6a 0xc6472e423b804e)) (q (w 0x27fc6994735972a 0x1d6e0f98d370b72 0x2e523aec59916dd 0x25960fd81ad19ea) (w 0x3f0a4ffc4211729 0x5cc5cf4ae78b3a 0x2c3e76b8b0e82e7 0x33ea5b0cbff01ad))))) (q (q (q (q (w 0x187c4d94b6f8102 0x233646680d6973f 0x401a5d0c1271415 0x26e4481802f1592) (w 0xcbc2a38c6e97af 0x12d242ec5b910ba 0x11cc6ac8a35005a 0x26dc765833c986f)) (q (w 0x229453c85570a8e 0x3b0431380fb10be 0x1a2c61b885d1bd6 0x19bc4d985630902) (w 0x29f43a287d91086 0xcfc3c587910f26 0xccc2dc86f90d2e 0xb6465745638272))) (q (q (w 0x151c6358689172a 0x4084246485d865e 0x3e644f68d1513ba 0x217442f81f100de) (w 0x22947a389b70d5a 0xccc2dc86031d82 0x12364d888d70272 0x11cc6ac901f1591)) (q (w 0xccc2b18c2c90bb 0x1a5c49689a71baa 0x159a616c33f10ba 0x30de3ed88431c6a) (w 0x1a545eb86271859 0x36b4668837b0d2e 0x10042464c6f919a 0xccc2b18c051bee)))) (q (q (q (w 0x2f5c6168c6f1b8e 0xdec37c86970d2a 0x12364668dad19a2 0x11544488bc50649) (w 0x2b6c1a383b3020a 0x1da2b1c3331162 0x3fc4fa816903e2 0x8dc3858cc50e3a)) (q (w 0x1d1c38c8563046a 0x1004207840d186e 0x23ec2dc8df706ce 0x158a03bc1390666) (w 0x404c200840f0fc2 0x1f644218c3f153e 0x1e2c3c8879314fa 0x4e447d85b900ee))) (q (q (w 0x122c1308b0c80ef 0x23a447b88f900ee 0x2f5c07b85b9091a 0x33441bd86970d2a) (w 0xcfc6d686f910ba 0x32dc4794077919a 0x1a5c42e80771316 0x1a644668dad067e)) (q (w 0x108432588ae80ef 0x3e62246c443142a 0x16e409c8ca90e7a 0x1c2e34c89768ac7) (w 0x1be463588570ac6 0x158e34d892711e2 0x1af478e84d91889 0x1dfc3f584890a96)))))))) (q (q (q (q (q (q (q (w 0x32a45868b0b1056 0x1a644bb85b90272 0x1ab4199897f12a6 0x12342b1471d84ba) (w 0x25ec38e83b313fa 0x1be44be825d0c4e 0x233434d8927118e 0x158e369807711e2)) (q (w 0x25da38ec4471c61 0x1f8620086991f96 0x261a2b1c6970ac5 0x158e03b85630d2a) (w 0x33dc22b87e1130d 0x1be42b183910656 0x158e03b869b124e 0xfac4bb8f8f1139))) (q (q (w 0xcac22c86990766 0x3bea1f5c6f90722 0x16a434086890a16 0x424c23886470b2e) (w 0x1f8646386f918c2 0x1f8242bc8d918fd 0x249c2b1898507d6 0x1de46680770d36)) (q (w 0x36b443686971bd1 0x3c743c18da487d7 0x22be42e887e8ac7 0x21e46d688cd067e) (w 0x1dc1f5896f00ee 0xfac457407792de 0x21e437d83eb867e 0x14455948af90fa)))) (q (q (q (w 0x231e2a18a9d19be 0x38f461a86271c71 0x12c445f833d0a2a 0x15d434b859f118e) (w 0x1be479185430bfa 0x150c2fe859d1b5a 0x266245fc6990df2 0x23d419f862710ba)) (q (w 0x231c34b899a918f 0x1dc6d688bf118f 0x171c81948bf919a 0x22742d08d210dca) (w 0x1e2c4bd8a7d141e 0x261412e83670c4e 0x4e434b87e112fa 0x1bec47883330df2))) (q (q (w 0x1dc45788bf12f2 0x22fc38588cd12de 0x22be34d892680ef 0x249a03bc8bf00ee) (w 0xf3c34988bf9b26 0x9f24a9c1050df2 0xa34228804f05ee 0xd1411683b31512)) (q (w 0x1a5c4938333068e 0x1be44a989851b9e 0x254e082832b0722 0x1e143a28d2b0e15) (w 0x1be40f08953117e 0x1c2c0fe889c8e17 0x227410988448e17 0x29f43a28a0f02d6))))) (q (q (q (q (w 0x9741b3878b0f22 0x22bc0f083330272 0x1a6434b897712fa 0x25bc03b870b11e2) (w 0x1dc38587e0908b 0x3b02385c845130a 0x189c4c688a50272 0x1f8634c8333118e)) (q (w 0x1f84422c627125d 0x30b44c547e18d36 0x1a545eb87e11332 0x3d1c34d86990d2e) (w 0x275469547e18df2 0x369c5b288e91122 0x15f42cf87e111ea 0x1a5422486cd1e8e))) (q (q (w 0x1a6437c81e10d56 0x112619f8f070d36 0x1c2c3f0c33f10b9 0x22be5cd8c4690bb) (w 0x189c45fc1fd1149 0x1aac1bd8697185a 0x7f444849538df2 0x189c452495392a6)) (q (w 0x23ca4bdc8a31122 0x231c4a9897f997a 0x2f5c1e7897b042e 0x275634c86970d2a) (w 0x24044d68627136d 0x2abc10588c69513 0x260438c8837117e 0x283a45fc3330c4e)))) (q (q (q (w 0x85c3c588a314fa 0x30b412e88c706ce 0x22fc4c58dd5134e 0x1a5c34a8bd70666) (w 0x1be4355837b0d32 0x211449648bf93aa 0x1aac1bd8697117e 0x85c46348458df2)) (q (w 0x1a545eb897b12a6 0x211434c88f30d2e 0x3fcc74488c6917f 0x41450787850e8a) (w 0x23a44798333117e 0x1a641bd8a89108a 0x112442e86ab0d2e 0x1c2c37c80770866))) (q (q (w 0xfaa03bc6f9144e 0x25bc03b88791b5a 0x1f4434583f280ef 0x1dc466437b8b72) (w 0xfae2e3859480ef 0x196412f8c0305dd 0x3582173c40f05ce 0x9c09f42ef842e)) (q (w 0xfce2ce8a52827f 0x124c25844498246 0x76428b81d48b2b 0xdbe1b780d68e17) (w 0x194a422c3371c09 0x1bf482544f189e2 0x1341b646538a86 0x44c711485d809e)))))) (q (q (q (q (q (w 0x308406b48bf828e 0x9bc0608302918f 0x9be3cd84108183 0x2f22466c2c30695) (w 0x7f418d8325172a 0x254e03988888637 0x1db24bdc02d0991 0x161431d49d59b8a)) (q (w 0x9be396826e8c77 0xd0a404c8091691 0x20fc38c87171f42 0x3d72513cdc91086) (w 0x377a529cfc71c9a 0x1792544c34501fe 0x1a346664a9d98ba 0x2f2627b89a2953f))) (q (q (w 0x2252581cb030acd 0xd1450780fb1492 0x308661f908697af 0x16e4616c6951271) (w 0x292608e8a48986b 0xe0459d883b0305 0x20ee1e387708703 0x240a54fca9f0689)) (q (w 0x36c40864b3b8d2a 0x1f4400e81670d16 0x277c61f87f70e8e 0x4360f985e50fd6) (w 0x24623e8ca7f02c5 0x7ac80d49198782 0x333432a8b5494ff 0x18f44464b559716)))) (q (q (q (w 0x20dc5778ccd0afa 0x150c53e87190f46 0x2252446c3c30d5a 0x1c46444c379b62) (w 0x35ec52589d698bb 0x31be25480769497 0x3d9a1d2c3a514d1 0x38bc6994c858b66)) (q (w 0x32de09c8f2e991f 0x1a4a668d0231a19 0x1ea468b4cd98786 0xf1c39f874513ce) (w 0x33ee2018ef099eb 0x343609e84870acd 0x34cc57f80271c25 0xccc1af80f71d06))) (q (q (w 0x1abc4124d178786 0x4f409f4d218afe 0x1c5c6b38343068a 0x210c41f87930e32) (w 0xac256ac45d15aa 0x402457f80270202 0x4f4013870c8563 0xd0c1a28e6d1c5e)) (q (w 0x1c6457183671972 0xccc1af80f70f26 0x2e665cc89889973 0x772692ca0320b9) (w 0xccc1404d2b840e 0xc1c70e86448503 0x1dcc568880f052e 0x1b5c2b784e10a06))))) (q (q (q (q (w 0x2bbc60686bd148a 0x1ab414088371086 0xf0c199835f01ee 0x3dc1e683d6852f) (w 0x53c60943d786be 0x203e16684288c8b 0x35a14bc409052d 0x23460b4c139b2e)) (q (w 0x48e09180d6982f 0x227a14bc6b7052d 0x10bc0ed4d378b5a 0x10241bd41db8186) (w 0x35567278900885f 0x23aa1cdcf610735 0xf2444f4d559aaa 0xb2c05d4d619282))) (q (q (w 0x1cf205dc0e901c6 0x7cc21740e39652 0x1c8c05e42cb8272 0x10be09480d6817b) (w 0x344e2d985811a25 0x365e356840911a1 0x36964ca889f1282 0x17926c6c7ab1b19)) (q (w 0xf045c44c6398c6 0x2d4c5928afa9b5b 0x1d140b44dd580d6 0x41c6ea4deb8f22) (w 0x15ec07a84649bab 0x359a07ac5531a46 0x10726e1c6ad1b86 0x1dc49f441d8b0a)))) (q (q (q (w 0x7f437c8b0e9bef 0x3a0c31e8e00961f 0x1a4a700c3c3160e 0x1d7a3c1c6bd0f06) (w 0x1cf44f0836705ca 0x407f89e502ce 0x3bbc50740018666 0xf3c3c142e5820a)) (q (w 0x13e47a94e05820a 0x1af270bc2570caa 0x35a70ec3cd1cea 0x67c1a24e2b8716) (w 0xf24199870115de 0x38c634d8870833f 0xa245e885cf0ce5 0x3b9c1fa8cdf17c6))) (q (q (w 0x15543668a570366 0x3b4c34b86990b3e 0x393637b8a47177e 0x94a584c6ad1611) (w 0x2aca129c2f50542 0x150c343833d0512 0xa2412986728513 0x143c52080830ff2)) (q (w 0x393434c8d1119be 0x1bdc34a8697177e 0x3a54354425380ee 0x210c5228bc90b3e) (w 0x4e406b8d670f26 0x2efc4bb89270716 0x16c42ee86991b26 0x21e434a89870dee))))))) (q (q (q (q (q (q (w 0x1dc129893f1da6 0x168460783fe84a7 0x36b434c889d12ee 0x10241c580d70786) (w 0xdfc4938391127e 0x3bea144c695130e 0x164c2f988990a66 0xa245e486ed0b3e)) (q (w 0xa265df82530bba 0xa261448ed310f1 0x219a17aced310e5 0x167c2d084f70e02) (w 0x78476d85f301ae 0x3c8c5df8543148e 0xbd476988830dee 0xbd614486fb04a6))) (q (q (w 0x2e7402d85f11a85 0x1a6c01782911d8a 0x2dc404b83950d2e 0xa2434a82f51116) (w 0x38dc2c8855285eb 0xcf634a82890972 0x16442cf8d7f180d 0x1bdc2a18be3144a)) (q (w 0x94c19e846f08e6 0xd6219ec6950512 0x42521c5c38b0232 0x20cc3e845938b42) (w 0x164c45683c1020a 0xbc1c580d70666 0x20c43287c303de 0xcf402f808f012a)))) (q (q (q (w 0xa2437d895105ea 0x25634a8c230d2a 0x394219ec40920a1 0x2bfa2f8cb5103ca) (w 0x29623e8c3330812 0x2f443cd8dc10caa 0x213c182872d0146 0x8245c582b7034e)) (q (w 0x1d5450183a7020a 0x24c449488950f56 0x102c5eb88371056 0x245c44686bf16a2) (w 0x1ab407b85251582 0x149606b81e10a86 0x17c31e8e2717c5 0x1d1441b81630d82))) (q (q (w 0x41450787850e32 0x35c46008333079e 0x14944a08921112e 0x15f42d0859101ae) (w 0x2894523853903c2 0x1bdc7918bbf0a86 0xbd437d827f0d5a 0xa2434c869b012a)) (q (w 0x167c512409584a6 0x177404a8bc90dda 0x239a04ac28904a6 0x16b469e41638806) (w 0x165c01c855484a7 0xbd658e8cc68513 0x35a1f1c3e301ad 0x79c5814525870e))))) (q (q (q (q (w 0x21b45b284850272 0x35ac34c8da711d2 0x1be434b88f90d36 0x23e229cc69500ee) (w 0x1dc34b86c18c4a 0x23d42c485388df7 0x142c6c745399122 0x191c23886890d02)) (q (w 0x240437d88f719d2 0x2a22285c6f91162 0x387463582610766 0x35c4258333161a) (w 0x1c644f383871b0a 0x1f4c587848d0e8e 0x21b44d981390fb6 0x369c6b585b9090a))) (q (q (w 0x23b447b869b11d2 0x1be434b88f91162 0x1a5448186ad00ee 0xe1e285853911ea) (w 0x1a5c1c386c100ed 0x41d47df8e3c870f 0x1be42198ff31916 0x3ce42a94387870e)) (q (w 0x14e639d84a68a17 0x35a360c79315c5 0x79c68046fb9aa6 0x21b239dc5b90272) (w 0x20ce07d8a5f1d12 0x2ac2473c14f1aa1 0xcbc5e14917823a 0x38745344a478426)))) (q (q (q (w 0x226e44d80d69513 0x114a5c5c5d91e95 0x2da5e1c4571eca 0x7f43ae8ed507ce) (w 0x55c2b54bd1898e 0x38402884a497af 0x14648880ab16b6 0x1802252c6551629)) (q (w 0x31ea58acf4916b2 0x15645b1847b1daa 0x1160fd8045014a 0x35a23dc81d16d5) (w 0xf0c217481da09e 0x2dae47586b71aaa 0x3772528c53f14a1 0x5b407780410036))) (q (q (w 0x1d5455081a302ce 0x1a845b24be38e8e 0x1fcc7448b3311d2 0x23cc3d287a90e82) (w 0x1fdc2db8b329803 0x344c3a38cf514d2 0x23a409c84031066 0x10e421f82e10d36)) (q (w 0x224479985891802 0x2dac52f812910da 0x23ac47d88ed01f6 0x20ce06b88f3070e) (w 0x4e4600c69b11d1 0x1a6441984ea980f 0x18d263dc90109a6 0x23c42d5855908f2)))))) (q (q (q (q (q (w 0x1a5c47c86359562 0x6d62bf81b49a03 0x4cc6f9801b0e0d 0x5b45998aa1026e) (w 0x1cfc3f6875302ce 0x1624082871316ba 0x212c7ef8fd28037 0x415c38388f100ce)) (q (w 0x7ec7bb4b3391da 0x1474069884b015a 0xc145998df30bd2 0x131c26988fb11da) (w 0x344602f8133007e 0x1a4400f89cf0539 0x1c4c1a2834b0afe 0x1e8c4ef8a7d13ce))) (q (q (w 0x1daa14ec3c30f42 0x1c641a28b69066a 0xb846888b330fee 0xa746bd843f060a) (w 0x2244263869711f2 0x23ac1e181f30036 0x23b447d84d3070e 0x419214ec133007e)) (q (w 0x10fc348833505c2 0xd147b4857f1af6 0x29f438989df0f52 0xf0c39f873d0e8a) (w 0xa740b6433583e6 0x45c300833502ce 0x224468080fb024e 0x23ec47681f30036)))) (q (q (q (w 0xf0c269869711f2 0xe9214ec38711d6 0xb842d985b70576 0x10fc5e08aa10346) (w 0x1e8c3f687530872 0xf0c2c4871316ba 0x224408e86348577 0x134c47d88ed0576)) (q (w 0xe1c475869711f2 0x23cc6b7829d10da 0x224408e84ea874b 0xa7443683a503da) (w 0xe1c475890118f6 0x69a14ec69911e6 0x1fb43a985eb09b6 0x7b415d871316ba))) (q (q (w 0x2dac08e88910b12 0x240447d88ed14be 0x369c07d838711d6 0x2e345f188368577) (w 0x1e8c3f6886f1f8a 0x162400d8713097a 0x136c419401b83e6 0x162400d81a70bd6)) (q (w 0x23ac0f988fb11da 0xe1c07d8b6b11e6 0x1d1c3fb873f1436 0xcd42c287128037) (w 0x6c44843a58e7e 0x35c41981290976 0x23e447d88ed074a 0x2dac47988eb0d2e))))) (q (q (q (q (w 0x59a00dc38701f6 0x3ec479801b180e 0x1a641c388eb03e6 0x6e48082bb10da) (w 0x4a606b86e317fd 0x3424436893311d1 0x16c4479890319c6 0xe1c47586950577)) (q (w 0x301c0b544bb9742 0x7cc2f287f70e8e 0x23ac02f808110da 0x143c25b85b1070e) (w 0x3e430044bd8a12 0x240425d8c9d097a 0x15f434c88f30036 0x142428785dd0b5e))) (q (q (w 0x3e614e85751c7a 0x23a225dccf11455 0x17645728903140a 0x28c41ab44bd8786) (w 0x301c25d886d0766 0x23e447884851606 0x1cba263c0d70d2e 0x7cc425886d1462)) (q (w 0xe1c47584c703ea 0x212c53b886c8a1f 0xf0c25d81f503e6 0x12141c388eb0a1e) (w 0x143e34b88f911e2 0x7cc4258a2910d9 0x12f425d860103ea 0x142428b85b10786)))) (q (q (q (w 0x28a415d817c897b 0x212c43685d91462 0x131c0f081f503e6 0x23c4242850f097a) (w 0x16bc28b850901f2 0x24042be85751c7a 0xa742ee838711d6 0x23e434c88f30036)) (q (w 0x21b207cc5b10d2e 0xe1c47581f3143e 0x287c06b42bb81ae 0x7cc19a816c897b) (w 0x3da478c8344866b 0xb8621c843f05c2 0x143e357857f1601 0x15522eccc791675))) (q (q (w 0x43207cc01b01f2 0x38f2086cb030916 0x6c2aa463592e6 0x18e459d48338afa) (w 0xd45b680e090df 0x2c5419f8601177a 0x78415d82fd0ab6 0x7b444880f914ee)) (q (w 0x7d442581f310da 0xaee00d838711d6 0xb2452a8cf901c1 0x237a164c0ab0362) (w 0x6e40c68601010a 0x29dc2ee80ab0592 0x31415d81ed1122 0x7cc436801b01f2))))))))) (q (q (q (q (q (q (q (q (w 0x23ac0fa884b03c2 0xc7418141b9870e 0x10a484782b30ce2 0xf0c50289030372) (w 0x23a406288331162 0x23cc07c8a7704f6 0x7b444889010d32 0x7cc436801b0702)) (q (w 0x23ac0fa884b03c2 0x338a07cc697070e 0x35c518817d19e6 0x212c0f0801b01f2) (w 0x23ac0f9886d03ea 0x7b44488635070e 0x6c14e838711d6 0x18fc29389e881f3))) (q (q (w 0x14bc4078d5c8373 0x12ea13dc6670dc6 0x23c426384850786 0x1a5c47c838711d6) (w 0x280c522890304f6 0x23ac45885e50fd6 0xaee5f788e9070e 0x338a13dc8b104f5)) (q (w 0x28c40c1817d20e2 0x346431f823a8593 0x279c3898e491c8e 0x1fdc3f687ab0f26) (w 0x9ec47885230bd6 0x2fbc474815f11f6 0xb241c388eb0786 0x1b8c6ae427b9cb2)))) (q (q (q (w 0x345c1c0c401063b 0xaec5b2827b1be6 0xe1c47588fb11da 0xb245f788e911e6) (w 0x1c6a13dc19d1cb2 0xf0c63c89030702 0x9ec436838711d6 0x23cc00d829d0c6a)) (q (w 0x3e448088330d32 0x23a4216831c8577 0xf0c63c89030576 0xa7431a838711d6) (w 0x240400d883301f2 0x43215dc69911e6 0xaec603869516ca 0x23b431a827b10da))) (q (q (w 0x23e414e838711d6 0x6c34c88f30d2e 0x6e07c88331202 0x6c6aa85d911e5) (w 0x240434c883301f2 0x1a3457f401b870e 0x3e61e088d103da 0x2b9a086c64d178d)) (q (w 0x1bcc5fc427b8242 0xaee1c280d6853b 0xb260f281051ed1 0x35a18ecd7901ad) (w 0xe3406b423d847a 0xd561aa80d68703 0x35a1acc35901ad 0xd5c06b42498492))))) (q (q (q (q (w 0xdd61ba80d686af 0x35a1c2c3d501ad 0xd6c06b438d87c2 0xd761ae80d686b7) (w 0x35a096c33f0259 0x45406b4125824a 0x46608c80d6822b 0x35a1a7c34f01ad)) (q (w 0xd4406b412b8256 0xe0e1c180d686a3 0x35a121c24301ad 0xdcc06b437186e2) (w 0xf561ed80d686e7 0x35a122c24501ad 0xcfc1d0424d849a 0xe7619f839c8743))) (q (q (w 0xe621cbc33f072d 0xcfc1274399867e 0x95619f8254849f 0x35a1edc33f07f1) (w 0xfc406b434d869a 0xfbe1f780d687c3 0x35a1f8c71101ad 0x2f3406b43ed87da)) (q (w 0x12ee59380d687f3 0x35a263cb1901ad 0x2f6c06b43dd87ba 0xff619f83fc8bb3) (w 0x35a300cb7501ad 0x138c06b463592b2 0x19c662580d689c7 0x35a388cc4f01ad)))) (q (q (q (w 0x283406b471b98ea 0x20ce65880d6901f 0x35a17fc2ff01ad 0x236c06b48b199c2) (w 0x256654180d691b7 0x35a4e7cdb501ad 0x22ec06b4815902a 0x231646280d69177)) (q (w 0x35a506ccf301ad 0xcfc1fa4a1f94ea 0x297e72080d687eb 0x35a53ace6b01ad) (w 0x19b406b433b8676 0x29de57480d68cdb 0x35a541cdf101ad 0x3a9c06b43d387a6))) (q (q (w 0x2ba679680d695cf 0x35a58ac33f1e0d 0xcfc078447788ee 0x2c6619f8f7c81e3) (w 0x35a593c33f1fdd 0x400406b4b339c16 0x2dae77580d696d3 0x35a5b6d03b01ad)) (q (w 0x2f9406b4b759f9e 0x28d619f8a349743 0x3eca5e6c33f1ee1 0xcfc1124bdb867e) (w 0x233e46780d6844b 0xfda5f1cdbf01ad 0x328406b43f7867e 0x29ae53580d697cb)))))) (q (q (q (q (q (w 0x35a125c24b01ad 0xcfc7734bef9ff6 0x2ffe80b80d697f3 0x35a603d09f01ad) (w 0x2e9406b407380e6 0x254e4a980d6974b 0x2a5a088c11101ad 0x29b406b433f867e)) (q (w 0x5ce0b980d694db 0x35a48dc91b01ad 0x112406b48c39186 0x2a4e54980d68893) (w 0x3aa06bc38b01ad 0x204088438b8a82 0x1702088c17d0302 0x8bc1a54a978a06))) (q (q (w 0x313e0388dae9897 0x1da63ac62912ed 0xe444798c7b8c52 0x2632650c697131a) (w 0x31ee479869718f6 0x2aaa658cdeb06cd 0x7843e84aab8d5a 0x1c7e3d1871e99c3)) (q (w 0x244a671c3d506b5 0xee441d4cf1a0ce 0x153c32b8c389077 0x19042bf84c1198a) (w 0x1ab435e86bf083a 0xccc555441d8bfe 0x277c3a08c208a9f 0x367a610c7a10f4a)))) (q (q (q (w 0x1f0461089631fb6 0x16042dc81ed0ee6 0x40c4fa4c398b0e 0x367c3b58f170e0e) (w 0x3f6c7e38925080a 0x30e47e6902112c6 0x30a2492c5b903da 0x280c3fb89f11b8a)) (q (w 0x3f6c39e87472042 0x3f44fa4c299f8e 0x33ce34e89b49873 0x307c67cc9ab0c4e) (w 0x2f044e385e50afa 0x1d1c61487f71392 0x25ac4dd8c21210e 0x1a2c6d84c219872))) (q (q (w 0x29f44f38a9e9853 0x340634c896c953f 0x52684cd2317b5 0x28242b580130072) (w 0x29046918bdb025a 0x28245e980108073 0x170c01c4bd3892a 0x2f8c0798a09002a)) (q (w 0x25b2006ca41001a 0x344af86991a46 0x11940a98bd2801b 0x37d40898cd30aa6) (w 0x28ca01cca4102be 0x155401c800d0a86 0x540ab8a08801b 0xe6006859d0b22))))) (q (q (q (q (w 0x15442598d9b12f5 0x3cc50584c881e7 0x344af88dd091e 0x172434c85430072) (w 0x342c8859d09a2 0x162c2b785c0801b 0x3ce0ff8d888073 0x277c6548f5f0acd)) (q (w 0x15f45a8448f9406 0x35f469844b38766 0x13460068bc71ad2 0x5843838dc50f81) (w 0x2574605456f820e 0x17f22e0c2a510c2 0x5ea2d1cbaf0b46 0x34ca0a9c08102a6))) (q (q (w 0x31624aec3330782 0x1a362048d330d1a 0xaac67482551cc5 0x95c3758ee90542) (w 0x66c43d81f3157e 0x94c3e289970106 0x232c79f86950b5a 0x250419980951312)) (q (w 0x12a434d892918de 0x1c3c20e899492bf 0x41c4af89e113ce 0x1e8c130825f0262) (w 0x2bfc44f88f30f42 0x189c21c8abf1a66 0x255c4c781f31712 0x10241998697131a)))) (q (q (q (w 0x375c5bc889e883b 0x2bf413082b101f6 0x255c55f8d3315fe 0x10241998697131a) (w 0x11d450342b190f6 0x4742a38a8f1fa2 0x7b40fa889f10b2 0x262c20e887b0562)) (q (w 0x3562158c695132e 0x1a544cb441d823a 0xdc169824e8e1f 0x257e307860b0aae) (w 0xf0c1e08d371329 0x282665d88f292f7 0x25da505c25d1b01 0x28244c586290fc2))) (q (q (w 0x264a3f0c99311e6 0x1f84504c98d0d2e 0x2f0c7f489fc8fc3 0x3b4c4bf4afd8de6) (w 0x17745cc497f9326 0x15f45f54b799326 0x1ab455b8abf14e6 0x26541e1870f0812)) (q (w 0x1aac1c08333162a 0x263434d892904ba 0x1bdc4a088f30d2e 0x25fe4c9897f16f2) (w 0x47e45d811f07e1 0xfc64c98ed312fd 0x95c0fa8e5b10b1 0x26241998d811c02))))))) (q (q (q (q (q (q (w 0x264c356840907e2 0x205208fc993023e 0x48c4e788cf140e 0x264c4a0811f072a) (w 0x4745618c72902b 0xf0c6d282b103f2 0xfc44c4811f102a 0x1adc4a08993072a)) (q (w 0x399a08fc99316e2 0x47c52e481582c6 0x3e8c4ca411f9326 0x264c6598993023e) (w 0x2d8208fc9931dfa 0x1a6c4c948598dd6 0x7845a88a5c9177 0x24a44c985891ac2))) (q (q (w 0x25040fc889f1176 0x25fe1f889890406 0xf041998abf0e1d 0x297634b898d04ba) (w 0x25fc4ca88591325 0x25fc52e8cb292ff 0x80c0fc8941113e 0x47c479899303c2)) (q (w 0x1f8608f87e092ff 0x264c3f088591329 0xfc46a4898894bb 0x313458e8c409587) (w 0x16ac0db8173013a 0x5f40c18cff07aa 0x232c37d89730aaa 0x264c1c0897f023e)))) (q (q (q (w 0x5ce25487e1208e 0x4a64c987e10251 0x265c45d8b511251 0x227c6b081ed0252) (w 0x10cc1f8898902e6 0x4a63f08a5d1586 0x25dc08888b1140d 0x1f841c0897f0252)) (q (w 0x47c63d41119326 0x4464c981111282 0x250208fc20b1741 0x204233412992f6) (w 0x28d20b9c4b90962 0x3fc423384b5012e 0x1e3c23983f9166a 0x2dc41ca8e80836f))) (q (q (w 0xfc60ba853887ab 0x5cc1fc83d512bd 0x16c7f88b350f1e 0xf562398081096a) (w 0x77c4a6840101f1 0x268407d83f1142e 0x1541ea89c71152 0x15dc2cb849500b2)) (q (w 0x443ea84b50aea 0x10741fc81b70102 0x150c68784e71ab2 0x2cd43c781730a5e) (w 0x16ba02ccff108e6 0x3b9449a40f985aa 0x79c1e78ccf18f2 0x271c4d088a91326))))) (q (q (q (q (w 0x8b414386ab110e 0x1643058ac90cf2 0x15ac239854300be 0x3564016809917b6) (w 0x14bc07c85750b2e 0x12c427385430a8e 0x15f402c8473096a 0x2fec7c280f882e7)) (q (w 0x24520dbc92308e6 0xb404c41df8dfa 0x77c2fd821f1ab2 0x150c02c847319be) (w 0x1a1a0efc6fd0ff2 0x356206fc5fb01be 0xa1412742d5805a 0x24d42a789c887ab))) (q (q (w 0x221c4e389a11152 0x16434c86a70d3e 0x6de00681b7001a 0x1a0c41b863d1c8d) (w 0x93c1d382850e32 0x14440ef8ddb129a 0x129c25782d519de 0x5cc2be84731d6a)) (q (w 0x22a402c8887036e 0xba0efc9c7045a 0x26840f38c790d3a 0xf3c0ef84912116) (w 0x221c0b9857d138e 0x6dc4c988a900b2 0x376c1ea868283bf 0x31c401b85111d6a)))) (q (q (q (w 0x3564323841501e2 0x5cc23981df1f0a 0x6dc4c98059110e 0x257a01bc4730c1e) (w 0x3c623984a9012a 0x33bc32386eb0cfd 0x129c257851101e2 0x6dc01b86971d6a)) (q (w 0x356201bc47302e6 0x154c02c803717f2 0x14bc2ca403788e6 0x1aac4b640f18022) (w 0x151c33c8099050e 0x12d42588ac90c16 0x3fc46ac811708ce 0x16ac2cc80f100b2))) (q (q (w 0x5ce23980371a1e 0x16640b982d51d39 0xde23980371a1e 0x5ce01b842f1ab1) (w 0x12c42a9854301f1 0x3fc423384c50992 0x5cc239803717ca 0x3c429d8ff681f3)) (q (w 0x11dc23980f901e3 0x201c31040f9806e 0x221c5958b12836f 0x268443088ff03ce) (w 0x19e435588a9110e 0x2b24305824506a2 0x15f47fb851d0a8e 0x133c6ac855301f6)))))) (q (q (q (q (q (w 0x5cc23b80f914c6 0x11cc7f8803717ca 0x38d4025403780b2 0x16e409c8dfd1366) (w 0x3ab2025ca0313be 0xf7207cc25704ba 0x1a0a0b9c6c51e06 0xa6c21f41df8cd6)) (q (w 0xa6e3508934850b 0x1d0484380fd1041 0x684012834a85ab 0x28fa012ca1b14fa) (w 0x68650189df0b72 0x17d21a8c5431c1d 0x1b9c6a343a78412 0xfc6662875e87ab))) (q (q (w 0x32ba20ec529204d 0x404c3b74467815a 0xaec47344738e1a 0x129e2d58caa88ef) (w 0x3c42257c69911fd 0x11a407d84ad0e86 0x20e424285530aaa 0x1474478886d1096)) (q (w 0x17cc51282050412 0x23ac34b88f90bee 0x1bdc25788f3070e 0x17c447444e791fe) (w 0x814104886d0d36 0x41fc2d085330bf6 0x23ac37b84e70afa 0x139a288c8ff070e)))) (q (q (q (w 0xe1c2888d550b42 0x23fc59d86b711fe 0x13dc2cf84e68a23 0x23fa273c8ff0a22) (w 0x18e460045118d2a 0x12bc479869711f2 0x14e647f838711d6 0x11ca29dc69b11fd)) (q (w 0x40245018109046a 0x4f456987a10fa2 0xccc47b89630276 0x2d8458a83c112ba) (w 0x14ec4748fb70dd6 0x240c5b2853910da 0x23b447d81ed0a22 0x12bc479838711d6))) (q (q (w 0x23d400d869711f2 0xe5a239c8ff09ce 0x1bac50f86ab0336 0x6c23988910a23) (w 0x23fc1c384e711ea 0x23e2239c8ff0d36 0xe1c475869710de 0x139e25788f311fe)) (q (w 0x14e6366834f17d1 0x23d46de859f072e 0x1bac1c388e909ce 0x19fa273c86d11fe) (w 0x33a46c785090a2a 0x23fc37584730c8e 0x384c809876a8a13 0x1e8401382351406))))) (q (q (q (q (w 0x258c804895d15fe 0x145619983c103da 0x23d47bc817517d1 0x2d841998ad30a2a) (w 0x23a428884e71122 0x1aac34d89031f6e 0x1bac28488f70d2a 0xe1c47588ed11f6)) (q (w 0x1a5c47c84af11e6 0x5d623985b111fe 0x1a4c1a1819f027d 0x98438c89e70e2e) (w 0x29cc421883d107e 0x240c7db86ad13ae 0x16c425788f311f6 0xf0c34b88f908e6))) (q (q (w 0x240447f838711d6 0x1a54474833302ea 0x23fc0af869b16c2 0x23ac4998902827f) (w 0x23fc23985b1070e 0x21b425788f311d2 0x1a540ba8901027e 0x1bdc47f869b11fe)) (q (w 0x23fc0ba801b11ea 0x4fe2a48ff48037 0x5d605281250381 0x11ea02ec0c900b9) (w 0x10fa1a1c4fd0786 0x722068c0d101a6 0x82c37241c98b3e 0x14d21c3c6f50b3e)))) (q (q (q (w 0x342c4c944738b9e 0xe3c00d447b9306 0x206c34b8e38871f 0x139e1c88dbc895f) (w 0x22cc27387f51035 0x7241c386f50656 0x7260e48e9518c2 0x36f21c3c5c31035)) (q (w 0x1bc47de44e79c56 0x237457489c889fb 0x1f5c204859f09ce 0x144627388868a13) (w 0x145646e859f15d1 0x1a3454385bf0cb9 0x14544e484091652 0x139c46e83dd05ba))) (q (q (w 0x27840f281390766 0x32dc081881713be 0x1e843d28f370e82 0xd7c07b81e50a12) (w 0x139c45441038766 0x142408185108a13 0x2532081c4fd07c2 0x40e0e4810309ce)) (q (w 0x40e08184e71325 0x40e081859f0979 0x167c25ec6ed1f3d 0x13f6254894d09cf) (w 0x12f2284c13913b5 0x22a2288c59f0952 0x14fc5d88139207e 0x3c3c7bd881b110e)))))))) (q (q (q (q (q (q (q (w 0x1bc43fa8b19136a 0x14442cf84a90bba 0x144425e89928a23 0x13f408184a90b3e) (w 0x12a463041038392 0x193434244bd8206 0x2440498c6089fb 0x280c7558ae28a23)) (q (w 0x294a28ac40f13c2 0x25b229acfd90e1a 0x2a141f68a771136 0x14ee1b88e7311ba) (w 0x14ec73f812509c5 0x21c03d896c824b 0x49c022453b8036 0x153e5a286be808b))) (q (q (w 0x27a22baca830035 0x14c527457783d6 0x32f2029c1f90e16 0x3a5408145959f4e) (w 0x32cc2ca801b012a 0x1aac34d83968207 0x315a2d7c27f0b2b 0x1a5c4c68c75006e)) (q (w 0x1ac46c90788be3 0x1fcc0b681671f8a 0x38ac35546218e8a 0x17c4346c01b0dd6) (w 0xecc09486cc8d8b 0x4a636284330dd6 0x262c158862512ed 0x40c4c48697131a)))) (q (q (q (w 0x17c400d8dcf1252 0x1bac67486c50252 0x1a540d489968dcb 0x227c1a58a7d0f46) (w 0x4a437285ad0756 0x40c4c4822d0d8a 0x17c400d8dcf1252 0xeac57f41298222)) (q (w 0x38ac204833312f6 0x7cc34a8ea3132e 0x373c49481031312 0x6c2d6811110f6) (w 0x99c3e243ab8be2 0x2dac73089cf051a 0x232c71580d716d2 0xecc15840d78dd6))) (q (q (w 0x1bac3668ce91f3e 0x373c49481031312 0x6c09483ab01ae 0x328475140d78be2) (w 0x115a06bc0d71282 0x1f5a081c323040e 0x8047a541298f56 0x44409184768563)) (q (w 0xa5614a801a8647 0x25b2122c2450035 0x9645bf43ab817e 0x17c629b881a88ef) (w 0xbd48428e8503b9 0xf8c191855d19e2 0x237448980c3070a 0x16246ba46c58406))))) (q (q (q (q (w 0xf8c19188a903d6 0x1b964e483e5138e 0x2184362851d1049 0x285435685890dca) (w 0xf8c1c689c71152 0x177446e83b307ca 0xc8e4e483230b72 0x1b1615d8be7023d)) (q (w 0x2682372c0591331 0x28545d143238646 0xaec1018be71226 0x1ba415dc31d071a) (w 0xaee37c82ba8ddb 0xc7436286ed0645 0x80c5b742bb8576 0x1fe03f801a863b))) (q (q (w 0x29f44f3854f0d25 0x24b402c89268647 0xf3c2c486c28a9f 0x165c2a880f08d8b) (w 0x1bb680287f481e3 0x6a148c2910035 0xc8c3c546f5954a 0x2fec1448c428e87)) (q (w 0x2fc75d4289892a 0x1b3224ac1dd03b2 0x9c07647d5882a 0x1f867b58a0081db) (w 0x1fe67998f0910f9 0x53409181e102f9 0x7cc7ad480786e6 0x3232410c80718ce)))) (q (q (q (w 0x39fa41cc0c3014a 0x237241cc839177e 0x208441c8833177e 0x138c7ce483983c2) (w 0x55453a87cf0bb2 0x221c34b888102b2 0x2182271c19d100e 0x138c2ecc1ef0d36)) (q (w 0x17647ad44e39072 0x2b47bb45d9900e 0x39a45ea885d1d1a 0x152446e80bf0726) (w 0x32bc056881a9073 0x3d34092827907d6 0x20e42a486a506da 0x92453b896c824b))) (q (q (w 0x4942158e6907da 0x176434d88dd1072 0x4960f0882109c6 0x92645481e5110d) (w 0x49640381250d36 0x4941ba88070491 0xdd4403888689c7 0x3a1c0df45d9824a)) (q (w 0xc9c1c98c4103a2 0x10ac73483ed0156 0x32bc15941bf8a92 0x3a341c98bc5015a) (w 0x25b473f8495017e 0x5d60df854902ea 0x30c64680ad1d19 0x7462a483ed1322)))))) (q (q (q (q (q (w 0x31473f908f05e9 0x16947438e8d1e9a 0x4540de44958a92 0x74424a8175031a) (w 0xdd40f08861037e 0x17640f784e3024a 0x4541ba88dc822b 0x17640f989a1024a)) (q (w 0x1d9a08ac12506ea 0x1a5c4b6412589ae 0x1ecc314817591ae 0x223a0dfc4650036) (w 0x19547918687060a 0x210c52286d70b62 0xda44f087930f42 0x1a543e186ad0812))) (q (q (w 0x1dc3e488bd04ba 0x150c46e86970dee 0x1f1409c81bf0952 0x19fa0dfc4650036) (w 0x1a5c37b81d18ce6 0x130c4b684650552 0xaa636984ed09ca 0xdd6472869512d9)) (q (w 0x2372154c4650552 0x12560df88b90d36 0x34040e487bf08ca 0x3b641c8896c89af) (w 0x334c23284d709c7 0x340424a44d788ca 0x125623284d70fc6 0x12a424a809512d9)))) (q (q (q (w 0x14e224ac2a908fe 0x23745df80950b2a 0x125447086f10b3e 0x57c154847f0952) (w 0xaa623284d70fc6 0x3ec0df87831c55 0x15543e382290d5a 0x1f9c34d87bf0c7a)) (q (w 0x34046198bbf1532 0x119426b88bd0fc6 0x1ab470241bf8552 0x1f1c00b83fb06b6) (w 0x16842a887bf0c7a 0x6fc54c87e70d36 0xabc1518c3311ba 0xaa423284d70fc6))) (q (q (w 0x23720dfc46506ea 0x1f1423282a38d32 0xabe4b7896c8553 0xdd6232886b0fc6) (w 0xfee3e386391179 0x1256472869511b9 0x189403b869b07f5 0x6fc3ee86970f92)) (q (w 0x12541ba82a90f3e 0x3b62154c96d08ca 0x102458343758722 0xa321fdc1f30d5a) (w 0x22e46c9837f0cf6 0xdd445e822907f6 0x334c3e486290036 0x1ecc31e88dd0d2e))))) (q (q (q (q (w 0x11941158ff10fce 0x2a643df81bf0fba 0x119424a8c330552 0x6fc3089042837f) (w 0x2520bac7bf02ea 0x1f0c31c87dd097a 0x373c3e487c70d2a 0xa8c3e288dd0d2e)) (q (w 0x18443f188bd02ea 0x138c04ac7bf037e 0x2374315807682eb 0x6c0df86110f3e) (w 0x25604a87bf02ea 0x155a0bacba90f7d 0x14947514229837e 0x206c0ba8229025a))) (q (q (w 0x131426784c902be 0x36520bac7bf012a 0x133c2648175055e 0x41020bac095098a) (w 0x12bc7d1801b146a 0x133c26481bf1036 0xfe43df8095098a 0x18e43e14229837e)) (q (w 0x1a543e1422b8f8e 0x378c3e382cb0547 0x6fc2a9869b0afa 0x8a43e781750f7a) (w 0x133c26287bf1036 0x1f1204ac0950992 0x116a04ac0951a02 0x8346a241758bae)))) (q (q (q (w 0xaa61068d068453 0x1732157c2071169 0x321c46143758dce 0xfee261904887f3) (w 0x11ca22dc541148d 0x199484b44658412 0xbd600482f488e7 0xf4a24ac6311019)) (q (w 0xf0c5b643d38576 0x135e3198ad0895f 0x1d6a271c6311889 0x27fc4b244e58812) (w 0x16561e18a9e8a73 0x33c2012c1090049 0x1ab460e45a587c6 0x176610387348b9b))) (q (q (w 0x5ca06fc54901bd 0x8c411041738d8e 0x184610390528443 0x25c2318c44b0e39) (w 0xe5400d46338666 0x6a363c6ab072b 0xc8400d431f863e 0x8fe11f801a8643)) (q (w 0x6a11ec23d0035 0xca400d43138626 0xcae195801a8653 0x6a1bfc37f0035) (w 0xddc00d43918722 0xe0e1c1801a86ef 0x6a196c32d0035 0xc5400d4317862e))))))) (q (q (q (q (w 0x246048801a862b 0x6a04bc0970035 0x21c00d408b8116 0x1ee03d801a810f) (w 0x6a041c0830035 0xdf400d42438486 0xdc61b8801a86fb 0x6a132c2650035)) (q (w 0x9a400d426784ce 0x9b6136801a84d3 0x6a120c2410035 0x23c00d4247848e) (w 0xa1e143801a811f 0x6a135c26b0035 0xa3400d46d79c56 0xa2e145801a851b))) (q (q (w 0x6a149c2930035 0x9fc13b401b851e 0x9e613f827884ef 0x93a128c27f04a1) (w 0x9fc1cf424f84fe 0x27613f809c851f 0x27a04cc27f0131 0x9fc1d0409f84fe)) (q (w 0xe7613f839c873f 0xe621cbc27f072d 0x7cc610427f84fe 0x609880008733) (w 0x183a1d0c3c30749 0xb4c12743a5848a 0x24fa169c60b0c1e 0x221238ec94500b2)))) (q (q (q (w 0xe3c4244735977e 0xf3c2c485768eb7 0x1d9e1b986fa8aef 0x22143c1c395177d) (w 0x131404a86b7037e 0x57c4b68cd3099e 0x1f8e16990408f7f 0x1a5c3e481bf0702)) (q (w 0x28123dfc7bf12da 0x1efc39a47e78792 0x131404a86b7037e 0x57c4b68cd3099e) (w 0x133e1e18b50898b 0xdb422782651729 0xddc0ae841f1546 0x4b42ab415d86be))) (q (q (w 0x6fc82a84c5037e 0xcac1bb8456825b 0x7bc6658f3c8e6b 0x1f3c4d990448f7f) (w 0x1a5c3e48485098a 0x1f8c1c8480780ee 0x1004197821308ae 0x210466a89d70fd2)) (q (w 0x201c4ef87d90fd6 0x1ab42dc901d002e 0x13143e781bf012a 0x1dc34b87c90df2) (w 0x25b41518d010f8a 0x5e09687dd0f7a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17614339893547377029035551396993376275),(1,51509329287318229683920247373133037572),(5,119860593524869),(6,15101255881),(8,119860593524871),(10,119860593524883),(11,657599221734047797),(13,792724804889280552),(14,1261025489527685125),(16,1459208065542299657),(17,693328631907169929454030012421),(18,126032730542822310992363525),(21,515044718533180521813973803150),(23,17047003262),(25,66497856797758229383905413),(27,1876169),(28,2535563672762512274618839613325341),(30,7416329789343385321605),(33,20771337609743961784390301034488209425),(34,927851484938379397),(36,56826647007791321735487001621160362056),(37,1022576859423557065249462099972),(40,569512871704852527901645709457),(41,57430138351365318950174864),(44,15369576601),(46,7637843850511506276487),(57,138548733771828),(59,16711688264),(61,79723788034088),(62,1040442027123286151),(63,84121834545192),(65,110510113611816),(67,79723788017704),(68,62871559003799854209179781),(69,84121834528808),(71,110510113595432),(72,84122371432488),(74,80273342496892),(75,110511187370024),(76,5608458792079585214505),(78,7379346223155702169641),(79,7379382251952721133609),(88,66497856833787026402869381),(90,614084758006532751171349880980),(93,515044717463179285298995593348),(94,1765453937969848326),(96,71938096854073946101915783),(101,8301967182757513920662),(102,67103315809224227145515142),(104,11806281034482084618249),(107,139104932773974),(111,9445804946160562086025),(113,10367642178258853093398),(115,7674638256168252833927),(118,1365185175439756402694),(120,1139532215249707143),(121,1153045214564819101),(122,8191345281052458524806),(123,1491011),(124,9150657026126594252839),(129,77378373754334915199254673),(134,139103322087612),(136,14362550358),(138,100609676443681),(140,10000425012),(143,1013416031379800116),(145,10268876852),(146,262472305979671135590703185948),(148,15975173135897138012185),(149,10000310324),(150,1013390189500858421),(159,1153045214564941969),(160,869295893689606294),(161,25994340335139282386731012),(169,7933005263191407755399),(174,64986884071754269598130216),(177,14352044306644888641580),(185,76472712488368409553420340),(186,14430101639),(205,16979828889),(207,7708078258839841491549495354630173),(208,15237582622516415488022),(212,96718751479049958212427805),(218,4612122917624860950560),(219,15237506057474526461990),(220,309515538777373061912037949457),(223,108311694327940),(226,1153061706232570032),(227,7674638251220450508936),(228,16980385985),(231,66497967581805463070761108),(232,77380624464301681490378926),(237,9408839372927153684625),(239,1062963875161702575),(268,7674714813513627435144),(272,51509734987502575441508606129801043986),(273,102814404739219),(274,5030535291636561665014521515900981),(275,30226798351064124178899015),(276,707149264204210309),(277,42206680626237938925405522464625664025),(284,10773132750418941878293),(285,3456759802112935742742340370331298469932892181),(286,95118829191208),(287,95118829854760),(288,125905692565544),(289,90718635196456),(290,125905154768936),(291,125905155432488),(292,1116978479695929377),(293,15369347124),(294,125905155432500),(295,774709854475821097),(296,1026915284114505769),(297,139101711081605),(298,1026915284114505781),(301,21103644608690191010825628886476464148),(305,10847144907794660253702),(306,100617059360808),(307,96218475716648),(308,127005338427432),(309,100616522227752),(310,127004801294376),(311,32038895686787773938122796),(314,29319845686869884097708052),(315,819750800901324841),(316,1035923583015108649),(317,123708816695429),(318,1035927981531652230),(319,9150449853405432553513),(320,130868618329269356340879401),(322,3568263526443932201454041125649878832506159136),(323,101715899654184),(324,9335052418625299865762),(325,6789194543930004275240),(326,828759099600830504),(327,9150449853405433364521),(328,828753601908244520),(329,828759099600601128),(330,828759099466383400),(331,38388006918185803495940137),(333,17114791990),(334,139102986444973),(335,38085074311363111413989420),(337,1121476580557750398),(339,77078319199902630703136940),(340,6789108968389319204997),(342,2535563670948496279326200072478766),(343,110513871790215),(344,8191286718313780134033),(345,102266259734690),(349,12953264180),(351,307041168638461097597651427356),(354,21103705478202829551900480125868154935),(356,96725429056282854917644313),(357,38386973855493774786355225),(358,140753461969069),(361,1031432075666169897),(362,8539907198078586317027548869140505),(363,8744747577974843482260),(364,138554371768461),(368,3568538477255042852988783921808678113652244500),(370,37780887443024900887068680),(371,1052364497245899770231578312751),(372,14905469169393964777511),(373,1216014784571498502),(375,1153045214564720797),(376,42207532655818064186526375102639046791),(377,105016045478050),(378,7674683292164526555269),(381,72241213829253783685759111),(382,999920074092650643),(383,9445602261633315512372),(384,77077433585028865186873501),(393,106114751782952),(394,97318524297256),(395,11879702568),(396,66498041319243261519470732),(397,8117436684477937197204),(398,905329640322834567),(399,97318390079528),(400,11879686184),(401,15385147574501423636533),(402,106115355779234),(404,106114751537192),(405,12953460776),(406,11879456808),(408,11806353092076257017881),(410,1393940871747516479141375800033539079272562696),(413,9408623198495906701364),(414,38388006751547119590703126),(415,5030513005692728290866910381350965),(416,11363464595622852853780),(417,63144820480370397701593152072028954656),(422,103916265316404),(423,103916265185332),(424,1013431975439237277),(425,140752589529248),(426,103366442385460),(427,103366442254388),(428,101166076821556),(429,103365100077108),(430,846777896022474804),(433,16913195132),(437,2089328375840462830992616904319001),(439,106115288719412),(440,101717106917416),(441,101717107744820),(442,1148541614803247264),(443,106115288719400),(445,38386973855493774584840214),(446,101717107744808),(447,136901614297128),(448,136901614051380),(449,106115287646248),(450,106115557187636),(451,9150598493086072553676),(452,13023838200941087367185),(453,7563957791725995524232),(454,106115557072948),(455,106115288473640),(456,136902151184424),(457,7674624745370176069774),(458,136901614051368),(459,7084382990301290471465),(460,8052730660229118212312928069328921),(461,571966685123701180777510469657),(462,9150418326556760252457),(463,9150449853403419287593),(464,382498151756759435198178190410558245904404),(466,125907235143720),(467,1013431976714698897),(468,126035017979635242799349786),(469,1116972981668667524),(471,68009715035036669172654216),(489,7416419867933874323508),(490,140202833731774),(491,2535563662182935433296210846433284),(493,1135012671898484789),(494,1139514621251829812),(495,1139514621251829917),(496,139100905775156),(497,106115556941876),(498,139101174472756),(501,15101288605),(502,851275997957562420),(503,139100905906228),(504,231979223061511774609214882860209876081912074664460292),(505,123708817088660),(506,864795044049289269),(507,5111711971772292256281481385705525),(508,1139516820946296884),(509,15369715917),(510,1135011021691519029),(511,26296424243129542303227924),(521,2398315440155648008200),(522,139104865722574),(523,1139516820879065241),(524,139101174456467),(525,1148524020670759074),(526,12986944728737325260817),(529,9408974489714014150812),(532,140200551743650),(535,10537312308),(536,628940642424331266672850813070),(548,1013422629590343732),(557,923344037020311688),(558,115457101809195093984813111),(559,119998505593084561550655492),(560,8376949633909195151592244694401028),(561,72241841050086835198623894),(562,1153045214430617745),(563,7674768868804790558865),(565,126035128835749417312296977),(566,8707854109071897665669),(568,1139536612759576738),(569,1040435979339817095),(571,160950945486661509220533534742),(573,103372308125991632708026390),(575,1026932878649892996),(582,633902075390193934037698420898),(583,124830113842981351662739478),(586,4021840609816753848364),(588,127008023109777),(589,140753327743152),(592,1008890439305035872),(593,963883583378350214),(594,114361021358189),(595,7564011834922329342097),(599,828746452464836669),(601,66800124974994000628342816),(605,101166680801332),(606,9335079445721493610551),(608,15053020595190753755202),(610,84122438516868),(611,76169411045734636842025012),(612,932334193106534532),(614,1148556458747240655),(615,38388006873149807222235168),(616,139103322169532),(619,33551455035463848864268334),(620,114860939934234693262360653),(625,32946918338680239438708780),(626,314466089639638480372145266710),(627,1139547610225057992),(628,140753461944496),(629,1679508),(631,108313439240333),(632,1135037413527888044),(634,14093884498192760496175),(635,138555177050236),(638,9445872507300859191472),(644,28412966809694823700963348),(645,125908847116494),(646,62569032400989367489888392),(647,4612122919274396745760),(648,125354594410633),(650,15237582629110666403887),(652,262474421489161483201370275844),(653,140204712886460),(658,136902151184436),(662,1013430876330598560),(666,3568500369119495685656052648375407914512433158),(668,58337644395335181254402189),(669,1116972981668618280),(679,819739251532431414),(689,37783433282871452972195881),(690,1540298698364862486),(692,15237433991083321770006),(695,32154218092820564943392167222132992806042644660230),(696,101709120864280),(697,124826092304153396034289690),(698,1031427681042202664),(699,37782916796570230849773585),(713,15100780691),(714,15385147566805177770004),(717,1139540462795194525),(721,77380587624853981290430624),(722,62871669760841433385934900),(723,1139533860959944732),(727,9445854467609822928937),(736,614076596539639133972722679824),(738,1148554259522642124),(742,115464222261430136812830767),(748,544751954929962656136533475464),(759,138555176222774),(760,1117012568382734481),(768,16979828788),(776,4503172834296600617139017157394577),(784,583945645280939089262663028902021004730388),(791,15237474523479968129046),(792,623991603678498999639901225117),(793,8194355942810861777646657154154518),(794,118208037281844),(795,1135012671898640540),(796,38387195238940657437827097),(797,2576175538225075449395465035399212),(802,118211393142937),(809,123709488177345),(814,1648378493358686254),(815,1648386740299874350),(816,140203236532407),(822,58035486826496356852596788),(823,10330613552982870114321),(824,140204712501300),(825,1144045712428351662),(838,139104931446824),(841,1387141674270367764),(852,9335174022963339526329),(861,76471679389625042964070560),(864,1950092727203307558),(866,14020088505352818434077),(867,140754199715880),(875,136901613223976),(876,115465919361883271307444302),(878,14020088513049668362285),(880,140204712665245),(882,1008916827718058080),(886,139102919393344),(890,869295894293446696),(893,103366442295348),(896,314474552821352054828417941533),(897,8191210140627708854419),(898,239478005721006349672821270983615739864671376789094404),(899,1787965337157812228),(900,9445868003702573760684),(901,932349587209011350),(902,1823994134176776196),(903,136903559987286),(904,9445602263833748308020),(905,15385147558008749203476),(906,1387199398966370324),(907,3449175),(908,3547445),(909,125357748543540),(910,864775247806136384),(911,15348254055017117622289),(912,17613731421256547063769279142847102980),(914,3318031),(915,3350799),(916,3481873),(917,3547409),(918,1769972931565568044),(919,828746454008995975),(920,3252501),(921,1148524020469465245),(922,9445602264933259804712),(923,3350805),(924,12987079838376689066064),(925,314470019017608721424500105241),(928,3449113),(929,11474437830874998693941),(930,3514649),(931,3547417),(932,3219739),(933,3318043),(934,3350811),(935,2629917),(936,227799103071384259407772860436),(937,3514653),(938,3547421),(939,3318049),(941,633902376256351068415522447400),(942,986391683225854100),(943,262474118076930293647676858374),(944,3252519),(945,1031446924644434117),(946,3350823),(947,103366375186484),(948,14499618272979467206722),(949,1783483730447679532),(950,307041169708493860410606764060),(951,1819512527466643500),(952,1842030525603495980),(953,14942340130748496445506),(954,32038674262801896899411984),(956,1176501089039917271056484411686916),(957,11252991316006586122306),(958,1878068121400131634),(960,13023964316573926596628),(961,136904298405928),(963,51177428023221085793878941840464576518),(964,2398355975300804952081),(966,3137847),(967,13490135173),(969,3547447),(970,3187007),(971,11363649248705133256724),(972,3252549),(974,1116978477883990077),(975,1026900988382969956),(981,3547457),(982,828750302635253896),(983,3318109),(984,693269394247027544480156811270),(985,900800198816596040),(987,3449161),(988,58337607600936672474448025),(990,864771401797632064),(991,8194885799888424430850827299790865),(992,14610298737421724516418),(993,1143994578694602878),(994,963850593599782998),(995,819735405523927094),(996,1035908187637710950),(997,262470492148165809933201719312),(999,684627416702812184),(1000,38385793119740276307656724),(1002,1153060609472446652),(1003,11806208975238779346969),(1004,3514711),(1006,1008886589873487968),(1008,38387896201690914952224790),(1009,59242752213941277497401385),(1011,314474552489432276284576555037),(1015,93394131737687874263891990),(1017,3514721),(1018,140754468692168),(1020,1008892088639037473),(1021,1144039658134233161),(1022,3416421),(1023,3449189),(1024,20771337599841348607198328976205774877),(1025,1143998427991883804),(1026,12987070831176427577376),(1028,1876101),(1031,13489971252),(1033,3468379739159299039239),(1034,2150183025642303247206571399487492),(1037,136354073264332),(1038,15100780596),(1039,38388006882169101574660118),(1041,1148541615004549255),(1042,37783433305411993916276796),(1043,140754468700333),(1044,31132533327436932286980103),(1046,37781330218940160975093792),(1047,1153045214430683343),(1049,828757999820709940),(1052,5030594710340632617528804766785671),(1053,15089999660526313381934),(1058,15385134050510213914643),(1062,12987070831176628543513),(1065,11806479192865823236121),(1066,19647258416744840498020384),(1067,21103644608692608973194863281422131204),(1068,139104932274228),(1070,855785096552194183),(1076,124834577955048838641868832),(1082,122105418783589787157012497),(1083,140754468438173),(1094,765124323832760472676617166901),(1097,1035945575529382021),(1100,1712333),(1101,103366442131508),(1107,140202833838225),(1111,2576140869556192473976843096408108),(1113,139103322087600),(1115,15053034108739421585474),(1119,869295344135118995),(1120,269902968640626434001976442908),(1122,136900204765236),(1123,106115154288692),(1124,140202833682585),(1126,11363685274753373151252),(1127,1026930676471988276),(1128,4612235510912603635741),(1129,140204712960188),(1130,12986944727637813633041),(1132,14647012062339038109700),(1133,9408978994413287260212),(1135,76170591772475986719899784),(1137,1117003217700716560),(1139,968380035106021524),(1143,1720444883154198590),(1150,29319919527907518755242016),(1154,8117288054694178087052),(1155,1035927981531652233),(1156,10330505474288394600455),(1157,1270064574820999191),(1158,140202833739933),(1159,53173338968778835835357546122576109593),(1160,126457260597391),(1161,869298643609600052),(1163,112713432015001),(1164,180758892735805324996622098452),(1165,1134989028707237940),(1166,123708548292741),(1167,15385156547615750807578),(1170,172881056634404904272801227475779668123673),(1177,38388006882169101775986713),(1182,139102919516317),(1189,1400652473018236964),(1193,138546787024920),(1194,118208037290131),(1196,68010194789996373361197108),(1197,1040445877025054856),(1198,19647332212729982784610326),(1200,38388006895683750760792096),(1201,11806353092076257116189),(1203,828746454143139973),(1204,38387453493357689371549721),(1206,136349240836228),(1207,16711688345),(1209,14698127508),(1210,16644759606),(1216,11363649245956354228265),(1224,67103057689934427164221585),(1231,8052809881137044397161287738646548),(1236,1387212592636117012),(1241,103367843486942513972305945),(1246,93091014645392451370721300),(1248,1387177408666705956),(1250,14093884496543895789647),(1254,12618036868861838114889),(1256,9335169523751355654197),(1257,2892057),(1258,479138177808791629520348145693450481958940),(1259,1720444885033271358),(1260,945889557857517472536567668761),(1261,28412966809682178847457300),(1262,28412966809682178847457288),(1263,3383639),(1264,3383607),(1265,589329277375936477927898816520),(1266,18740379584583234373206036),(1267,3416445),(1268,37782916796576829731733536),(1269,37783433354953239219109920),(1270,37783433323428041827393568),(1271,421971238626495623837783361260723659489286),(1272,12987079838376621506589),(1273,14765236377),(1274,3468379716618840866835),(1275,13023973324872827199510),(1276,12655038443398636167190),(1277,9150274186628532019249),(1278,9445602263833815302304),(1279,869299744127860893),(1281,3383679),(1284,14362132566),(1285,314474552710815711071929016361),(1286,6789122479187865673780),(1287,11363757328498918924313),(1288,11363568183911840456729),(1289,101715093749800),(1290,106115691282594),(1291,869295893421146248),(1292,55616233081574214498517032),(1294,2892061),(1295,140754468184116),(1296,136350247157824),(1297,3121473),(1298,1153045214564942025),(1299,2576175537922622588514282166984740),(1300,7674552683927042113669),(1301,29319919527919614859722784),(1302,3137889),(1303,1724931989905735712),(1304,101715093651496),(1305,123709488234653),(1307,2892097),(1308,1445708813008764960),(1309,240188780329896536974230421536),(1310,250093206785087918140614320157),(1312,15101173961),(1313,122060220735623),(1314,14093884498192558989367),(1316,15100780697),(1317,314474552489441271389002047513),(1318,2629943),(1319,7010469897823791005838),(1320,139103322226893),(1321,1000352270494106844472881258528),(1322,8191061518541202309262),(1323,1153045214430568608),(1324,945882303675396962261567692846),(1325,123708212748441),(1327,9408979010358152020020),(1328,136349710721076),(1330,1144040757645615145),(1331,9445746397715199426717),(1332,262470492037476332793191841836),(1333,103366442246196),(1334,103365100068916),(1335,7933005284632488460420),(1336,1148524020201029785),(1337,38387896201690914952200230),(1340,16979828884),(1341,112713432350856),(1342,3416373),(1343,38388006895683748143276049),(1344,112713432014995),(1348,34714098371530974360864533747380914579881737994286),(1349,12986944728737324965905),(1350,1013396238090027144),(1351,905307647808536721),(1352,123709488152729),(1353,14765236276),(1354,7010483406423381401742),(1355,274854728797776962301364633666),(1356,16980418724),(1357,1121520017038639249),(1358,309514329740872973494287368224),(1360,703187724824897537175839735820),(1363,2150098845719447346883892655210500),(1364,29319845655362830996938769),(1365,38388006895661207953580057),(1366,1391681012522254396),(1367,14020097521897922011165),(1368,112713432014996),(1369,123708548612232),(1370,9150490364358582894632),(1371,314474552304843223513463930918),(1372,1121498015665127448),(1373,11437553318590417354790),(1374,1855518784765788192),(1375,38385793119740276106379296),(1376,38388006873149807692054560),(1378,42207532655818064223487422742362464392),(1379,628941247698974383220416757902),(1381,1445724208050700348),(1382,13758963848),(1383,37783433305389451108974621),(1386,1416267477408951249535312181486815401545711640),(1387,1589839396126556220),(1388,37783433305410893599178784),(1389,1387141674270367780),(1390,115465033918157287552933975),(1391,139103120875677),(1392,11806488200064608370720),(1394,12282208403),(1395,139100570230836),(1397,11437553318590417379366),(1398,828750302903738504),(1399,1711437685778513980),(1400,8301904129064732737693),(1401,38387453493361538668937248),(1402,1589806406750928928),(1403,29319919527907518889558048),(1404,9445602257235134111805),(1405,11363649242107861958661),(1406,1139516820946174112),(1408,37783433305411993916112928),(1409,29319919527919614054105110),(1410,9445868003702574022860),(1411,37783433354935644885319712),(1412,38388006945207401125904416),(1413,28412966863738020437475350),(1414,28412966809694825110355993),(1415,1121502422436692125),(1416,9408839379524223475862),(1419,1148544913472233662),(1421,1445724207111176252),(1422,102266460979345),(1423,141303955308668),(1424,14899962013),(1425,17114554525),(1426,2531609),(1427,9334737104521325355032),(1428,15237582613718174720022),(1430,29319845686869884097691656),(1431,864776896871931929),(1432,314465182133603519358027694100),(1433,129757741097012),(1435,11806479192865823260701),(1436,1445730799080120340),(1438,1135030266030686356),(1439,8215069157966257656968425051930630),(1440,11437445226701668032534),(1441,1212509),(1443,38386973832963681350492182),(1444,15369273477),(1445,15237402456538739040278),(1446,19647258394216945212899336),(1447,10330505466592283009046),(1448,38388006873149807557795872),(1449,10330415389651463372805),(1450,63144820685877512273553139284926767129),(1451,1157563659410440256),(1452,990895282853224595),(1453,62870636653085369849487502),(1454,15790975927630359339028),(1455,29319919505397767626555414),(1456,140754199715892),(1457,125908846542981),(1459,86321730322579),(1461,9445872497402972487732),(1463,905324690909896839),(1465,12986944728738600427593),(1466,15369019444),(1467,1148541614937571529),(1469,8191075030989150511246),(1470,11806353092076122742801),(1472,15089828501747556081668),(1473,1144044058731069540),(1474,1144038015242321948),(1475,8302025743298712887456),(1477,9408771827179080302737),(1478,12987070831176427241489),(1479,7674638264415596716168),(1480,66497856833787026402869393),(1481,3579060206902842753046),(1482,869298643609600157),(1483,9445602263833815302289),(1485,314470321470415540720478142508),(1486,828754151395762311),(1487,6936898554770341732061924385153049),(1490,100616321048628),(1491,1153045213423935648),(1492,16980123805),(1493,1153045214564835488),(1494,1153045214095057056),(1495,1153045214095073440),(1497,7416419867934143488133),(1498,828750302635278469),(1499,84122774085765),(1500,101165808427141),(1501,13154549853),(1502,120956547833989),(1503,16711950520),(1504,12987070831177568362525),(1506,104466222637213),(1508,138555176222816),(1509,140754468774076),(1510,1139537709519003701),(1511,1873567272162672702),(1512,8080543185334462185604),(1514,67102135271651103778979985),(1515,122060220711059),(1516,136904499298358),(1518,38387453479834795660148768),(1519,8301827554674377588872),(1520,1139547607807819828),(1521,14765154356),(1524,16980385940),(1525,1153045214429700129),(1526,1139516821281816738),(1527,81922609283096),(1528,1720444885033402430),(1529,9297978754048064987190),(1530,9298194926832661831741),(1531,9298059818841827450941),(1532,702645114753835061),(1533,16980222153),(1534,136354408882380),(1535,125906430500916),(1537,14094708658021262041135),(1538,11437373169107428777991),(1539,123709756219444),(1540,1148524020469465248),(1542,208924121587772),(1543,1802261),(1544,1013431975439507609),(1545,84672462872628),(1546,8302034753246813429788),(1547,114362699423877),(1548,74961075566961964667256977),(1549,136353871487108),(1551,140204712960220),(1553,139654687866934),(1554,65803925514002631188525785215066701853),(1555,9334957830937624461457),(1556,4612122919273859915805),(1557,96718751479049957876768785),(1558,136901412503606),(1559,11806488233050628382752),(1560,19949194611138482535448580),(1561,108312969494662),(1562,9187298257172228137014),(1563,450657327019078901515644575798),(1564,3468379716619109343251),(1565,1062976519612522641),(1566,140204712624301),(1567,1540282755445891091),(1568,932341890627543180),(1569,8043748802220925706402),(1571,4095636594410358423596),(1572,14905446628855839596585),(1573,11363464594522804396052),(1575,10330505473189151449105),(1576,38387896201692564689485856),(1577,16644759654),(1578,136354744426537),(1579,15301525545),(1580,314473646274561299195126587417),(1581,314473645684265489936201023517),(1582,240188780329932549276225929233),(1583,136352864444457),(1585,38387453493361539474243616),(1586,1117010918779699332),(1588,136354877710377),(1589,1153027620231151761),(1590,515041394061004091374806638734),(1592,136354073288905),(1593,125357748551812),(1594,963880278332981289),(1595,12618036865013211799574),(1596,38388006895682650913603616),(1598,122408425186410819356295234),(1599,119688342092277903713206338),(1600,314467903397401868480129982505),(1601,1711436585125765173),(1602,1540284404982276118),(1604,29319919473846178935898120),(1605,140752589643936),(1607,8194355942810861777645007618179094),(1608,309517653216830649460676886550),(1609,309514328670826706480123846678),(1610,37783433323410446352719904),(1611,110514207334535),(1612,1035933474190000169),(1613,1035953271506206761),(1614,114362699792517),(1615,38386973832963681350451225),(1617,38387896273767753061204000),(1618,1720444885033402462),(1619,1067478469435760772),(1620,15237433991081509568534),(1622,17114833101),(1623,936844940499099788),(1624,16624574865259053319356424),(1625,136903559659574),(1626,6493974569610130817159),(1628,8782545832198088765692615363829798),(1631,12101960372664677203976),(1632,11437445232199360462895),(1633,3456759802611396243640586916833859183545827332),(1634,3456759802610970293228846808983953707041439748),(1635,7674638256168252850309),(1636,11806208974138261053457),(1637,11806479192864682352657),(1638,14020088513050138124341),(1639,215419702752330945951726510088),(1640,465523892125557326400481637227177852452868),(1642,12986944728737324933137),(1643,905324690909896837),(1644,11363757335096324431892),(1645,255044968012293734397450125334),(1646,828750302635278483),(1647,1035950524204638342),(1648,48663950005250511327371284),(1649,842263300809064500),(1650,76472970819353782716506244),(1651,77380587192420445796605976),(1652,140754468774108),(1653,1035941177416278153),(1654,1153047412648550576),(1655,1135030266232430748),(1657,17114792038),(1658,10367633169960086642720),(1659,17114800312),(1660,140204377407529),(1661,4611978784842451255318),(1662,101165338599559),(1663,828750302635262087),(1664,118207298977924),(1665,309514329740872988338164072470),(1666,11074216069),(1668,8117270037547090878517),(1670,12617996332615961337863),(1673,3579078225696647258134),(1674,4612122917624860639254),(1677,1153045214564786336),(1678,1153061706232332450),(1679,115465033918157287351607383),(1680,4612122919274396909628),(1681,1802373),(1682,15237582629114357489719),(1683,7563957791726800871560),(1684,1148541614803345562),(1685,8191223667918795579534),(1686,10330613566177009647636),(1687,67),(1688,16980385988),(1689,19647332235249081641074710),(1690,1135033558256656425),(1692,1153061707239112879),(1693,15237906891035434999890),(1694,120959769223301),(1695,8301904129062719258757),(1696,1139534415682830481),(1700,689119468974743604),(1701,9445746397715199697049),(1702,140202833739929),(1703,14020097521897586565149),(1707,38388006895679900658098201),(1709,1153061708313141438),(1710,140754602811582),(1711,139104060145821),(1712,7896071240446439505981),(1713,11437553318590417354774),(1714,139103590424764),(1715,11437553318590417379350),(1716,16980385925),(1718,11806479192865823432736),(1720,58035265456512438152527895),(1721,93696436884977388666396697),(1722,57126431012789236640964640),(1723,125909182554260),(1725,96718677692073663508422681),(1727,77380550641284494938177735),(1729,77380403053827704187617437),(1730,10330613570575056158737),(1731,8818579612809165349060),(1732,9445746397714998100125),(1733,2576128490155799620174094440783916),(1734,1950163646374445088),(1736,139104932896988),(1739,4686035998006323896349),(1740,15237433991081979469849),(1742,9445872497404113436834),(1743,14905541226988472623148),(1744,62266801009150399167463567),(1745,7416311779893550694533),(1748,15385147558008279416877),(1749,140754468700221),(1752,4612235510914549817373),(1753,4686022490505305563183),(1755,38385793119740276307787798),(1756,8301827550826086908040),(1757,633893310308972276957801005110),(1758,139104932864184),(1760,2576128491667288936085707345477676),(1761,38388006954214600514904086),(1762,1585320401457225760),(1763,16710942774),(1764,14093884498193632993367),(1765,1950088878576943126),(1766,828750302635261975),(1768,1116979029519540358),(1769,8276094660117651752209828521984032),(1770,30528070408622418444886021),(1772,314474552489409746191140593681),(1774,178283314408939000453610389508),(1775,51177306242105847302383458256748167174),(1776,16711139430),(1778,262470492037476332790507159556),(1779,1000352269719158943043713048608),(1780,1035911483957256216),(1782,10330505479785952755729),(1783,8191322755910046236806),(1785,119687567288493311217205314),(1786,120959769190533),(1787,136902620020800),(1788,2576128492272046993798201755557932),(1789,123709823656081),(1791,125908846616709),(1793,792374714829100677082189766688),(1794,37783433354930146722947097),(1795,999903581619535899),(1796,8449347462419258081413),(1798,1540282755446136851),(1799,1013431975908999325),(1800,6936696433977169444957),(1801,14647106643980540108804),(1802,2251609936497299083896645445173292),(1803,69823362190001982730264615),(1804,15089914069593136472110),(1805,124826276812127629019258942),(1806,114859316620756203868667949),(1807,7305658333200229924999),(1808,1139534414273028249),(1809,7121267459154894831764),(1810,1711436585126035507),(1812,1153060604506030237),(1814,855785096552431751),(1815,14905446628856175190060),(1816,136899398647832),(1817,127007486189734),(1821,106113677393948),(1823,140754602934447),(1825,314467903397401870129397424169),(1826,59243416400319521383055493),(1827,14020088505352482988085),(1828,15385147558008749203492),(1829,983009018693486864887852507156),(1833,93702598165064096694992915),(1834,88520954478620),(1835,88520953921552),(1838,6494042131851214160008),(1839,10330320810210796642311),(1842,76472675441733133644497041),(1844,105015642783906),(1846,11363649248705133297709),(1847,4612122911576070422557),(1852,549700692219197857197966205078),(1854,1013411083510292628),(1855,136351724003460),(1857,37781330218939061262123040),(1858,136349710737540),(1859,1117016417478754461),(1860,84628386433217747979804692),(1861,1008916274606768169),(1862,136354543165644),(1863,140204377366732),(1864,1116971878934913049),(1865,1116984526607818884),(1866,16980418785),(1867,628940642424331268322118254734),(1868,84122774044726),(1869,8191340761509778399374),(1871,7563885732483294199948),(1872,1873531533537984534),(1873,16980582584),(1876,172884213794315999365151217887529065201710),(1879,1153060607929049296),(1880,1013415480079679516),(1884,1116971876787429401),(1886,62569327638966539927036037),(1889,1035927981732978822),(1892,3456787025699210412184038061023333265229160470),(1894,1117016417277452492),(1895,628945781760990156851004973196),(1896,19647332235236435579535368),(1898,986376289861664908),(1902,7674777876553801015432),(1903,172881056005580874663032708443925809012742),(1904,314470018906806646047871598609),(1905,1117024113858846924),(1906,16644497534),(1908,9445872497402972487837),(1910,963883583378350223),(1911,1391626030229389320),(1913,1153048512093036720),(1914,837764099563708551),(1915,136354743263273),(1916,1117003218775326857),(1919,8486204919017993150497),(1920,936844940499099784),(1922,38386863053417298511839264),(1925,127001042673703),(1926,1144040757645844521),(1927,140752589652175),(1928,10330505479785952739345),(1929,828762947488784520),(1930,433311053604868139712348897324),(1931,10330568516987066195975),(1933,71334740861516989099909265),(1934,11363757328498919055401),(1935,38385793119740276307787796),(1936,9150274191577006022788),(1938,1153027619828285597),(1939,9150409305613543809165),(1940,9408979010358152020125),(1941,936859236700463239),(1943,10330469431197724491796),(1944,136349240819719),(1946,77380403053827703516528797),(1948,125908712800453),(1949,14130777953351474946080),(1951,16979828883),(1952,16644890750),(1953,16644890678),(1954,5131999333438996736523977849225361),(1955,140754468479133),(1956,8117414157133615865989),(1958,1013423728363749521),(1959,67405252188283597323616392),(1962,2150098845719558013830939430526982),(1963,14905446626656480772125),(1964,1387141674538803220),(1968,124830113842983000930181145),(1969,564563529583925776382690467982),(1972,96725429056282854917668884),(1974,1540300897656692758),(1975,1033125766064871907334),(1977,11437553313092724973609),(1978,1008890439170834528),(1980,16980385952),(1981,16980385945),(1983,11363649245956488470569),(1984,1071983718196174983),(1985,11363649242107862032389),(1987,9150584980637319004314),(1988,18135916674775919785852948),(1989,15237474527328594223126),(1990,18135842874288826065534996),(1991,29319661129369800717606937),(1992,232759023736076107084845989908),(1993,136352864460841),(1994,136354743509033),(1995,232759023736076107085114449942),(1996,84628386433217748785111057),(1997,1117002668414541833),(1999,1153060608130384072),(2002,29318849450111458238210070),(2003,139104932896993),(2004,140754602811567),(2005,1139531664957227170),(2006,17114456257),(2007,26296350433634148407255060),(2008,10330505459994743455761),(2010,421971238626555051005072979392653101989910),(2012,552147553871704218008820039700),(2013,140754468774113),(2016,12618036865012607639574),(2018,12986944719391476154397),(2019,11806488200064071442464),(2020,515045625780947561594479673489),(2021,38388006895679900456771609),(2022,11843381705806361255968),(2024,936859236566245521),(2029,11806208965891655467037),(2030,12987079838376689000521),(2032,6789122479188066500624),(2033,9445602264933327044641),(2034,1010191112170163810792387452994),(2035,1365185175439622160390),(2037,15089733919008555704326),(2038,7637857366808617689224),(2046,6936818032816577216652),(2047,12618036868861837647879),(2049,3122248619648405961909656206986831367122337798),(2050,17249050688),(2052,29318849481636657039179805),(2053,900819987944882217),(2054,38386973832963681350492185),(2055,136354743509065),(2056,1026904284836995096),(2057,1720444882952609847),(2058,9445746397716004708497),(2060,905324690440110213),(2061,38388006895683748143300637),(2062,37783433305411991298613273),(2064,10367642179909597126688),(2066,138555176239228),(2068,1153060607929049303),(2069,136352864460901),(2070,8486484173537817460935),(2071,37782510923150869070585881),(2074,76169411036720840517574803),(2075,1010196854899879905402200621122),(2076,9187491968584946090036),(2078,11806208974137992618001),(2079,255041944922882352690147565590),(2082,1121476580557750326),(2083,86321931657268),(2086,1135017065582485545),(2088,37781330218940160975044630),(2091,14647043593583743614985),(2092,8191075029339883053191),(2093,14499438108649850052614),(2094,14093884496544365289527),(2096,1144024264971444265),(2097,8191210138978240045198),(2099,62871669760841434258440337),(2100,71334740861516989099909253),(2103,71335109796399012845584558),(2104,10268778629),(2106,123708817023136),(2107,2150158270771006118240176891420676),(2109,9298280511169976664088),(2110,968380035106021512),(2112,11806479192864413949969),(2113,136349710721158),(2115,8052809885368284702762095335383058),(2116,1720444885033271343),(2117,136354543149262),(2118,38388006873149807222194205),(2120,139104932864188),(2122,14765236371),(2128,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2725780 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aac371869b0455 0x1a5c3e484c50f9e 0x1f1409687dd002e 0x190c4f4422b9a02) (w 0x38bc3f4c5230b0a 0xa8a403c70d0982 0xdfc3e382a39aae 0x1f7400b84c50f9e)) (q (w 0x34043e28095025a 0x1a5c3e487e30456 0x37a00bc96d037e 0x361c258809919be) (w 0x2efc2a186d70972 0x1a5c00b84c5037e 0x189403b40998dee 0x1f0c31c87bd01bf))) (q (q (w 0x1b5c1d28cf70f3e 0x1a5c3e48017037e 0x1ef2096c4c50f9e 0x4b431480770546) (w 0x1f2426287cf012a 0x1b5c35540958d2e 0x1bdc04c87b30c52 0x1f2400b80950fba)) (q (w 0x25b4822855d0d2e 0x25434c87c4812b 0x8545ef409592da 0x294096c32d0133) (w 0x5a400f83468457 0xddc37a401f820e 0xdfe04b82928547 0x29c18f808701d5)))) (q (q (q (w 0x12c61358094874b 0x25221c5c32d0715 0x114225cc9bb00ee 0x30c83146f58706) (w 0x22044b789468f3f 0xc5c15947b38d2e 0x25c25b47bd8642 0xe1e2e483868f87)) (q (w 0x184e32484790c25 0x192419586fd0d11 0xc6407347c58a7e 0xb6016809e81cf) (w 0x25218cc08b1a7d 0x1f1e3d6818102a2 0x1f1e3e3885d0129 0x49e09381170129))) (q (q (w 0x41f23e4c08b12cd 0x44c04a47cf80fe 0x52c0a280948fbb 0x2036312899a8fc7) (w 0x18ce3b98e130c65 0x20862d584790ab5 0x2d22424c2431749 0x11f42ab4247848e)) (q (w 0x1fc1c78a189097 0x1f3e1c787ce90d7 0xa4a436c6eb0d8d 0x914462486f860a) (w 0x3941688254910b 0xcb402a805b0036 0x3960028547192e 0x5c478f8b9d10dd))))) (q (q (q (q (w 0x3ec7ba812302de 0x784828835882df 0x1c0028bb91866 0x10240b78c730aae) (w 0x1a544d189a5095e 0x25bc4a1812f10da 0x180c34d892b072a 0x1e3e48c72800b)) (q (w 0xf043e886951349 0x5be4b789431142 0x60c67f8bbd0129 0x395408e8f3f0b5a) (w 0xf0c1e089a31142 0x5c64b789430fa2 0xe540b88cf71349 0x1a168c69b1256))) (q (q (w 0x161ca8999000a 0x3954380886d1345 0x155c23e84a102fa 0x3ec0028695134a) (w 0x24ac1ca899d05a2 0x1e4b789430d36 0x5f40c0807f1ee9 0xb445dc84a085a3)) (q (w 0x78400342d1872a 0x2214002400785a2 0xa42002c0070246 0xa52003c2951d86) (w 0x3bd404a42d18642 0x7640ee818d031e 0x1a5c2ae88928f93 0x5ba437c005012e)))) (q (q (q (w 0x78407d88c5023a 0x1c02b8b9d02fe 0x1a5c148869b1256 0x1202bc097072a) (w 0x12840bf416f80b2 0x3ec0b844a18246 0x52c5b7817f03c2 0xa84163829304fa)) (q (w 0x1a544d284a104aa 0xe5434b892b02de 0x144378057012e 0x189c37240058d36) (w 0x3a2c00286971336 0x1634b899b000a 0x15e0a881470129 0x5e2002c0051341))) (q (q (w 0xef47ac41478122 0x54627084948297 0x2ac0b7c07b1969 0x2b945ea8095063e) (w 0x19645f8417183f6 0x3bbc1a542c78816 0x1b962dc8ffe8943 0x1994437cbed0d95)) (q (w 0x9ac15146778cee 0x8f414a488f8106 0x2246133804f0566 0x41f2449c425162d) (w 0x3d1c45648b1812e 0x85c6c448b5820a 0x22ee133809a9173 0x25245ec8910519)))))) (q (q (q (q (q (w 0x2e00a80110016 0xff433940118a66 0x2a00ac4550d0a 0x164400543fd86a6) (w 0x352c1a985f70a66 0x2ebc0054685843a 0x2a461cbad1916 0xd4c465cc8b0b9e)) (q (w 0x41d446585fa91af 0x1944120860c91bb 0x1fc04580168483 0xfbc11e83548ca3) (w 0x3ec0a343ef86e2 0x23860028988828f 0x2a472ce190981 0xce41d448e9818a))) (q (q (w 0x1d2439681890d62 0x34020c4c3110eee 0x6b40b785d9010e 0xca422786110362) (w 0x12542ca41ad8426 0x8f416841b18296 0xa4402d80068427 0xb4612b801a80b7)) (q (w 0x34e427485d50015 0x71448984230cd2 0x7161f183e50dd2 0x2a19cc8e110f9) (w 0x51432843a98a7e 0xc7c07541458306 0xa4a18fc1fb0156 0x387a211c31704d2)))) (q (q (q (w 0x127c136807b02b6 0x9b65da87c682b7 0x21fa24fc3331e39 0xa02274c9450576) (w 0x165c00542818786 0x6ec0c680168c23 0x16ac056807b010e 0x5ba00bc32d1a4e)) (q (w 0x1140058095015a 0x1dde122801a8e93 0x4c004800f0129 0x3e056838a8013) (w 0x4e14c84e31905 0x349a14cc1210989 0x25c56644c5841a 0x349c47480e88f8f))) (q (q (w 0x23a6196887d83f6 0x80c57e48eb8122 0x2a1c7c009071e 0xcb4693887d0a6e) (w 0x23c62b6876891db 0x14a479c26517d9 0xbb413748f5831e 0x3c744c0849484df)) (q (w 0xd1415f834685db 0x2ac21487c8857f 0x3da224ac009014a 0x23b247bc7ab0e32) (w 0x23ee02f88f983f6 0x1d1453e87a905c1 0xb7c36042e18e7e 0x196c36d8bdd1086))))) (q (q (q (q (w 0x218232dc4090b76 0x1b06788816d11f6 0x16ec28f865715e5 0x14a4475886091f7) (w 0x191c36748eb8a3a 0x23fe00483df1356 0x31c447188e910c1 0x1de6083877891d3)) (q (w 0x1f942f48e1915e9 0x163c2dd851f0cb6 0x1de232dc4090eda 0x10741df83b505be) (w 0x1fcc21c843d0d82 0x4c409a87ab0e8e 0x1f8453988431082 0x15b42da86b311de))) (q (q (w 0x1024199898303e6 0x1f861718c468ef3 0x14bc2cd86790fa9 0x1f4425b83b318e2) (w 0x3ec55a8a6f126a 0x155412986a7212a 0x166e004869f1392 0x367c52c8e191c05)) (q (w 0x1eac47d86570816 0x1fac50187f70e32 0x19e628f85bb0bd2 0x19e4480c6a51369) (w 0x1f7c3f287af0f2a 0x196c3b6858f126a 0x12b22c7c96b1376 0x10e430d87a50f6e)))) (q (q (q (w 0x3e6c4e88409157e 0xc5c33586830a6e 0x18944d588ff0c8e 0x27240cd8887136a) (w 0xccc2cd89830d3e 0x7cc351893d1036 0x148c4ba819b110e 0x166c4c184d309ba)) (q (w 0x15f40cd888703e6 0x163c3bc897489bb 0x27242cd898309ba 0x67435b857d0d3e) (w 0x1a640cd888703e6 0x6a431087a889bb 0x1f444ba458f83da 0x166e07d81ed0782))) (q (q (w 0x348c5fe828918c9 0x166c2aa461b97f6 0x15f4454869f1392 0xf043e844dd89ba) (w 0x137634c84dc8b37 0x1b0232dc9f3110d 0x2722335ccd9164a 0x41c83b46798d3e)) (q (w 0x10243e8833d11f6 0x196c4ba81f30786 0x260c4b589bb136a 0x292c08388568ef3) (w 0xf0c20487d1067a 0x1a8c3bc479583e6 0x7e435382248ef3 0x2b9404a47af823a))))))) (q (q (q (q (q (q (w 0x221c3ca89748fbf 0x1de469e8c1b0f5e 0x26ec219857d0cf2 0x22a42bf858512d6) (w 0x137626e89c70b12 0x13723bcc3231079 0x18a44da44dd8d32 0x260c42bc6a30f5f)) (q (w 0x23ec01b8c5491f7 0x137626e86991207 0x22022e9c5d30015 0x222a489c8a5023a) (w 0x175c3b148039006 0x245601b8f948ec7 0x4132491c9b51f26 0x2ce421c495f806e))) (q (q (w 0x1bc40d988c292cb 0x206a0d9cbe909a2 0x14fc29984d19642 0x13744d085cb1466) (w 0x3cc00549678d32 0xdd60ff83750dce 0x17d45c383eb0751 0xea610885cb1522)) (q (w 0x168c2fb853f070d 0x24400745a38de2 0x26ec3808974801f 0x40a4417800a92e3) (w 0x15524bdc6f114a2 0x1a8c0e8497f9a12 0x168c2f685c90de2 0xfd44bd83870c9a)))) (q (q (q (w 0x10cc4bd8387021a 0x259c2be86d3021b 0x74626e86991342 0x1a6426e85cb1341) (w 0x17d42a4886087eb 0x24d438081e103d2 0x26ec2be83f50d4e 0x7444e384dd1342)) (q (w 0x19e434c89671152 0x7c462e41d18d32 0xe4435543f58a52 0xc5472e44dd8df2) (w 0x17b6313892c8b47 0x29a215fc719057d 0x1a4c0a58967879a 0x273e1e68c4a9347))) (q (q (w 0x27460e88ba91299 0x186a500d00519d1 0x147c644461b8012 0x31ac5348c7d1f36) (w 0x8d41d983bb1eae 0x18843c28347068a 0x4140f3896b1376 0x2ff21ddc9830666)) (q (w 0x30c78081dd0a82 0x5b4430805f040e 0x1e140978745189e 0x1b341d983451f1a) (w 0x79c30d8a151306 0x247d5829d020a 0x40144a6857d0666 0x22a44d0897503a2))))) (q (q (q (q (w 0x274634c888713a2 0x6345ac89ff03b1 0x55e00481fd02ae 0x268c3c287451c95) (w 0x26d44148db31fd6 0x1ab401b89830d46 0xccc4dd896b0982 0x11540588a14940b)) (q (w 0x240fe8f250c62 0x27941e68d8a8163 0x38747da4a079f12 0x1cf453e89e713c2) (w 0x3fc82b816b0e7e 0x1ab46ea88d9140e 0x290c04a4a198666 0x28644c18d3d1437))) (q (q (w 0x55c49a8a051356 0x16ec63f81fd02ba 0x25342be85b10bc2 0x16144b589bb03a2) (w 0x17862c488a90afe 0x281628f8a2f1389 0x1e143a2899f140d 0x13043e08feb1346)) (q (w 0x1ab44148db3140a 0x306c3e4499f8666 0x14dc0c887489347 0x11545ca89910f3e) (w 0x7f41958f25091a 0x3d244d1448d8012 0x100415a81ad0896 0x26ec80989d714d2)))) (q (q (q (w 0x240ab81fd12d6 0x279c0098a88835b 0x6b4421883d0e32 0xccc356896b1376) (w 0x2540c890588027 0x13e402287491836 0x1b4c0ab848d0026 0xdc30181fd0656)) (q (w 0x1ab435189b51b66 0x19242a08f1a8027 0x21840098bfd0ec6 0x1a8c4da899f03e2) (w 0x25ac4dd80371306 0x55c537856a8027 0x2b32022c0091a7a 0x1145fe8a81156a))) (q (q (w 0x1f02022cd3d1836 0x23640b541579432 0x404c000876b20ae 0x279c50185151c3a) (w 0x1fb43f587470e32 0x55c28f85e90fee 0xccc3568dd5133e 0x29404385d88003)) (q (w 0x55e00481fd1e92 0x6345ac85390375 0x45e00481fd022e 0x23b450a8bfd1d35) (w 0x2fc03d85c108b6 0x55c60d8117012a 0x260c00081f110c2 0x7f400989ab008a)))))) (q (q (q (q (q (w 0x6004896b1376 0x449a81fd02b9 0x178419589c71342 0x7444a6857d0656) (w 0x1624454857f0b0a 0x39a000c9a1138e 0x240fe8541015a 0x39e01b88fa8027)) (q (w 0x221c4e889030001 0x145c7a740018d32 0x17c22d8f9a82bb 0x1a640008678835b) (w 0x112e3148cf28003 0x1724285445b9306 0x2fe46f7448d8b86 0x20bc285c55512fe))) (q (q (w 0x253400086fd0afa 0xddc578451783a2 0x85c46145418012 0x437e85170b83) (w 0x145e25481d1129a 0x15f434484ed0aa5 0x7444a6832b0dfa 0x428b83870a7e)) (q (w 0x142c2468f94870f 0x1a8c37e882f136a 0x344c183870afa 0x170400081d1129a) (w 0x40e8894d0dfa 0x1f3c3ee40018d32 0xe1e2be85551a46 0x3154802857d19d1)))) (q (q (q (w 0x253400089c7070e 0x524328438783a2 0x744509818302fa 0x27cc45441498002) (w 0x15f44d083870b12 0xc643ee43878002 0x87450981490f9e 0x7444a68001070e)) (q (w 0xe1c006898310ae 0x52637e88c28003 0x2482000c6990001 0x21c28641d18d36) (w 0x3140ee8c1b014a 0x252194c32903fa 0x55c60d8387822e 0x419c67689aa89db))) (q (q (w 0x27c463583bb17da 0x148c29487f710c2 0x9d43a3840f0a3a 0x79c195816713ca) (w 0x22a40828433200a 0x68a1ddc0091306 0x21847ab82071c0e 0x1d541738c4f167e)) (q (w 0x26ec3fb87f10e8e 0xccc414810512d6 0x31ac1038f448347 0x68c2f5852910c2) (w 0x21043c88433200a 0x25ac0f389bb0c42 0x1b420d1c009020a 0x2ff420a864d1352))))) (q (q (q (q (w 0xb9e21990050bae 0xeec09781310345 0x21ba098c9831152 0x4c42108a150c9e) (w 0x4310878505ce 0xccc0f3896b1376 0x22a40828433200a 0x1052098c0091306)) (q (w 0xcac50086470936 0x31920d1c433200a 0xa24173cc71193a 0x2fec30d8bfd0b2e) (w 0x19e400481310513 0x271c55586788263 0x4c619988a90262 0x1142144c0090511))) (q (q (w 0x241bb836d11e6 0x26d409889748777 0x4c635188871342 0x2ab4349449b9752) (w 0x16ac2cc800a8a17 0x3e6c2948b2c8a1b 0x13b228bc98310c2 0x2c74d8599017e)) (q (w 0xca60fe8bfd0652 0x4e2d5801309d9 0x2794028812f0ad5 0x2ff41948401142a) (w 0xcac00085170026 0x13b2028c00903fa 0x5bc276c00b0b32 0xca450a80ab1882)))) (q (q (q (w 0x1440f888610026 0x4c400481fd0656 0xb9a028c8871342 0x1142d585991886) (w 0x4c402880458012 0xb9e009832880a3 0x12640ad801309d9 0x1a8c028415b90c2)) (q (w 0xef41e6876a80a3 0x2b642918c7e8653 0x20a438383291602 0x126635683331b66) (w 0x14546c288d90651 0x17ac3fb87eb0e8e 0x56c356852915b2 0x26ec0008499136a))) (q (q (w 0x260c34f89c912d6 0x310440d4045808a 0x28543ae80ab02b7 0x218400982e713fe) (w 0x41c07f804503e2 0x2684443805101f6 0x7f424d89c70656 0x4e4ba80090262)) (q (w 0x25ac4dd858f0cf1 0x22a4082894d0782 0x3f146fc4045910e 0x1fdc16489630bca) (w 0x1d143a38a7d0f52 0x1461e081f30e7e 0x50c19b80ef0ea1 0x3cbc0b6804100d6)))))))) (q (q (q (q (q (q (q (w 0x4141e081f300a2 0x26ec000855d0cf2 0x22a4022894d12d6 0x260c4d088870026) (w 0xb7c29188e48083 0x10e457085eb1fba 0x1ea43fb8aeb11de 0x1d143a389e11406)) (q (w 0x11620481f30e7a 0x31fc3f985230bd5 0x10e457b88d90f52 0x14620481f31a66) (w 0x16d42918f151cc9 0x17942f58fdd10c2 0x244b589bb11aa 0x300c09a83f081df))) (q (q (w 0x280c5708d6715d6 0x1fdc3f587ab0f26 0x1441df83b501de 0x1b0407d810701fe) (w 0x133c4e385ad127a 0x25ac4dd8001008a 0x17aa022c33303e6 0x1ea43fb85e50686)) (q (w 0x1cfc3a2874713ce 0x2534022867880a3 0x1044ba89831342 0x271a020c8870026) (w 0x7cc00084cf0512 0x1a7c4e48975129a 0x4c4d088870082 0x2420d40139206)))) (q (q (q (w 0x11600482b28083 0xf7a077c0091429 0x241f641318012 0xa260048b948287) (w 0x2e5a159c00913f9 0x245f642df8012 0xca600483dc85cf 0x309a1a1c0090991)) (q (w 0x2441943dd8012 0xc96004832487bf 0x310a1f6c00911b5 0x246ce43f18012) (w 0x126600487b88837 0x39a224dc00914bd 0x2419d44c98012 0x13b60048e788677))) (q (q (w 0x3ba2180c0090601 0x245ea45178012 0x16d60048faa8b1f 0x39922e0c0091c51) (w 0x2463645c38012 0x105e00484168b93 0xeba2ecc00916d5 0x2421443af8012)) (q (w 0x11c600484708853 0x1aea179c00905e5 0x2458e45e18012 0x18860048f248c37) (w 0x14e218dc0090635 0x2431845398012 0x192600489fe8c63 0x2c3a07ac00901e9))))) (q (q (q (q (w 0x2417f46bb8012 0x47e004811e85ff 0x5ca360c00915f9 0x242d241738012) (w 0x1b460048a6e8b4b 0x40a3a4c0091e51 0x2468e41038012 0x1d8e00487c88ea3)) (q (w 0x19da0b8c00902e1 0x240e246778012 0x1d6e004875a838b 0x22f23cfc0090f79) (w 0x2444847b98012 0x177451088c28013 0x1ef6009894d0dfa 0x1bf410f841f08ad))) (q (q (w 0x167c246897a8f93 0x9244b8448d8026 0x271c33c87bd1152 0x3392246c48d0f9f) (w 0x4c6b48d310b3e 0x4a246c48d0f9e 0x58426741b38366 0x1a9c49a8cd91ace)) (q (w 0x2bbc41b87930e32 0x221c000869f1392 0x6cc4e387bd0786 0x172c4bd41b3891a) (w 0x340d9448d8b3e 0x44c32840138026 0x53c50b88e70367 0x1f3e090884a8f7b)))) (q (q (q (w 0x25344c181a3201d 0x26ac2208bca8347 0x15ac488862703ba 0x80c360814f136a) (w 0x11e44d5456b8026 0x11e62d486270aa6 0x68c23c8bfd0ad5 0x68e4da894d200a)) (q (w 0x33aa23cca130f79 0x15540bd8c6519de 0x26ac07d87cf09d6 0x80c23c86270d26) (w 0x2abc41b8719029e 0x4c0d189c7079e 0x24d44d0894d1152 0x4a0d1c679136a))) (q (q (w 0x68a23cc94d08f2 0x105414e41a38d46 0x68e35381a2853b 0x25340d1821d0291) (w 0x7b42cd41498026 0x40408480028347 0x27840d180038666 0x6a455f87a104c2)) (q (w 0x157434f89c90812 0xf04009815f12d6 0x68e45481ed0666 0x167c08644eb8292) (w 0xc66c410d8d3e 0x20dc13087930e32 0xf042048aef156e 0x4344e386790666)))))) (q (q (q (q (q (w 0x57c4b580010aba 0x13ac4d081491152 0x1a8c4ba8013136a 0x15c400988b10003) (w 0xe4a6801302be 0xc4da89150001 0x43601b89aa8007 0xc4da81a312e9)) (q (w 0x400686a31342 0x5f408786508003 0x1ba43ad40038302 0x40b42e482b08293) (w 0x19140ba809d1222 0x16ac40d8bfd20e2 0x239c32d817b0b32 0x83c0af811d029e))) (q (q (w 0x11e44a680010026 0x2ff40c680cc813b 0x16ac19f865100fe 0x53c32d86a702f6) (w 0x4c0af811d03f2 0x25d2066c4330002 0x4c0cd89c71416 0x272406689b50002)) (q (w 0xaa44b6409d813a 0x1a7c04e40cd8e5e 0x474000409d9342 0x25544b641a38026) (w 0x53c6d181a302a6 0x274000894d041e 0x29ec63241538026 0x368c08781a38da2)))) (q (q (q (w 0x40fc814f044a 0x4c04b86a70026 0x2ecc368410f8866 0x151c10687ad096e) (w 0x1e8461588610126 0x97413f8abb13c2 0x4c000835f0666 0x43c4e489750866)) (q (w 0x26d44d0809d02a6 0x5d46e8409d8d3e 0xea40a78e8702f6 0x43e00980010422) (w 0x43c4888b7b0ca1 0x8440a785cb1522 0x18a4009809d0002 0x260a000c983136a))) (q (q (w 0x3400040138f5e 0x3e32000c6a3013a 0x5d41a1409d8766 0xc8c0b08ea0821f) (w 0x1ab426784090a16 0x2a0a9c3c30666 0x20dc57741618b3a 0xd0e20483c30502)) (q (w 0x21d4c3c10351 0x241c14a40018d32 0x18944964479851a 0x154e83089b889d7) (w 0x24bc2b5c297136d 0x1676314899a8b33 0x21847cd81e302c9 0x78e0c7804482cb))))) (q (q (q (q (w 0x16e44d081ff06a1 0xe9a2d5c5b106a3 0xccc76443a79d1a 0x7c66845c98272) (w 0x1e4453e87450fb2 0x27842e445cb8f16 0x3a247c6873d0796 0x22a44d0810503ce)) (q (w 0x26ec4e386e10392 0x4e4199894d0da6 0x3e421e5c0011326 0x204c5c984c11fd6) (w 0x19161d081668b93 0x130482b8feb0669 0x7cc0da85b71be6 0xf047cb465b890a))) (q (q (w 0x150c48646d183e6 0x1cf4348862e8dc3 0x44ed89928c5f 0x3eb4656881a8eb7) (w 0x79c3ad85b91392 0x268445486ed020a 0x44c981c91752 0x3312376c94d110e)) (q (w 0x387400f861d108a 0x1ab419983672026 0x1e6a30ecca513ce 0x1d420888ed11e2) (w 0x10460b4814b00be 0x25b438580c103c5 0x3141c98cc71cfe 0x14e476a40c18a6e)))) (q (q (q (w 0x55c227881b1cfe 0x14343148377002e 0x2b9420880fb0182 0x1004197861d126a) (w 0x275c4e288610caa 0x136466a84f5194a 0x279c3f5884103fa 0x22a43c987470e32)) (q (w 0x1f6c3e989df0fb2 0x25ac2dc847b203a 0x1ab4443894d1376 0x26d424286ed138e) (w 0x3064c180011326 0x15f42a484650029 0x142c31e8f9b0802 0xf3c70282e507fe))) (q (q (w 0x272435688a9020a 0xcac19986fd138e 0x26d44c188870c52 0x1a4a00ac0011326) (w 0x1cf453e8b4b15f2 0x3cd20abc1690e7e 0x403a0f1c4c30a66 0x18a437e8f350f8a)) (q (w 0x3a3426844119306 0x16840f184110a7e 0x564da80150dfa 0x3e6c0b2862f05c9) (w 0x41400089831326 0xb94317816882cb 0xcbc3e4837700ea 0x260c4c9810502ca))))))) (q (q (q (q (q (q (w 0x1502208c8870002 0x24d420888a90026 0x3044d08a21002a 0x121437689c7129a) (w 0x260c0008993136a 0x3a3480a40159392 0x229a060cf9b035a 0x3ebc0f389a12116)) (q (w 0x264c08283cf02ca 0x3a420b2c8870002 0x3ec4d089dd002e 0x38fc0ab8d5b0b62) (w 0x206c14481ad0cd2 0x22a40fe8b230e66 0x221c314832b02ca 0x260c0008993090a))) (q (q (w 0xa6c2128fad0dd2 0x121437689c7002a 0x260c4a68993136a 0x274c66a40158002) (w 0x152c2e541659b0a 0x38743af83671616 0x1dfc3f584d91212 0x96c247882b0e7a)) (q (w 0x16e435683330c2a 0x6b67e5840d081e 0x2c3436c8e171949 0x1f6401f84871082) (w 0x1dc422f87071032 0x20ac3bf8e1d0ed6 0x6b408380ff08c2 0x16e47e5840f081a)))) (q (q (q (w 0x3d0419986150d5a 0x260c4dd896b126a 0x264c5e689c7110e 0x6b600a86a50002) (w 0x3e6c31e85490d11 0x221c19982e51c0a 0x52c70e875e8823 0x1cf453e89e70a2a)) (q (w 0x32c40b484870e7e 0x22a42d080c102ae 0x260c4c989bb0822 0x24d419980010dfa) (w 0x185419586ad110e 0x44c98bcd138e 0xb9431088a88183 0xccc4c18075073a))) (q (q (w 0x2c20abc887126a 0x206a058c32b048e 0x78c45c901517a2 0x702123c6fd0b42) (w 0x14fc318868905b2 0x91c74685c707f6 0x22a431085a10162 0x2f3444380fb020a)) (q (w 0xcac37e80011326 0x1a7406089c88163 0x2f344e381570162 0x1a9437e80011326) (w 0x540d689a11442 0x40141dd4015929a 0xa2422740b18656 0x31e477240c183fa))))) (q (q (q (q (w 0xf3c2c481e702af 0x2c44e380c11152 0xcac1bb836d04ca 0x4e449a841f025e) (w 0x264c4a68887002a 0x260c4da86290002 0x5409c89350d4a 0x6b60008993110e)) (q (w 0x1cd4123c6a50025 0x6b44d08a210dfa 0x5409c8935083e 0x25340008993110e) (w 0x29f457d804a802b 0xf2c39f873d1392 0xccc082902f1d12 0x6b60008993126a))) (q (q (w 0x211400f8e1d1989 0x20ac39e877f0f26 0x37240d08843107a 0x19543568fcb081a) (w 0xc0416e87091392 0x25ac22a828907ce 0x24d409c83331376 0x17fc0008993110e)) (q (w 0x259a180c9c71356 0x7c47d78d1513da 0x25ac26584f911d2 0x221c49a81391376) (w 0x29a21ddc0011326 0x34544f683cd2042 0x1ab409c8faf02ce 0x3f2c206840f0b72)))) (q (q (q (w 0x151c08b8c188797 0x14341e581f110c2 0xcac4dd896b0776 0x16e435680371356) (w 0x27247e5840d081e 0x264c5d489c70dd2 0x104649a88870002 0x1c343c887d91ffd)) (q (w 0x1dfc70e876f198a 0x41c07f804b1056 0x103c2dc86ad0666 0x41ba025cfcb081a) (w 0x151c0e38f0105b2 0x10440f8886111c6 0x103402583bb0796 0x1ab47e585b9081e))) (q (q (w 0x26ec4b586e91392 0x221c49a80011326 0xdc4d5832b136a 0x10465d489c703fa) (w 0x10042128fcb1391 0x7f44e384110602 0x26ac0d688a91752 0x24d40008993006e)) (q (w 0xcac00a89b5110e 0x5401b8f95129a 0x150c46e41ad936a 0xc064d08a210dfa) (w 0x6b600a894d035a 0x2724208c4011f95 0x18843188c0908aa 0x3062212c1fd138e)))))) (q (q (q (q (q (w 0x21845ac84558a8e 0xeec1d981f10a1a 0x26ec4b586930796 0xdc4d5902f1152) (w 0x103420785b90d5a 0x221c00089931f96 0x7c472f43bb926a 0x1d74780828888bf)) (q (w 0x218447488e30a8e 0x3ec07f870d08be 0x7c70e876f0776 0x3d84415873d0efe) (w 0x1ab47e5840f081a 0xcac21286e91392 0x4e419989bb12d6 0x40bc45481fd006e))) (q (q (w 0x221c5e689c7126a 0x113a00fc0011326 0x260443083b3065e 0x100439e877f0cde) (w 0x1ba44e48fcb1ec2 0x26ac00f839d0c42 0x40bc454803703fa 0x221c49a81390666)) (q (w 0x44c98bcd138e 0x544a681ad0602 0x99404782a2803f 0x2c41738e7f035b) (w 0x55a058c94d083e 0xecc05889c70b12 0x107c000899308a2 0x22a44a683770656)))) (q (q (q (w 0x271c2dc901a8163 0x2c437486f31392 0x544a688a903ce 0x44c98887003e) (w 0x3040d680948163 0xcac20f80b115ca 0x544a6888f06ee 0x115443040b1803e)) (q (w 0x26d448a801482af 0x2d402240b18162 0xb6434186630cca 0x6f40e08c71031e) (w 0x2c20d6c0370eba 0x54180801f0d4a 0x24544da4015929a 0x1a2444c8ee2803f))) (q (q (w 0x2732058c7f50d02 0x1cf453e89df1422 0x367c70d42a38e7e 0x30943fb87eb11ee) (w 0xa8c0b68b3f20ae 0x4dc08281f30b72 0x3b94151d03f0266 0x4e449a89bb12d6)) (q (w 0x221c4c18015207e 0x2a62180c0011326 0xc0c1b682fb050e 0x2542158265018e) (w 0x180c6ff88ff1cfe 0x260c80785ad1e7e 0x109c5e240c7926a 0x31c18b879f0262))))) (q (q (q (q (w 0x31e4c98639126a 0x4c66568e8f0e91 0x271c2d680c71392 0x1ac1d08b52818f) (w 0x13042e48b811fd6 0x31e450288130b0a 0xf0c0f986ad0b72 0x3fac5c98806850f)) (q (w 0x4144414810701fe 0xf0c199866b0272 0x6d414389c91646 0x264c4c181f3090a) (w 0x544b589bb0002 0x26d418088a9110e 0xdde0f9864485f7 0xe7602f88f91f35))) (q (q (w 0xa6a1d0c53b11f1 0x6d414389c905f6 0x25ac18088a9018e 0x544d081f31376) (w 0x264c4da8485110e 0x3d0a063c9830002 0x2f344e388871aae 0xbee00a80011326)) (q (w 0x5ac3b9858500a1 0x24d409c90511c5e 0x44c989bb12d6 0xc0600a888703e6) (w 0x4e468185850b91 0x264c4dd896b126a 0xf0c0f9850f1306 0xeee4438001002a)))) (q (q (q (w 0x268406382fb1e81 0x271c5e687ae818f 0x31c00089831326 0x260c3d780c685f7) (w 0x1624028816c818f 0x2d32212c1f3020a 0x24d418081390616 0x541e1888703e6)) (q (w 0x44c985b70b66 0x31c2dc8f408603 0x109e00089a11326 0x31c21386a50775) (w 0x92063c9a105f6 0x10143a5870d0316 0xb244e48d9f0b7a 0x24d453e87a90d42))) (q (q (w 0x4dc099873f0e8a 0x40fc6278ed10272 0x26ec4b583c1020a 0x264c5e689b51306) (w 0x350443081ef1f36 0x31c000859f0b62 0x360a012c015110e 0x944548adf01e6)) (q (w 0x16c406386f10b3e 0x28442b04025938e 0x1cfc39e8a7d13be 0x19cc27e8e8c81e7) (w 0x11941968d411e02 0x218402f82090a92 0x1a840798c4f02da 0x41481f8139126a))))))))) (q (q (q (q (q (q (q (q (w 0x221c00a88a90492 0x121406386f10b3e 0x264c4e38bcd136a 0xbee01289830002) (w 0xeee7468adf1035 0x145c0f183171166 0x31c378859f05f6 0x3cc0b642fb938e)) (q (w 0x264c4548249020a 0x109e44380150002 0x7fc0f183530775 0x1d421386f10b3e) (w 0x26d4242802505f6 0x260c4c989c7179a 0x9606388870002 0x2bbc2e682c91001))) (q (q (w 0x279c1e185bd0b7e 0x1d143d4873d1406 0x1cfc53e81050296 0x26ec4b58ee503c7) (w 0x22a40828faf126a 0x221c00082491326 0xb2600a80250786 0x162c5ae8753034d)) (q (w 0xf0c2de85bf0f82 0x3ac0508ee5034f 0x8242a4832d20ae 0x5b4430813300be) (w 0x25ac1648c4f02ce 0x24d406389831376 0x264c45481051f5e 0xf0c44380010492)))) (q (q (q (w 0xdd2075c015004a 0x2724164c5a11646 0x264c49a8139067a 0x9406388870002) (w 0xaf43b842fb802a 0x32a1bac43f116e 0x22dc58340cb8856 0x13b415a8d9f1582)) (q (w 0x134c590881b0196 0x4dc5c0870d0982 0x5ac5a980ff025e 0x221c4dd896b02da) (w 0xbec06381ff0786 0x9400a86ad0b62 0x44c985bf0b7a 0x30bc2e683748197))) (q (q (w 0x280c3d48aef0d7a 0x1cfc39e874513ce 0x25ac35685bf0196 0xf0c00089931376) (w 0x13b2065c015004a 0x152418f8f011cfe 0x32c02f8f9b0456 0x221c17d86a11392)) (q (w 0x31c07581ff0b62 0x3fc70e818886eb 0xffc1718a7d13ce 0x10246db8dc30f16) (w 0xf0c19981391ae6 0x3f041a241898d5a 0x1cfc39e8a7d13be 0x2c841d043bb82d2))))) (q (q (q (q (w 0x17343b8442795ca 0x1ea40a588b70586 0x29f438985951406 0x128439f873d0e8a) (w 0x5c222ac3c302d2 0x24d20b8c58f074a 0x26ec2de8189084e 0x16c401280011326)) (q (w 0x7bc43080eb033a 0x117e00a888706ea 0x15240ff86e714cd 0x119422f89c888cb) (w 0x221c1ba81ef10c2 0x3ac2d880c7002a 0x4140f1816c81d7 0x26ec4b588a90492))) (q (q (w 0x9400080151326 0x221c4c180eb00ea 0xa5e314829686eb 0x1ab457788c10d79) (w 0xfdc793858e88bf 0x11b404f44878866 0x21f406280bf1036 0x121c1938b5b05ae)) (q (w 0x1adc07d85a11642 0x21842a481ff0b62 0x1d41ba80cb03de 0x3ac14b8935018e) (w 0x221c00a8983004a 0x644834881a88db 0x27c16b81bb0062 0x31404c8e87005a)))) (q (q (q (w 0xb61938b5b0156 0x1154097858f1072 0x152414b893508da 0x7fc06581ef10c2) (w 0x26ec4b585bf06ea 0x9406380011326 0x221c4c180750b62 0x5421980eb073e)) (q (w 0x24d433087ae8063 0x22a412481051f5e 0x941e180011326 0x221c4c180eb002a) (w 0x26606380311392 0x1a842328eb905f5 0xc44e480990197 0x16c40638015110e))) (q (q (w 0x28444e689008063 0x1cfc39e8a7d13be 0x4147d7816d126a 0x260c4c988a90492) (w 0x941e188870002 0x54204cc031002a 0x16543d48f690f0e 0x1cfc3a28a7d0e26)) (q (w 0xbaa075c3c302da 0x329406a80dd09fe 0x1e843d38a030e52 0x102c3b787bf061a) (w 0x3563568c51080a 0x218421380171d19 0xad41fb80a101aa 0x1c3439185a10ede)))))) (q (q (q (q (q (w 0x3ec08380ff20b6 0x3144205840501d6 0x10cc4dd896b1026 0x7fc1e186b71306) (w 0x24d435680c70132 0x221c01280311266 0x5e0008993002a 0x55473f853b0455)) (q (w 0x5460ff817081ab 0x3a346938ae50a75 0x152419680d502a2 0x24d400b81ef10c2) (w 0x221c00089931266 0x7fc0188015004a 0x32a00bc0c70132 0x5c4e480cb8ba2))) (q (q (w 0x2640638015110e 0x8c42028aa6802f 0x30e44098c511232 0x22a412481050826) (w 0x221c4c189bb12d6 0x264c00b80310786 0x9400a86ad0002 0x18a425f865c82a3)) (q (w 0x280c724858d194a 0x1e843d1822f0c86 0x31245298d9f1612 0x3fac38688110fca) (w 0x3ac08380ff20b6 0x204c628840b080a 0x6c20aac6ad0786 0xd2c27090890466)))) (q (q (q (w 0x1c4c2ca8a03139e 0xf0c39f873d14fa 0x15240ff802c82e3 0x3a342338278805b) (w 0x13242c786a506da 0x15240ff8839005a 0x5c60b881688363 0x5c407d85a10375)) (q (w 0x2946578045031e 0x4bc0ac8e7f005a 0x7bc43085490362 0x5440ce81ff02aa) (w 0x26ec4b58933126a 0x221c00089831326 0xc401280c70bba 0x542198017073e))) (q (q (w 0xb67d7829a802f 0x31c00a80cb110d 0x5e04c80171392 0x210c35e84a51949) (w 0x1c346cf88f7106e 0x9240828c3918a2 0xf0c4dd896b1152 0x152403580650062)) (q (w 0x1d47cd832d018e 0x264c4438983002e 0x9400a86ad0002 0x1ae2e3858e80cb) (w 0x19447c831f01aa 0x44c98933126a 0x17c0188015004a 0x3e6c2a4898300ea))))) (q (q (q (q (w 0x1960638887002e 0x229c2168b8b2115 0x3e4449a812f0412 0x22a412481051f5e) (w 0x941e180011326 0x5c7cd8031002a 0x31c03289c9110e 0x349c2e28a66804b)) (q (w 0x27243738025042a 0x1d42a4832d00ca 0x31c00b805f1f36 0x289200bc8871306) (w 0x69a012c59f0de2 0x2e0438384c10146 0x5b42df85bd00ce 0x4cc09b810503c6))) (q (q (w 0x2ec062908a8063 0xc44308209074e 0x3cbc5598acd08ea 0x78c0b6805f0a86) (w 0x16e44d08025138e 0x25ac4dd80170b62 0x5412488a9020a 0xc60008993110e)) (q (w 0x1a8449a81391f49 0x44c980251342 0x16c400b8015110e 0x19601889c91152) (w 0x213406884db0f95 0x1d4c3f987a31542 0x16242128b5d0e26 0x4141e085b30b6e)))) (q (q (q (w 0x2ddc266908a8133 0x268405dc017006e 0x272403289c70132 0x25ac45482490062) (w 0x5400089931376 0x16c400b84a9110e 0x16ac3a489c88063 0x16c44c989c70b5a)) (q (w 0x2661e182e080cb 0xc42d883511325 0x262063c001002e 0x2e3204cc0510b0a) (w 0x1c1c6f985850f02 0x2c4430d40cb80ce 0x32c43081fb1832 0x59c09781370266))) (q (q (w 0x24d4572809902da 0x16c44dd896b1f5e 0x16dc2d981f30786 0x19400a8b2318e2) (w 0xc406389c9110e 0x26600b80011326 0xa7c66686051381 0xc247178b810aca)) (q (w 0x33243b984c10a32 0x1ea42c28d7b087e 0x14453e89e713be 0xf0c39f873d0e8a) (w 0x16140dc40cb83e6 0x5ac5c081518982 0x23a434e89b50196 0x7cc1e189bb12d6))))))) (q (q (q (q (q (q (w 0x272459185b70b66 0xdc4d58993018e 0x40188065002a 0x26407f8107002e) (w 0x1a841804155910e 0x19406389c902aa 0x55600b80010062 0x5460308feb02a1)) (q (w 0x13043d185851c91 0x8cc1828feb087e 0x2184474887d00c6 0x2640aa805f02a2) (w 0xdc59189ab18e2 0x25ac0f985b30b6e 0xf0c44389931376 0x400b803100ca))) (q (q (w 0x18e06389c9002a 0x2684032c5a116ed 0xc406389c900c6 0xa12018c0170b62) (w 0x17a46e2886913e2 0x1e1453e87f30f46 0x102c20287870efe 0x3b94031c3c11662)) (q (w 0x26ec4b580371356 0x41412480170952 0xf047c78935026e 0x5445480310da2) (w 0x26644380011326 0x960128bfb1d19 0x31e04c89a1002e 0x1e8c41b8b551949)))) (q (q (q (w 0x1dfc53e87191406 0x102c01b89ab0f0e 0x25ac4e486ad1662 0x2644d085431376) (w 0x4dc06389c7002e 0xc412481051f22 0x264c00a88a90782 0x2ea0aac8870002)) (q (w 0x2644d081550ba2 0x15b44744099818e 0x21a429a80d10eda 0x5b42f48dc50bca) (w 0x29f43a287f30f46 0x102c3c3877f0f0a 0x25ac7c88b31026e 0x26ac04c819d1376))) (q (q (w 0x7cc4fa8017006e 0x44c98887002a 0x347c3b640bb8062 0x277c50187f70bca) (w 0x1484293873d0e8e 0x31e0f98c8902da 0x2184068c32d1831 0xc464480c70a3a)) (q (w 0x67457281f3002e 0x24d404c896b1376 0x271c5e689b50c72 0x221c00a80011326) (w 0x23bc76f88e8818f 0x37142f2876d0ada 0x277c50187f70dca 0x25ac39e87472042))))) (q (q (q (q (w 0x5560f9819d1376 0x1dac6cf86591dc1 0x5c603387070e1a 0x2184068c54701a1) (w 0x5540b3813702e2 0x7cc4fa8017018e 0x2ec1da83bf0062 0x2644b589bb15ca)) (q (w 0x2f344da8639126a 0x540008993138e 0x26ac4da8627110e 0x271c5e68017006e) (w 0x24d205dc0011326 0xecc3508f910272 0x7cc05d89c90a36 0x264c0188887002a))) (q (q (w 0x26400089c70b5a 0x1bc45fd8f348177 0x16b405d89a10a86 0x2ee04c8017138e) (w 0x329443486dd115d 0x1c6450187f3106e 0x27b43c3877f0f0a 0x292c356840b080a)) (q (w 0x143c4dd896b1392 0xc40f98f91026e 0x26ac00089930786 0x221c05d8015006e) (w 0xf0c0f9802d002e 0x44c980150176 0x29f4466402d910e 0x1efc18687a31612)))) (q (q (q (w 0x19c383870d0ed6 0xc7c03540678786 0x1ae430854311d2 0xdb441c86a504f1) (w 0x2184780806b073e 0x4dc075805f00ce 0x25ac7c889f5025e 0x5c2a184331376)) (q (w 0x2640ff80011326 0x1f4449a802d1342 0x2cc4202840b0802 0xc405d83c3110e) (w 0x1aa063c9c9002a 0x1ae43088e301aa 0x20e406ac91d0fbd 0x1ac1cf886103fe))) (q (q (w 0x264c4e48933126a 0x221c06381ef0002 0xb44d080bb0062 0x5421980170132) (w 0x1ac0ac80d480d7 0x268404c8933126a 0x44c98017005a 0x221c05d89c90062)) (q (w 0x1b8400b406b802a 0x1ac01689a10132 0x3fac6428dd2805b 0x408424589df0fee) (w 0x5ac4ee873d0e8e 0x176249805c80d7 0x9ac02e89731035 0x11bc23a81bf1cfe)))))) (q (q (q (q (q (w 0x2ee02f855915ca 0xc44dd896b00d6 0xb42d681f301f6 0x26d431c89350132) (w 0x27240008993179a 0x31e00b8887002a 0x35621c8cc91b3d 0x280c3f98add0add)) (q (w 0x1e843d48fcd13be 0x55a0aac13701fe 0x55421f80d5060a 0x25ac06381370e1a) (w 0x3fc08380311376 0x26457281f3002e 0x2f344da8639126a 0x544e480011326))) (q (q (w 0x2ea063c887005a 0xc2443040bb8b5a 0x367c16e83310b86 0x554383870d0ed6) (w 0xed405d806b026e 0x26ec4b580c7077e 0x3fc08380fb0062 0xb42d681f3002e)) (q (w 0x26d431c89350132 0x27240008993179a 0x26d43138887002a 0x5c01b89ab179a) (w 0x24d205dc0011326 0x542063cd571202 0x1ac06acb5f0a42 0x26ec4b580c70a32)))) (q (q (q (w 0xf0c28780ff020e 0x264c4e486ad13da 0xc400a81f30002 0x221c01680371356) (w 0x31e00b80bb138e 0x1c342608fcd0f7d 0x218406381371702 0x41c4dd896b01a2)) (q (w 0x1ab44f6850f01fe 0xdc4d5803103e6 0x2641e18ae5002e 0x2ec4e38d57126a) (w 0x44c980151392 0x3c5a063c887005a 0x367c534870d2042 0x102c20280c7192a))) (q (q (w 0x1ab4525850f13da 0x7cc05d89c70786 0xc400a89bb12d6 0xdc4d580ff020e) (w 0x272400b8887005a 0x383a05dc0011326 0x150c1f981ff1d1a 0x26400b80bb1342)) (q (w 0x4c205dc02d01f6 0x2ec04c80c78b5a 0x2d7c2448cf281a3 0x32c67941318a42) (w 0x25ac098815102d6 0x1b4c07f81071376 0x264c0f980310a1e 0xf0c01b89ab0002))))) (q (q (q (q (w 0x23a400a80d1138e 0x221c0168b23002e 0xa6a018c0990176 0x44c980310272) (w 0x21f2018c0bb110e 0x333c42a805f060a 0x2c8c638829b0666 0xc411980bb0132)) (q (w 0x264c00b80371356 0x3444e383c30002 0x32e443801503e6 0x21840378ccf0535) (w 0x26ac01882330196 0xf0c05d8017006e 0x221c0f980011326 0x5600a80d1138e))) (q (q (w 0xc628780d513b9 0x26841f985c500c9 0xb407d80bb002a 0x3bb200ac0170132) (w 0x3a1200bcac70a26 0x80c50b81830242 0x25341c78014805b 0x26632380b080cb)) (q (w 0x260c77b80bb88e2 0x3e402a80948197 0x111c33281130606 0x1b042da8df50aaa) (w 0x38cc10184150faa 0xd941b3840104ae 0x189c3bf89b513c2 0x26ac00a83331efe)))) (q (q (q (w 0x105c49a4055806e 0x19400a80cb00aa 0x1564a689c7200a 0x42242808b7309ad) (w 0x1fcc23d85671eda 0x20d44ef8a030342 0x25ac2c48aaf1056 0x264c4e485b91306)) (q (w 0x185c42240d18002 0xb0c39b83490216 0x32944e28d8b0982 0x279c42086bd13ae) (w 0x1f6c3e987d90e32 0x57c4dd896b08f6 0x44c985b9002a 0xca06ac3330d5a))) (q (q (w 0x26d421182950512 0x15f42bf858501aa 0x24d474280191392 0x22a408e8179029a) (w 0x80c1958a7101a2 0x11ec2304033802a 0xcc35f882b13be 0x25ac0bc8e850032)) (q (w 0x264c2dc82031306 0x4744e486ad0002 0xcac53880d11152 0xf9c2774033802a) (w 0x6345ac85590376 0x3542be882481ab 0x194404888610a52 0x80c4c1811d0066)))))))) (q (q (q (q (q (w 0x1ab400089930b72 0x29c406888a91392 0x522019c0150656 0x25c01641318656) (w 0x5450980330293 0x2e42019c055129a 0x50445441518882 0x264c4e485b914fe)) (q (w 0x27220a0c0150002 0x5562d885b91126 0x1fac35e84d905d9 0x158a0abc82b0efe) (w 0x140426b8c470b0a 0x277c0d08c850ace 0x207c207840d02ae 0x3d040abc3330d5a))) (q (q (w 0x26d40aa896b02e3 0x541bc89350c52 0x69e00089931306 0x44c981550f5d) (w 0x6ee31481568363 0x21842c481eb1a05 0x29c4310832f1152 0x9c43d741bf8dd2)) (q (w 0x14c0c783250182 0x107c572836d019a 0x4740dd8935029a 0x25ac4e480d11152) (w 0x264c0d381b1002a 0x14e22d89830002 0x1e2c53e8f7f0219 0x541bc89351682)))) (q (q (q (w 0x14a068c9b500a6 0x264c0aa89b5122a 0x18540b8410d8002 0x25ac1bc80d1126a) (w 0x43400a80011326 0x2184742814081a3 0x540168093011a 0x44c980d1037e)) (q (w 0x14e0868053002a 0x2347428cdd12d9 0xb6101802d063a 0x253402a80530065) (w 0x115c18982e68067 0x420c0bc405388a6 0x346328817880ab 0x544a6838f138d))) (q (q (w 0x194404880d4821b 0x1624454811d02f2 0x35600a82030afa 0x14a41a2814710c1) (w 0x20d438c87f30bc6 0x16e435686bf106e 0xccc1958a711392 0x80c00089931306)) (q (w 0x54509810d01aa 0x5064a68033025e 0x29fc430809100a9 0x3044e488a90b72) (w 0x9ac132832b14e2 0x50449a841f06da 0xcc097894d0406 0x44c980151426))))) (q (q (q (w 0x52400a4055821a 0x253400a8a1300aa 0x50656285c280ab 0x1c647bf80bb1355) (w 0xb9a05dc9c70fee 0x51e1978c6b158a 0x3bc14e85371db9 0x14420a3c32f028e)) (q (w 0x218419781470132 0x27242dc80bb1516 0x541018379126a 0x22a42ee89931306) (w 0x26600089c71752 0x3a3c20a8e3f0b69 0x401404c8cad1f5a 0xcc4a68055025e))) (w 0x99938e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,55616491367525793296457768),(2,123155570753623),(3,69520023849405603923410984),(4,56221839806624734437081128),(5,14631420108),(6,15101255881),(7,7563885732483227066408),(8,123709689569484),(9,136354878521385),(10,16644243509),(11,628941247698978891769859801238),(13,792724804889280552),(14,1261025489527685125),(15,136354878529577),(16,1459208065542299657),(17,693328631907169929454030012421),(18,139104865755337),(21,515044718533180521813973803150),(22,1117003221459992729),(23,17047003262),(24,766327098276616451696430407000642457771246723877839216657),(25,9150021944912191594518),(27,1876169),(28,2535563672762512274618839613325341),(30,7416329789343385321605),(32,140200686117036),(33,20771337609743961784390301034488209425),(34,12483674284),(36,56826647007791321735487001621160362056),(37,1416267478904515311245225428804333319221354517),(40,695760084589329389408634708000),(41,77380587377136758250799144),(42,9150021944912191594536),(43,100615582834820),(44,15369576601),(45,69520577260744911948415016),(46,7637857361310388387975),(49,95042366040471626289464993137532427941993652982808582),(50,1139547049461981224),(51,778601280547845078224642046779783892877672045452244099078),(53,11601851326022018003905713063947442415175295213576),(57,138548733771828),(59,16711688264),(61,79723788034088),(62,1040442027123286151),(63,84121834545192),(65,110510113611816),(67,79723788017704),(68,62871559003799854209179781),(69,84121834528808),(71,110510113595432),(72,84122371432488),(74,9798992004),(75,110511187370024),(76,614078712602383154765638369333),(78,57123700556860616949809172),(79,7379382251952721133609),(88,9445872512800296337584),(90,614084758006532751171349880980),(94,1765453937969848326),(96,7121298997547969659037),(99,140204713115805),(101,9445872512797880361001),(102,614073875866217661653094383761),(104,455610297135183834202753114152),(106,5030515482176900710423370259669032),(107,139104932773974),(111,136902150512741),(113,10367642178258853093398),(114,68916187962248216017543208),(115,136354811535401),(117,1393940865599187889721348694366627921947328518),(118,1365185175439756402694),(119,12953575596),(120,1139532215249707143),(121,695750715045193414815976235033),(122,999920078253367430),(123,1491011),(124,9150657026126594252839),(129,9445602264933461328017),(134,1116960881604206632),(135,118211392716932),(136,14362550358),(138,100609676443681),(139,8117436673482015531153),(140,10000425012),(143,123708011642932),(145,10268876852),(146,262472305979671135590703185948),(147,10537312390),(148,15975173135897138012185),(149,10000310324),(150,8301741978034784763944),(152,1148524018388901928),(159,1153045214564941969),(160,23204159841825256822261975032446629431849451135112),(161,103915527053364),(162,55616491349510295141130280),(165,1387177408666705940),(168,4462608015391565611171028973813905),(169,38388006873149807222235161),(171,1416267478239779611467505346640123554699747350),(173,74961444515354237941719180),(174,8228180198765087563912),(176,123709890969806),(177,14352044306644888641580),(178,3579091728798478155793),(183,6493974569610130808872),(185,9335047911177784369204),(186,14430101639),(196,1416267478904251615154927673535952078015504400),(205,16979828889),(207,7708078258839841491549495354630173),(208,15237582622516415488022),(209,9150553444990539858052),(212,96718751479049958212427805),(214,41875712476801352097097444054101368980),(217,689132665798303784),(218,4612122917624860950560),(219,15237506057474526461990),(220,309515538777373061912037949457),(226,9408744807232529891380),(227,7674638251220450508936),(228,16980385985),(231,66497967581805463070761108),(232,136902083084342),(237,9408839372927153684625),(239,1062963875161702575),(265,828757448319205416),(268,7674714813513627435144),(272,51509734987502575441508606129801043986),(273,102814404739219),(274,5030535291636561665014521515900981),(275,30226798351064124178899015),(276,707149264204210309),(284,10773132750418941878293),(285,3456759802112935742742340370331298469932892181),(286,95118829191208),(287,95118829854760),(288,139103590260776),(289,90718635196456),(290,125905154768936),(291,136352865116201),(292,1116978479695929377),(293,15369347124),(294,125905155432500),(295,774709854475821097),(296,1026915284114505769),(297,139101711081605),(298,1026915284114505781),(301,21103644608690191010825628886476464148),(305,10847144907794660253702),(306,100617059360808),(307,96218475716648),(308,127005338427432),(309,100616522227752),(310,57430765657760713921446034),(311,33551602492314600683782188),(314,29319845686869884097708052),(315,819750800901324841),(317,123708816695429),(318,1035927981531652230),(319,9150449853405432553513),(320,130870831952070099880812585),(323,1416267478904515311246132898013367328699752473),(325,6789194543930004275240),(326,828759099600830504),(327,9150449853405433364521),(328,828753601908244520),(329,828759099600601128),(330,828759099466383400),(332,84122639941766),(337,172881056756109265415283791985043514302489),(339,77078319199902630703136940),(340,6789108968389319204997),(342,2535563670948496279326200072478766),(343,110513871790215),(344,8191286718313780134033),(345,1153027620096901280),(349,12953264180),(351,71946980553112057894194050500774821908),(354,21103705478202829551900480125868154935),(355,14093884498193162969135),(356,140202833854621),(357,38386973855493774786355225),(358,140753461969069),(360,792723703497818151),(361,1031432075666169897),(362,8539907198078586317027548869140505),(364,138554371768461),(367,1153027620096901265),(370,37780887443024900887068680),(372,14905469169393964777511),(373,1216014784571498502),(375,1153045214564720797),(376,42207532655818064186526375102639046791),(377,12819341489),(378,7674683292164526555269),(382,999920074092650643),(383,1153027619828146228),(394,97318524297256),(395,11879702568),(396,8301904129062719234088),(397,990898032773144724),(399,7674624743720103247912),(400,11879686184),(401,15385147574501423636533),(402,12953534641),(404,139100905914420),(405,12953460776),(406,11879456808),(410,1393940871747516479141375800033539079272562696),(412,123159664394264),(413,1148513574035103796),(414,38388006751547119590703126),(415,5030513005692728290866910381350965),(416,11363464595622852853780),(417,38388006873149807222235177),(422,103916265316404),(423,103916265185332),(425,140752589529248),(426,103366442385460),(427,103366442254388),(428,101166076821556),(429,103365100077108),(430,846777896022474804),(433,16913195132),(437,2089328375840462830992616904319001),(439,106115288719412),(440,101717106917416),(441,101717107744820),(443,170158797820741757707318536198358858645524),(445,38386973855493774584840214),(446,101717107744808),(447,7416419876730840490024),(448,136901614051380),(449,106115287646248),(450,106115557187636),(451,66498041229164671096897668),(452,13023838200941087367185),(453,7563885725885284810792),(454,106115557072948),(456,136902151184424),(457,7674624745370176069774),(458,136901614051368),(459,7084382990301290471465),(460,8052730660229118212312928069328921),(461,571966685123701180777510469657),(462,74961444497329386017726473),(464,9150566931600166232104),(466,7674624745369370665000),(467,9150598491436335333521),(468,96718751479049957876867101),(469,1116972981668667524),(471,8301967162414870962312),(477,2089303612808067765794752537198600),(485,1416267478904474746426018125463485424181911572),(489,7416419867933874323508),(490,140202833731774),(491,2535563662182935433296210846433284),(493,1135012671898484789),(494,1139521219596877969),(495,101166747983924),(496,139100905775156),(497,106115556941876),(498,139101174472756),(501,15101288605),(502,1148557006153965620),(503,1139511322648936488),(504,981902929958609095),(505,123708817088660),(506,3579091728798478139409),(507,5111711971772292256281481385705525),(508,1139516820946296884),(509,15369715917),(510,1153045214296391840),(511,26296424243129542303227924),(520,57730893922596550892511257),(522,139104865722574),(523,139101174423705),(524,139101174456467),(525,1153060607593275566),(526,12986944728737325260817),(529,1040432680737505320),(532,17114325164),(535,10537312308),(536,628940642424331266672850813070),(548,1013422629590343732),(549,140204376137769),(557,140204377178153),(558,115457101809195093984813111),(559,63140905975320217622819762066220875804),(560,8376949633909195151592244694401028),(561,72241841050086835198623894),(565,126035128835749417312296977),(568,139103590424753),(569,1040435979339817095),(571,160950945486661509220533534742),(572,69520023849412203543560232),(575,1026932878649892996),(582,16980386007),(583,124830113842981351662739478),(586,77077212075463599038013581),(588,7121289990348714901657),(589,1148557008100360244),(591,11363757329598632009769),(593,963883583378350214),(595,7564011834922329342097),(599,828746452464836669),(600,824250550828695592),(601,66800124974994000628342816),(604,7181238336),(605,101166680801332),(606,9335079445721493610551),(608,15053020595190753755202),(610,7563957790077264994440),(611,76169411045734636842025012),(612,12819292332),(614,1148556458747240655),(615,38388006873149807222235168),(619,33551455035463848864268334),(622,16711688232),(625,32946918338680239438708780),(626,314466089639638480372145266710),(627,1139547610225057992),(628,1026875694917255192),(629,1026920777511411766),(632,1135037413527888044),(634,14093884498192760496175),(635,138555177050236),(644,28412966809694823700963348),(645,37783433282875301598502932),(646,14832746653),(647,4612122919274396745760),(648,125354594410633),(650,15237582629110666403887),(652,262474421489161483201370275844),(653,140204712886460),(658,136902151184436),(662,1013430876330598560),(669,1116972981668618280),(679,819739251532431414),(681,1144040762612105257),(692,15237433991083321770006),(693,623991297720391897348741439529),(696,101709120864280),(697,124826092304153396034289690),(698,1031427681042202664),(699,37782916796570230849773585),(713,15100780691),(716,623991299749646355789112582185),(717,38385793097221177249865748),(718,1035951066040573993),(721,6457081081462711713832),(722,7674764375102713897012),(723,1139533860959944732),(727,9445854467609822928937),(730,139102986444974),(736,140754468323485),(737,9335043388883103547537),(738,1148554259522642124),(745,122609976590540),(748,1153060607593136180),(752,9334921800491338252448),(758,1026920777511256105),(759,138555176222774),(760,1117012568382734481),(768,16979828788),(776,139103053660364),(777,15369609380),(781,12483698833),(782,171563034824164040804667458654726058591083395172888051938576506902),(792,76170850058410522416980125),(793,297080352262427933156668006664191605575200020611039236),(794,118208037281844),(795,1135012671898640540),(796,38387195238940657437827097),(797,2576175538225075449395465035399212),(804,106115691421853),(808,689131016530862120),(809,123709488177345),(813,93545788386145527065908552389117127930400909899743238),(815,1648386740299874350),(822,58035486826496356852596788),(824,140204712501300),(827,9445872507852158542017),(828,16644759678),(834,1153045214564720793),(838,139104931446824),(852,9335174022963339526329),(861,136902151176349),(864,139101174431904),(866,14020088505352818434077),(867,140754199715880),(872,240188780588150949056281255958),(875,136901613223976),(876,115465919361883271307444302),(890,77378373754336014173110312),(893,103366442295348),(896,314474552821352054828417941533),(897,8191210140627708854419),(898,239478005721006349672821270983615739864671376789094404),(899,1787965337157812228),(901,932349587209011350),(902,1823994134176776196),(903,136903559987286),(904,9445602263833748308020),(905,15385147558008749203476),(906,1387199398966370324),(907,3449175),(908,3547445),(909,125357748543540),(910,864775247806136384),(911,15348254055017117622289),(912,17613731421256547063769279142847102980),(914,3318031),(915,3350799),(916,3481873),(917,3547409),(918,1769972931565568044),(919,828746454008995975),(920,3252501),(924,12987079838376689066064),(925,314470019017608721424500105241),(928,3449113),(929,11474437830874998693941),(930,3514649),(931,3547417),(933,3318043),(934,3350811),(935,2629917),(936,140754602811564),(938,3547421),(939,3318049),(942,986391683225854100),(943,262474118076930293647676858374),(944,3252519),(945,67102393526067036201074820),(946,3350823),(947,103366375186484),(948,14499618272979467206722),(949,1783483730447679532),(951,1819512527466643500),(952,1842030525603495980),(953,14942340130748496445506),(954,32038674262801896899411984),(955,8449401510561984184360),(956,14130768977489174126645),(957,11252991316006586122306),(958,1878068121400131634),(961,136904298405928),(964,2398355975300804952081),(966,3137847),(967,13490135173),(969,3547447),(970,21104029996758603524979576041539805209),(971,11363649248705133256724),(972,3252549),(974,1116978477883990077),(981,3547457),(983,136354877481001),(984,693269394247027544480156811270),(985,136896043286552),(987,3449161),(988,56221839806623085169639464),(992,14610298737421724516418),(993,936859236700463144),(995,112713431982120),(997,262470492148165809933201719312),(1002,1153060609472446652),(1003,11806208975238779346969),(1004,3514711),(1008,4095636594410358448172),(1009,10268893316),(1011,314474552489432276284576555037),(1012,37782510878124768871424032),(1015,93394131737687874263891990),(1017,3514721),(1020,1008892088639037473),(1021,1144039658134233161),(1022,3416421),(1023,3449189),(1025,1143996227424321560),(1026,12987070831176427577376),(1028,1876101),(1030,1035951066376306761),(1031,13489971252),(1033,3468379739159299039239),(1034,2150183025642303247206571399487492),(1037,136354073264332),(1038,15100780596),(1039,38388006882169101574660118),(1040,125907839983764),(1041,1148541615004549255),(1043,140754468700333),(1044,31132533327436932286980103),(1046,37781330218940160975093792),(1053,15089999660526313381934),(1060,824242853374230568),(1062,12987070831176628543513),(1065,11806479192865823236121),(1066,19647258416744840498020384),(1068,139104932274228),(1070,855785096552194183),(1077,58336316175706580385792040),(1078,139104932274216),(1082,122105418783589787157012497),(1083,140754468438173),(1086,8043717261627418091656),(1090,1121522211564716072),(1094,765124323832760472676617166901),(1095,905329640255578152),(1101,103366442131508),(1114,633902076238581994998850592789),(1115,15053034108739421585474),(1117,495228912380657396922425835560),(1119,869295344135118995),(1121,140752589611168),(1122,136900204765236),(1123,106115154288692),(1124,140202833682585),(1125,1153045214631919776),(1127,1026930676471988276),(1128,4612235510912603635741),(1129,140204712960188),(1130,12986944727637813633041),(1131,140752589676704),(1135,76170591772475986719899784),(1136,123159664861280),(1137,1117003217700716560),(1141,614084151735684356859524358184),(1143,1720444883154198590),(1146,57430876266165912873386128),(1147,15975173130948329078804),(1148,981871040161447976),(1149,136353871888425),(1150,29319919527907518755242016),(1152,16644497510),(1154,8117288054694178087052),(1157,1270064574820999191),(1159,53173338968778835835357546122576109593),(1161,1035909834756816920),(1163,112713432015001),(1165,1134989028707237940),(1166,123708548292741),(1167,15385156547615750807578),(1169,16644882473),(1170,172881056634404904272801227475779668123673),(1177,38388006882169101775986713),(1189,1400652473018236964),(1193,138546787024920),(1196,68010194789996373361197108),(1197,1040445877025054856),(1198,19647332212729982784610326),(1199,1135033008501088297),(1200,38388006895683750760792096),(1201,11806353092076257116189),(1202,41408107677786795868889108),(1204,38387453493357689371549721),(1206,136349240836228),(1207,16711688345),(1209,14698127508),(1241,103367843486942513972305945),(1246,93091014645392451370721300),(1258,479138177808791629520348145693450481958940),(1259,1720444885033271358),(1260,945889557857517472536567668761),(1262,28412966809682178847457288),(1263,3383639),(1264,3383607),(1265,589329277375936477927898816520),(1266,18740379584583234373206036),(1267,3416445),(1268,37782916796576829731733536),(1269,37783433354953239219109920),(1270,37783433323428041827393568),(1271,421971238626495623837783361260723659489286),(1274,3468379716618840866835),(1275,13023973324872827199510),(1276,12655038443398636167190),(1277,9150274186628532019249),(1281,3383679),(1282,314473646016451016044577366048),(1284,14362132566),(1285,314474552710815711071929016361),(1286,6789122479187865673780),(1287,11363757328498918924313),(1289,101715093749800),(1293,999917328266313860),(1294,2892061),(1295,140754468184116),(1296,136350247157824),(1297,3121473),(1298,1153045214564942025),(1299,2576175537922622588514282166984740),(1300,7674552683927042113669),(1301,29319919527919614859722784),(1302,3137889),(1304,101715093651496),(1307,2892097),(1308,1445708813008764960),(1309,240188780329896536974230421536),(1310,250093206785087918140614320157),(1312,15101173961),(1314,14093884498192558989367),(1316,15100780697),(1317,314474552489441271389002047513),(1318,2629943),(1319,7010469897823791005838),(1322,8191061518541202309262),(1323,1153045214430568608),(1325,123708212748441),(1328,136349710721076),(1330,1144040757645615145),(1332,262470492037476332793191841836),(1333,103366442246196),(1334,103365100068916),(1337,38387896201690914952200230),(1340,16979828884),(1342,3416373),(1343,38388006895683748143276049),(1350,1013396238090027144),(1351,905307647808536721),(1353,14765236276),(1354,7010483406423381401742),(1355,274854728797776962301364633666),(1356,16980418724),(1357,1121520017038639249),(1358,309514329740872973494287368224),(1364,29319845655362830996938769),(1368,112713432014996),(1370,9150490364358582894632),(1372,1121498015665127448),(1373,11437553318590417354790),(1374,1855518784765788192),(1376,38388006873149807692054560),(1381,1445724208050700348),(1382,13758963848),(1383,37783433305389451108974621),(1386,1416267477408951249535312181486815401545711640),(1387,1589839396126556220),(1388,37783433305410893599178784),(1389,1387141674270367780),(1392,11806488200064608370720),(1394,12282208403),(1395,139100570230836),(1397,11437553318590417379366),(1398,828750302903738504),(1399,1711437685778513980),(1401,38387453493361538668937248),(1402,1589806406750928928),(1403,29319919527907518889558048),(1404,9445602257235134111805),(1405,11363649242107861958661),(1409,29319919527919614054105110),(1410,9445868003702574022860),(1411,37783433354935644885319712),(1414,28412966809694825110355993),(1416,9408839379524223475862),(1421,1445724207111176252),(1423,141303955308668),(1425,17114554525),(1427,9334737104521325355032),(1428,15237582613718174720022),(1431,864776896871931929),(1433,129757741097012),(1435,11806479192865823260701),(1438,1135030266030686356),(1439,8215069157966257656968425051930630),(1441,1212509),(1443,38386973832963681350492182),(1445,15237402456538739040278),(1446,19647258394216945212899336),(1447,10330505466592283009046),(1448,38388006873149807557795872),(1451,1157563659410440256),(1452,990895282853224595),(1453,62870636653085369849487502),(1455,29319919505397767626555414),(1456,140754199715892),(1457,125908846542981),(1459,86321730322579),(1463,905324690909896839),(1466,15369019444),(1467,1148541614937571529),(1470,11806353092076122742801),(1473,1144044058731069540),(1474,1144038015242321948),(1478,12987070831176427241489),(1479,7674638264415596716168),(1481,3579060206902842753046),(1485,314470321470415540720478142508),(1487,6936898554770341732061924385153049),(1490,100616321048628),(1491,1153045213423935648),(1492,16980123805),(1493,1153045214564835488),(1499,84122774085765),(1501,13154549853),(1502,120956547833989),(1503,16711950520),(1504,12987070831177568362525),(1508,138555176222816),(1509,140754468774076),(1511,1873567272162672702),(1512,8080543185334462185604),(1515,122060220711059),(1516,136904499298358),(1520,1139547607807819828),(1521,14765154356),(1524,16980385940),(1525,1153045214429700129),(1527,81922609283096),(1528,1720444885033402430),(1529,9297978754048064987190),(1530,9298194926832661831741),(1531,9298059818841827450941),(1532,702645114753835061),(1533,16980222153),(1534,136354408882380),(1535,125906430500916),(1538,11437373169107428777991),(1539,123709756219444),(1542,208924121587772),(1543,1802261),(1544,1013431975439507609),(1545,84672462872628),(1546,8302034753246813429788),(1547,114362699423877),(1549,136353871487108),(1551,140204712960220),(1553,139654687866934),(1554,65803925514002631188525785215066701853),(1556,4612122919273859915805),(1558,136901412503606),(1559,11806488233050628382752),(1560,19949194611138482535448580),(1561,108312969494662),(1562,9187298257172228137014),(1563,450657327019078901515644575798),(1564,3468379716619109343251),(1565,1062976519612522641),(1566,140204712624301),(1567,1540282755445891091),(1568,932341890627543180),(1571,4095636594410358423596),(1576,38387896201692564689485856),(1577,16644759654),(1579,15301525545),(1580,314473646274561299195126587417),(1581,314473645684265489936201023517),(1583,136352864444457),(1585,38387453493361539474243616),(1588,136354877710377),(1589,1153027620231151761),(1592,136354073288905),(1593,125357748551812),(1594,963880278332981289),(1595,12618036865013211799574),(1596,38388006895682650913603616),(1600,314467903397401868480129982505),(1605,140752589643936),(1607,8194355942810861777645007618179094),(1608,309517653216830649460676886550),(1609,309514328670826706480123846678),(1610,37783433323410446352719904),(1612,1035933474190000169),(1613,1035953271506206761),(1615,38386973832963681350451225),(1617,38387896273767753061204000),(1619,1067478469435760772),(1620,15237433991081509568534),(1622,17114833101),(1623,936844940499099788),(1624,16624574865259053319356424),(1625,136903559659574),(1628,8782545832198088765692615363829798),(1631,12101960372664677203976),(1632,11437445232199360462895),(1633,3456759802611396243640586916833859183545827332),(1635,7674638256168252850309),(1637,11806479192864682352657),(1643,905324690909896837),(1644,11363757335096324431892),(1645,255044968012293734397450125334),(1646,828750302635278483),(1648,48663950005250511327371284),(1649,842263300809064500),(1651,77380587192420445796605976),(1652,140754468774108),(1658,10367633169960086642720),(1659,17114800312),(1660,140204377407529),(1661,4611978784842451255318),(1662,101165338599559),(1663,828750302635262087),(1665,309514329740872988338164072470),(1666,11074216069),(1670,12617996332615961337863),(1673,3579078225696647258134),(1674,4612122917624860639254),(1677,1153045214564786336),(1680,4612122919274396909628),(1682,15237582629114357489719),(1683,7563957791726800871560),(1684,1148541614803345562),(1685,8191223667918795579534),(1686,10330613566177009647636),(1687,67),(1689,19647332235249081641074710),(1690,1135033558256656425),(1693,15237906891035434999890),(1694,120959769223301),(1700,689119468974743604),(1702,140202833739929),(1703,14020097521897586565149),(1707,38388006895679900658098201),(1710,140754602811582),(1711,139104060145821),(1712,7896071240446439505981),(1713,11437553318590417354774),(1714,139103590424764),(1718,11806479192865823432736),(1720,58035265456512438152527895),(1721,93696436884977388666396697),(1722,57126431012789236640964640),(1723,125909182554260),(1727,77380550641284494938177735),(1733,2576128490155799620174094440783916),(1734,1950163646374445088),(1736,139104932896988),(1739,4686035998006323896349),(1740,15237433991081979469849),(1743,14905541226988472623148),(1744,62266801009150399167463567),(1748,15385147558008279416877),(1749,140754468700221),(1752,4612235510914549817373),(1753,4686022490505305563183),(1756,8301827550826086908040),(1757,633893310308972276957801005110),(1758,139104932864184),(1760,2576128491667288936085707345477676),(1762,1585320401457225760),(1763,16710942774),(1764,14093884498193632993367),(1765,1950088878576943126),(1766,828750302635261975),(1768,1116979029519540358),(1772,314474552489409746191140593681),(1774,178283314408939000453610389508),(1775,51177306242105847302383458256748167174),(1776,16711139430),(1778,262470492037476332790507159556),(1779,1000352269719158943043713048608),(1780,1035911483957256216),(1782,10330505479785952755729),(1785,119687567288493311217205314),(1787,136902620020800),(1789,123709823656081),(1796,8449347462419258081413),(1798,1540282755446136851),(1800,6936696433977169444957),(1801,14647106643980540108804),(1802,2251609936497299083896645445173292),(1805,124826276812127629019258942),(1806,114859316620756203868667949),(1808,1139534414273028249),(1809,7121267459154894831764),(1810,1711436585126035507),(1814,855785096552431751),(1815,14905446628856175190060),(1816,136899398647832),(1817,127007486189734),(1821,106113677393948),(1823,140754602934447),(1825,314467903397401870129397424169),(1826,59243416400319521383055493),(1827,14020088505352482988085),(1828,15385147558008749203492),(1833,93702598165064096694992915),(1835,88520953921552),(1846,11363649248705133297709),(1847,4612122911576070422557),(1854,1013411083510292628),(1855,136351724003460),(1857,37781330218939061262123040),(1858,136349710737540),(1859,1117016417478754461),(1860,84628386433217747979804692),(1862,136354543165644),(1863,140204377366732),(1865,1116984526607818884),(1866,16980418785),(1867,628940642424331268322118254734),(1868,84122774044726),(1871,7563885732483294199948),(1873,16980582584),(1876,172884213794315999365151217887529065201710),(1879,1153060607929049296),(1880,1013415480079679516),(1886,62569327638966539927036037),(1894,1117016417277452492),(1895,628945781760990156851004973196),(1898,986376289861664908),(1906,16644497534),(1913,1153048512093036720),(1915,136354743263273),(1916,1117003218775326857),(1919,8486204919017993150497),(1920,936844940499099784),(1922,38386863053417298511839264),(1925,127001042673703),(1926,1144040757645844521),(1927,140752589652175),(1928,10330505479785952739345),(1929,828762947488784520),(1931,10330568516987066195975),(1935,38385793119740276307787796),(1936,9150274191577006022788),(1941,936859236700463239),(1944,136349240819719),(1948,125908712800453),(1949,14130777953351474946080),(1951,16979828883),(1952,16644890750),(1955,140754468479133),(1958,1013423728363749521),(1962,2150098845719558013830939430526982),(1969,564563529583925776382690467982),(1974,1540300897656692758),(1975,1033125766064871907334),(1977,11437553313092724973609),(1980,16980385952),(1981,16980385945),(1983,11363649245956488470569),(1984,1071983718196174983),(1985,11363649242107862032389),(1987,9150584980637319004314),(1988,18135916674775919785852948),(1989,15237474527328594223126),(1991,29319661129369800717606937),(1993,136352864460841),(1996,84628386433217748785111057),(1997,1117002668414541833),(1999,1153060608130384072),(2002,29318849450111458238210070),(2003,139104932896993),(2004,140754602811567),(2007,26296350433634148407255060),(2008,10330505459994743455761),(2012,552147553871704218008820039700),(2013,140754468774113),(2019,11806488200064071442464),(2020,515045625780947561594479673489),(2021,38388006895679900456771609),(2022,11843381705806361255968),(2024,936859236566245521),(2029,11806208965891655467037),(2032,6789122479188066500624),(2033,9445602264933327044641),(2034,1010191112170163810792387452994),(2035,1365185175439622160390),(2037,15089733919008555704326),(2038,7637857366808617689224),(2046,6936818032816577216652),(2049,3122248619648405961909656206986831367122337798),(2050,17249050688),(2052,29318849481636657039179805),(2053,900819987944882217),(2054,38386973832963681350492185),(2055,136354743509065),(2056,1026904284836995096),(2057,1720444882952609847),(2058,9445746397716004708497),(2060,905324690440110213),(2061,38388006895683748143300637),(2062,37783433305411991298613273),(2066,138555176239228),(2069,136352864460901),(2071,37782510923150869070585881),(2074,76169411036720840517574803),(2075,1010196854899879905402200621122),(2076,9187491968584946090036),(2078,11806208974137992618001),(2079,255041944922882352690147565590),(2083,86321931657268),(2088,37781330218940160975044630),(2094,14093884496544365289527),(2104,10268778629),(2106,123708817023136),(2109,9298280511169976664088),(2112,11806479192864413949969),(2115,8052809885368284702762095335383058),(2116,1720444885033271343),(2117,136354543149262),(2118,38388006873149807222194205),(2120,139104932864188),(2122,14765236371),(2128,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2725780 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15442da86771f01 0x25424b8f2b096a 0x2ee0bd81130242 0x106420a83251de5) (w 0x2040bb896d0aaa 0x31a410180bb011a 0x26401b89ab200a 0x253402a812f138e)) (q (w 0x20f2040c033002a 0x1d344eb890b123e 0x2362608d8b14d2 0x1df440b883d0db1) (w 0x120c2af82270ee6 0x103c26b8a268133 0x3e47098a730462 0x25ac27c86630f82))) (q (q (w 0x264c2dc83331376 0x2ee4da86ad0002 0x2d8c1698bd11e71 0x141c2228686828f) (w 0x51c33180bb002e 0xc6c31589ab0132 0x26ec4b5857d0b0a 0x1ab41018333025e)) (q (w 0x4742948d21019e 0x18a44da8a7f1152 0x260c2ee89c90b72 0x264c00a8379126a) (w 0x2b5c39c40cf8002 0x264c4c18529019e 0x33e4e486ad0002 0x205c3bf8a030db1)))) (q (q (q (w 0x120c04c87731efe 0x64452740998666 0xb4c04a8f39017e 0x4bc00b80bb16c6) (w 0x26400a811d0bba 0x25ac4dd85b90d5a 0x44c989831392 0x5440774149926a)) (q (w 0x5440a48ef682a3 0x1624454811d022e 0x4bc2be857f0b0a 0x18a406788610406) (w 0x33e00a83791306 0x280c56d901313dd 0x20dc41587930e32 0x1ab406781178d7e))) (q (q (w 0x26ec4b589c90b72 0xde449a813d0276 0x112c0008993002a 0x253401980551306) (w 0x18c40d640cf8102 0xc6c4d58627136a 0x16244548037023a 0x1adc00a82030afa)) (q (w 0x2b6c80982208293 0x1e4c38c8a030a2a 0x52435f88371056 0x264c4dd85b90d5a) (w 0x541bc89350002 0x7e34e801e8293 0x24d409d81491392 0x54000899306f2))))) (q (q (q (q (w 0xcc4a68081019e 0xe1c0a3408180aa 0x188c4d5804f16c6 0x26d4097862b0176) (w 0x16e431486ad0132 0x260c08e896b1376 0x199400a80011326 0x18a44da80170182)) (q (w 0xc6c2c2857f0bba 0x22a408e81790afa 0x272436089c70b12 0x4101812f1306) (w 0x13e40464017802a 0x29cc15a80b504b2 0x5c20080ef0c92 0x16142c488a9023a))) (q (q (w 0x26ec4b5857d0afe 0x271c35685b90666 0x272400a82030d82 0x1ab408b80011326) (w 0x26ec4b589c90b72 0x1b044e3813d0276 0x44c980150406 0x271a00bc9830896)) (q (w 0x2402046c94d082e 0x91c49a40998c52 0xcc02a8081002e 0xb400a4017929a) (w 0x5e00b8081129a 0x253450990050195 0x3a143b1402d802a 0x2d440d80b30067)))) (q (q (q (w 0x10046c584f90bb6 0x7044e489bb12d6 0x147c01484ac80ab 0x1b411883470906) (w 0xf5c38c87b714d2 0x4ec421883f04b2 0x15440f89d714e6 0x25ac2be857f0b0a)) (q (w 0x1ab419985b91376 0x4743ae83cd077a 0xecc00a83cf1152 0x264c4e485dd1306) (w 0x123c3f540558002 0x1b62dc85290e72 0x7dc5c98c471945 0x103c3b7875700da))) (q (q (w 0x26ec314881f136a 0x272435685b91306 0x1ce451686d880db 0x2062dc85290c52) (w 0x2ac03c82f10089 0x254040886102a2 0x1dbc40c870d0032 0x17744dd896b0ee2)) (q (w 0x264c4c1811d0406 0x1e347b940b39392 0x3bc3b140bb89ea 0x2cc27c85db016a) (w 0x2d640e081bd031e 0x80c08e875d0bba 0x26ec3b7870d0032 0x3bc0ea40b392d6)))))) (q (q (q (q (q (w 0x310405580c5035e 0x13e40408861065e 0x1dc440c80b30a1a 0x4bc09d813d0176) (w 0xf34454805500da 0x271c35683cf077a 0xde449a8203005a 0x540af89bb1426)) (q (w 0x260c00b83b3129a 0xb600089931392 0x1ce42be81cf01a9 0x22a408e875d11d6) (w 0x275c42087f3079e 0x54101844f0802 0x5c1d9894d0656 0x1944e385b9005a))) (q (q (w 0x44c989c91306 0x2d427c80808167 0xc6c066849910c2 0x1b044e386ad16b2) (w 0x2d64c1811d0406 0xcbc62080ab0931 0x143427c808110c2 0x1dc40978819016a)) (q (w 0x15405d88a900da 0x1ab41e783bd079a 0x26ec10186c1138e 0xecc4a6801502be) (w 0x264c4e48983002e 0x156059802d0002 0x113c19788f50649 0x83c20f814d06da)))) (q (q (q (w 0x24d404683cf1152 0x253400a802d00aa 0x192016c0170766 0xb44e3869d0026) (w 0x22a422d81308027 0x540168013079e 0xeaa009c017129a 0x2a3c0ee81130242)) (q (w 0x284c04b8aec805b 0xf3c454820f0026 0x54101894c80ab 0x189c4ad89b480cb) (w 0x542f084191df2 0x1f542978d651356 0x110c7798c6880db 0x26ac3ea82b300da))) (q (q (w 0x4c4e390051aca 0x4344a680170766 0x15400b406580ca 0x1560328015129a) (w 0x38cc42182571b95 0xccc31389b50db2 0x2d9c77c406d89f2 0x206c036812f02f6)) (q (w 0x47448b89ab0eba 0x272400a820f006e 0x22a400983b3129a 0x206435685b9079e) (w 0x272402a80bb0ee2 0x26ec1e680011326 0x15600b8065077a 0xde445f8ef91e25))))) (q (q (q (q (w 0x83c0098055126a 0x5c03283cf1152 0x4c202ac015129a 0x22a402a8015003e) (w 0x5c0098065079e 0x28e41d44013929a 0x1acc6f2401783da 0x31447e685230212)) (q (w 0xf041d480170b36 0x4ec20485b903da 0x107200bcb47027a 0x12b200fc1f515ea) (w 0x1dfc3da83411ede 0x15620484851c36 0x196199894b15d5 0x98c3b2880b0c59))) (q (q (w 0x6c116805500ca 0x1564234847f0c06 0x3c0417b80a50a3a 0x2440a082dd0b46) (w 0x218419685c3001e 0x10242dc815f003e 0x2d1c09e813b025e 0x7e44e3811d0b5a)) (q (w 0x26ec4c180171152 0x44c985dd12d6 0x3e00a89c90026 0x10f457583090ebd) (w 0x1fac3d587931c36 0x21840fa841d0fee 0x2d643ae865111f2 0x3c1d983bf076a)))) (q (q (q (w 0x2d1c09e84090b72 0x7e44e3811d0b5a 0x26ec4c180171152 0x4c000899312d6) (w 0x2a62007c0151392 0xaa428882a1049e 0x4740bc85ad0b86 0xe2420e401f83f2)) (q (w 0x3c13f801f10c2 0x2d1c09780171152 0x544dd896b1306 0xd7c4c985b90866) (w 0x271c4e480130812 0xba436d400f8002 0x11c35a8a030e1a 0x1e8411b82350202))) (q (q (w 0x166c782895d18a2 0x7b41e083a92012 0x22a200fc4090666 0xdc4d5801f0336) (w 0x26ec4b589c7001e 0x27242dc8013002a 0x2b52007c0011326 0xccc204800f0786)) (q (w 0x16e4009801502be 0x3e00089931392 0x2fc023c1130531 0x244074817900ab) (w 0xc14430851d0402 0x1fac21d841d0bd2 0x27242dc8e1b0f42 0x44c11140659306))))))) (q (q (q (q (q (q (w 0x2a6430580451866 0x18944d586470482 0xdf41b6826504d6 0x26d40328401029a) (w 0x406c4e3814d0d4a 0x16e400981ed0782 0x44c989831392 0x54007893506fa)) (q (w 0x7e457280d080cb 0x1b608e837d029a 0x22a400a800f126a 0x1964c1862900ca) (w 0x20620e8a3716f9 0x3c49a80651201 0x2360428f2080cb 0x56a059c8df0a19))) (q (q (w 0x3b541fb83271a4e 0x17740598015023a 0x3e1a059c0130866 0xdb40e581c317f6) (w 0x271c135805d082a 0x22a40898a7f12da 0x1b480c8f1302fe 0x44c989c90b72)) (q (w 0x534032809706fa 0x1760078935002a 0x17443082010301 0x3c49a837d029a) (w 0x17600a8065012e 0x16044ef86270091 0x1e847e686910b0e 0xc3c5be8a3d11fa)))) (q (q (q (w 0x1261e081ed0b72 0x44c0908f3100c5 0x1244308a8f01f6 0x25ac0f680371356) (w 0x264c4e485b91376 0x17403284a90002 0x24d400a814d0026 0x3be40bd405d801e)) (q (w 0x7e40a68ae5023a 0x24d400a805d1152 0x15ea007c065001e 0x3574022881b075a) (w 0x32b428d841b104e 0x1fda02ec6df1c7e 0x105446a8d5d1b1a 0x3c36f805d0afa))) (q (q (w 0x16c400983c103da 0x42440a40659306 0x1c4c724846b1ada 0x1fb43588a690f56) (w 0x2b6418683090fee 0x271c2c48e6f11aa 0x7b44dd896b00ca 0x16cc00989350782)) (q (w 0x14a400089930b6e 0xac61e40659306 0x10543a88537018a 0xcb436f8cad00ba) (w 0x8042d8819d001e 0xae00a806510c2 0x27a2036c0a90715 0x8fc28e82db0c7a))))) (q (q (q (q (w 0x112053c3a5014e 0x76440d80c30332 0x2a610082b103ba 0x69205ac5371f91) (w 0x147405085eb143a 0x6140e68cc701c2 0x76c1d880448177 0x29c21480a90176)) (q (w 0x1624048820100da 0x10e2036c32d138e 0x10040c281a50e9e 0x5bc0ee81d70142) (w 0x2bc1c540a1817e 0x6540cb80451036 0xac40ee81d90186 0xb42053c0910402))) (q (q (w 0x1004741882d045a 0x3a140508095014e 0xf6c2c4832d00da 0x804048802b138e) (w 0x542d8806510c2 0x7b40ce800f0866 0x4c49a83330782 0x2bdc2008d5c8057)) (q (w 0x3a3c02e857d082a 0x377a032c6df195a 0xd8415b87191972 0x2a743fb813b027a) (w 0x2f046818af711fa 0xac03289c70b12 0x7b400789bb12d6 0x4c49a83330782)))) (q (q (q (w 0x3a015c0011326 0x1a8401589830896 0x30a4515402b801e 0x10fa032c1ed0b12) (w 0x2861e18d6d10ea 0x42c2a68c771ca5 0x336456d80271c26 0x1e8c4f089df14fa)) (q (w 0x1cc43b080a10f42 0x16cc1e18df30ee6 0x8ec72440278b6e 0x18fc32187930e26) (w 0x20144f487f70fda 0x23e2053c3c30b0a 0x34347f340a98122 0x277c66c8adb1c1a))) (q (q (w 0x17a43fb87eb0e32 0x29c0548861004e 0x26ec4b58b2311d6 0x260c007801502be) (w 0x264c1e1802b1152 0x37ca013c0130002 0x161411782310c66 0xccc1878aa910aa)) (q (w 0x29e2db85b30786 0x336456d80ed191d 0x278453e8c05093e 0xccc6f387a10f46) (w 0x100401940af8786 0x3141408a290726 0x201440d87f70a6e 0x29c430877309a6)))))) (q (q (q (q (q (w 0x25ac2d885b30b6e 0x2bc59181f91306 0x22a406389c7004e 0x4c0158935001e) (w 0x44c9801502be 0x241406640339376 0x206c286812f015a 0x4740fc84f91726)) (q (w 0x4f40768712814f 0x20146818a9d0fda 0x218405387730b0a 0x2bc01980810a1e) (w 0x57c4dd896b1646 0x9fc1e18983002a 0x22a406389c7004e 0x400789930056))) (q (q (w 0x9e0098433126a 0x3c00a8b230151 0x7d4430802b1152 0x1432019c013004e) (w 0x2c4417e861b1882 0x20608e8495019a 0x5404280a50165 0x31c0fa886103c2)) (q (w 0x3c01588a90026 0x3a3c0568e9e810b 0x3a144b68081031a 0x5408e872f010a) (w 0x78401588a9001e 0x9fc01381f510c2 0x1a8400984330066 0xb343a84027801e)))) (q (q (q (w 0x17420a86670a5e 0x1ac4468402b8dbe 0xce3b98a691c5e 0x3e0c7178e1312b9) (w 0x2843d18a7d1b52 0xccc0dc8df30ee6 0x16dc2d985890782 0x3a14023833e80bb)) (q (w 0x2184036820101ca 0x10cc4dd896b00ba 0x26ac00089351326 0x25c00983c1006e) (w 0x1f1c747802b138e 0x1b60078027002a 0xd140d281010315 0x1b1441b87190eaa))) (q (q (w 0x38bc31f80a30e96 0x16241e083330066 0xc3438f4081880e 0xccc04080859b52) (w 0xd474240818b12 0x151c01681c71fa2 0xb64308201065a 0x1a743b78cc11369)) (q (w 0x8dc358870d13c2 0x4ec09e87a1046a 0x25744b18e8311a2 0x44c989bb12d6) (w 0xdc4d589350666 0x271c00988a90782 0x543e38e8f0056 0x15a2050c00f004e))))) (q (q (q (q (w 0x8dc41584811c26 0x31c456786bf0f86 0x25ac2b686af0a96 0x24d419980011326) (w 0x9c01b89ab002a 0x28e2c480130782 0x26d47c181011985 0x1a743c987190e26)) (q (w 0x14842f387f70fda 0x25ac3b580a30102 0x44c9800f1376 0xf0401b89ab0666) (w 0x101c4e38589004e 0x21400989350806 0x162400989350666 0x284200802d138e))) (q (q (w 0x3a3c01583db00da 0x4c21980970f8e 0x22a400a8027001e 0x33f402381828057) (w 0x21840498201005b 0xac13f8a3d061e 0xccc00984331152 0xdc4d58015126a)) (q (w 0x305c742402b804e 0x7e4591822518e2 0x4c219802b023a 0xae00a8027001e) (w 0x206c74284751d79 0x47448b8b23044a 0x7d40f688611152 0x10cc00a802b03c2)))) (q (q (q (w 0x1a84013800f0026 0x11c0be400f801e 0xc6410e8e8510d6 0x544a68a131342) (w 0x15419f4013801e 0x81419680911b72 0xd4c6458ecc804f 0xae10286e71a9a)) (q (w 0x74c062908b0be9 0xcb40488db9004e 0x1c040f488610a92 0x3dec4e3802b1392) (w 0x10cc49a89bb040a 0x5400789a10026 0x3b5476685f48027 0x84413d80351d1a))) (q (q (w 0x9e08e8a5b0b42 0x3a1454685930ca1 0x5400789a1004e 0x3c4a009c0131152) (w 0xdf41028e7d0366 0x54009800f1342 0x6ac06481d68027 0x41d47468684804f)) (q (w 0x3c4d0821d0dfa 0x81400a4035802a 0x3c7a02ac00f1342 0x5f407d804713f6) (w 0x9fc1e080550302 0x4c4548035129a 0x26845248015126a 0x67a036c015001e)))))))) (q (q (q (q (q (q (q (w 0x1e2c4e38a7d13ce 0x253402a8d631ef2 0x26844dd88a9006a 0x4bc5248333001e) (w 0x3c4d0893500da 0xac4d04055802a 0x1544e48015001e 0x9e0138dd08057)) (q (w 0x1564c187af0025 0xae02a86a50055 0x388c6d08a9504d9 0x1560a68379083e) (w 0x1b64d580fb1379 0x9e08d8e85004d 0x2532040c1e90e01 0x21844dd8081006a))) (q (q (w 0x8147bc89c71152 0x272400a800f1342 0x15f45659080806b 0x150c60885f5129a) (w 0xdc03683f28103 0x7a421f87a314fa 0x173c02a894d061e 0xd449a80811d1a)) (q (w 0x3de44e383cf0d5a 0x540158013040a 0x21844e4800f1342 0x100438140359152) (w 0x1eac0bd84371df2 0x9c49a8837029a 0xc3c1e1834315de 0x30544a6857d1d0e)))) (q (q (q (w 0x6742a180131822 0x268471089c70422 0x9e00a802b001e 0x272401389171d19) (w 0x3c4d0803510c2 0x3a32013c0150056 0x30446fd821909e6 0xb201ac0930a8a)) (q (w 0x24c009803504fe 0x2684013821b0056 0x422a009c015001e 0x24c009814d075e) (w 0x3c4d080270056 0x2b341d34013802a 0xac04985450026 0x5400789a1004e))) (q (q (w 0x268400a802b1192 0x4e4497400f801e 0x3ba009c6970f66 0xe4402982df07d2) (w 0x220481789b6802b 0x2441ca802c804f 0x269a016c2010057 0x26e43d98059003e)) (q (w 0x1a5c07b89b1164e 0xb44324035801e 0x25bc445402d9116 0xd44db405392a2) (w 0x214201ac00f0d2e 0x1644d6402b8056 0x31e449c40559112 0x1b62c483cf205e))))) (q (q (q (q (w 0x249c042c629125d 0x286088887a8123 0x2652051c0371259 0x14c400540a781ae) (w 0x7e40a280028153 0x2be4ea85e48007 0x23e04780830129 0x5aa059c1590129)) (q (w 0x3fac7f240bb9bba 0x14244148b9316be 0x1daa060c3330272 0x3fc383865b0fd2) (w 0x20a41b58cfb020e 0xf0c19981391f5e 0x14405d40c783e6 0x122c28c85850372))) (q (q (w 0x1460f98d150786 0x98432f81b70efd 0x29a438388111cda 0x17fc1998df30ed2) (w 0x20dc3c98cc28177 0x18fc3f78e471cda 0xa064c3330b0a 0x220448980cb872a)) (q (w 0x32a067c19d0d2e 0x200c00140cb823a 0x24fa068c19d1116 0x34206ac87912de) (w 0x21c2068c3950d2a 0x7bc0c440e18a9e 0x4e4499833d0b7a 0x426e894081d3)))) (q (q (q (w 0x161426740ed801e 0x2812080c1f30f2a 0x40465941098b76 0x3c053898f12ae) (w 0x2912080c00101da 0x1e8c41e843917d6 0x10240a983230afa 0x262437b869b1252)) (q (w 0x29c1e186ad0202 0x1c3c00080ed001e 0x25da076c00f0002 0x262c080c629006e) (w 0x3c0768697131a 0x1a5c4c686270002 0x3b6000800f01da 0x3e3c085cf471149))) (q (q (w 0x26dc4a38dc70dd6 0x3b400786971336 0x44e09c83ba821b 0xe4436081e10a11) (w 0x216c43188510b72 0x6a08bc0ed001e 0x1f6c12b87190e2a 0x46e2dc89b3161a)) (q (w 0x250c00ac2070029 0x45c196811b1792 0x3c089805f00e2 0x44e076810d090a) (w 0x16e400a83f5109d 0x3c49b892b1242 0x2772089c11301da 0x228403881f10b72)))))) (q (q (q (q (q (w 0xe4435d4117908e 0x1c40f8806a8237 0x250c4a488510b72 0x3dc08b811b01da) (w 0x4e4082800f0d36 0x22aa035c0ed090a 0x251200ac11b002a 0x225c2d6862519d2)) (q (w 0x1ac0078015129e 0x3d1c44a4015820a 0x5449b892100d7 0x3c34d8113020a) (w 0x1bac5ab410d821a 0x45e09c89e48227 0x24dc365864f01dd 0x3c0768113022e))) (q (q (w 0x42c4db41178802 0x5403589368217 0x78408b81050216 0xcac1c8845908a2) (w 0x4341d9869b0d2e 0xafa035c00f0226 0x97c3ed89f903ce 0x5458685670a12)) (q (w 0x16e424283330272 0x250c4a389491242 0x1a6c076869700d6 0x32c200ac00f0226) (w 0xccc09c805f04ae 0x24e445a8295051a 0xe4467b89cb005e 0x1ae00780ed0656)))) (q (q (q (w 0x42e4a88695001d 0x54089869b00d6 0x2e7c6544015801e 0x1ae2dc89df0342) (w 0xd1444b83b310ed 0x225a086c3331d12 0x43407d810514f2 0x2544035873d0efe)) (q (w 0x1aac34a89211ae2 0x250c4a789470d36 0x3b434b801500ee 0x2a00ac00f0226) (w 0x2fec2a18f0f1d5e 0x36f42cf8ce90d52 0x44c00a84f7021b 0x46c4524015801e))) (q (q (w 0x3c34b899b004e 0x45e07686b702be 0xffc7d784011fc5 0x11442088e3a8243) (w 0x4c61d983cf08b2 0x1ac025882b1819 0x22820a0c1390d6e 0x48408281410236)) (q (w 0x3dc07681170262 0x3c1c8832b0d36 0x407408d8894822f 0x1ab408b892b186a) (w 0x45e007869b01da 0x1dfc3c988410c39 0x1f6c3e987d90e7a 0x36cc09c89b300d6))))) (q (q (q (q (w 0x24842dc84850243 0x45c4a189471292 0x3dc07686ad0d2e 0x9f208bc00f0d36) (w 0xcb4072801b1e02 0x214402f822d0a8e 0x7840f88169068e 0x1ac1e5873d0efe)) (q (w 0x24846b883330096 0xdc34d86ab128a 0x12e44a1893b128e 0x1a5c08b8077127e) (w 0x45e00a800f01da 0x24e4817811b1159 0x3c1c88cf7134a 0x3c34d810b01da))) (q (q (w 0x482085c117002a 0x74408bc6ad0b72 0x251c4a4893b090a 0x3b44a8800f0d2e) (w 0x2bec390411b9286 0x1dfc0f88e1d02d2 0xf2c245882b0e7a 0x45c6d9806b081a)) (q (w 0xccc09c8fcb0096 0xdc34d89451242 0x2544356811b127e 0x250c49d89471292) (w 0x1a5c08586e30df2 0x12e00a80ed001e 0x17da085c4dd001d 0x7842be811791ae)))) (q (q (q (w 0x1ab41e78f890a16 0x3ac42d081168237 0x41408d4117912e 0x25446b88921022e) (w 0x42c34a86ab0d36 0x3b400a804b0dee 0x21dc3fc4015801e 0x57c1a281670766)) (q (w 0x3ec08285a68097 0x283c074404b8096 0x27644ce804b1792 0x29f43a287d91086) (w 0x35cc3c587910f26 0x4e41998015001e 0x3ec04e404b81da 0x22b42d68a790d9a))) (q (q (w 0x272c4d281f31f4a 0x1a5407681390666 0x276025800f002a 0x31c0f98d150181) (w 0x26e44e189a5090a 0x1a54060c13901ee 0x54007869701da 0x2c0c27c80ba818f)) (q (w 0x1442be850d0192 0x3fc4d784070aaa 0x345445680fb020e 0xddc01b905119f6) (w 0x26944c381f3205e 0x3dc00a89b91386 0x3c07681390d2e 0x2740078695018e))))))) (q (q (q (q (q (q (w 0x33a4496404b8096 0xa8c44a85ad0c4a 0x24c434b892f01ee 0x3b4495800f002a) (w 0x99c12a801a813b 0x23c04a82a1062e 0xdc1298f3f0b82 0x1b4409b80628037)) (q (w 0x24b400d8895020a 0x16e404e8927006e 0x7cc49880ed01ee 0x24dc61680151256) (w 0x19a04ec04b001e 0x213c075806793ea 0x155401f80e501f6 0x34f484a808f012a))) (q (q (w 0x10141438927006e 0x143c44a857d0816 0x16e480d8c791496 0x1a5c49780ed01ee) (w 0xf0c00781f31262 0x2740078c2d002a 0x1b22025c04b1256 0x3eec25e409d8b3e)) (q (w 0x1ab43a140c78002 0x2192075c3c31ae6 0x3ebc0f081ef1536 0x22b42d0855501f6) (w 0x1a540758de1207e 0xf0c0768139001e 0x3c0638bc9002a 0x3ee2063c04b0bba)))) (q (q (q (w 0x3ec52b8a2503c2 0x1b345f48f9f0766 0x13dc076859f19d2 0x3b409c804b001e) (w 0x4145c285548217 0x232c68d411781f6 0x290408b8faf03c2 0x3b434a80eb130e)) (q (w 0x42c00a83c3001e 0x36ea063c04b018e 0x33a43268f9f0a86 0xff204ec59f013a) (w 0x16840ff83eb1e1e 0x213c0798f1081d7 0x17f42f982090b62 0x23dc80140f3820a))) (q (q (w 0x20dc20584050e7e 0xf0c5778ac10e26 0x171c07a410b820a 0x3cc5fc853f0016) (w 0x42c2be85551e1e 0x121481f8133026e 0x225449880f702be 0x1cfc38240f381d6)) (q (w 0xcdc11b87130f46 0xd2c3cb814b0afa 0x29044468dbb141e 0x3cc49385430146) (w 0x24c434b892f01ee 0xf0c0758895020a 0x3b42ee809d1792 0x3c34a8939002a))))) (q (q (q (q (w 0x31c075889503ca 0x3c34d80150096 0x24dc8068bc88097 0x24bc01380e8813b) (w 0x1a5c0af89b11336 0x12c37586f7013a 0x9e00780ed002a 0xa1a051c1390679)) (q (w 0xcd2063c485036a 0xf0c63c858500ce 0x16e452584050816 0xfc072884f181e) (w 0x34f484a808f012a 0x22542be8927006e 0x24ac0368c79018e 0x3dc37180a31262))) (q (q (w 0x1bac37b809d0786 0x5400780ed0096 0x3a44954027804e 0x9c0f981e5133a) (w 0x1bdc3758015013a 0x9e00780ed0096 0x1f345af80310a55 0x13e406487690176)) (q (w 0x25cc4d7800b00a2 0x3fc01b84071562 0x34cc45680fb020e 0xddc68a898719f6) (w 0x4e406081f31f4a 0x26e44e183c30666 0x9c58f8939134a 0x1b8c00a869701ee)))) (q (q (q (w 0x3b4007804b0dee 0x1cf200ac00f0d36 0x96c5a7810708c2 0x1a5c4d8892f0026) (w 0x16e407b8015001e 0x18a400a402781da 0x3bfa013c0270063 0x57c31489471752)) (q (w 0x55c1978af88097 0x4c42f86f91f96 0x16e407b8947125e 0x12c69a81f103c2) (w 0x3c34b80ed004e 0x9e00a8629002a 0x251c31380371289 0x1a5c0138077127e))) (q (q (w 0x251a013c015001e 0x3c34b899b0392 0xbba025c0150c52 0x38ec45283531196) (w 0x4c37b833305ca 0x1d44cd8947125e 0x3b4013804b1a6a 0x4e00a800f0d2e)) (q (w 0x322c4658bab0015 0x1460f0804b86a6 0x250a009c0310025 0x4c03b8397177e) (w 0x540af800f004e 0x9e80680848027 0xe5c4cd8dbd0b31 0x4c013815f0866)))))) (q (q (q (q (q (w 0x3c34b80ed002a 0x1662013c0150c52 0x19e00786971d46 0x18e449380370bd9) (w 0xe5c013806701da 0x54009815f0866 0x2167518bc880db 0x25e431380371331)) (q (w 0x9c0368067177e 0x540098433072e 0x3a009c00f02be 0xc4013c0131bc2) (w 0x261c01b89ae8063 0x4c3138cf700cf 0x3c0188077072e 0x4e013815f002a))) (q (q (w 0x5600785ad1b21 0x1a02013c04b1331 0xc9c32580ab1d9e 0x82402540318542) (w 0x27637b80ea80db 0x4a051c62700cd 0x2292009c00f0d36 0x1a6c067892f002e)) (q (w 0x1a5c4d887b31372 0x400980a11a5e 0x1aac00740bb801e 0xa060c0130ae2) (w 0x7840154003823a 0xc44b901b14fe 0x3c37c811310e6 0x4c05085b90ae2)))) (q (q (q (w 0x14c060802b8002 0x2b6a060c013001e 0x31e19983451fce 0x219c2d68ce92021) (w 0x326009800f0d8e 0x32444483c3018d 0x386c09d813d0efe 0x16e42048b47002e)) (q (w 0x220c445869b10e2 0x2ec0078d2f0d8e 0x400980a10182 0xc00b88aa8193) (w 0x41ec34d89bf126e 0x2846978b1f1112 0x3c37580010026 0x4f43bf80c6819f))) (q (q (w 0x10245a38e1b0276 0x12142dc80650786 0x39600080130142 0x39443880cb1129) (w 0x121400785b900ca 0x32e00080130142 0x19431e805d1705 0x7d429488ad0aee)) (q (w 0x270c017802d01a2 0x34bc065888b1272 0x324067800f090a 0x4c05080bb0182) (w 0x2ee007869b0002 0x1eca060c0031129 0x2ec009800f0c52 0x1a5c31488808193))))) (q (q (q (q (w 0x4c05d800f0197 0x156c5de8ca6819f 0x16b40fc817b0d92 0x4bc4528913002a) (w 0x1a6c4978b47002e 0x3242548d2f0dd6 0x33c00080130142 0x5600786971362)) (q (w 0x1a5c00a869b0b31 0x18a400780c90176 0x1a5c05d8a650176 0x560078695001e) (w 0x29141e186ad0ef1 0x21cc01586c6802f 0x3c03b801300a6 0x2c7c02e88ac8057))) (q (q (w 0x7d41ca86ab01a2 0x222c4e180671846 0x3c69785b9005a 0x4c05080150056) (w 0xdc43f402d8002 0x1544c2405390f2 0x219a02ec05310da 0x21e4445801f0036)) (q (w 0x34bc43686eb1106 0x22aa00dc013001e 0x272c4df801f0006 0x34bc00d888920f6) (w 0x3c009805d0056 0x1a6c43689368007 0x3c00980031c62 0x210c38c80c68007)))) (q (q (q (w 0x2d1c522813b027a 0x220c4458053003e 0x4c05080151a5e 0x1f0a00dc3c30002) (w 0x25c14a805b0cfa 0x1b1c00b802f130e 0x1a5c1af801b072a 0xb4001802b001e)) (q (w 0x36c40604017802a 0x38c435683950d36 0xb400180171846 0x4c00a800f0056) (w 0x26e2001c00f0d2a 0x28434b85b90146 0x5e00780010026 0x4c44486eb0b5d))) (q (q (w 0x1c7200dc00f00ee 0x1dc00fc7b30c4e 0x2292015c013001e 0x25f44db80350336) (w 0x2841af800f0d2e 0x228a016c0010026 0xecc5e586cd0b5a 0x29f43d083a9018e)) (q (w 0x122c09d878b13c2 0x19c6408b471576 0x4c0508333002a 0x1bac001825d0002) (w 0xac0168627001e 0x5400180170036 0x261431380548057 0x6c00b802d0056))))))))) (q (q (q (q (q (q (q (q (w 0xae00a80130006 0x3ec023803f00c5 0x12474c884f151e 0x66c44a878f03da) (w 0x24e4493893101c2 0x74400b8d2f0d36 0xac03b80030036 0x4c050800f002a)) (q (w 0x3c01585ef0002 0x21cc505888a802f 0x4c00786971102 0x6c009801e8037) (w 0x26e200dc00f00ee 0x7e00786970ad6 0x6c00f8a0b0145 0x1a6c070401b8d6e))) (q (q (w 0x6c00fcdc70c4e 0x4c00a800f002e 0xe00786950006 0x1c045e48e950979) (w 0x12c04e81e110ce 0x1a5434d888b10e2 0x1e0c26e888310e6 0x400983390dee)) (q (w 0x8140254015801e 0x3c00980ca802f 0x5e37b80168037 0xce400a800f0036) (w 0x5600080130006 0x2fa452b80fb19c1 0x1bdc009859f19ce 0xc8c5e7401b801e)))) (q (q (q (w 0x2c141e186ad0caa 0x1024520801b1792 0x21cc44580370a86 0xce437b878310f2) (w 0x400780770026 0x1dc1cb8bbe8037 0x3c00d8017001e 0x400980030672)) (q (w 0x3c34a835f002a 0x7c3c18e30802f 0xc19c8015002e 0x600780010026) (w 0xf641f480ef0205 0x7c40b6400385be 0xfec005400f80e2 0x4629f80108027))) (q (q (w 0x2a200ac5a90c21 0xc545c740178a7a 0x7e04480948037 0xae68d8ba71195) (w 0x81c19782af003d 0xb62eb85d2803f 0x40da00fc547003d 0x30fc0c340358b0a)) (q (w 0x16cc2a586af0ae6 0xfac005403f93be 0x7fc2d083f30a5a 0x1262e882c8808f) (w 0x2ddc266859102c1 0x16e2e88055806e 0x175c0ba8bd70129 0x165c00a847507e2))))) (q (q (q (q (w 0x417202ec5550aae 0x2fec02e40638c3e 0x1d74253800a80bb 0x1c603c809480cf) (w 0x2a6203cce571fc1 0xd62044c001048a 0x409182451462 0x28c02c8f928147)) (q (w 0x2a634c86a3136a 0x2ee00083e11abd 0x260a060c0011109 0x3f1a063c00110b2) (w 0xedc3fb8c470f56 0x318c2f284f9078a 0x7b42be801515ee 0x3e43458d3a8193))) (q (q (w 0x3c1462886650f42 0x16e41d983290352 0x1b3c00081ed0812 0x26d405d88a90192) (w 0x390c20486470b72 0x3260448059018e 0x24d2065c00110b1 0x31c06580c90132)) (q (w 0x5204cc08900b2 0x234c60f83291f52 0x26406589c90dbe 0x2ccc74240998002) (w 0x26604c8110818f 0x48c04c8be911c1 0x2f844a640998002 0xaec03980a90132)))) (q (q (q (w 0x246c1ac40738002 0xcac1468295009e 0x2660008383048a 0xc5c133807b0eed) (w 0x4300407b8002 0x1a5c4af89b68153 0x33e34c88868193 0x1a64073808906c5)) (q (w 0x38674a89a081a3 0x3142044c089138d 0x1dac7aa8d9f0d6a 0x3f6c7e3816d167e) (w 0x30943fb87ab0e8e 0x16e440983991872 0x7cc03a896b1376 0x39422589c881cb))) (q (q (w 0x260c32380bb1152 0x264c0398887006e 0x2244a689c701a2 0x2c2044c9c701c2) (w 0xdc323900508e2 0x2264e380890866 0x1a5c4db86392049 0x2644a740b19792)) (q (w 0x29c34d89370162 0x224039888901a2 0x26406480888133 0x2c6000868c8133) (w 0x2ae42928e4310e5 0x1bac7d386ab0672 0x1a5c440860300a6 0x4242029c0010162)))))) (q (q (q (q (q (w 0x45f48dbd069e 0x1cc02980a68177 0x14e06880990112 0x1cc02986951115) (w 0x2c404440538112 0x18e449340c98132 0x2d3a070c97d12f2 0x24bc09c80e381c6)) (q (w 0x3842ce85b90c52 0x1a6c2928be10ff2 0xdc37586ab143e 0x32400080bb0d2e) (w 0x344053805300e6 0x154a029c0990112 0xdc05880738d2a 0x22404c80530d2e))) (q (q (w 0xa5410f88ba80a7 0x230c5ba828d08f2 0x914351832b0dfa 0x41c180a3006e) (w 0x26605188868113 0x221a05dc001023d 0x16447d40c98576 0x17c2068c0990222)) (q (w 0x3a5c0c88f01098a 0x3961008a550862 0x39e000824d1c11 0x63c55d8e111c49) (w 0x19fc30d80f90c7a 0x14dc231815d093a 0x177437f835f00ce 0x32fa074c6b70da6)))) (q (q (q (w 0xa0c23486230a3a 0x183c33282731e02 0xecc1a68143086e 0x1b4c1af80e501d2) (w 0x1644c1840900a6 0x25405f80cd0402 0x48c5b3808d01ce 0x2f044da88a90002)) (q (w 0x279c3db87f31c86 0x218409787ab0f26 0x20f441f88411306 0x11746ec881f1086) (w 0x14c02c85b90812 0x7a45a8408d929a 0x3a5a05fc0530792 0x31405a867b018e))) (q (q (w 0x17d42be80bf10c2 0x22a41028e8d0bf6 0xd7c299824b1492 0x35dc603800b0da6) (w 0x404680050246 0x221c04c80d1129a 0x173c2e38012811b 0x41f180668027)) (q (w 0x4064808c80cf 0x26641d8034811b 0x28c02c845b1391 0x391202cc887011a) (w 0x1ec04a847d010e 0x338c0fd8031008a 0x4122842f0c6a 0x1ee08c83588063))))) (q (q (q (q (w 0x23bc21c88050559 0xc2439680bc810f 0x2b846178ccb0046 0x4172011c7ab0e56) (w 0x1eec42184ad0c32 0x3c61880290046 0xc44308f9b0a52 0x26ec1af80f7026a)) (q (w 0x1ab40f981090da6 0x14c4c186a3136a 0x4454803700b2 0x1640188f9a801f) (w 0x8e36986a3006e 0x1640f9800f02d5 0x21a007c8a90046 0x280c3d487f7058e))) (q (q (w 0x42439e87450e8e 0x234400740238d5a 0x7cc20486ff0046 0xd7c07b86b70866) (w 0xdc02c89831376 0x1ab436986a3136a 0x26a007c9a100a6 0xbe460d8bfd1a56)) (q (w 0xa5415584210012 0xcac23c828d16ea 0xd7c007894d0706 0x184c01b805902be) (w 0x2600086a3048a 0x17c7cd832d0eed 0x2433c400f8002 0x18f401c86c28013)))) (q (q (q (w 0xd7c07b80530c1a 0x195c3d189e70bba 0x102462c843918a2 0x92412289bb0d5a) (w 0x25341e4805902be 0x22a4029835f0112 0x1a8c4da8009103a 0x264c33c80011326)) (q (w 0x2a4c2be8cf48013 0x1fdc203880514d2 0x5ac39e87471696 0x22a42178973073a) (w 0x33ec4dd835f01ee 0x4e40f98b931a2a 0x8e00089a11306 0x279c38282bd0d85))) (q (q (w 0x39bc3fb87ed0f56 0x34b425580fd109a 0xd7c07b816b003a 0x162409c81f319f6) (w 0x2014271401d8792 0x33d44f387f70d86 0xf2400e873f0e8e 0x26d424280230b12)) (q (w 0xd7c07b86030d3a 0x34546ab89c91376 0x4e40f980531726 0xdc4c180590012) (w 0x403d401d9342 0xa54749828c8047 0xe0c011832b16ea 0xa64a68001048a))))))) (q (q (q (q (q (q (w 0x1d741ce401d803a 0x1cf421c816b0766 0x10245a581ff0f42 0xc6000842f0272) (w 0xc601880491391 0x11201ccb4b1579 0x206c69481990496 0x17141ea8e3f2116)) (q (w 0x100420489c90dce 0x1e7401c405f8002 0xe82018c1390062 0x42178a6d0eba) (w 0xe41d9845e8073 0x272440f85bf0b7a 0x78412481e50092 0x57c1af80f70062))) (q (q (w 0x218441585dd1376 0x12145a5873d1bda 0x2402981391306 0x184c02f8059006e) (w 0xc6000801d048a 0xf24454842f06b5 0x409c8c910766 0x1b0c09284ac8093)) (q (w 0x12045a5882b0f6a 0x50c134800f0c46 0x4fc01c86750766 0x9240f288610b42) (w 0x16f402481e103de 0x11a440f85b10b7e 0x1a74307863d1392 0x17c01889b50c1a)))) (q (q (q (w 0xd7c07b80530c26 0x260c4dd824502be 0x16401b80090272 0xa4000801d0bba) (w 0x314c01b8f930013 0x1274311400f9326 0x21f200ec09f009e 0x594430832f0a6e)) (q (w 0x4e46ab85b9129a 0x202400e8f410053 0x18a44da80530cc6 0x25cc00589830012) (w 0x1640af800f1042 0x76000842f006e 0x278c39e86551a49 0xc6204813902d6))) (q (q (w 0x15641ef86091875 0x1524000842f06b2 0x1024147878910c2 0x4e40af835f0866) (w 0x268434e89c90b42 0x3c31489b5003a 0xdc4c1800900b2 0x15e4331800a8073)) (q (w 0xcbc2a490150d0e 0x85c4ac81c1016e 0xe44a686fd07c6 0x18a44da824b1012) (w 0x168401b89830012 0x10bc00e89a11aee 0x794018401d8002 0x16241cd40318d5a))))) (q (q (q (q (w 0xc94239403983ce 0x65c0cc896d008a 0x2024845881b0af6 0x412580ef0026) (w 0x25b424e80f88093 0x38941d8819506ce 0x15f431e8447064a 0x198c2fc867f0d0e)) (q (w 0x202409c80490a66 0x4c08f8a210dfa 0x92c07780391342 0x744548031129a) (w 0x1d40078629136a 0x16400480371306 0x278439f89e700a6 0x31aa009c0010e7a))) (q (q (w 0x3ec443085490b4a 0x268437e81390026 0x253412580ef0072 0x26d400e88a90062) (w 0x260c03a800f0c52 0x14c02c8009006e 0x253451090750002 0xe44d080750062)) (q (w 0x18a44da801d1152 0x3c01b89830012 0x26d47a0805300b2 0xdc4c180090c52) (w 0x2dd402780948013 0x2172007c295051a 0xdc4146829105e6 0x3a009c00104d6)))) (q (q (q (w 0x412280230656 0x2ffc009896c801f 0x9141b885750046 0x4e0008009126a) (w 0x76000836f023d 0xdc4c186290025 0x2449a86a5136a 0x1432009c6990013)) (q (w 0x45498635021e 0x18dc33d84788063 0x1aac1ac860d085e 0x1adc12286d706aa) (w 0x4004869700a6 0x1a5c080898c8073 0x4c21980390012 0x1b5c00789408093))) (q (q (w 0x13e00080090d32 0x13c0098c751319 0x1240048697006e 0x11341c287b88027) (w 0x436b86ab06aa 0x13e21980388093 0x390c43c838100f1 0x373440f40598002)) (q (w 0x220442f8381041a 0x1a5c0ce842f00b2 0x42dc8dd90812 0x390c6cb889c80b3) (w 0x22945fa81a880bf 0x210c3d5805900be 0x16634b86b708ba 0x21e202fc0011039)))))) (q (q (q (q (q (w 0x1bdc5b088810c52 0x157434b80590672 0x17c07040798002 0x1ee01b80090d2e) (w 0x1ec314809d1335 0xdc03c8fcb0d2e 0x4c0298009009e 0x29343eb407b8812)) (q (w 0x97444e8bf706d2 0x1f82043c1390c52 0x207c67d85030616 0x1d40f28c59169a) (w 0x21c4be88a517ea 0x1adc03c813900f6 0x1ab402786970026 0x2401b840900a6))) (q (q (w 0x1a5c01b807280a7 0x14e029804f0012 0x24bc02780372015 0x13e004869700a6) (w 0x30436b800f10e5 0x35431480010012 0x2402787b3006e 0x1b5c007803880a7)) (q (w 0x217a01cc0010012 0x37842dc816505fe 0x18a44a385250df2 0x1a5c01b80391bee) (w 0x14c09c804f0012 0x2efa009c0010026 0x18a44a3899b0a4a 0x1a5c01b8df70072)))) (q (q (q (w 0x13c00980010012 0x3c3148df68027 0x149434b892f006e 0x13c00980091242) (w 0x1a6c004400f8002 0x16245814009801e 0x283404a400f83ce 0x4823820d19fe)) (q (w 0xde00083548027 0xd5a01cc00106b1 0x4292404f8002 0x1ce000836e80a7) (w 0xd6a03ac0010719 0x41ae40798002 0x226000842e80f7 0xd3a046c0010231))) (q (q (w 0x4095409b8002 0x28e00083e4813f 0x50a05ac00114c1 0x425d40b78002) (w 0x2fe00084c6817b 0x19c2060c0010651 0x438840c78002 0x336000871a8193)) (q (w 0xf7a068c001101d 0x444d40d58002 0x39e00083ec81cb 0x2312074c0011825) (w 0x45f040ed8002 0x3d6000849a81e7 0x19b207cc0010675 0x41e940fd8002))))) (q (q (q (q (w 0x4060008b6081ff 0x1bea081c0010bb1 0x446741058002 0x4260008be2820f) (w 0x29aa085c0011a91 0x45f7410f8002 0x45e00090388227 0x254a08cc0011749)) (q (w 0x4536411b8002 0x47e00083f8823b 0x231a090c0010891 0x454941258002) (w 0x4c60008ae68257 0x48a099c001180d 0x41b941238002 0x4de0008380826b))) (q (q (w 0xf8a09dc001208d 0x40b9413d8002 0x50600086d6827f 0x28c20a1c0010575) (w 0x41c141458002 0x5260008242828f 0xdc208ac0010229 0x411e414b8002)) (q (w 0x5460008766829b 0x7120a9c0010de9 0x41f741558002 0x566000821282af) (w 0x8e20adc0010f71 0x4424415d8002 0x600084e882c3 0x4ec0bd822900e1)))) (q (q (q (w 0x1f8c66e809480e3 0x2efa09dcb6f19ae 0x51c05d41698282 0x4e009886082db) (w 0x45e43c81171305 0xc20b7c0d11435 0x52401e403181a2 0x7e410087e30172)) (q (w 0x1f1c09d817f02b2 0x5ba01ec123012e 0x1745fd808d005a 0x271c35688d0805b) (w 0xb6018802d1152 0x260c4d5862518a5 0x24204802d0063 0x26844a68993126a))) (q (q (w 0x43c0728094805b 0x23404f809480bb 0x27c0a480388173 0xb6353802c81cb) (w 0x99413580c100b9 0x52c0ab84c906da 0xb6016899280bb 0x37406c806105d5)) (q (w 0x10f4069816a80c3 0x27dc3d0873d0bd2 0x34e0f984091652 0x3662f48a2d2025) (w 0x54a06ec1e101fd 0x3fe051832b0de6 0x25403dc14900f5 0x2cf2089c10f0226)))))))) (q (q (q (q (w 0x27c03d4157832e 0x224027407b812a 0x5ae0a3809f827a 0xda03dc10f00f5) (w 0x51c07f80ef029a 0x2ad40d140ef8146 0x55c074410f81a2 0x34460d810f011a)) (q (w 0x2340048030811b 0xb44c98c5702d6 0x315c01680ef0012 0xc634c802d8012) (w 0x22402784b30255 0x21ec05381f30282 0x2504659802d0222 0x32ca046c02d0062))) (q (q (w 0x2bbc41b87ab0352 0x29c44f8d610b12 0xb404680311282 0xb434c8988811b) (w 0xb450480df011a 0xb600480311316 0xb2018cde910fd 0xbd2016c00918ae)) (q (w 0x49c04a80a51ffa 0x514443408d83f6 0x3c040608112814f 0x218428882010e5e) (w 0x1fac2f4841d0a3a 0x102401e89831c36 0x4c4454894d03da 0xb405385b90246)))) (q (q (q (w 0x37e08d88870012 0x31c425b8d7f0015 0x43e00480970f8e 0x260c066841d0025) (w 0x240918973021e 0x22a42c487e68027 0x117442087f30026 0xb405385b90027)) (q (w 0x1bfc4a688870d6e 0x37e36980df0d6e 0xb406f86391299 0x108c060810481bf) (w 0x311c27c84a2820b 0x9a4332830d0c46 0x3645798a3b05ba 0x260c29483b30182))) (q (w 0x1fc04b88610226 0x7b420481050a22 0x4c4454894d136a 0x29c06f85b90aba) (w 0x46c4438009005a 0xff 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,125351036977176),(1,1153060605781278865),(2,123155570753623),(3,69520023849405603923410984),(4,229),(5,14631420108),(6,15101255881),(7,309514329740850460992097951766),(8,15101280465),(9,23386836428780144882771943555902296290158465966120),(10,16980353230),(11,119860794826897),(13,7674633752568625430568),(14,15101075639),(15,905329638510837905),(16,1459208065542299657),(17,12349374611),(18,139104865755337),(19,1153046859670650976),(20,2765589165238711393891119344627759405584539673),(21,140752589496480),(22,15033426006),(23,17047003262),(24,1035953268821663768),(25,1393940870750453483152542626525872306040176669),(26,123315045764145496264917058),(27,12617973924),(28,12349374612),(30,110513267875880),(31,68627115231418841376800101055399690265),(32,140200686117036),(33,20771337609743961784390301034488209425),(34,12483674284),(35,123708548292756),(36,1121502421094293544),(37,17181712544),(39,12617973908),(40,17181712417),(41,16711688377),(42,1148556458545889481),(43,100615582834820),(44,41376278165200789367625530392623521816),(45,140204645818569),(46,139100503064616),(47,1843357),(48,45199228305374108293393178723526778892),(49,945824577910272758283002896423),(50,37782510954693659789369373),(51,7600927841067885297809),(53,1022576859644963047723443101718),(54,17181712529),(56,5903665252851260735633),(57,12953526455),(58,12953559213),(59,16711688264),(60,12617810068),(61,103366442139688),(62,1040442027123286151),(63,5030592236876339488498679537795096),(64,2765598695638180157716354157948382842099834897),(65,110510113611816),(66,136901546704992),(67,41874738735414005637474671208656347161),(68,1286293),(69,84121834528808),(70,62871079302877847454072966),(71,110510717607976),(72,1035937877672247337),(74,9798992004),(75,110511187370024),(76,2535563673064669874981211669504046),(77,12685090965),(78,16711950493),(79,12953518237),(80,14362001432),(81,16980123837),(83,136351857311768),(84,2072733),(87,58488547095799759462919605856837566492),(88,16980582440),(89,100615448576132),(90,16644251797),(91,12685000861),(92,1220742),(93,15101075640),(94,12349448340),(95,9298023809293778911380),(96,16980091054),(99,17114833069),(100,1153027620096893104),(101,16980582553),(102,15302459539),(103,14429650968),(104,1646725),(105,314466089897892894653286629393),(106,12349456541),(107,139104932773974),(110,905324690439405601),(112,4665508866430490215450297879765017),(113,2576098774456442327750068270211094),(114,12349120552),(115,140204712665279),(116,10335994003),(117,17181712541),(118,16711450777),(119,16980123688),(120,1139532215249707143),(121,139104932593728),(122,140204712902876),(123,1491011),(124,140199410892957),(126,7084410013000043561108),(127,139101174480936),(128,17181909145),(129,140754468700334),(131,125357748592772),(132,1802387),(133,84121028927581),(134,140754468937953),(138,12281454625),(139,123708480487448),(140,12282265753),(141,16912449560),(142,12617810067),(143,139101174431921),(144,123708817088665),(145,1253525),(146,12953510045),(148,15975173135897138012185),(149,1802397),(150,8301741978034784763944),(153,15101288601),(154,12416639129),(155,16711622809),(157,110513267933337),(158,12953559197),(159,1139532215719944381),(160,16711622696),(161,1581209),(162,12416393256),(163,12953526312),(164,11074052136),(165,12416639016),(166,11611185192),(168,12617965721),(169,9445602264933595480104),(170,1148528418851627184),(172,101166680703016),(173,6863017554519419576360),(174,1315075283132653589),(176,100615582687272),(177,14352044306644888641580),(178,3579091728798478155793),(180,16711950376),(181,12953296936),(182,15101075496),(214,41875712476801352097097444054101368980),(220,309515538777373061912037949457),(232,136902083084342),(239,1062963875161702575),(292,1116978479695929377),(296,1026915284114505769),(306,100617059360808),(307,96218475716648),(309,100616522227752),(311,33551602492314600683782188),(314,29319845686869884097708052),(315,819750800901324841),(325,6789194543930004275240),(327,9150449853405433364521),(328,828753601908244520),(329,828759099600601128),(339,77078319199902630703136940),(354,21103705478202829551900480125868154935),(357,38386973855493774786355225),(362,8539907198078586317027548869140505),(364,138554371768461),(378,7674683292164526555269),(395,11879702568),(397,990898032773144724),(399,7674624743720103247912),(400,11879686184),(405,12953460776),(406,11879456808),(412,123159664394264),(445,38386973855493774584840214),(447,7416419876730840490024),(460,8052730660229118212312928069328921),(467,9150598491436335333521),(494,1139521219596877969),(505,123708817088660),(559,63140905975320217622819762066220875804),(571,160950945486661509220533534742),(575,1026932878649892996),(582,16980386007),(583,124830113842981351662739478),(595,7564011834922329342097),(599,828746452464836669),(600,824250550828695592),(606,9335079445721493610551),(608,15053020595190753755202),(612,12819292332),(622,16711688232),(626,314466089639638480372145266710),(627,1139547610225057992),(629,1026920777511411766),(632,1135037413527888044),(635,138555177050236),(646,14832746653),(669,1116972981668618280),(713,15100780691),(759,138555176222774),(796,38387195238940657437827097),(797,2576175538225075449395465035399212),(809,123709488177345),(899,1787965337157812228),(901,932349587209011350),(902,1823994134176776196),(907,3449175),(914,3318031),(915,3350799),(916,3481873),(917,3547409),(925,314470019017608721424500105241),(928,3449113),(931,3547417),(933,3318043),(936,140754602811564),(942,986391683225854100),(949,1783483730447679532),(952,1842030525603495980),(954,32038674262801896899411984),(957,11252991316006586122306),(964,2398355975300804952081),(972,3252549),(981,3547457),(984,693269394247027544480156811270),(985,136896043286552),(992,14610298737421724516418),(997,262470492148165809933201719312),(1009,10268893316),(1017,3514721),(1020,1008892088639037473),(1021,1144039658134233161),(1022,3416421),(1023,3449189),(1030,1035951066376306761),(1039,38388006882169101574660118),(1041,1148541615004549255),(1053,15089999660526313381934),(1065,11806479192865823236121),(1095,905329640255578152),(1115,15053034108739421585474),(1137,1117003217700716560),(1143,1720444883154198590),(1150,29319919527907518755242016),(1152,16644497510),(1159,53173338968778835835357546122576109593),(1166,123708548292741),(1169,16644882473),(1170,172881056634404904272801227475779668123673),(1177,38388006882169101775986713),(1200,38388006895683750760792096),(1202,41408107677786795868889108),(1204,38387453493357689371549721),(1209,14698127508),(1259,1720444885033271358),(1264,3383607),(1267,3416445),(1268,37782916796576829731733536),(1269,37783433354953239219109920),(1270,37783433323428041827393568),(1275,13023973324872827199510),(1276,12655038443398636167190),(1281,3383679),(1284,14362132566),(1297,3121473),(1312,15101173961),(1314,14093884498192558989367),(1332,262470492037476332793191841836),(1355,274854728797776962301364633666),(1368,112713432014996),(1376,38388006873149807692054560),(1394,12282208403),(1399,1711437685778513980),(1409,29319919527919614054105110),(1410,9445868003702574022860),(1411,37783433354935644885319712),(1421,1445724207111176252),(1425,17114554525),(1431,864776896871931929),(1435,11806479192865823260701),(1441,1212509),(1445,15237402456538739040278),(1446,19647258394216945212899336),(1447,10330505466592283009046),(1448,38388006873149807557795872),(1452,990895282853224595),(1453,62870636653085369849487502),(1459,86321730322579),(1478,12987070831176427241489),(1485,314470321470415540720478142508),(1492,16980123805),(1499,84122774085765),(1501,13154549853),(1503,16711950520),(1516,136904499298358),(1524,16980385940),(1528,1720444885033402430),(1529,9297978754048064987190),(1530,9298194926832661831741),(1563,450657327019078901515644575798),(1564,3468379716619109343251),(1567,1540282755445891091),(1568,932341890627543180),(1576,38387896201692564689485856),(1580,314473646274561299195126587417),(1581,314473645684265489936201023517),(1583,136352864444457),(1589,1153027620231151761),(1592,136354073288905),(1593,125357748551812),(1596,38388006895682650913603616),(1609,309514328670826706480123846678),(1610,37783433323410446352719904),(1612,1035933474190000169),(1613,1035953271506206761),(1615,38386973832963681350451225),(1617,38387896273767753061204000),(1622,17114833101),(1623,936844940499099788),(1635,7674638256168252850309),(1637,11806479192864682352657),(1645,255044968012293734397450125334),(1659,17114800312),(1660,140204377407529),(1661,4611978784842451255318),(1665,309514329740872988338164072470),(1666,11074216069),(1673,3579078225696647258134),(1674,4612122917624860639254),(1683,7563957791726800871560),(1690,1135033558256656425),(1703,14020097521897586565149),(1707,38388006895679900658098201),(1722,57126431012789236640964640),(1733,2576128490155799620174094440783916),(1740,15237433991081979469849),(1743,14905541226988472623148),(1749,140754468700221),(1752,4612235510914549817373),(1757,633893310308972276957801005110),(1760,2576128491667288936085707345477676),(1762,1585320401457225760),(1763,16710942774),(1764,14093884498193632993367),(1772,314474552489409746191140593681),(1780,1035911483957256216),(1782,10330505479785952755729),(1787,136902620020800),(1802,2251609936497299083896645445173292),(1814,855785096552431751),(1815,14905446628856175190060),(1817,127007486189734),(1855,136351724003460),(1858,136349710737540),(1862,136354543165644),(1873,16980582584),(1876,172884213794315999365151217887529065201710),(1906,16644497534),(1925,127001042673703),(1926,1144040757645844521),(1931,10330568516987066195975),(1941,936859236700463239),(1949,14130777953351474946080),(1952,16644890750),(1958,1013423728363749521),(1969,564563529583925776382690467982),(1974,1540300897656692758),(1981,16980385945),(1989,15237474527328594223126),(1996,84628386433217748785111057),(2019,11806488200064071442464),(2022,11843381705806361255968),(2038,7637857366808617689224),(2055,136354743509065),(2069,136352864460901),(2074,76169411036720840517574803),(2078,11806208974137992618001),(2094,14093884496544365289527),(2104,10268778629),(2112,11806479192864413949969),(2115,8052809885368284702762095335383058),(2116,1720444885033271343),(2117,136354543149262),(2118,38388006873149807222194205),(2128,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2725780 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xb42dc80131299 0x221c36986b70dfe 0x1dea009c0a700fe 0xc446e28f6d09fe) (w 0xb8c4fb89f90bd2 0x7cc27280d30572 0x253464f89690812 0xd7c07b85b91376)) (q (w 0x4e01680130272 0xc5c639814506fd 0x24091816104ca 0xdb407484b080ff) (w 0x11406a80fd075a 0x54405e805700fe 0x221c0a2812302c2 0xdb202bc013126a))) (q (q (w 0x1fe0a582650856 0x29e0a5826b1c59 0x1b3c041867b0525 0x34e060810300f6) (w 0xc5c1498109011d 0x39fc02e40d381a6 0x24d40a5805d81ca 0x31e206cc013138e)) (q (w 0x22402783b31686 0x36c4454814b005a 0x1ab44a6893503e6 0x16e4009805701b2) (w 0x2c408d4013805a 0x18e44db40578026 0x15c75180b1929e 0x4c0a08697005a)))) (q (q (q (w 0x50475185ee80af 0x77a02bc01300ae 0xc5c28684f10a5e 0x35409580bd18e6) (w 0x36600480e50112 0x37e2c4810b10cd 0x41a07ecd4f10cd 0x20f44f380fd007a)) (q (w 0x39401685b9148a 0x50435b80d901be 0x37463c403d8012 0x5241d98c730216) (w 0x21cc09180ed009e 0x240a0802d007a 0x362a01ec0570026 0x1cec1bd83d10cae))) (q (q (w 0x34544f6858918f2 0x1ab42dc8b2f112e 0x252409c835f01ee 0x3760048d57128a) (w 0x37406cc14101b1 0xb401e8d57128e 0x15c35b80130d2e 0x1a6c06c8c36807b)) (q (w 0x7442dc86ad0d6e 0xf402b8013005a 0x1e415082508027 0x14bc795813f04ee) (w 0x34400a8e330922 0x94201ec0090aaa 0xf44da40578c9e 0x241af89ab0c4e))))) (q (q (q (q (w 0x2405a89ab18be 0x2f46828250807b 0xf449a81350232 0x4c08d8887016a) (w 0x421c3e0403d8012 0x2be0f98dc5015e 0xc2c1e2892511f9 0x1daa06ec1f30b72)) (q (w 0x316a06fc40b080a 0x23bc05740fd8d6a 0x3f3450187410fe6 0x3f1c3d087a50f52) (w 0x16e461c80fd0ed6 0x37406f80dd03e6 0x26ec4b585b90732 0x2bc05488a8815f))) (q (q (w 0xf44a6802d138e 0x2d9c038403d8026 0x218440f820d025e 0x221c05a8dd90812) (w 0x1ab42dc8db11152 0x31e401d8bba80e3 0x46405e84af04a2 0x1c449a8115026a)) (q (w 0x240168887016a 0xee01e8013129a 0x1a434787b10c0d 0x13ec11687070ac2) (w 0x1dac78b8c3f0bd2 0x1c5c3f98a6900f2 0xee435c87470ffa 0x20fc420857f0766)))) (q (q (q (w 0x25846288843107a 0x32542dc89ed13ae 0x1faa034c6ad03e6 0x2e6c31d85e5007e) (w 0x3724480803f8b72 0x7cc64a89ed12d6 0x26ac6d88d57126a 0x1c600486ad0b72)) (q (w 0x218404a807d1369 0xd429080190c4e 0x30fc2f285e90e1a 0x1d1c38b87f31e2e) (w 0x1c4421883f1082 0x367c3b8874b15ca 0x26ec4b58069080a 0x355c49a81f3192a))) (q (q (w 0x26ac6d888a90112 0x2425486ad0b72 0x1a679d90888033 0x26ac034801918bd) (w 0x2401685b903e6 0xf4009803b129a 0x24065887e8033 0x26c07886cc8077)) (q (w 0xec0658de8807b 0x64009811b0d2e 0x15f43758daa8077 0x4e416580b109ca) (w 0x15c03c40718d2e 0x54297813f0d96 0x15e00480d10aaa 0x3a8c02b803d0171)))))) (q (q (q (q (q (w 0x1a6c03889370dd6 0x4e407180e0807b 0x7cc01685b906be 0x1a5c34d809080af) (w 0xec01e805700e3 0x6434b8013005a 0xec079894e8077 0x4dc027403b8032)) (q (w 0xb3c0688250807b 0x2409180ed007a 0x2434b8031007b 0xb2018c0190026) (w 0x4c018807100b2 0x3142018c03b0032 0x15e35689610132 0x1d2c01a803f1945))) (q (q (w 0x15c2028d9f0ee2 0x27b464a800b09f2 0x6740448ab112e6 0x30dc4968931125e) (w 0x1a46ab86ad01ee 0x1a6c00485b903e6 0x24201fc02d0d2e 0xc401f869b1aae)) (q (w 0x6434b8013005a 0x1a5c0098c9b0076 0x271a009c0090032 0xf74430401981de) (w 0x1cf47cc89c70146 0x16e409c8923091e 0x322018c143110e 0x271c05186f3023e)))) (q (q (q (w 0xc401dc93500e6 0xc601680130032 0x1cf463584011b31 0x79c0b28b4f10c2) (w 0x1bcc5d488a91306 0x4e42dc89c70146 0x6401d8143110e 0x6601680130062)) (q (w 0x3852018c143110d 0x328c58183a307a2 0x344c68189ed12c2 0x1ab42dc81e70b12) (w 0xec04f88a88077 0xc409c89bb1356 0x64016835f01ee 0xfe0048013028e))) (q (q (w 0x79c2c48d7500f5 0x5ac49a88a9111e 0x29a02bc1470062 0x3944b080950802) (w 0x24d445481e70b12 0xc402b80cd02d6 0x4c2dc8147007e 0xfe0048019005a)) (q (w 0x27aa02bc0310025 0x27b468a8c79058a 0xd7c07b86ad0b72 0x3e64035873c80b3) (w 0x7c0d68861136a 0x7f409c8b590636 0x942034c089027a 0x310408e8b5b014a))))) (q (q (q (q (w 0x2184197801f018a 0x143427c805903e2 0x1adc63880690afa 0x7f43ae85b9103e) (w 0xec4548089027a 0x3dc09c89bb1356 0x1c2a00fc00906be 0x3d8c026855b035e)) (q (w 0x31040148537011a 0xcbc03384a7018a 0x260c066816510c2 0x4f4044875d003e) (w 0x100401d88a903fa 0x4e440f89bb1356 0x16e41af80f700ae 0xfc00c802d0026))) (q (q (w 0xf44137401f8012 0x31e465189610746 0x49445481e70b12 0x7c01889bb126a) (w 0x10cc2dc80190d5a 0x1eca00cc02d0026 0x1dc21980010c4a 0xc42f40018012)) (q (w 0x34d431481650dde 0x14c34b85b909ba 0xb4000813900ee 0x3a001c0130032) (w 0x244d388a3090a 0x26c401d88a4801f 0x16e404f800f0c4a 0x4e403b80530d2e)))) (q (q (q (w 0xc1af80f70002 0x601680130032 0x2434d84eb1b8d 0x4c00c800100ee) (w 0xe00489aa8003 0x502007c1410d55 0x266c4cc80850c4e 0x2400089a10d2e)) (q (w 0x2d2c03183688027 0xce409c89e11406 0x1024016855d0002 0xecc07d804e8033) (w 0xce409c843902ce 0x250c204802d0aba 0x3643fc401f8002 0x1adc0028141003e))) (q (q (w 0x6439e87a1005a 0x44a186971336 0x266431380130d5a 0x2400086971336) (w 0x1434d892a800b 0x3aa2002c0011342 0x44d040138b16 0x1a5c40680768033)) (q (w 0x44cc80050032 0x26c5f440018012 0xa002c59f0d9a 0x44d686f1021a) (w 0x1a644d540198012 0x1f8a00fc0091316 0x8140be81830116 0xa60918001028a))))))) (q (q (q (q (q (q (w 0x1fa016c089008d 0x39406a8ae50166 0x1bdc080887e8063 0x228a01dc0090002) (w 0x3ac0f087a1166e 0x9741b4802713c2 0x437b85dd001e 0x4e42048697134e)) (q (w 0x7c4d580090076 0x26ac5ec80090032 0x18a426e400f8012 0x1dc0048697134e) (w 0x244d5800f128a 0x5ec8388c72801f 0x53c00480b5001a 0x33c0008699040a))) (q (q (w 0x5b4000400d8142 0x7e05c8be88033 0x42ee848d2141 0x9c06b8992804f) (w 0x9e00085dd2142 0x11400581930379 0x1a0c3328663016e 0x4b469382d90156)) (q (w 0x2410a832d0a92 0xfe02f80008077 0x31442c58583152d 0xf242048b5118b2) (w 0x57c00085dd0492 0x22a44b589bb0d5a 0x317c0b64045926a 0x1a9c02240478ca6)))) (q (q (q (w 0x401f8047129a 0x1a640078027001a 0x28243138168801b 0x3c000800d1326) (w 0x9e0148886801b 0xa625e80251305 0x116004814b126a 0x2d44583801318a1)) (q (w 0x22a412483c919f6 0x10244b589bb001a 0xea009c00f0d5a 0xecc4308b590a76) (w 0x20ac39e845f1bda 0x271c4b589bb0bba 0x2242d081ff033a 0xee000802d1306))) (q (q (w 0x2d2c1b48f0b17e1 0x22a2023c9e11406 0x11c3d0803b10a6 0x26d449985bf0b7a) (w 0xf2432c8c588077 0x260c01688a90026 0x57c00780010c4a 0xec356800d0272)) (q (w 0x271c01dc4090272 0x4006855d008a 0x52c49a8147129a 0x99c0694045804e) (w 0x7e3788103003e 0x260c25e805d1269 0x1774850859f003e 0x7e004855d0002))))) (q (q (q (q (w 0x11400f86b70075 0x22a201dc00d004e 0xecc1e4804f0112 0x2f481a80e8808f) (w 0x39403d80b9012a 0x3ec4b2828a809b 0x132405f814d0642 0x13413580a70802)) (q (w 0x39402380311cfe 0x1adc01d8935022a 0x9c022801f0866 0x644a6401f801a) (w 0x2edc6394019803e 0x8140c1813b02fa 0x7e09a80090246 0x3fb2013cf7b0001))) (q (q (w 0x20418288610126 0x22a42be83c9211a 0xb42aa8e8d0016 0x1ab40a1894d0242) (w 0x410281330246 0x279c5a18aee8063 0xf2409189d7107a 0x331a01dc143129a)) (q (w 0xc3c6398861018a 0x15f4845908d060a 0x4401d85b10bea 0x814018803f1152) (w 0x46c00081230266 0x25342048019004e 0x24d400488870286 0x4400f80008023)))) (q (q (q (w 0x240144011910e 0x4c1838476803f 0x1562009c4090492 0x32bc17a80ad08fe) (w 0x152406a82ab0186 0x1684044878910c2 0x4c00481ff005a 0x1024147801f138e)) (q (w 0x642ae80010866 0x4449a813902be 0xac62f4013801a 0x82c00786fd0032) (w 0x4e0008013129a 0x1b5427f850501b5 0x160c2c584c11b82 0x280c4f387290d7e))) (q (q (w 0x42043d087a30f4e 0xf24356806f061e 0x29041d3401f8ee2 0x39fc3d5890e804f) (w 0x2bbc0628f4d106e 0x824013857d2116 0x102c202801f10c2 0xb543e040278802)) (q (w 0x16f431f87a5116e 0x2c1c56084390b7e 0x3c356800d18a2 0x325401380298792) (w 0x22a44e386ad0792 0x3c2a1802d004a 0x25ac4dd8019001a 0x744a681150022)))))) (q (q (q (q (q (w 0x3c62f80130002 0x40b480118032 0x3c01e8de88027 0x6600980110d2e) (w 0x3c00c862b022d 0x4a200cc0130002 0x189c42188a517ea 0x40f200ec40920ba)) (q (w 0x15f44278aef1446 0x2fcc0258dbb0412 0x2c143568655003a 0x17c520800509ee) (w 0x1a5c0078bbf0a86 0x4400c80130dee 0x139a002c0090002 0x274043401d8012))) (q (q (w 0x400e869712fa 0x1b442f40258812 0x102401286290f12 0x437b86970272) (w 0x102c202801e804b 0x82444a884f0052 0x14464a804b013a 0x13dc35680251262)) (q (w 0x340078005003a 0x4c00080110dee 0x3262002c01901ee 0x1a5c00784a900ee) (w 0x3600880050026 0x18a44a380530175 0x346fb86970002 0x1a6c00280130022)))) (q (q (q (w 0x34474240018022 0x2d40a2809702fe 0x2c2ea80f4800b 0x1b7c0638751002a) (w 0x271c00089c9195a 0x272434f89928017 0x1224032400d8002 0x14443400f8b6e)) (q (w 0x152002c0032056 0x22404a83f31046 0x336a008c91d0b26 0x181a009c5b70a42) (w 0x1ff40ae806109be 0x1fdc3f682750e56 0x1d6431f8b8d0a4e 0x58c53480350e4a))) (q (q (w 0xf1c21a883b1c5e 0x181a00ac40703e6 0x842ef80610582 0x2d347c587fd0e52) (w 0x1e643d087a30f4e 0x1c9c3208ccb061a 0x161401a8a690f82 0x4c02184070bfe)) (q (w 0x332a00cc13903e6 0x6e453486411636 0x101c00980150032 0x7cc09c85ff0086) (w 0xc7c00d80f88027 0x218447181fb002e 0x345467d8b230026 0x3dc00889a103e6))))) (q (q (q (q (w 0x26ec00586b70006 0x24d400281391392 0x4600084a9001a 0xcc3e5864113d1) (w 0x1dd200ac5890792 0x1ffc21f8607056e 0x135441b88310f56 0x5431f89e90d86)) (q (w 0x324c20385890792 0x3c68a8cfb0026 0x2682007c1390bfe 0x22a4124800f00b6) (w 0x1adc00180f70022 0x57c4e489bb0016 0x12a40068935000a 0x3b94001902b0002))) (q (q (w 0x3d044da40038002 0x3b2001c0010006 0x222c0018001005e 0xc0a08cf70002) (w 0xdc13380c0800b 0x1a5c04780070522 0x26e2003c1410046 0x400186970ff6)) (q (w 0x272c00389870012 0x3a003c0010006 0x3644d288ad0ff2 0x270c0af80f7177e) (w 0x1449c86971372 0x26bc01780070d6e 0xc0a08699132e 0x26e431280090002)))) (q (q (q (w 0x44d780030d2e 0xc0a08cf70012 0x2722001c0030d36 0x56402040058002) (w 0x55403d81530106 0x260c0a386e90656 0x1e0028003129a 0x403a005c0e701fd)) (q (w 0x56c03d400d8012 0xa9c1528075029a 0xcac005800d136a 0x14001894d028e) (w 0x2542002c0070012 0xc002814119ee 0x12405c40038002 0x1a540a0802f0072))) (q (w 0xe00080050006 0x26bc4e486971e19 0x600480010006 0xc000869519f1) (w 0x12 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h60 h64 h79 h106 h108 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2725780 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u79 Z808 79),Z1553,Z2511⟩,⟨⟨Z176,Z3933,Z176,Z176⟩,Z990,Z1765,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z465,Z4032,Z465,Z465⟩,(R u85 Z1171 85),(R u37 Z1970 37),Z3317⟩,⟨⟨(R Z616 u108 108),Z4109,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1430,Z2333,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z836 1) 21),(R u79 Z1587 79),(R Z2620 u59 59)⟩,⟨⟨Z247,Z3952,Z247,Z247⟩,(R u85 Z1060 85),Z1812,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u106 Z500 106),Z4050,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u120 Z1221 120),Z2020,Z3353⟩,⟨⟨Z692,(R Z4138 u60 60),Z692,Z692⟩,Z1446,(R u106 Z2368 106),Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,Z922,Z1633,Z2771⟩,⟨⟨Z332,Z3991,Z332,Z332⟩,(R u21 Z1082 21),(R u37 (R Z1888 u5 5) 37),(R Z3183 u58 58)⟩,⟨⟨(R Z534 u15 15),Z4069,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1309 u28 28),(R u120 Z2053 120),Z3434⟩,⟨⟨Z723,Z4159,Z723,Z723⟩,Z1512,(R Z2404 u15 15),Z3665⟩⟩,⟨⟨⟨Z146,(R Z3915 u60 60),Z146,Z146⟩,Z956,(R u37 (R u1 Z1677 1) 37),(R u120 Z2837 120)⟩,⟨⟨Z400,Z4014,Z400,Z400⟩,(R u21 Z1131 21),(R u37 Z1913 37),Z3294⟩,⟨⟨Z566,Z4088,Z566,Z566⟩,Z1358,(R (R Z2191 u44 44) u59 59),Z3501⟩,⟨Z777,Z1537,Z2439,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u79 Z812 79),Z1560,Z2586⟩,⟨⟨Z180,Z3938,Z180,Z180⟩,Z1032,Z1782,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z476,Z4036,Z476,Z476⟩,Z1190,(R u101 Z1986 101),Z3322⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4124,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1434,Z2345,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z862 65) 85),(R u79 Z1595 79),(R u52 Z2657 52)⟩,⟨⟨Z286,(R Z3958 u60 60),Z286,Z286⟩,(R u85 Z1065 85),Z1818,(R u123 Z3085 123)⟩,⟨⟨(R u106 Z504 106),Z4055,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1225,Z2029,Z3395⟩,⟨⟨Z701,Z4143,Z701,Z701⟩,Z1470,(R u106 Z2372 106),Z3618⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,Z926,Z1644,(R u120 Z2791 120)⟩,⟨⟨(R u79 Z344 79),Z3997,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1104 85),(R u101 Z1894 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z542,Z4073,Z542,Z542⟩,(R Z1313 u58 58),(R u120 Z2057 120),Z3443⟩,⟨⟨(R u79 Z756 79),(R Z4166 u60 60),(R u79 Z756 79),(R u79 Z756 79)⟩,Z1516,Z2413,Z3672⟩⟩,⟨⟨⟨Z155,Z3920,Z155,Z155⟩,Z969,Z1712,(R u120 Z2841 120)⟩,⟨⟨Z404,Z4018,Z404,Z404⟩,(R u21 Z1142 21),(R u101 Z1934 101),(R u120 Z3299 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4092,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1366 u28 28) u59 59),(R Z2196 u59 59),Z3519⟩,⟨Z791,Z1541,(R (R Z2460 u44 44) u64 64),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,Z816,(R Z1574 u15 15),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z184,Z3943,Z184,Z184⟩,(R Z1039 u116 116),Z1797,(R u57 Z2928 57)⟩,⟨⟨Z488,Z4041,Z488,Z488⟩,(R Z1205 u56 56),(R u101 Z1996 101),Z3328⟩,⟨⟨(R u79 Z648 79),Z4128,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1438,(R u106 Z2356 106),Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,Z1601,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z290,Z3982,Z290,Z290⟩,(R u85 Z1073 85),(R (R Z1865 u108 108) u116 116),(R u57 Z3112 57)⟩,⟨⟨Z515,Z4059,Z515,Z515⟩,Z1229,Z2044,Z3415⟩,⟨⟨Z707,Z4148,Z707,Z707⟩,(R (R Z1496 u89 89) u125 125),Z2382,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3903,(R u65 Z118 65),(R u65 Z118 65)⟩,Z932,Z1654,Z2797⟩,⟨⟨Z371,Z4001,Z371,Z371⟩,(R u85 Z1108 85),(R u101 (R Z1904 u69 69) 101),(R Z3210 u122 122)⟩,⟨⟨Z546,Z4078,Z546,Z546⟩,Z1328,(R u106 Z2161 106),Z3454⟩,⟨(R u79 Z764 79),Z1520,(R u79 Z2418 79),Z3716⟩⟩,⟨⟨⟨Z159,Z3924,Z159,Z159⟩,Z980,Z1750,Z2852⟩,⟨⟨Z429,Z4022,Z429,Z429⟩,(R u85 Z1156 85),(R u101 Z1939 101),(R u120 Z3304 120)⟩,⟨⟨Z593,Z4100,Z593,Z593⟩,Z1422,(R u37 Z2296 37),Z3525⟩,⟨Z795,Z1545,Z2481,Z3761⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,Z820,(R u79 Z1582 79),(R u52 Z2600 52)⟩,⟨⟨Z188,Z3947,Z188,Z188⟩,(R u21 Z1046 21),Z1808,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u106 Z495 106),Z4045,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1216,(R u101 Z2000 101),Z3339⟩,⟨⟨(R u79 Z660 79),Z4133,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1442,(R u106 Z2362 106),Z3606⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z297 u69 69),Z3986,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1078 21),(R (R Z1870 u108 108) u116 116),Z3178⟩,⟨⟨Z522,Z4064,Z522,Z522⟩,(R u57 Z1248 57),Z2048,Z3424⟩,⟨⟨Z718,Z4153,Z718,Z718⟩,Z1504,Z2388,Z3656⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,Z941,Z1658,Z2824⟩,⟨⟨Z377,Z4008,Z377,Z377⟩,(R u85 Z1112 85),(R u37 Z1908 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z555 79),Z4084,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1338 u89 89) u122 122),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3488⟩,⟨(R u79 Z773 79),Z1530,(R u79 Z2428 79),Z3722⟩⟩,⟨⟨⟨Z172,Z3928,Z172,Z172⟩,Z985,(R u106 Z1755 106),(R u120 Z2899 120)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4027,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1167 85),Z1958,(R u120 Z3308 120)⟩,⟨⟨Z612,Z4105,Z612,Z612⟩,Z1426,(R u101 Z2317 101),Z3547⟩,⟨(R u79 Z804 79),Z1549,Z2485,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u79 Z809 79),Z1554,Z2541⟩,⟨⟨Z177,Z3934,Z177,Z177⟩,(R u52 Z1008 52),Z1770,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z470,Z4033,Z470,Z470⟩,Z1180,(R u37 Z1972 37),Z3318⟩,⟨⟨(R Z617 u108 108),(R Z4111 u60 60),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1431,Z2339,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 (R u1 Z842 1) 21),Z1588,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z262,Z3953,Z262,Z262⟩,(R u85 Z1061 85),Z1813,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u106 Z501 106),Z4051,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1222,Z2022,Z3384⟩,⟨⟨Z694,Z4139,Z694,Z694⟩,(R u21 Z1449 21),Z2369,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,Z923,Z1637,Z2773⟩,⟨⟨(R u79 Z334 79),Z3992,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1083 21),(R u101 Z1889 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z538 u15 15),Z4070,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2054 120),Z3436⟩,⟨⟨(R u79 Z753 79),Z4160,(R u79 Z753 79),(R u79 Z753 79)⟩,Z1513,Z2409,Z3666⟩⟩,⟨⟨⟨Z149,Z3916,Z149,Z149⟩,Z959,(R u37 (R u1 Z1678 1) 37),(R u120 Z2838 120)⟩,⟨⟨Z401,Z4015,Z401,Z401⟩,(R u21 Z1133 21),Z1931,(R u120 Z3295 120)⟩,⟨⟨(R Z586 u28 28),Z4089,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3505⟩,⟨Z788,Z1538,(R (R Z2456 u44 44) u64 64),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u79 Z813 79),Z1562,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z181,Z3939,Z181,Z181⟩,Z1036,Z1785,(R u57 Z2924 57)⟩,⟨⟨(R Z481 u42 42),Z4037,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1193,(R u101 Z1987 101),Z3323⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4125,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1435,Z2349,Z3574⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z868 65) 85),(R u79 Z1596 79),(R u52 Z2663 52)⟩,⟨⟨Z287,Z3959,Z287,Z287⟩,(R u85 Z1066 85),(R u52 Z1837 52),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u106 Z505 106),Z4056,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u120 Z1226 120),(R Z2034 u56 56),Z3399⟩,⟨⟨Z704,(R Z4145 u60 60),Z704,Z704⟩,(R u85 Z1475 85),(R u106 Z2373 106),Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,Z927,Z1645,(R u120 Z2792 120)⟩,⟨⟨(R u79 Z346 79),Z3998,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1105 85),(R u101 Z1895 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u79 Z543 79),Z4074,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2076 57),Z3447⟩,⟨⟨(R u79 Z760 79),Z4167,(R u79 Z760 79),(R u79 Z760 79)⟩,Z1517,(R u79 Z2415 79),Z3689⟩⟩,⟨⟨⟨Z156,Z3921,Z156,Z156⟩,Z970,Z1724,(R u120 Z2842 120)⟩,⟨⟨Z405,Z4019,Z405,Z405⟩,(R u21 Z1143 21),(R u101 Z1936 101),(R u120 Z3301 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4097 u60 60),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1367 u59 59),(R (R Z2218 u105 105) u108 108),Z3521⟩,⟨Z792,Z1542,(R (R Z2461 u44 44) u64 64),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,Z817,(R Z1577 u15 15),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z185,Z3944,Z185,Z185⟩,(R Z1040 u116 116),Z1798,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u106 Z489 106),Z4042,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1213,(R u101 Z1997 101),Z3331⟩,⟨⟨Z654,(R Z4130 u60 60),Z654,Z654⟩,Z1439,Z2358,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,Z898,Z1606,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z291,Z3983,Z291,Z291⟩,(R u85 (R Z1075 u69 69) 85),(R Z1866 u108 108),(R u57 Z3117 57)⟩,⟨⟨Z516,Z4060,Z516,Z516⟩,(R u57 Z1239 57),(R u120 Z2045 120),Z3417⟩,⟨⟨Z709,Z4149,Z709,Z709⟩,Z1500,Z2383,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3904,(R u65 Z126 65),(R u65 Z126 65)⟩,Z933,Z1655,Z2804⟩,⟨⟨Z372,Z4002,Z372,Z372⟩,(R u85 Z1109 85),Z1905,Z3211⟩,⟨⟨Z547,Z4079,Z547,Z547⟩,Z1331,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3456⟩,⟨(R u79 Z768 79),Z1524,(R u79 Z2421 79),Z3718⟩⟩,⟨⟨⟨Z160,Z3925,Z160,Z160⟩,Z981,(R u106 Z1752 106),Z2858⟩,⟨⟨(R u65 Z434 65),Z4024,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1157 85),(R u101 Z1940 101),(R u120 Z3305 120)⟩,⟨⟨Z596,Z4101,Z596,Z596⟩,Z1423,Z2299,Z3540⟩,⟨Z796,Z1546,(R Z2482 u108 108),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,Z821,Z1583,(R u52 Z2604 52)⟩,⟨⟨Z189,Z3948,Z189,Z189⟩,(R u21 Z1052 21),Z1809,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z496,(R Z4047 u60 60),Z496,Z496⟩,(R u120 Z1217 120),Z2009,Z3341⟩,⟨⟨(R Z669 u69 69),Z4134,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1443,Z2365,Z3608⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,Z906,(R Z1630 u64 64),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3987,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1079 21),(R u37 Z1873 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z528,Z4065,Z528,Z528⟩,(R u57 Z1251 57),(R u120 Z2049 120),Z3427⟩,⟨⟨Z719,(R Z4156 u60 60),Z719,Z719⟩,Z1506,Z2390,Z3660⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,Z944,Z1659,Z2826⟩,⟨⟨Z378,(R Z4011 u60 60),Z378,Z378⟩,Z1128,(R u37 Z1909 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4085,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1339 u89 89) u122 122),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3491⟩,⟨(R u79 Z774 79),Z1532,Z2429,Z3724⟩⟩,⟨⟨⟨Z173,Z3930,Z173,Z173⟩,Z986,(R u106 Z1756 106),(R u120 Z2900 120)⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,(R u85 Z1168 85),(R u37 Z1959 37),Z3309⟩,⟨⟨(R Z613 u108 108),Z4106,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1427,(R (R Z2325 u105 105) u125 125),Z3551⟩,⟨(R u79 Z805 79),Z1550,(R Z2486 u108 108),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u79 Z810 79),Z1557,(R u52 Z2554 52)⟩,⟨⟨Z178,Z3935,Z178,Z178⟩,Z1027,Z1773,(R u120 Z2909 120)⟩,⟨⟨Z471,Z4034,Z471,Z471⟩,Z1182,(R u37 Z1974 37),Z3319⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,Z1432,Z2343,Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R u1 Z847 1) 21),(R u79 Z1589 79),(R u52 Z2650 52)⟩,⟨⟨Z284,Z3954,Z284,Z284⟩,(R u85 Z1062 85),Z1814,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z502,Z4052,Z502,Z502⟩,(R u120 Z1223 120),Z2024,Z3388⟩,⟨⟨Z695,Z4140,Z695,Z695⟩,(R u21 Z1461 21),Z2370,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R u1 Z92 1),(R u1 Z92 1)⟩,Z924,Z1639,(R Z2776 u56 56)⟩,⟨⟨(R u79 Z335 79),Z3993,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1085 21),(R u101 Z1890 101),Z3200⟩,⟨⟨(R u79 Z539 79),Z4071,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1311 u28 28) u58 58),Z2055,Z3437⟩,⟨⟨(R u79 Z754 79),Z4161,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1514,Z2411,Z3668⟩⟩,⟨⟨⟨Z150,Z3917,Z150,Z150⟩,Z967,(R u101 (R u65 Z1692 65) 101),(R u120 Z2839 120)⟩,⟨⟨Z402,Z4016,Z402,Z402⟩,(R u21 Z1140 21),(R u101 Z1932 101),Z3296⟩,⟨⟨(R Z587 u44 44),Z4090,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3506⟩,⟨Z789,Z1539,(R (R Z2458 u44 44) u64 64),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,Z1566,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z182,Z3941,Z182,Z182⟩,(R Z1037 u116 116),Z1788,(R u57 Z2925 57)⟩,⟨⟨(R Z484 u42 42),Z4038,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1196,(R u101 Z1988 101),Z3325⟩,⟨⟨(R u79 Z645 79),Z4126,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1436,(R Z2351 u42 42),Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,(R u79 Z1598 79),(R (R (R u52 Z2669 52) u56 56) u60 60)⟩,⟨⟨Z288,Z3960,Z288,Z288⟩,(R u85 Z1068 85),(R Z1840 u44 44),(R u57 Z3106 57)⟩,⟨⟨Z506,Z4057,Z506,Z506⟩,(R u120 Z1227 120),Z2042,Z3408⟩,⟨⟨Z705,Z4146,Z705,Z705⟩,(R u85 Z1481 85),(R u106 Z2374 106),Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3901,(R u65 Z116 65),(R u65 Z116 65)⟩,Z929,Z1647,(R u120 Z2793 120)⟩,⟨⟨(R Z349 u69 69),Z3999,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1896 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u79 Z544 79),(R Z4076 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1325,(R u57 Z2080 57),Z3449⟩,⟨(R u79 Z761 79),Z1518,Z2416,Z3690⟩⟩,⟨⟨⟨Z157,Z3922,Z157,Z157⟩,Z972,(R Z1734 u42 42),Z2849⟩,⟨⟨(R u1 Z408 1),Z4020,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1144 21),(R u101 Z1937 101),Z3302⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4098 u60 60),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1388 u89 89),Z2276,Z3522⟩,⟨Z793,Z1543,Z2470,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z818,(R Z1579 u15 15),Z2594⟩,⟨⟨Z186,Z3945,Z186,Z186⟩,(R Z1041 u116 116),Z1800,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z491,Z4043,Z491,Z491⟩,Z1214,(R u101 Z1998 101),Z3333⟩,⟨⟨(R u79 Z656 79),Z4131,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1440,Z2359,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,Z901,Z1608,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z293,Z3984,Z293,Z293⟩,Z1076,(R (R Z1868 u108 108) u116 116),(R u57 Z3118 57)⟩,⟨⟨Z520,(R Z4062 u60 60),Z520,Z520⟩,(R u57 Z1242 57),Z2046,Z3418⟩,⟨⟨Z713,(R Z4151 u60 60),Z713,Z713⟩,Z1501,Z2385,Z3652⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,Z934,Z1656,Z2806⟩,⟨⟨Z374,Z4003,Z374,Z374⟩,(R u85 Z1110 85),(R u37 Z1906 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z550 79),Z4080,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1336 u89 89) u122 122),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3458⟩,⟨(R u79 Z771 79),Z1527,(R u79 Z2424 79),Z3719⟩⟩,⟨⟨⟨Z161,Z3926,Z161,Z161⟩,Z982,(R u106 Z1753 106),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z437 65),Z4025,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1159 85),(R u101 Z1941 101),Z3306⟩,⟨⟨Z603,Z4102,Z603,Z603⟩,Z1424,(R u101 Z2304 101),Z3545⟩,⟨Z797,Z1547,(R Z2483 u108 108),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,Z822,Z1584,Z2607⟩,⟨⟨Z190,Z3949,Z190,Z190⟩,(R u21 Z1057 21),Z1810,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u106 Z498 106),Z4048,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u120 Z1218 120),Z2011,Z3351⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,Z1444,(R u106 Z2366 106),Z3610⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,Z920,(R (R Z1631 u28 28) u64 64),Z2753⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3988,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1080 21),(R u37 Z1875 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z532,Z4066,Z532,Z532⟩,Z1256,Z2050,Z3432⟩,⟨⟨Z720,(R Z4157 u60 60),Z720,Z720⟩,Z1507,Z2394,Z3661⟩⟩,⟨⟨⟨Z139,Z3910,Z139,Z139⟩,Z945,(R u37 (R u1 Z1666 1) 37),(R Z2829 u56 56)⟩,⟨⟨Z379,(R Z4012 u60 60),Z379,Z379⟩,Z1129,(R u37 Z1910 37),(R Z3261 u125 125)⟩,⟨⟨(R u79 Z557 79),Z4086,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1340 u122 122),Z2170,Z3495⟩,⟨(R u79 Z775 79),Z1533,Z2435,Z3733⟩⟩,⟨⟨⟨Z174,Z3931,Z174,Z174⟩,Z988,(R u106 Z1758 106),(R u120 Z2905 120)⟩,⟨⟨Z460,Z4029,Z460,Z460⟩,(R u85 Z1169 85),(R u37 Z1960 37),(R u120 Z3310 120)⟩,⟨⟨(R Z614 u108 108),Z4107,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1428,Z2329,Z3560⟩,⟨(R u79 Z806 79),Z1551,(R Z2487 u108 108),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u79 Z811 79),Z1558,(R Z2566 u58 58)⟩,⟨⟨Z179,(R Z3937 u60 60),Z179,Z179⟩,Z1029,Z1774,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z473,Z4035,Z473,Z473⟩,Z1187,(R u101 Z1985 101),Z3321⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4113,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1433,Z2344,Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z849 1) 21),(R u79 Z1591 79),(R u52 Z2651 52)⟩,⟨⟨Z285,Z3956,Z285,Z285⟩,(R u85 Z1064 85),Z1817,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u106 Z503 106),Z4053,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u120 Z1224 120),Z2026,Z3390⟩,⟨⟨Z697,Z4141,Z697,Z697⟩,(R u21 Z1467 21),Z2371,Z3617⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3896,(R u1 Z102 1),(R u1 Z102 1)⟩,Z925,Z1643,(R u120 Z2790 120)⟩,⟨⟨(R u79 Z343 79),Z3994,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1103 85),(R u101 Z1891 101),Z3204⟩,⟨⟨Z541,Z4072,Z541,Z541⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2056 120),Z3439⟩,⟨⟨(R u79 Z755 79),(R Z4165 u60 60),(R u79 Z755 79),(R u79 Z755 79)⟩,Z1515,(R u79 Z2412 79),Z3670⟩⟩,⟨⟨⟨Z152,Z3918,Z152,Z152⟩,Z968,(R u101 (R u65 Z1698 65) 101),(R u120 Z2840 120)⟩,⟨⟨Z403,Z4017,Z403,Z403⟩,(R u21 Z1141 21),(R u101 Z1933 101),(R u120 Z3298 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4091,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3517⟩,⟨Z790,Z1540,(R Z2459 u64 64),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,Z815,Z1571,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z183,Z3942,Z183,Z183⟩,(R Z1038 u116 116),Z1796,(R u57 Z2926 57)⟩,⟨⟨Z486,Z4040,Z486,Z486⟩,Z1199,(R u101 Z1995 101),Z3327⟩,⟨⟨(R u79 Z647 79),Z4127,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1437,(R Z2354 u42 42),Z3577⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,Z894,(R u79 Z1599 79),Z2700⟩,⟨⟨Z289,Z3981,Z289,Z289⟩,(R u85 Z1069 85),Z1851,(R u57 Z3111 57)⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,(R u120 Z1228 120),(R u120 Z2043 120),Z3412⟩,⟨⟨Z706,Z4147,Z706,Z706⟩,(R u85 Z1487 85),Z2379,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,Z930,Z1653,(R u120 Z2794 120)⟩,⟨⟨Z353,Z4000,Z353,Z353⟩,(R u85 Z1107 85),(R u101 Z1898 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u79 Z545 79),Z4077,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1326,(R Z2086 u42 42),Z3452⟩,⟨(R u79 Z762 79),Z1519,(R u79 Z2417 79),Z3706⟩⟩,⟨⟨⟨Z158,Z3923,Z158,Z158⟩,Z979,(R u106 Z1749 106),Z2851⟩,⟨⟨(R u1 Z417 1),Z4021,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1154,(R u101 Z1938 101),Z3303⟩,⟨⟨Z592,Z4099,Z592,Z592⟩,Z1421,(R u37 Z2278 37),Z3524⟩,⟨Z794,Z1544,Z2477,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3824,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z819,Z1580,(R u52 Z2595 52)⟩,⟨⟨Z187,Z3946,Z187,Z187⟩,(R u21 Z1044 21),Z1801,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u106 Z492 106),Z4044,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u120 Z1215 120),(R u101 Z1999 101),Z3337⟩,⟨⟨(R u79 Z657 79),Z4132,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1441,(R u106 Z2361 106),Z3602⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3985,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1077 21),(R (R Z1869 u108 108) u116 116),Z3158⟩,⟨⟨Z521,Z4063,Z521,Z521⟩,(R u57 Z1245 57),(R u120 Z2047 120),Z3420⟩,⟨⟨Z717,Z4152,Z717,Z717⟩,Z1503,Z2387,Z3654⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,Z936,Z1657,Z2823⟩,⟨⟨Z375,Z4004,Z375,Z375⟩,(R u85 Z1111 85),(R u37 Z1907 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4083,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1337 u89 89) u122 122),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3473⟩,⟨(R u79 Z772 79),Z1529,(R u79 Z2426 79),Z3721⟩⟩,⟨⟨⟨Z164,Z3927,Z164,Z164⟩,Z983,Z1754,(R u120 Z2888 120)⟩,⟨⟨(R u65 Z443 65),Z4026,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),Z1957,(R u120 Z3307 120)⟩,⟨⟨Z605,Z4104,Z605,Z605⟩,Z1425,(R u101 Z2311 101),Z3546⟩,⟨(R Z798 u15 15),Z1548,(R Z2484 u108 108),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,Z823,(R u79 Z1585 79),Z2613⟩,⟨⟨Z191,Z3951,Z191,Z191⟩,(R u21 (R Z1059 u5 5) 21),Z1811,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z499,Z4049,Z499,Z499⟩,Z1220,Z2016,Z3352⟩,⟨⟨Z684,Z4136,Z684,Z684⟩,Z1445,(R u106 Z2367 106),Z3613⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,Z921,(R (R Z1632 u28 28) u64 64),Z2770⟩,⟨⟨(R u79 Z331 79),Z3989,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1081 21),(R u37 Z1879 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z533 u15 15),Z4067,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1288,(R u120 Z2051 120),Z3433⟩,⟨⟨Z721,Z4158,Z721,Z721⟩,Z1511,Z2399,Z3663⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,Z954,(R u37 (R u1 Z1672 1) 37),(R Z2830 u56 56)⟩,⟨⟨Z396,Z4013,Z396,Z396⟩,(R u21 Z1130 21),(R u37 Z1912 37),(R u120 Z3292 120)⟩,⟨⟨Z565,Z4087,Z565,Z565⟩,Z1341,Z2185,Z3500⟩,⟨(R u79 Z776 79),Z1536,Z2437,Z3742⟩⟩,⟨⟨⟨Z175,Z3932,Z175,Z175⟩,Z989,Z1761,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z462,(R Z4031 u60 60),Z462,Z462⟩,(R u85 Z1170 85),(R u37 Z1961 37),Z3313⟩,⟨⟨(R Z615 u108 108),Z4108,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1429,Z2332,Z3563⟩,⟨(R u79 Z807 79),Z1552,(R u57 Z2490 57),Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
