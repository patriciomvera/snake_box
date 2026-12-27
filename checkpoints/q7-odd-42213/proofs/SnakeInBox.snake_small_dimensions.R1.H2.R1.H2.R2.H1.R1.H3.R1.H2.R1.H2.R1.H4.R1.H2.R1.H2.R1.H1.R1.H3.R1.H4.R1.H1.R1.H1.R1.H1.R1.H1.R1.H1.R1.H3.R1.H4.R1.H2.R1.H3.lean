import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2753631 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 96218610196615) (lf 14430134419) (lf 3195179)) (node (lf 110511187370119) (lf 12550840499) (lf 53332555702301) (lf 3318163)) (node (lf 99516071190661) (lf 4362592303) (lf 13208364209366475784230) (lf 125354526933016)) (node (lf 10551960982613844508694) (lf 127008023044231) (lf 208915397443644) (lf 126456722931776))) (node (node (lf 4630618117) (lf 828755251310133384) (lf 1540282755446358086) (lf 3424567)) (node (lf 9961593105863934074886) (lf 9002839869819446395028) (lf 1008927826794610844) (lf 3457383)) (node (lf 5838675991) (lf 1441187619047702576) (lf 1007723) (lf 11275624488)) (node (lf 53330676293661) (lf 1794253) (lf 2040001) (lf 17047249022))) (node (node (lf 2617319431) (lf 7315234853) (lf 123709622509721) (lf 3293509)) (node (lf 10134659219) (lf 136902151184553) (lf 123710025162959) (lf 3375485)) (node (lf 84122774184073) (lf 1613893) (lf 1666398938913718322) (lf 98967321215016)) (node (lf 417827) (lf 120960037978252) (lf 3547567) (lf 126458199326806))) (node (node (lf 22541666164743) (lf 104465350049934) (lf 14967087323) (lf 3244369)) (node (lf 46730922074117) (lf 4362575917) (lf 6913040483) (lf 105562780467216)) (node (lf 119859250954395) (lf 8412634141899923931268) (lf 16712130775) (lf 116560312827956)) (node (lf 88255274414894044026257412) (lf 53331750395977) (lf 3326235) (lf 15772467302)))) (node (node (node (lf 1597573) (lf 1035920284480454790) (lf 1531274456545771540) (lf 3326251)) (node (lf 110511187370117) (lf 29140480991253) (lf 6241755165) (lf 3490145)) (node (lf 117110136348821) (lf 69823350956079) (lf 1892553) (lf 139648178307096)) (node (lf 2214830105) (lf 40136939708425) (lf 2089087) (lf 139650862661696))) (node (node (lf 78582687194285503361908741) (lf 10994736881380318609442) (lf 135804653068439) (lf 3522875)) (node (lf 44533509398543) (lf 170428463464486) (lf 6510338139) (lf 3309933)) (node (lf 712727) (lf 1441187618913386528) (lf 7315497005) (lf 14228414548)) (node (lf 53330676293649) (lf 1794243) (lf 3187075) (lf 125357748158536))) (node (node (lf 2617434119) (lf 11611185293) (lf 136904298930389) (lf 3408201)) (node (lf 7748434236364146507923) (lf 4228358203) (lf 1144037465621479630) (lf 3473789)) (node (lf 7969714099905612644488) (lf 46734143692805) (lf 2007219) (lf 109962437656616)) (node (lf 1466531) (lf 7449747535) (lf 3227913) (lf 125359358771296))) (node (node (lf 22541666164741) (lf 35737416605737) (lf 14967070875) (lf 3424597)) (node (lf 46732801122309) (lf 4094009373) (lf 1603340847750594628) (lf 16644177936)) (node (lf 51129505521685) (lf 47834058006599) (lf 2040025) (lf 126455917625396)) (node (lf 125906229502117) (lf 1728595) (lf 3490079) (lf 2031851)))) (node (node (node (lf 1335443) (lf 26940786663433) (lf 121510330671253) (lf 3375413)) (node (lf 1155085) (lf 1387141674136010772) (lf 121510733455517) (lf 3391845)) (node (lf 1677910035) (lf 8523341883) (lf 1876137) (lf 105563585773596)) (node (lf 4362346521) (lf 1477224663142154248) (lf 1720444884026638398) (lf 15033983072))) (node (node (lf 11074117765) (lf 1532079) (lf 9076770979996205891734) (lf 3408193)) (node (lf 87970662170764) (lf 1396149972701069334) (lf 69825498701903) (lf 3342703)) (node (lf 83573018345606) (lf 565315) (lf 13503516619794991923246) (lf 15301640227)) (node (lf 106113677893777) (lf 5436448837) (lf 3260675) (lf 139651399532616))) (node (node (lf 10134560903) (lf 3288719375) (lf 136903762026649) (lf 3162443)) (node (lf 46730922074131) (lf 1548349) (lf 1585320401457348688) (lf 3383707)) (node (lf 7969822190145161560200) (lf 97926090784102505085681668) (lf 1859795) (lf 126455112319016)) (node (lf 55528357437477) (lf 7449862223) (lf 3293461) (lf 16644833376))) (node (node (lf 40133852274697) (lf 11215841098488869093392) (lf 6510321755) (lf 3359063)) (node (lf 86321931657363) (lf 106115557138605) (lf 1603340847750348836) (lf 92369177608216)) (node (lf 88521223397525) (lf 56630687948871) (lf 1007675) (lf 139650057355316)) (node (lf 3154452519) (lf 6107619411) (lf 3309863) (lf 3154452519)))) (node (node (node (lf 872488965) (lf 1333088032240467976) (lf 9002984002601856041108) (lf 3506485)) (node (lf 112710479093893) (lf 103915996881045) (lf 121510330736797) (lf 3539301)) (node (lf 204823) (lf 8523341871) (lf 1117019166727536808) (lf 123155772080156)) (node (lf 6510092321) (lf 745549) (lf 17114800321) (lf 15436636262))) (node (node (lf 13221798021) (lf 4094042157) (lf 119311441764553) (lf 3522881)) (node (lf 1812111379) (lf 101716973658265) (lf 8523604059) (lf 3252619)) (node (lf 1261025489527685140) (lf 1614019) (lf 1007667) (lf 2031651)) (node (lf 123708011454617) (lf 7315497029) (lf 3416479) (lf 15772319828))) (node (node (lf 13355901063) (lf 7449600047) (lf 6376087635) (lf 3293515)) (node (lf 15944596496389) (lf 35738221977645) (lf 1585320401457250336) (lf 3506559)) (node (lf 10404369013426366930962) (lf 117111478853765) (lf 16712114357) (lf 139649252048936)) (node (lf 55528894341157) (lf 14966972559) (lf 3473689) (lf 15772450916))) (node (node (lf 79791760533807327459983364) (lf 3959857203) (lf 53332555767885) (lf 3490135)) (node (lf 117110136283283) (lf 864795044787617948) (lf 61029808136231) (lf 109961363914776)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 17114816731) (lf 116561118134336)) (node (lf 56627600613383) (lf 14430150867) (lf 3457321) (lf 56627600613383))))) (node (node (node (node (lf 1106053) (lf 127005338443943) (lf 14698569875) (lf 3244331)) (node (lf 84122371432581) (lf 12148170899) (lf 6510321693) (lf 3375457)) (node (lf 117108257235077) (lf 532543) (lf 1108012517094375590) (lf 126454038577176)) (node (lf 10551960982613844508686) (lf 8486430125394151096454) (lf 208915397312572) (lf 12885778496))) (node (node (lf 2483200005) (lf 385069) (lf 1540282755446358038) (lf 3473719)) (node (lf 113811198713999) (lf 9002857884217955877012) (lf 1826911) (lf 3539303)) (node (lf 188435) (lf 1441187619047702560) (lf 1925347) (lf 12080930868)) (node (lf 35736342700049) (lf 1695939) (lf 1843393) (lf 116561655005256))) (node (node (lf 4764803079) (lf 7315365933) (lf 119311441666201) (lf 3211591)) (node (lf 10403094675) (lf 136902151184537) (lf 140202833862871) (lf 3391869)) (node (lf 101715094446217) (lf 46734412161093) (lf 2023669) (lf 105564391079976)) (node (lf 811043) (lf 1695823) (lf 3383707) (lf 15772336214))) (node (node (lf 40133852209159) (lf 35737416622121) (lf 16846135515) (lf 3277139)) (node (lf 46732801155093) (lf 4362575901) (lf 8634112179769926238370) (lf 109960827043856)) (node (lf 119859250946194) (lf 8412670170696942895236) (lf 17114783975) (lf 117659824472116)) (node (lf 99517413531813) (lf 53331750395921) (lf 3391773) (lf 16644882534)))) (node (node (node (lf 1204359) (lf 1384489) (lf 1531270608053633044) (lf 3178801)) (node (lf 92919001391241) (lf 1387141674136125476) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 117110136283269) (lf 8523358271) (lf 1892521) (lf 10940022812)) (node (lf 2214830097) (lf 44535120453641) (lf 1720444884832075870) (lf 14228676692))) (node (node (lf 10000343173) (lf 1433773) (lf 9076798002144061571270) (lf 3178813)) (node (lf 79724190736521) (lf 170428463464470) (lf 53332690001999) (lf 3211631)) (node (lf 5838659591) (lf 12953575585) (lf 13429720636300764741676) (lf 14362632278)) (node (lf 88521223381137) (lf 1925339) (lf 3195139) (lf 126457259802696))) (node (node (lf 4764917767) (lf 12684992653) (lf 123709622493337) (lf 3424585)) (node (lf 1220629) (lf 4094124083) (lf 1843297) (lf 3506557)) (node (lf 7969822190145161576596) (lf 55530236715013) (lf 2056439) (lf 116559507521576)) (node (lf 1859747) (lf 5436465167) (lf 3293455) (lf 126458870415456))) (node (node (lf 40133852209157) (lf 26941055115281) (lf 9224371956933029675162) (lf 3473749)) (node (lf 83417800140907063963435012) (lf 95507501207548606221221916) (lf 1603340847750594596) (lf 139647641436176)) (node (lf 51131384569877) (lf 56630151028807) (lf 2039993) (lf 12080472116)) (node (lf 125906229436549) (lf 5839167571) (lf 3522847) (lf 17046683755)))) (node (node (node (lf 1597587) (lf 26940786647049) (lf 9003002018649834406084) (lf 3391797)) (node (lf 86321394720901) (lf 103915996995749) (lf 123709890928845) (lf 3424613)) (node (lf 1677910035) (lf 516143) (lf 2040009) (lf 13087506460)) (node (lf 6509830169) (lf 1477224663142137864) (lf 14093884496544365527102) (lf 15301640259))) (node (node (lf 13221601413) (lf 1532067) (lf 9076798002144061472918) (lf 3440961)) (node (lf 87970662170760) (lf 106115288703145) (lf 6510338127) (lf 3482023)) (node (lf 117657878806662) (lf 581699) (lf 13503584176538449985582) (lf 15302156388)) (node (lf 123705863938193) (lf 6241787981) (lf 3293443) (lf 117661971955796))) (node (node (lf 13355786375) (lf 7449485359) (lf 136903761928345) (lf 3195211)) (node (lf 29139004465171) (lf 35738222026781) (lf 12986944728738600452128) (lf 3408255)) (node (lf 1269787) (lf 97926681079912863791333380) (lf 1728691) (lf 11275165736)) (node (lf 29139809902597) (lf 7449731087) (lf 3375385) (lf 139653010145376))) (node (node (lf 40134926016521) (lf 11215908654132681342992) (lf 53332555816989) (lf 3408215)) (node (lf 99516071190675) (lf 106115557138589) (lf 15369543845) (lf 98966247473176)) (node (lf 121508719763613) (lf 56630687883271) (lf 8523833435) (lf 12885450816)) (node (lf 56628003282983) (lf 5839151123) (lf 3375401) (lf 56628003282983)))) (node (node (node (lf 1409359877) (lf 1333091880732508168) (lf 9003002017000365523092) (lf 3522869)) (node (lf 918828892453707908) (lf 6936804533563976614036) (lf 1008927827197329612) (lf 3359079)) (node (lf 5838675991) (lf 139650863194298) (lf 893035) (lf 126454307012636)) (node (lf 35736342732825) (lf 12175328519692063703106) (lf 2089185) (lf 2031683))) (node (node (lf 7231862348606289805445) (lf 3288702989) (lf 136903762043093) (lf 3547567)) (node (lf 5570207763) (lf 136901614280873) (lf 8523604055) (lf 3449251)) (node (lf 1261021641035644936) (lf 1630403) (lf 811091) (lf 2031779)) (node (lf 864779649611399312) (lf 7315628109) (lf 3449251) (lf 16644735060))) (node (node (lf 7305658333200028598407) (lf 7449468943) (lf 8255168603) (lf 3342667)) (node (lf 29139004497941) (lf 35738221977629) (lf 1585320401323032608) (lf 3539327)) (node (lf 102814874558611) (lf 125908377247941) (lf 16443547861) (lf 105565196386356)) (node (lf 55528894275589) (lf 122059683840142) (lf 3490073) (lf 16644866148))) (node (node (lf 79791760605864921497911300) (lf 3557187603) (lf 6510321749) (lf 3539287)) (node (lf 86321931657349) (lf 4362592315) (lf 1612349146651181126) (lf 116558433779736)) (node (lf 8117414155484147122316) (lf 118210990497927) (lf 8255283293) (lf 117660629778496)) (node (lf 6912598055) (lf 14698586323) (lf 3506473) (lf 6912598055))))) (node (node (node (node (lf 1204357) (lf 783718705347707014) (lf 1744981) (lf 3260715)) (node (lf 110510650499205) (lf 12550824083) (lf 6241820749) (lf 3408225)) (node (lf 117110136316053) (lf 8523358271) (lf 1892581) (lf 10201423896)) (node (lf 10551960982613844475918) (lf 1646665) (lf 1711434935858593852) (lf 15772155968))) (node (node (lf 4630683653) (lf 483373) (lf 1540278906820018198) (lf 3506487)) (node (lf 113261375783055) (lf 9002857885867424645268) (lf 53332690034775) (lf 3178861)) (node (lf 5838659603) (lf 11806208975238779502624) (lf 7315693645) (lf 12886237248)) (node (lf 53328528744465) (lf 1794255) (lf 139654621561024) (lf 117661166649416))) (node (node (lf 1543626759) (lf 7315234829) (lf 136903762043033) (lf 3293511)) (node (lf 10403111059) (lf 136901614182553) (lf 140202699612375) (lf 3416479)) (node (lf 119309428007049) (lf 55530505183301) (lf 2056437) (lf 11274838056)) (node (lf 1351843) (lf 5436465223) (lf 3178761) (lf 16644751446))) (node (node (lf 40134925950983) (lf 26941189333009) (lf 14832853147) (lf 3375445)) (node (lf 29139004465157) (lf 4094074925) (lf 1876069) (lf 123154966773776)) (node (lf 1286173) (lf 8412670172895966150788) (lf 17114783959) (lf 123157382692916)) (node (lf 99517145063557) (lf 53331750363153) (lf 3522845) (lf 139653412798566)))) (node (node (node (lf 1335431) (lf 26940786663461) (lf 12544200348022960848916) (lf 3211569)) (node (lf 110511187435657) (lf 1387141674136125460) (lf 123709890978005) (lf 3539297)) (node (lf 6641530511650192507012) (lf 516155) (lf 2040037) (lf 92369446043676)) (node (lf 4362346525) (lf 1477224663142154308) (lf 1720444884832075838) (lf 14362894422))) (node (node (lf 11074084997) (lf 1417379) (lf 8191327264458147414166) (lf 3350935)) (node (lf 720655664502898824) (lf 170427658059798) (lf 69825498701911) (lf 3285391)) (node (lf 118207768879251) (lf 12953559201) (lf 69826438291535) (lf 15033172003)) (node (lf 106113677893785) (lf 1053962173398220994) (lf 3227907) (lf 15772221512))) (node (node (lf 4765048839) (lf 3288719399) (lf 136903762026697) (lf 3457353)) (node (lf 15944596496403) (lf 94905178124558541550665754) (lf 53332690051153) (lf 3539325)) (node (lf 7969822186296669536392) (lf 55531042086981) (lf 2023635) (lf 117659019165736)) (node (lf 1351717) (lf 6375989319) (lf 3178773) (lf 15033262176))) (node (node (lf 40134925950981) (lf 35737416605713) (lf 1810525) (lf 3490133)) (node (lf 83418980732527781374738436) (lf 106115557187765) (lf 1603336999258325028) (lf 85772107743256)) (node (lf 85837127663781805736280076) (lf 56630687899719) (lf 1040507) (lf 15772057652)) (node (lf 8412490009117514285188) (lf 6107603027) (lf 3178789) (lf 17047576702)))) (node (node (node (lf 873787397950718084) (lf 10920688686960707141640) (lf 8117540287063797563540) (lf 3424565)) (node (lf 95118293082253) (lf 103916265447589) (lf 123709890928797) (lf 3457381)) (node (lf 47830433718291) (lf 8523341871) (lf 2039977) (lf 109961632350236)) (node (lf 4362346513) (lf 13490495625) (lf 2089209) (lf 15302418532))) (node (node (lf 11074183301) (lf 1053944579064430754) (lf 9076798001593970114710) (lf 3473729)) (node (lf 87970662154376) (lf 106115288703129) (lf 8523620447) (lf 3391859)) (node (lf 1253401) (lf 680003) (lf 1007715) (lf 15436374118)) (node (lf 106113677861009) (lf 7315529805) (lf 3326211) (lf 123159530176596))) (node (node (lf 10134610055) (lf 4228243495) (lf 9150593986187843240136) (lf 3244363)) (node (lf 46731190509587) (lf 4362575931) (lf 1585320401457348640) (lf 3441023)) (node (lf 3959660571) (lf 117111747322053) (lf 9224480056518695862450) (lf 15771959336)) (node (lf 55528894308389) (lf 14966972615) (lf 3408153) (lf 126459138850916))) (node (node (lf 40134926082057) (lf 1466419) (lf 6241869909) (lf 3424599)) (node (lf 117108257235091) (lf 103915996946589) (lf 1892455) (lf 105563317338136)) (node (lf 6936696433977169445004) (lf 98531217821735768159698950) (lf 8523833403) (lf 13087801408)) (node (lf 2751782919) (lf 6107586579) (lf 3408169) (lf 2751782919)))) (node (node (node (lf 2483101701) (lf 1333091880732491784) (lf 9003002018649834291348) (lf 3359031)) (node (lf 3154255887) (lf 9002857885867424759972) (lf 1008927827197329564) (lf 3408231)) (node (lf 1677910023) (lf 139650863194286) (lf 909419) (lf 16644276252)) (node (lf 53328528777241) (lf 1695949) (lf 2089153) (lf 2031811))) (node (node (lf 1105927) (lf 7315267629) (lf 119311441764505) (lf 3178821)) (node (lf 1812127763) (lf 136901614280857) (lf 8523604047) (lf 3187075)) (node (lf 1261025489527685128) (lf 1728707) (lf 811059) (lf 17046683683)) (node (lf 303139) (lf 14832738501) (lf 3457285) (lf 139652204838996))) (node (node (lf 1122313) (lf 11745419407) (lf 6376087579) (lf 3178833)) (node (lf 46731190542357) (lf 4362575925) (lf 1013431976714764448) (lf 83572547584016)) (node (lf 120407060603027) (lf 125908377182341) (lf 16443547829) (lf 13087703092)) (node (lf 88253503491431971867082756) (lf 53331750412361) (lf 3522841) (lf 139653278580836))) (node (node (lf 84122371432583) (lf 483379) (lf 53332555767837) (lf 3391835)) (node (lf 99516339658901) (lf 4362592315) (lf 1612349146651181094) (lf 117657945423896)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 7315628093) (lf 123158187999296)) (node (lf 6912532487) (lf 14295916691) (lf 3522857) (lf 6912532487))))) (node (node (node (node (lf 1335429) (lf 1035923583082487970) (lf 1531274456545771588) (lf 3309867)) (node (lf 92919001325701) (lf 1482805) (lf 6241820701) (lf 3440993)) (node (lf 117108525670533) (lf 4362592303) (lf 2040039) (lf 16644243480)) (node (lf 1318945) (lf 44535120453701) (lf 208914457788476) (lf 16644571200))) (node (node (lf 4630814725) (lf 876591) (lf 1540282755446259734) (lf 3522871)) (node (lf 113261375774854) (lf 4228177943) (lf 69825498701915) (lf 3244397)) (node (lf 188423) (lf 1441187619047604256) (lf 7315693613) (lf 1597603)) (node (lf 53330676293657) (lf 1925327) (lf 3162371) (lf 123158724870216))) (node (node (lf 2617368583) (lf 12684992677) (lf 123709622493385) (lf 3342663)) (node (lf 12013723795) (lf 1116998273120665752) (lf 140202699579599) (lf 3441021)) (node (lf 6789122479188201341064) (lf 55531042054213) (lf 2007251) (lf 13087604776)) (node (lf 1368227) (lf 6376005711) (lf 3211529) (lf 139652339056726))) (node (node (lf 22541129293829) (lf 35737416622097) (lf 14967070931) (lf 3391829)) (node (lf 46731190509573) (lf 4094074909) (lf 59930162274341) (lf 126453501706256)) (node (lf 51129237069845) (lf 1630279) (lf 16577781975) (lf 125356405981236)) (node (lf 125906229469349) (lf 12396576851988690042896) (lf 3359007) (lf 2031723)))) (node (node (node (lf 1597575) (lf 22542605918217) (lf 1531274456545656852) (lf 3309873)) (node (lf 110512261243017) (lf 1387137825643986964) (lf 123709890977949) (lf 3375461)) (node (lf 1237015) (lf 8523341883) (lf 1876169) (lf 98966515908636)) (node (lf 6509830173) (lf 1477220814650114056) (lf 1720444884831944766) (lf 15033172035))) (node (node (lf 13221568645) (lf 1532077) (lf 9076798002144061571222) (lf 3375425)) (node (lf 79724123619464) (lf 170428463366166) (lf 6510338135) (lf 3309935)) (node (lf 118207768879239) (lf 869299194305118368) (lf 69826438291503) (lf 15033720928)) (node (lf 123705863938201) (lf 1679437) (lf 3252619) (lf 16644636744))) (node (node (lf 9597689991) (lf 4228259887) (lf 119311307448473) (lf 3539273)) (node (lf 29138736029715) (lf 12685107355) (lf 53332690051105) (lf 3359103)) (node (lf 7969822190145161576584) (lf 55531042021381) (lf 2023603) (lf 123156577386536)) (node (lf 29140078370853) (lf 7449731143) (lf 3277077) (lf 15772418144))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 53332555817045) (lf 3539285)) (node (lf 83418980840616371454885892) (lf 103916399665309) (lf 13134568224772871192612) (lf 10939990040)) (node (lf 85837127663781805736230924) (lf 56629748359175) (lf 1007707) (lf 16644472884)) (node (lf 1368103) (lf 5704933395) (lf 3227941) (lf 17047683198)))) (node (node (node (lf 1089541) (lf 1333091880732508196) (lf 9003002018649834406036) (lf 3473717)) (node (lf 112710479126669) (lf 101716973625493) (lf 123709890863261) (lf 3506533)) (node (lf 1677910023) (lf 1040447) (lf 1646761) (lf 116558702215196)) (node (lf 6509830161) (lf 972888033719779464) (lf 17114800353) (lf 15435874371))) (node (node (lf 13221666949) (lf 3288703013) (lf 123709622509781) (lf 3506497)) (node (lf 1543675923) (lf 136902151184565) (lf 6376087639) (lf 3539315)) (node (lf 13745439023113) (lf 811075) (lf 1007699) (lf 1925283)) (node (lf 123705863905425) (lf 5436448781) (lf 3350935) (lf 126458065109076))) (node (node (lf 13355835527) (lf 7449468967) (lf 6376104027) (lf 3260747)) (node (lf 46732801122323) (lf 4094124085) (lf 12986944728738600452128) (lf 3473791)) (node (lf 6107144219) (lf 125908377215173) (lf 16712114389) (lf 16644374568)) (node (lf 55528088969221) (lf 13893165199) (lf 3424537) (lf 15301697636))) (node (node (lf 79790579942186610048679940) (lf 434227) (lf 6241869853) (lf 3473751)) (node (lf 117108525670547) (lf 864795044787683500) (lf 61029808365607) (lf 13087473688)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 8255135803) (lf 109964048269376)) (node (lf 6912548903) (lf 102157552558725185994768402) (lf 3424553) (lf 6912548903)))) (node (node (node (lf 4630585349) (lf 11342749833) (lf 1761367) (lf 3408183)) (node (lf 5301739535) (lf 9002857885867424759956) (lf 1008927827197264028) (lf 3424615)) (node (lf 47830433718279) (lf 1581121) (lf 876643) (lf 139648446742556)) (node (lf 53328528777233) (lf 1679555) (lf 2040033) (lf 17046683715))) (node (node (lf 1006706695) (lf 4094009381) (lf 123709622509769) (lf 3227973)) (node (lf 5570224147) (lf 106115288604825) (lf 123710025195735) (lf 3219847)) (node (lf 1261025489527668744) (lf 1859779) (lf 679987) (lf 17046986878)) (node (lf 319523) (lf 13758931085) (lf 3514795) (lf 123159664394326))) (node (node (lf 13745036271623) (lf 12819226767) (lf 104576584825608357357961242) (lf 3211601)) (node (lf 29138736029701) (lf 35738221912093) (lf 1859683) (lf 98965710602256)) (node (lf 102265051635858) (lf 7822338331541218279556) (lf 16443416757) (lf 109963242962996)) (node (lf 88255274378863047984037892) (lf 53331750412305) (lf 3277083) (lf 15435915366))) (node (node (lf 92919001325703) (lf 417811) (lf 6510321741) (lf 3178845)) (node (lf 117108525703317) (lf 69823350956091) (lf 1612345298024710182) (lf 123155503644696)) (node (lf 6375858203) (lf 118211393151111) (lf 208915397443676) (lf 125357211287616)) (node (lf 88859811084653856798556166) (lf 14698602707) (lf 3162411) (lf 88859811084653856798556166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6343f8c3030645 0xdc425584208fe7 0x1fde35d86868feb 0xa6e14d85490549) (w 0xc5c152c56d0b1d 0x1fe61f584228a93 0x1fee2bf8537080d 0x1a423fec5370b1d)) (q (w 0x19c421347ff8d8a 0x4f4400c5d30b86 0x10aa402c4af1007 0x19c2403c565098e) (w 0x1b4430e48098da2 0xaac406c5d31017 0x203e07182770272 0x1b0a408c4b50a91))) (q (q (w 0x205634288138d8a 0x11fc40bc4d50afe 0x1a400048198a4a 0x7c4154481b80c2) (w 0x180c0ef8229062a 0x16b42d485af0bda 0x4e20efc0010b4e 0x30c0af481d8242)) (q (w 0xb3c0b1481f82e2 0x174a410c17702fa 0x14e415548239012 0x1b5431288258b1e) (w 0x19d433c85bb0b7e 0x1ba41378756904f 0x108a414c07d00fe 0x151c20a482b8a7e)))) (q (q (q (w 0x9dc1554415883a 0xfac204441d8252 0x20be2b2842e905b 0x108a418c6d10d9d) (w 0xfac09484bb104e 0x10b42a684329067 0x10ce2608377085b 0x42c2a6c3590831)) (q (w 0x20de06d828c906b 0x20e63c382c50e85 0x1e8a41dc4e109f5 0x1eea3d1c45108a6) (w 0x1e8e3d187af089e 0x1c1c37c844d0df5 0x1b142f1483d8f46 0x20fe08284168bc7))) (q (q (w 0x210633886d10cc9 0x20e2421c6c50c61 0x1afc32942c38586 0xb0c15f8756908b) (w 0x1b4434142bf9072 0x136441cc6cf0587 0x2126420840a908f 0x212e15c82bd0ead)) (q (w 0x16a426c6bb0c29 0x1acc33b405b86f6 0x202c308484f8d42 0x214e29d84ec90a3) (w 0x1a1442ac6c50ccd 0xb0e161867090af 0x1a2c34446718842 0x184a42cc6370d13))))) (q (q (q (q (w 0x1a1426b485b9086 0xde61bc843090bb 0x1bc437a82c10e0d 0x1aec33442c1857e) (w 0x218629b858a90bf 0x1dba431c3550825 0xb164258741058a 0x10b241fc55f107d)) (q (w 0xc142c7484b86f6 0x219e368862e90cb 0x1c5a434c80b0c5d 0xa7a435c70f020a) (w 0xd5420a486d8a9e 0x21c630e82a890df 0x1d063a581050e81 0x21ce3b881050f79))) (q (q (w 0xe6c30386810cb1 0xdec00a48758452 0x8a42db860890ef 0x21e61fc84168c13) (w 0x13b243dc7fd0841 0x20e42a4487d8a7a 0x3fc3b0487f89ae 0x184a435c86b01fa)) (q (w 0x1e7400a48818d8a 0x1a2c30c479d8e76 0x102c147866d1107 0x110c22987c4910b) (w 0x1ebc22287a488a7 0x1acc335445388a6 0x102e276840b0d2a 0x1b3a3d2c85709b5)))) (q (q (q (w 0x221e193886790ce 0x19b23d2c7a5081d 0xcec43b48898d16 0x222e368869a90ef) (w 0x8a22b9c5730b1d 0x57423546078c0e 0x1ff4211488d8806 0x6b407e81508ffb)) (q (w 0x2246241816e911f 0xab2449c8690645 0x1b1a30ec5c30c3a 0x1aec363484d909a) (w 0x21364268582912b 0x155244bc5950f8d 0x1264437489988c6 0x227604681489137))) (q (q (w 0x160c154880b0d81 0x1d8244fc56d060a 0xaa2450c6fb057a 0x18bc19148a3860a) (w 0xc1444982a8914b 0x210e42186c2914f 0x3ec0a848a98646 0x17dc35d86329157)) (q (w 0x22be0cc84d4915b 0x14c41cd88450d55 0x1b5433c887a908b 0x188431285bb0b7e) (w 0x21ee18284ad0552 0x108436a86bb0ce9 0x21ec29c853f10ca 0xc2c1934675895a)))))) (q (q (q (q (q (w 0x192e35d864a90f7 0x13641c888b18d0e 0x188635d86208723 0x163c15488b38daa) (w 0x22de35c85ac916b 0x17da45cc0010c06 0xc2c15248bb8d76 0x445b8654917b)) (q (w 0x1b0c2c148b78736 0x20542c148bf8b72 0x230e13b828a9183 0x13aa462c6c30b01) (w 0x12b421048c78a6a 0x232613b82a88843 0x163a465c1d509d9 0x16dc2da48cd9072))) (q (q (w 0x16de14180c88b6b 0x1a44203853b09d1 0x2042348c5b90cce 0x1b04367c5c30d9e) (w 0x8160e38204919f 0x12d436c868909a1 0x1a2c33c48d19022 0x85a469c6250cf3)) (q (w 0xc1446448d583aa 0x23662b6858291af 0x15b425a83171169 0x205640a84da91b7) (w 0x216626a88590645 0x101a338c67109a9 0x22a42c148dd8a7e 0x237e42d83229153)))) (q (q (q (w 0x230426a48e1851a 0x238e16184d49183 0x1602472c8d3084d 0x234c15648e79086) (w 0x64c08d880491d3 0x23162dc88c4900b 0x4fc2eec5c10bb9 0x23b613b88da91d7)) (q (w 0x1b1a477c347080d 0x14dc20448f190be 0x1b1c33688f38b06 0x185430c85bb0b7e) (w 0x16bc2d680008b7f 0x170e2e188708c2b 0x14fc2dd86690811 0x16fc2c1828d0d8e))) (q (q (w 0x19a625a84d48b77 0x16ea336c075071d 0x15fa438c0e305ba 0xf9436f48f58772) (w 0x17de3fb85f691ef 0x189a2fec5c10bf9 0x170430d46278b82 0xd3c1a487a88b83)) (q (w 0x1fde45c82288c37 0x1e2245cc8b109b5 0x16fc14648f98b42 0xb7407185bf8a72) (w 0x16543c4487190e2 0x23f62ca877091f7 0xaa2301c6030451 0x14d427448ff8a7a))))) (q (q (q (q (w 0x195632a839a9203 0x160a481c2ed0469 0x1b0c20389058a6e 0xe32333c5b90cce) (w 0x1752483c4db1162 0x1922484c6130d8a 0x1ffc2fa490b8ffe 0x243e123829e921b)) (q (w 0x2192326c6b30c99 0x18cc19349118a72 0x16bc2d6881a9227 0x16be08c82ae8b5b) (w 0x4f240dc5390b1d 0x21542ea4915901a 0x246623c8406922f 0x169e2d485a70001))) (q (q (w 0x17e22d4c3170b5d 0x246e2ec85f98d66 0x48440e88230849 0x67426a481d87d6) (w 0x23a647484249047 0x247620489170271 0x175a48fc11d0279 0x248631985d78d76)) (q (w 0xab2491c303055d 0x11b420b492584ee 0x16543ac49278196 0x24ae29f84249253) (w 0x4f2490c9210279 0xc14454492d80ea 0x46409e492f8ada 0x24ce06f813e9263)))) (q (q (q (w 0x232249ac1d50431 0x14e42c148939126 0x184c361828d126f 0x220c14645b98b72) (w 0xb0c26c46138bb6 0x23ac34646c3884e 0x2b2441c4d50196 0x1b442f948eb8106)) (q (w 0x24ee04580b29273 0x232249ec3171065 0x237c145493f8606 0xb9c0c788c091bf) (w 0x23ae04988ea9283 0xca2167c2cf05ed 0x234c21242f784de 0x240a158c2b11287))) (q (q (w 0x21a4157490385e2 0x203409c4945864e 0x25261a08414928f 0x10624a5c59f0fa5) (w 0x66c194494d87f2 0x12ec432494f85c6 0x245648a85ae92a3 0x255618289538232)) (q (w 0x21d24abc4870811 0xe5a0aac15502ae 0x1aec36a4157887e 0x225644a869292b3) (w 0x10aa4adc4c10855 0x10224aec3ff097e 0x21d24afc7f91082 0x1a4a4b0c52d0a5e))))))) (q (q (q (q (q (q (w 0x144c3d646938d76 0x25664ac869e8f5b 0x1a6a350c6b30d41 0x2740aa469b9272) (w 0x13c444a8584813b 0x1a5635986949273 0x258e015802d0535 0xfe44b2c1050831)) (q (w 0x16d400049678abe 0x25a625f842c8b6b 0xe4a4b5c4c30859 0x138427e496d80e6) (w 0x243e48782a092df 0x25c600280030265 0x18e24b9c59b0fdd 0x138427f46398c76))) (q (q (w 0x1aec34f497586da 0x1aee1f5895e8d3f 0x17aa4afc02f0831 0x15b44a845eb8c76) (w 0x25de171871a92a3 0x714018824903d9 0x8260e382088063 0xe0a0e3c1c7040d)) (q (w 0xcfc27142078676 0xd9619c8364867f 0xd821afc33906bd 0xce41b143618672) (w 0xe0e21f843286c7 0x259a0f6c1c503d9 0x146c2954433887a 0x7fe0df81fe89c7)))) (q (q (q (w 0xd4a1fbc33507ed 0xccc1ba43538662 0x7760de81dc86eb 0xd42295c51d0a65) (w 0x147429843518662 0x7860de81e08a63 0x23aa299c2b5111d 0x157c4b2488f8356)) (q (w 0x2596094892291d7 0x25024aac19112a9 0x14744b049418906 0x77e0de81de92c3) (w 0x22d9c5b30001 0x16c400045ab8b56 0xa62de80288003 0x8a22d8c5ff0451))) (q (q (w 0x181411445bd8c02 0xb3631482cc8453 0xe6a2ffc6510735 0x195c1cd46018ca6) (w 0x18a632c839a8c0b 0xfda1cdc65b0735 0x19f422f43f78cc6 0x194635a854088bf)) (q (w 0x179a2a0c6b70a81 0x1b1422f45e78da2 0x1946362865088bf 0x176a014c6b30051) (w 0x1a2c2f445db8d16 0x179631d85e48bd3 0x16c2166c63b0599 0x1af42ff45b18d7a))))) (q (q (q (q (w 0x16ae35f85aa8bff 0x18022dec6bf0b79 0x1ae42e446018d7e 0x17be35c85ee8b93) (w 0x231dc6b90c7d 0x1ab411440018d5a 0x181635686048453 0x17422e5c6810b95)) (q (w 0x1a0432045d18d02 0x190634086448c7f 0x18a22d9c6810b65 0x18b42f046298d02) (w 0xe8e1d180148bc3 0x5219ec33d0029 0xcec00a43398672 0xe7e1cf80148677))) (q (q (w 0x521d4c3a90029 0x1e5400a462d8e8e 0x194e3c580148c8b 0x5232bc7750029) (w 0x1e3400a46598f42 0x198e3cc80148cb7 0x5233ec6f70029 0x1d7400a46818f22)) (q (w 0x5638980148d17 0xeb2009c0130759 0x241d646ad8e4e 0x3e00783ac8013) (w 0xcfa1d6c7370d59 0x1c8431641cb8396 0x18b63998644867f 0x195a322c7290ca5)))) (q (q (q (w 0x1cfc32c46538e4a 0x1966395865a8caf 0x19f232dc7350cc5 0x1cbc34046638dde) (w 0x1a06391868a8cfb 0xa2a00ac70b0029 0x7b2345c1d510fa 0x1ab6150890f005a)) (q (w 0x1a2e44087ff0d15 0x2400780130f39 0x4a415546b38fd2 0x189c15546b58606) (w 0x21d235cc6db0d6f 0x13b428d823d0772 0xd1c3d846bd89d6 0x79415046bf8fba))) (q (q (w 0xb74171870e8d8b 0x1bde1fe83388da3 0x27c0c0809d0309 0x464155409d830a) (w 0x18f631e83508e17 0x1c3e14d803102f9 0x1c4e1f783ed116d 0x103a390c8110fdd)) (q (w 0xe4a393c13f122e 0xb2443a47299172 0xc9c1f681d104aa 0x102410e821b0652) (w 0x175c42a85f90c66 0x95609f85d50bb2 0x14ec14d81cd09d9 0x1ffc20784070196)))))) (q (q (q (q (q (w 0x16fc2dd472b90aa 0x7cc0fc87f68b77 0x16fe089861483f3 0x4fa2b9c4a70ae5) (w 0x7dc4b740d981b2 0x1cce25484d48e5f 0x1cde09e82a70435 0x1d1e0df81bd042d)) (q (w 0x1cde2fe85dd0e6d 0x384068811d0b69 0x4e23aec13f027a 0x16d23bac11301a2) (w 0x1d743c5c06900c2 0x20e426a475d8eea 0x11bc25385730f1b 0x9f408982aa8f23))) (q (q (w 0x7d40f886090b6a 0x87410d81d703a2 0x44c13f82aa8f2b 0x1e643c587948f33) (w 0x1e5623784068f17 0x103a3d0c4a709a9 0x11bc3994027804e 0x21f608881388e67)) (q (w 0xaaa45cc4c50d65 0x215440584090a7e 0x46409c85d50ba6 0x600085ce922f) (w 0x1e6401180ef023a 0x1cdc09f813d043a 0x173e2fe85dd0c4e 0x26a239c4730f41)))) (q (q (q (w 0x33409c47a1877e 0x16b430140cd8226 0xc9c17d83010e6e 0x1d1c31c832905be) (w 0x3362ee80cd0bfa 0x1e2a2d6c1f709fd 0x1eba4b3c6270bfa 0x105a39bc73700ea)) (q (w 0xddc40349798212 0x25f6085841692f7 0xaa24bfc0930169 0xd1c1c949818a72) (w 0x21405a498380ea 0xc442c740858126 0x247e030891e8623 0x16fa4c2c0310169))) (q (q (w 0x84409e45bf823a 0x189c4188824930f 0x136a4c4c68d0d06 0x14842c0498b88f6) (w 0x18ac175498d8a36 0xefc019836085d7 0x4240be841b0c57 0x14842bf498f8abe)) (q (w 0x42421c84169323 0x26562b885829327 0x1aca41ac55f1069 0x105c4bd84910932) (w 0x157c08483f90872 0x93c129858c932f 0xcd419884069333 0x2676065813e9337))))) (q (q (q (q (w 0x267e13985b10c15 0x1972278c02509e1 0x4fa32ec3e70bfe 0xcc433649a1804a) (w 0x1d449849a38666 0x269e29e84fe934b 0x26a6127824d055d 0x26424d5c1d70431)) (q (w 0x6f410c49918a36 0x8e42c349ad837e 0x1a424d8c527135f 0x2652348c525069a) (w 0x24042bf499585aa 0x3ba480c5250762 0x64c26a40018002 0x26d602584fe9367))) (q (q (w 0x26de129824d12dd 0x26e603480e1027d 0x1024207834d0e25 0x1a44d049bb9336) (w 0x26d602489b49343 0x13c24dec4e109d1 0xeec27444f183ae 0x27061fc841a937f)) (q (w 0x12c426c83c90b15 0x149c11c85808793 0xbfe17f83229387 0x264e2af83f91325) (w 0x13624e2c0b70001 0xe419c43cb8796 0x272603a813e938f 0x272e16a82fd0645)))) (q (q (q (w 0x2736153857d0645 0x231e29388c71385 0x8624e1c1f70431 0x2fc20449cf8046) (w 0x5fc0b640bf81a2 0x5fe11e89ae82db 0x26be0eb80690439 0xde61fc843906f1)) (q (w 0xc9a4e8c307064d 0x1244e249d38606 0x1d1c10d813d027e 0x275648d821c8e8f) (w 0x275e1fc81090835 0x1d1a4e3c1c5138d 0x185433049d9935e 0x1bc4dd83e701a2))) (q (q (w 0x15fa330c99b00c2 0x1954203845b09ce 0x2fc02486150e26 0x198409e821d0436) (w 0xf1c4cd89b91322 0x116e258858e817f 0x147e28d851f09d1 0x127a4cdc1190559)) (q (w 0xcea4ddc419077a 0xed43fd49db8026 0x1dd445b47fb8762 0x22de4dc8733123e) (w 0x277631486a909c5 0x1fda358c6b10a61 0x272c4dc891f0eea 0x9a413186390bba)))))))) (q (q (q (q (q (q (q (w 0x1fec1e3887493bf 0x136c26a8733132a 0x277c337868d0d9a 0x277e23d826904c6) (w 0xbfa4f0c6890cd1 0x9a430342ff85aa 0x22c41c949e384c6 0x22ec4ec48b189b2)) (q (w 0x276619486330bae 0x163e31788310b1d 0x1ce44cb89df0f75 0x3ba4efc79b0fce) (w 0x4f409f89a1016e 0x1ebc03a89830e52 0x1774143816513be 0x1744343864b0d1a))) (q (q (w 0x1a14409899513c6 0x3be39c87e709b6 0x21d44ca88431395 0xf844d0c4a90ba3) (w 0x17940b6832293cb 0xedc2c386cd0c72 0x17420b6c2e30a4a 0xca419382e1060e)) (q (w 0x22de45b85d70c66 0x197c36389950b79 0x1bc33083e710be 0x210c17f466180d2) (w 0x22b410d485f932a 0x273410c48ad864e 0x4fc4e281d709e2 0x17f43ff891f027a)))) (q (q (q (w 0x193c32486390bba 0x1ebc1a080750726 0x1c742af899713ae 0x11ec24184cd0f76) (w 0x1e6c39c828708da 0x1a3431c87f2938b 0x9f416649cd85c6 0x160c2de86cd05f6)) (q (w 0xf9c2b7845d0cbe 0x136c1e3816d0ba2 0x277c38e82e3139a 0x1e6c3f387390f5e) (w 0x98c13787ef0f8a 0x273438e416d84d2 0x1852077c4db01de 0xb3615386031356))) (q (q (w 0x247c09e82fb0226 0x18e42ee85fd0646 0x279222ec5830d9a 0x9a40b680ef078e) (w 0x1e6c3f3873904c6 0x1f143c387ef138a 0x1dd42d940ef8fb6 0xb844cb86070f76)) (q (w 0x26bc38e89950602 0x204c1938329123e 0x18e42ee85fd019a 0x1f9c39c868d0d0a) (w 0x7c44cd416d8f36 0x14e42b785270ba2 0x204c48085830b0e 0x18bc318880b0ffe))))) (q (q (q (q (w 0x274a2e8c3c70652 0xf1c45b86910c62 0x275448f48b789b6 0x38414d8615039a) (w 0x198412a80cb01a2 0x22ec05f42558c06 0x18cc42a88130bae 0x95418083270c62)) (q (w 0x265c3dd88b70732 0xb5417182e10e3a 0x136c1e385d105a2 0x1f9c39c87af02da) (w 0x1f143f789c50f36 0x17f40668746817f 0x1a341a583470bba 0x33603a84db0e52))) (q (q (w 0x9560f883011159 0xf842e882e11342 0x2fc03a80cd078e 0x1ce414389c501de) (w 0x1f6c3e2879b0fce 0x4d410582c70f0e 0x175c49840bf8fde 0xb5417d83230c66)) (q (w 0x27641708606819b 0x18a406689e304aa 0xd0403a88b107ba 0x4244cb89c10f5e) (w 0x11c43dd871d0abe 0x11b423d848308fe 0x1e6c3f38739050e 0x277c4d287ae81df)))) (q (q (q (w 0x1a342ee89cd0e3a 0xc9a1ccc0ef09aa 0x18e41cc816d0e6e 0x2fc07784d50d1a) (w 0x1e1c3e287db0fde 0x3344f18966817f 0x18a41cd83930c9e 0x11fc18284b1099a)) (q (w 0x278a066c07508e2 0x18e42e7862905fe 0x219445886db07ba 0xd043d78075019a) (w 0x42420b89c10872 0x1eec38e855f07f2 0x11ec241847f08e2 0x1f9c39c828708da))) (q (q (w 0xa2066c56d0f36 0xedc0eb806909e2 0x247c26d86150762 0x177434986890f32) (w 0x1b1c36486cb0c4e 0x21d4292857f0d9a 0xa613182690c06 0x15fc3c585250735)) (q (w 0x18cc40588131176 0xa4193862f0c62 0xc142b684b1094e 0x1e34432402990be) (w 0x2fc2b680cd0052 0x1f6c3cd87e70e72 0x1c72014c7870f8a 0x11ec24187bb1326)))))) (q (q (q (q (q (w 0xd541cb40bf88da 0x10c426280510d66 0xfe42b2897b0856 0x18e419140cd86f6) (w 0x5b62c7832281df 0xd042ee899d1381 0xbfe26c88b10d1a 0xc8a1ccc3ed080d)) (q (w 0x16421d8c5d70c66 0x219c2c843b79062 0x244415544cd864e 0xe4a278c80b1062) (w 0x1fba2c7c5d90c9a 0x174601485cf8b3a 0x7dc276890d0431 0x12d42e8466189c2))) (q (q (w 0xf940d886e88d93 0xfe417f82f3131e 0x120c3dd871d0abe 0x6c63d7846d08f6) (w 0x149c12c830f0599 0x15fc2c582a50226 0x204c418891f027a 0x1a1434185dd0bfa)) (q (w 0x1b240d884d50d1a 0x1e6c3f387390ada 0x1d43ed80290f8a 0x862014c5d10f5e) (w 0x1abc29841b18d36 0x14e405085930b96 0xaac02381f703e2 0x202c41881850b52)))) (q (q (q (w 0x46409e85d30bce 0xf941ee8047862e 0x1cbc1e784fe859b 0x1a0a17fc1f709c2) (w 0x2fe05f84d50d9e 0x2fa298c0a30165 0xa42e887c50d92 0x4f440685a88053)) (q (w 0x22cc40840bf8232 0xa234dc5a90ba3 0xef41b040298326 0x3e4364c4170832) (w 0x10ac02c8131000a 0x15641fc843b085e 0x16543d846cb8ac2 0xc9c10885a88d9f))) (q (q (w 0xa92108c6390c4e 0x20343cc47378f1a 0xe6c30a875d0e8f 0x84436d475d8caa) (w 0x1d42ca87b11022 0x1d43bb80290606 0x1e2e33386308423 0x247c3ba89b90c29)) (q (w 0xb8429389388f1b 0x15b4460480d83a2 0x11b4441485f896a 0xd82441c4130832) (w 0x105c20c83bd0012 0x240609a86ca916f 0x16543de84b51049 0x4f42e9880b1062))))) (q (q (q (q (w 0x1a8a412c3030232 0x24e615489118c4e 0x22a624182e31151 0x18a2473c8e70645) (w 0x9524b3c4b1094e 0x129c32a425584c6 0x1d1c09e44a78962 0x20923a3c5bf0c2a)) (q (w 0x1de2412c0291202 0xa409a88250d96 0xf2c0c246cb8422 0x174c2eb85e70d0e) (w 0x244a1e5c119027a 0x4f402385d704de 0x12d4023c1190796 0xf2e2ca87b1060a))) (q (q (w 0x181c1cd856f1019 0x34407085b30b6a 0x1ca439383dd07c2 0x1e52406c34708f6) (w 0x16543f5479587da 0x15c422e4825860a 0x95423d880d05aa 0x11762e185f284ab)) (q (w 0x13b2480c30312a5 0x6f40e189ad121a 0x278c0e8821c837b 0xdd432186410b7a) (w 0x19344c1838f07ba 0xa9c09e85d90bf2 0x7dc1a381bd05f6 0x9520e1c1f503e2)))) (q (q (q (w 0xd1c0de880d044a 0xf84070875c837b 0x1e44394872707ba 0x7d40f881bc83a3) (w 0x83427641bd9202 0x192431c87ff064e 0x6f419b89a30c9e 0x6f61a389010386)) (q (w 0x1654418858d0fd5 0x147428f88250d1e 0xf2c1a381bd0a42 0xc142ca87dc837b) (w 0xedc34141c392a6 0xf741c884d9079e 0xd0c3a3875d094e 0x74212ac7910c36))) (q (q (w 0x1cc43eb825508f6 0x1f7418287a90f26 0x6f40e181f50b2a 0x2fc3c441bd8052) (w 0x141c3c040bf8b2a 0x1b2c0de80bf03ee 0x220a05fc2110052 0x105a0dec3f90876)) (q (w 0x1ef20e1c3f90876 0x172c4f141d18b2a 0x61419389cb0142 0x174c2eb85e70c66) (w 0x16543f58119027a 0xc0c45883e507ba 0x156425181bd0682 0x128c02381d10d9e))))))) (q (q (q (q (q (q (w 0xc0c0fa81f1037e 0x22c2023c0291202 0x128c0de8341059a 0x23ec2ac87790eee) (w 0x2fc1088029008e 0x1a1c23d84d4808f 0x128c08c813d0bae 0x11e10880bf008e)) (q (w 0x28610d891b0279 0x2fe0e481c50539 0x11e01485a1008d 0x6f608783670869) (w 0x276a023c193008d 0xaaa0e8c37706f6 0x14e4108c62f1016 0x1fca12ac8a90646))) (q (q (w 0x3e419d42a785c6 0xc0c25a84f0859b 0xede1fc88348723 0x13c21e5c8430651) (w 0x148c0e543cf860a 0xf3c31783268397 0x17dc10d44f1860a 0x14860fb89448a3f)) (q (w 0x1022291c1f71159 0x11a2e5c4d510ae 0xe5a023c0290a26 0xc0c4a245f780a2) (w 0x1906200833c8c37 0x190e26a88390b15 0x5f22c5c56d0b15 0x1654014464f812e)))) (q (q (q (w 0x1b3e0fb89008d97 0xe4427885d3130d 0x69c08c84b50d36 0x1b2c3e380470ef6) (w 0xa601485a1008e 0xf741c683cd09b1 0xd1429284e8808f 0x46418182aa8723)) (q (w 0xf7425984d8879b 0xd4c31f86a889e3 0xc0c12a435389c6 0xc0c0c242558232) (w 0x7ec154469b8232 0x7f415646cb8602 0x180c2d985bf0e4f 0xa9c38e47318c0e))) (q (q (w 0x1d1e355852a854f 0x248a3aec4c50855 0xe8424e47938232 0x8c418e449d8942) (w 0x155c20c42318636 0x22408081508637 0x12860298206863b 0x108a3d4c5370845)) (q (w 0x2502161c4d50586 0x1b4a3ebc4b50ada 0xa94406c56d117e 0x2302412c48305ce) (w 0x20c0a848398a6e 0x10bc1ea82069087 0x215e2b084010862 0x220e02e810f0299))))) (q (q (q (q (w 0x22fe01c84f303d9 0x24360a5805102a1 0x161a489c32d0535 0x243c0f64815902a) (w 0x157c14f490f8542 0x248e1fc84309237 0x13524a0c36d084d 0x213c27f48cd919a)) (q (w 0x260e21b887892a7 0x103a4acc9590b19 0xfc41614987868e 0xca24c7c471094a) (w 0x265e170817f82fe 0xa324cdc1210849 0xdc20b499d84ee 0x268e2ab89a18826))) (q (q (w 0x1b6c2f583170301 0x271a4d2c811096a 0x26ae14d829f0506 0x4e24d6c2770d69) (w 0xc1441349af834e 0xd6420a49c1895a 0x79c14d49c5820e 0x26441049c78572)) (q (w 0xcdc19985ac8133 0x79c159829a866f 0xd5e1ab84189043 0x1a6235bc6b70cf5) (w 0xf5421849cd8b82 0x10ec21743d5885e 0x262426a49d58ac2 0x26260d383030232)))) (q (q (q (w 0x1062385c2770e15 0x105a4ecc417077a 0xdf440349bb9376 0x277e26389d493b7) (w 0xc8a4f2c8110f3d 0x9bc19342118422 0x224e16e889293cf 0x167c3cd49e98606)) (q (w 0x1c2e18b870a93d7 0x1e5a4f6c1910279 0x16421747978a0e 0xcdc3cb40598856) (w 0x1e5e1bf842c866f 0x27be1818199064d 0x15841fc843b00b1 0x27ce2f4862493e3))) (q (q (w 0x4641e683030302 0x19d60fb8674879b 0xaaa1abc55b06ad 0xc8a4fac18113e6) (w 0x27e618189f78322 0x3cc14184010191 0x20c42a449fb825a 0x1e5e097879693fb)) (q (w 0x1740a449ff8982 0x280e1ff80589403 0x1642502c64b0c65 0x16544f24847908e) (w 0x1d1419b86a10dae 0xcde4f5878f0a2a 0x1b5e2ab80ff0385 0x1e6a4f2c0970169)))))) (q (q (q (q (q (w 0x82c28c4337866e 0x27ae0d083228a33 0x1352503c081072d 0x81c2154a09895e) (w 0x127c1d284611417 0x6641914a0d93b2 0x41421e8878941f 0x28461ff842e90f3)) (q (w 0x1942509c081029d 0x157c15042898512 0xdc0a64a15820a 0xe842644a17805e) (w 0x286e16e83229433 0x190250ec82b0559 0x159c216842f0702 0xbec05b87f68c83))) (q (q (w 0x287e15486cb055a 0x229c44f84cf1169 0xe3a267c3050ada 0x83e4ba836d041e) (w 0x16d21bcc56706f1 0x199a510c0d701d2 0x20ac1554a2388f6 0x2896404880b0242)) (q (w 0x1d762b283ff0eb9 0x161a431c49310c5 0x2204172828b0482 0x165439e4a279026) (w 0x7040df88da8e7b 0x167c39641bf8e7a 0x11ec16141bf837e 0x706257819907d6)))) (q (q (q (w 0xdb44ba884f084d 0x120c17188c08e5b 0xec61d881388e7b 0x201603a836d1009) (w 0x1b12475c45111d5 0xeda362c55f0216 0x63419143b78872 0x20d622788349453)) (q (w 0xa82430c8610845 0x1d44804a2b8aa6 0xfe421c8356945b 0xfde30283f6945f) (w 0x20b2302c8b30b19 0xf9426d482d88f6 0x28260c98a089463 0x52c0a3808f08a9))) (q (q (w 0x11560658948811f 0xf241e285370841 0x15b436685828793 0x133e16e84ce8843) (w 0xd820dfc1bf0e71 0x156c3154739877e 0x18ae20b817d082a 0x27520e1c5570385)) (q (w 0x157c43c494987f2 0x27562af89d690f3 0x25f24ebc3f913bd 0x1214348497d8abe) (w 0x1a6e0c8869a8d23 0x22a242bc00b10ad 0x10e406648a98342 0xf360c883cc819b))))) (q (q (q (q (w 0x1fea463c237118d 0x11e41cd47fb890a 0x1384465446f88de 0x2dc4da87f693bf) (w 0xa3c145824f0592 0x170446482ad042e 0x7dc13b86270bfa 0x8e414547f7837e)) (q (w 0x17f42e087f7042e 0x85a11cc1f704ee 0x7dc4db825908ba 0x2dc2d9445d8e5e) (w 0x13b41568025136a 0x22043ff880b051e 0xcdc13b85f50be6 0x6fc0fb81d509c2))) (q (q (w 0x8e400d828e804b 0x8e619b82770b82 0xd442b783ef0a81 0x7c1c483b90b66) (w 0x1a6427684eb0d7a 0x86410b80430472 0xcdc303863f004a 0x13840fb84ff05fe)) (q (w 0x14740ea827708ba 0x1502012c1bf0e5e 0x15021fac57707ea 0x18ec2b883510e26) (w 0xd460df83b90caa 0x15042d383ed0c79 0x941a8857707ea 0x13ac1c483b9047a)))) (q (q (q (w 0xcdc11c869909da 0x85c397851d05fe 0x7dc27f82190086 0xa3a11cc1bf09c2) (w 0x202450e41db83b6 0x273427642ff9016 0x23c44ab4351851e 0xe2629c853f0b06)) (q (w 0xb2616482cb0551 0xd82165c8ff09f9 0x13ea1fac03909e6 0x108a22ec4e106da) (w 0xdb42124115822a 0xb3608582cc89f7 0x1506092827f0559 0x215424288f5080d))) (q (q (w 0x173407545779026 0x782075c1bf0b4e 0x40442141e1846e 0x4b4079814a8c77) (w 0x240c1018a0c8c7b 0x26ec1d589710442 0x1c2af89a1029a 0xbcc2a780870006)) (q (w 0x20d408281e50536 0x80e15a86c50aa6 0xad408281e51225 0x18fc4b881468c7f) (w 0x4140438203087a 0x127c20d4203856a 0x18fe1cf83a90672 0x1af625a84af0f8d))))))))) (q (q (q (q (q (q (q (q (w 0x63c241885f0fdd 0xbcc168871d0b3a 0xf9446846c588a2 0x20d622887e88fef) (w 0x1e8c37487f70fdd 0xd8420d846d1087 0x154c410844f080a 0x11442af8105053e)) (q (w 0x1b0a20dc2b50b3a 0x1ba41b683e5032e 0x43c3d187c50fc6 0xe7c03f850b028e) (w 0xcbc12f893b0836 0xa7c14180bf080a 0x11442af8105056a 0x97e21e859d0d7a))) (q (q (w 0x210c20dc4830e39 0x167412f81ad036a 0x8d42288203080a 0x78c41a829f0502) (w 0x157c05f81050536 0x88205fc2b50d8a 0x2fc3e841e38402 0x78c11a40bf88a2)) (q (w 0x26ec31f83ab00fe 0xbcc0e485530506 0xa6c15082f105da 0x80c15a81050abe) (w 0xcb40a841e3817e 0x106428b83608403 0x157c14f855313b2 0x2fc10182b5020a)))) (q (q (q (w 0x8020f3c1e303ce 0x4140f181e7043e 0x133a05fc0bf056a 0xb842c141e384ee) (w 0x144029842c83cf 0xc5c09482ae80a3 0x46c25b84228403 0x87e08d89ec8407)) (q (w 0x88626c83b309a9 0x25820aac1bf02a9 0x6fc0fc425f837e 0xbc60df85a683f3) (w 0x1c4a196c1bf0b55 0x6fc2da43b3837e 0x133e0df8614896f 0x181a2d3c1bf0b65))) (q (q (w 0x6fc04e45ab837e 0x16ce0df8608813b 0x16c22dac1bf0c05 0x6fc2de45b1837e) (w 0x8a60df82288b7b 0x278a301c1bf10e9 0x6fc4cf4607837e 0x18560df878c8c13)) (q (w 0x16fa000c1bf0001 0x6fc39845bf837e 0x1b160df8a1e8c7f 0x180a0dfc1bf1441) (w 0xc2c4fb471387ba 0x1c1c21e87c48e63 0x10ec22886fc8f1b 0xd14274478d8f1a))))) (q (q (q (q (w 0x111437d43458c06 0x3ec3ce46fb8f66 0x17c40ff47a381e2 0x1140c141ff8b4e) (w 0x118426440458302 0x17c62d385aa8303 0x9b632e826d0c05 0x22f237dc78d0df5)) (q (w 0x3bc36d4835896a 0x664185883501df 0x171617885c4906b 0x12dc1cd484380f6) (w 0xca417d860690bf 0x181446448758646 0x18160fd852f062a 0x52247ac1d5051d))) (q (q (w 0x122a47fc12f00a2 0xc72245c5ff0cfe 0x110c44e431d856a 0x2de05b80ea8bff) (w 0x19fe25584a50ca9 0xaac44ec8690fe5 0xd0c42f49038606 0x24ee23d88ae9227)) (q (w 0xd64081844f0829 0x255e29e88ca889f 0x23224b0c1d50439 0x7dc2d7499f83ee) (w 0xa9425c825e8b5f 0xfe450549b58b1a 0x924e6c56113e2 0x267c145830f0486)))) (q (q (q (w 0x222c405888104ee 0x17d43ff84eb0be6 0x85c4f1c4e103aa 0xbfa4fbc1d503ee) (w 0x4842134a0b8242 0x1ac62d986b0941b 0xcea50ec3f30ca1 0x109a01bc0370186)) (q (w 0x13aa061c4ad1382 0xc8211fc23f0486 0x3f417c485b90b6 0x21c217cc29d0542) (w 0x18e44f7487188f6 0x17162e28078943f 0xaa2510c1a7064d 0x269c1544a3383ee))) (q (q (w 0x200a4d3c6271116 0xa7251ac1910236 0x52251bc5430a9e 0x24fa250c4310942) (w 0x164251cc62f1016 0xc144e0882b0d72 0x20d251dc4ad0242 0x13e445a4a3d85ba)) (q (w 0x12b44e080c31056 0x30e09083051476 0x242e274890b0719 0x104c18d80ff093d) (w 0x1d5628a87549477 0x19d251fc0ff0295 0x1d542d0878506da 0x1f3c28387e10f5a)))))) (q (q (q (q (q (w 0x19d62ca87ed0b3e 0xeac1d384c91399 0x141c2cf85690a26 0xe9e33a87c30b2a) (w 0xb74342872b0ed9 0x11ec46084d505a2 0x15a625a87ec8757 0x1f3c2d081990f09)) (q (w 0xd1c1d546758b3e 0x1eb43c283a70f72 0x1fb42b6850d0fb2 0x16542cf87cf0ad2) (w 0x1ae21d3c6750b42 0x22f441383ab9056 0x23ba2b4c3050242 0x2144145467591e2))) (q (q (w 0xe9a35cc277133e 0x75414543a78ad6 0x148e18285228ad7 0x28323aac057040d) (w 0x9e4145476d895a 0x1eb613e82a88f0b 0xe661a384750731 0x181a352c5b10d49)) (q (w 0xd3c27647b98b4e 0xcb4306434f83ae 0x1836138806b00c6 0x1f0e2da81f5099d) (w 0x1f3e2b882d70b01 0x1ee03d85c90b69 0x208a2e4c1a71435 0x11e426d47d98906)))) (q (q (q (w 0x14d629a84fc88f3 0x12bc094882b0d69 0x4ac26747e19012 0xc8410688c88fdb) (w 0x20ae0d68a3e9047 0x23bc428c34710a5 0x23c60d489e690a7 0x1fa2506c46d09b5)) (q (w 0x26fc20343a7874e 0x149c2c0434d869a 0x26fe182858c8fd3 0x78610c81e10435) (w 0x1fa20f3c1e709c5 0xbcc38747e985c2 0x1c3e0d682b501fa 0x16d24e7c01b139d))) (q (q (w 0x15d4188426584ca 0x9dc0e781de8623 0x11d432a41df83aa 0x9ac1324575890a) (w 0x9342e2821884cb 0xcdc26785b504ca 0x9ae16b878484cb 0xbf617e83070b69)) (q (w 0xcdc0fc8265042d 0x99629c857e83f3 0xc8a2e2c2b50535 0x8d20b4c16b02d2) (w 0xe9c004416b874e 0x3e1d3800e8013 0x22da009c3a70025 0xe9c0e84235874e))))) (q (q (q (q (w 0xe9e004868083a3 0xbaa3c2c3010b55 0x3c32d42eb8b62 0x23ba45bc0090026) (w 0x210427d4a3f90aa 0x4c00783a69083 0x29062ce8758874f 0x21b2521c4e109d5)) (q (w 0x24c01d486d8a86 0x291616e85868077 0x1c3206ac0d5096d 0x13842764a4785c6) (w 0x117e2b7845e9493 0x76616c81d90515 0x12da1a4c3491225 0xd32489c0d101c2))) (q (q (w 0xd363ff885509c2 0xc82120c2410515 0x65c3704a4b9332 0x13ec4278974949b) (w 0x1c7406e8706909f 0x23e047870681bb 0x1aca527c1990585 0x24f44b94a51891e)) (q (w 0x28c60d48a3094a7 0x293a4a9c9531335 0x7043e8499b895e 0x16743c34a4f821e) (w 0x266a527ca4f14ab 0x64c047499b8252 0x1aec16180cb030e 0x11ec5278129095e)))) (q (q (q (w 0xfac2028a530fa2 0x23e49e87ef083e 0x1aee1f5884111dd 0x702420c1930585) (w 0x19d42c141c18252 0x24f62ca87d28ceb 0x1e22047c515011d 0x1bd2527c5a105c6)) (q (w 0xc144194a538b42 0x295e2ca87e49067 0x29663b7859f0ec9 0x123e24784970025) (w 0x210252dc8fd0edd 0x20cc3c34841895e 0x20ce04782bb0566 0x1fbc52ec59b0fa1))) (q (q (w 0x23c41982bb14bf 0xfac23d88409067 0x82c16287070242 0x20ce419808f0576) (w 0x163c09e4a5994b2 0x210423d8a588b1f 0x1bcc0908a5907d6 0x20cc105808f058a)) (q (w 0x20ce44488ee811f 0x292a420c49714a1 0x139c5224a4b8612 0x22044098a230516) (w 0x294613b847b05ba 0x25ba457c4af115d 0x168c3c3496f92b2 0x167c2d0877c94b3))))))) (q (q (q (q (q (q (w 0x121423a860294c3 0x1a9635284e294c7 0x26b2532c1910271 0x64409c85d31016) (w 0x203a071c0e30236 0x217a407c1910606 0x1ba242fc37306e2 0x1adc3fc4a67810a)) (q (w 0x7f41b988e88d6f 0x1e1617d878494d3 0x8e2532c11b14c9 0x74c0ef4a6b9116) (w 0x77e0958a6883a7 0x25b235bc3170d6d 0x17f4535496d87ca 0x75427586990d1e))) (q (q (w 0x102a275c27709c2 0xcc41a44a698a7a 0xd2625d86b68663 0xd220e9c1d3051d) (w 0x1e721a4c2770252 0x1a1426846b78102 0x1a841a7823894d7 0x187c31187ff0bf2)) (q (w 0x29b613b81d509c2 0x29be28385090f5d 0x206a044c0890d6d 0x229c19186b790ce) (w 0x20c4432481b860a 0x29ce51285d294e3 0x238253ac1cf0515 0x1f43ce46b78d6e)))) (q (q (q (w 0x1e8601987a094ef 0x80a19ac3350765 0xcdc075420387e2 0xece21d89cc81d7) (w 0xe2205bc337016d 0xccc42f4389890e 0x203e08c880e8667 0x27211cc1d50471)) (q (w 0x17e411c409d8316 0x644383418b9116 0x19bc4d3866490bf 0x269e48884fe8ccb) (w 0x52a30ec61d0ba5 0x1adc19149cd8f46 0x6840d386ec8d6f 0x254c29e88e894f3))) (q (q (w 0x7dc42749538242 0x29ee03680b6909f 0x52253ec1f70e05 0x200409c4a7f8106) (w 0xd601a84149003 0xb4e16982df0b55 0x1a020ffc3f303fd 0x3dc3ce42df81ee)) (q (w 0x108c18a81fe9503 0xcdc4048a2505fe 0x8dc19441ff8242 0x109a16cc2d90522) (w 0x4c19c4423809a 0xd741ad83ad001e 0xbfc21181fe9507 0x8520ffc8090242))))) (q (q (q (q (w 0x173407641cf839e 0xa2a076c33705e2 0x7c446444238a7e 0x115414845cd862a) (w 0x216c2b542918d16 0x1a2e13b856a88ab 0x216e09c89091339 0xc5c09488e50839)) (q (w 0x4a447286b4883b 0x1f8235ac36d04ee 0x2e41e647e19016 0x273c47a40b984fe) (w 0x290c34c85fd0b82 0x7dc13b81d509d6 0x13ae1268608879b 0x239638488050f61))) (q (q (w 0xb6c06d8613135d 0x14ec4d3461384ee 0x174a474c8e9055a 0x14fc47449098fc2) (w 0xd2c27648e992a6 0x48442d434b83ae 0x107625d841c92a7 0x23a24d3c27d0be1)) (q (w 0x23a60fb836d0242 0x1f2a521c0c10219 0x29cc5324a8583ee 0x12ec51a4a658606) (w 0xf841ee839a946b 0x2a1e314860694e7 0x136a43ac2d310e9 0xc9a240c3e10902)))) (q (q (q (w 0x2a2e1808a8984c6 0xeac3fe487590ea 0xc5c09483ab904e 0x1f8434188ae8ffb) (w 0xc261848a88904f 0x362457c18f0e21 0xf2426c406980d2 0x1bd206cc8311012)) (q (w 0xf841cd43c98326 0xc6618c85909513 0x1f7a092c1250fd9 0x1d1a3efc51d08ba) (w 0x11744ba860104ae 0x33c25b445d8fbe 0x6dc26e47df81be 0x25d643987088fdb))) (q (q (w 0x28a225dc4bb0ff9 0x49439347fd85b6 0xbec3c285b50b4e 0x47c1b984268e4f) (w 0x4561f98114823f 0xfce13885b10c15 0x48406189c10f51 0x12ec3f740c3895a)) (q (w 0x126e232849a8f53 0x102a4e0c2dd11cd 0x7541a383510a7e 0x28a62a3842a8817) (w 0x27060c8830b1381 0x3b23e1c1f10f85 0x133c32a857508ee 0x7ec4b74575866e)))))) (q (q (q (q (q (w 0x8cc0af496f862a 0xddc215415f8022 0x2a3e3ff89bc951b 0x2a324dec3471379) (w 0x140a546c4c1087e 0x15462b3842b0aa2 0x28a2548c8811339 0xc0984a298a86)) (q (w 0x10c423384c89527 0x7c2074467885a 0x1a342ee80e1027e 0x4e254ac68510aa) (w 0x259254bc13d0036 0xfc020869b13e6 0x4f449d8001007f 0x174c34180b9152e))) (q (q (w 0x48425787e114ca 0x1a6e4ca85b48083 0x124c20949f3932e 0xb9453a4a999506) (w 0x2a6e238839a94eb 0x260a133c2670cb9 0x10aa4c1c55f0212 0x5254ec54f0aa6)) (q (w 0x11ec241864513aa 0x120c42c401588da 0xe9a54fc18d095e 0xbe21d3c4c7098a) (w 0x7140e4822d0ab2 0xc1435c422d8466 0x1454316833f03aa 0x3400380110a1a)))) (q (q (q (w 0x141c39a423385ba 0xaf411642338466 0x4432982330e46 0x165439f800d000e) (w 0xe32116c6ef0e76 0x27641b0423386d6 0x1e742d0822c85f3 0x3400880070d73)) (q (w 0x18440c586168ddf 0x21a4510418b84ee 0x125420a47358556 0x72415a8a149543) (w 0x18e44fc41c5838a 0x260e24a89828393 0x285613b82dd0421 0x269a1c3c38709d1))) (q (q (w 0x2a5c3cc82ab00c6 0x13a62eb8621027a 0x38606880e10b4d 0x104a310c43b0635) (w 0x157c20949a7886e 0x155c24a84129547 0x2a9e2268412954b 0x28ee2ab84511475)) (q (w 0x162550c44b1541 0x12fc02c4aa98982 0x109629b84249557 0x161a48dc1051235) (w 0xc6a556c6311026 0x156414d89d907ea 0x204c49b856a8637 0x6a417b43f59102))))) (q (q (q (q (w 0x1ffc428840685ef 0x144c18d456b90aa 0xaf448d88518aa6 0x213c3d8491b88a2) (w 0x1f1c28387e50a26 0x1064219810f07d2 0x243c3568039029a 0x114415e85570fba)) (q (w 0x143448d82930eb2 0x155c17c88ea8527 0x145414942f988a2 0xa4e3b887bd10e6) (w 0x1fba356c5150fdd 0x23a43d8484f8a0e 0xfe43e3851310e7 0x22fc38485570832))) (q (q (w 0x91e12382990eb2 0x113421d88e50f8d 0x167c3e98759048e 0x91e3f7884f0fca) (w 0xa661f0847f09b5 0x16843c48909043d 0x1f1c3e9875900ea 0x1134224843b0f62)) (q (w 0x169c43a421f8e12 0x2e448f8a970002 0x2894532862f0ba6 0x4643cf87eb095e) (w 0x7a445f841891cb 0x23943e3802907f2 0x1c243de85570606 0x1e2414b87590526)))) (q (q (q (w 0xa4c10f8771056e 0x214414f48bf8f7a 0x141c3f248518aae 0x120c527858291cb) (w 0x23940fb82ad0a72 0x17542e988131016 0x32c08481390e3e 0x1fbc3de812110a2)) (q (w 0xa2428c7590ee2 0x1d6438488510a1a 0x1ab412388bf043e 0x1ef43f787710526) (w 0xd5c1ca898490a3 0xa7c2a9831b0832 0x1c7c37582b70212 0x69c0ce81a50f12))) (q (q (w 0x1c242ab8851030e 0xa4c3568247043e 0x252c3de87ef0ee2 0x7dc492421f8fde) (w 0xd601c8034848f 0xc0c01cc2dd11bd 0x1e240e682770332 0xa4e3f7894b0b42)) (q (w 0x202436684250afd 0x1b0a15bc6110b82 0x4f21abc4ab07ba 0xe5603181fd0c3a) (w 0x14ec35082530a01 0xc0415886230e6a 0xac609081fb0d96 0x87a212c3f90c41)))))))) (q (q (q (q (q (q (q (w 0x1d44e1421f8526 0x126424880088527 0x159c1be895a8c43 0x1cd627083508d5b) (w 0x1e82428c2d70f85 0xb3c0be42498492 0x75439a417782ee 0x1cd625f8a10859f)) (q (w 0x2a823d0c491082d 0x3e420b48bf81fe 0x23821fec55f07fa 0x36e13b819b01b6) (w 0x15d445e83d10b19 0x8c06980491062 0x238410884890c5e 0x229c49783230072))) (q (q (w 0xc1406d856d04ee 0xbc37b404985c6 0x22fc4868151082e 0x279a06dc1af092a) (w 0x181c4e846f7832a 0xf7445fc6290c06 0x265c26d873307c2 0x204c31b868d132a)) (q (w 0x11ec2ea85db0bba 0x15bc0f3857e91bf 0xf841ee86550732 0x204c42a86a708f6) (w 0x265c17e832683cf 0x79c26d868d0c72 0x11ec40989950c0e 0x136c3998a7283cf)))) (q (q (q (w 0x169c25b81e70d0a 0x1dd44dc892d022e 0x11ec0d388df0c2a 0xe741d2849e822f) (w 0x7441bb800883cf 0x120c435841683a3 0x22f217ec40508da 0x80230ac6d1101a)) (q (w 0x262100c9511166 0x1cba04cc3a1092e 0x4b434043a192b2 0x1a0c50446a7825e) (w 0x1a2434b46d1944a 0x7dc4c083a08d2f 0xe8639786a30c4e 0xb2e313869f0595))) (q (q (w 0x21ea34fc1891261 0xe1c41d46a38322 0x1b04363888b0d26 0x9f43e1438789c2) (w 0x1b1e2d0876e8d27 0xbae187831505d5 0x163436d82cb0da9 0xe6642a83988597)) (q (w 0xeae25681210755 0x81a064c2850191 0x133a142c75d1406 0x21fa36ac06b00c6) (w 0xc14175472f896a 0x10ec1fc842a85d7 0x1fd430147c38ac2 0x97c29f85768feb))))) (q (q (q (q (w 0x15b418289bf0556 0xe761ce8a18901b 0xdd241dc3431231 0xdd61c683930086) (w 0x134625883dd09a1 0xfda125c24b0135 0x257a1fbc4590176 0x1cbc47e44598206)) (q (w 0xf5c44786df07ca 0x141c097820703ce 0x10f41fc89a308da 0x1d94363875b0332) (w 0x10941ac875f0b3e 0x81e35381030ede 0xf64397888f11ed 0xe9c264849f0ee2))) (q (q (w 0x1d7c103842b08c2 0x1d941ac846d0332 0x10944d1875b13b2 0x1b1c2ab85610b3e) (w 0x40c21e83f90ede 0x12a430141038d4e 0x21ac0c08416840f 0x59430a43a7880a)) (q (w 0xbf452d8589074e 0x1d6c1ea84a30eca 0x155c2b089490b3e 0x10f4081876f0d8e) (w 0xe741b0410387f2 0x135423689a30826 0x1d6c0d3855707f2 0x1bcc3b284a30d8e)))) (q (q (q (w 0x29c434143618206 0x167c2b6858906c2 0xd8625186c70eb6 0xd82083c10705bd) (w 0x19b40ee42df8a26 0x1ffc32585ef09da 0x1a1434382d50b6a 0x135446082430a5e)) (q (w 0x69c2b688170c86 0x1b2400b84b509c2 0x1c8c3b581d10ebe 0x40c379859f0eca) (w 0xd9c3b386c70eb6 0x11b420c834113b2 0x7761fc8557082e 0x15541ac80c70d01))) (q (q (w 0x7741d284630766 0x155c1fc8419082e 0x1f0c0e587690ac2 0x31e16f894913e2) (w 0x26840f385130765 0x252406381071486 0x40c1fc82df13e2 0xcea063c59f0aae)) (q (w 0x1f0c4f889490182 0x141c28680c68207 0x41e25a89b2818f 0xde209803708d5) (w 0x1dba063c0c70edd 0x2a9a063c0c70876 0x40c0e141dd8aae 0x40e1fc843b1346)))))) (q (q (q (q (q (w 0x105a16fc30511e1 0x6ac04d43618f1a 0x26204dc0af0166 0x2660d7800501f6) (w 0x2ce01983bf06bd 0x117206cc4ad01b1 0x68439e435f89ea 0xefe2018898874f)) (q (w 0xf6635181911241 0x180a201c1950dc9 0xc8c2c3824f076a 0xed64cb89950652) (w 0x135426c84710e25 0x8f42c0445d8442 0x162a190c2e10642 0x1aca12cc2a504b2))) (q (q (w 0xaba152c48d0926 0x118e1f581211286 0x2aaa264c44710c5 0x112455243ff87fe) (w 0x155628e86b089db 0xbe211cc2770471 0xda41ab42f9820a 0xda61a3856a86af)) (q (w 0x99a2b5c2e3153d 0x12bc3684227844e 0x12861ea84a084cf 0x9b21cac11d0729) (w 0x26444f94227844e 0xed64c883b484db 0x160a2f7c5a30f01 0x1cc230ac56f08ae)))) (q (q (q (w 0x244a321c95110ce 0x19b609f813d023a 0x21f223cc3e108f1 0x1ac03184b71226) (w 0xb9c41b40638cda 0xb9e08085c480d7 0x62c00f801b06a1 0x7dc4f188c30432)) (q (w 0xd460ea84e104ee 0x1662b284c300b1 0x66c18280ef137d 0x12de185816c81df) (w 0x19b61f5884909f5 0x8e2340c27711c1 0x187c44088f501be 0x8e631186a10bf2))) (q (q (w 0x29a44424623855a 0x1a9e27c88608d47 0x1ac631386391045 0x174c2ee868d01b1) (w 0x25604a80b481b3 0x22b2368c6cb0e4d 0x38430346df84de 0x46e08d88008de7)) (q (w 0x41422c802d1455 0x14fc519402d8abe 0x1c8e2a38a2a8e27 0x11a6217846902c1) (w 0x10241f683ef0661 0x110c50943ed881e 0xc1c51043ef825e 0xca2183c5ab0c0e))))) (q (q (q (q (w 0x9a41708527155a 0x96625682588e4f 0x1dc239ec1a71315 0x15a23afc5950976) (w 0x9f41084569895a 0x24ac155476785aa 0x16aa3b4c80b1012 0x121c497476b81c2)) (q (w 0x2006418880c8f87 0x11ec406c4b51199 0x15b406383050ec2 0x1d6c0cc85950ee2) (w 0x31e2cf87650d8e 0x1b1e18581991019 0xf2c3f4475b8ada 0x1d8a1e5c2e104d2))) (q (q (w 0x11e2063c0c70ebe 0x18c1cd475f8d0a 0x1d7e348875e80c7 0x241a3b0c47b0d8d) (w 0x19c23b1c3dd06d6 0xd7a1f8c4a507e2 0x1021afc6770d42 0x31c3b740418906)) (q (w 0x12962b68760818f 0x18a26cc3dd09b1 0x18e399847909e2 0x18a3b0c0fb14fd) (w 0x6f427f40638326 0x14fc1f4853b055a 0xf5e1eb8754837b 0x1cba27fc3ad03a1)))) (q (q (q (w 0x2aa4007475587ca 0x49c076476587fe 0x238410880230246 0x3b618182770072) (w 0x230a268c4d107d9 0x22e2358c5c10d62 0x9fc349476f898e 0x13e627c876c84ff)) (q (w 0x1022349c06f0c11 0x202c385440988f6 0x7dc31147718c22 0x173416486928c47) (w 0xd4410c851b047a 0xf344fb89e30472 0xb260fb827703aa 0x8e613b8239133d))) (q (q (w 0x24722e8c5d10e15 0x7dc47646938a7e 0x188e13b86228e17 0x15e4262888d10ed) (w 0xd4e1dc83528af3 0x1fa62b284c51421 0x2532406c49310dd 0x287240bc55f1356)) (q (w 0x111c406427b84f6 0x11ec2418716901b 0x208e01583a28e2f 0x2702321c2dd0c85) (w 0x238c21348378ada 0x16ce17085b2884f 0xa460ea88810521 0xfd6148846d07e9))))))) (q (q (q (q (q (q (w 0x1fe429b83a70001 0x17741618a970272 0x1a0c40481150d1a 0x186208ac1a709aa) (w 0x11ec42942c39066 0x186444486170d2a 0xa601480c6874f 0x102e205853b0d45)) (q (w 0xec229dc36914d5 0x75420546198322 0x18844d0440b868e 0x11e44cb88be8d47) (w 0x5d23fcc995066e 0x1f419e41758936 0x105a24dc1490ec2 0x155c22882bd0e46))) (q (q (w 0xfe421d84129067 0x1a8c36448498aae 0x204c31b817e8d47 0x5fe17085d50bb6) (w 0x3b2429c2fb0ecd 0x169a431c2dd0332 0x7643c2812b0046 0xab42a0828b051a)) (q (w 0xcdc31385c11192 0xc0c108412b84ee 0x219e08782108a83 0xcdc155827f055d) (w 0x98c22a84e284ff 0x18a442286a90446 0x163422b83bb07a2 0xd12131c581117a)))) (q (q (q (w 0x2634131423f847e 0x1ac436686db11b2 0xb7413b83370ada 0xd1640b80c684c7) (w 0x115619b82e510a1 0x138e4b683690c91 0x12d418b818f1199 0x35c07484548d53)) (q (w 0xfee1fd87a088ab 0x1c32131c30504c5 0xb4451147a181fe 0x251240bc47b0e56) (w 0xd451548458c0e 0x1d0a01ac97d0216 0x4644f64851948e 0x21f62cf87b490df))) (q (q (w 0x22a243fc53f1145 0x184a442c3050ada 0x33c36a48898232 0xc0c50a488d827a) (w 0xb941208580911f 0xaee15d80c68483 0x285244cc6390e61 0xc1447048a3860a)) (q (w 0xbcc06348b984ee 0x160028a9285e7 0x22fe2b083f91519 0x1daa461c0ff1135) (w 0x1d5a3b5c1fb03fa 0xddc50348c98b42 0xed630a83b491bf 0x1d0c38688510f85))))) (q (q (q (q (w 0x1f0e2cd87588c2b 0x1862471c18d0091 0x63430a46198232 0x200230ac7430e1a) (w 0x17542e984751016 0x1d9c09c891705c2 0xec230cc1910c32 0x228c063810910a2)) (q (w 0xc7c18b80cb0232 0x1d0416e88b89003 0x1d2c06588010de2 0x6343d086f09003) (w 0x1e863a588010322 0x1d0a400c983018d 0x18623d0c7a11192 0x141c3a88119062e))) (q (q (w 0x1e8406587450eae 0x1d5a30cc8c90e86 0x28f43a788a38b3e 0x186437880fd018e) (w 0x1e8446487430c2a 0x91401085f08c2b 0x1b2c448840d0b0e 0x178c42a88130246)) (q (w 0x18bc31889031016 0x27ac29c85370ae2 0xcfc3a7803d1152 0x31c07981010b2e) (w 0x1d6406587530e8a 0x1d5c28387510606 0x29043a1818d10a2 0x1a0438684870c2a)))) (q (q (q (w 0x32c3868851031a 0x185452087430606 0x165c507874e8043 0xb7414688810c62) (w 0x8407e80c704ee 0xc0c3ac80cb0eae 0x8630a8a410e86 0x1d3a122c47b122d)) (q (w 0x1bc40c882450f86 0x29043a183030042 0x1f0a010c0cb0c2a 0x42406342458c2a) (w 0x1d0c42882dd0213 0x32c08c83b0867f 0x9143a781990606 0x843a5833f0e86))) (q (q (w 0x1d022c3c6151482 0xc8c37886311522 0x1d3c0cc833f0b0e 0xc0c010874b048a) (w 0x32c30a8a410e86 0x245c3b587928043 0x11c41f842458606 0xfc636a8932867f)) (q (w 0x1fd22c3c4ab09b1 0xca429f8279049e 0xa3416c84710b92 0x22042dc88090c6e) (w 0xb742ea85d30bb6 0x266c3a1424f834e 0xa3623d83eb0b42 0x16ea07ec0fd018d)))))) (q (q (q (q (q (w 0x1d6c3ac42d985ba 0x93c23f85b88653 0x165419445978baa 0xca62d0847b0e86) (w 0x16e616e88351251 0x912194c3290e95 0x1d9c2e9817f1016 0x9120bfc1190606)) (q (w 0x18e43138813132e 0x5fc031868d0d0a 0x11ec18181190ece 0xe94262828480c7) (w 0x16843ad874282ff 0x8419481c308da 0x31a122c5950eb2 0x20e433842838506))) (q (q (w 0xb14228831a850b 0x48414286f105a2 0xdb4338842707d2 0x31c28387510e92) (w 0xca6279890e850b 0xd441f84150aa6 0x155c16284511066 0xca439143a5818e)) (q (w 0x105c2a98415006a 0x93c09f40358aae 0x11c4460424f834e 0x144c14243298ade) (w 0x1d0c0cc83a508da 0xa343a584af0b42 0x109c1b98114850b 0x48402084af0332)))) (q (q (q (w 0x1d443a282850de2 0x16843a181990a0e 0x1d342d087430b72 0x2052010c021048a) (w 0x31a020c52507c6 0x1b344794115856a 0x17940b742458cde 0x31a0b7c487048a)) (q (w 0xaf4063424585ea 0xa3614e80c6850b 0x31a14ec2a1018d 0xbb4063429f853e) (w 0x41608280c68543 0x31a151c2a3018d 0xa1c086429b8536 0x3ce07980c6821b))) (q (q (w 0x31a07cc0f9018d 0x42c06341018202 0xa5e14b80c68217 0x31a15ac559018d) (w 0x157406342bd8abe 0xace15980c685db 0x31a15cc2b9018d 0xa0406341e583ca)) (q (w 0xbbe17780c68503 0x31a0f4c1e9018d 0xa5406341eb83d6 0xbd629980c6852b) (w 0x31a1d2c963018d 0x1cac06344278866 0x14ce4ea80c68867 0x31a2acc993018d))))) (q (q (q (q (w 0x271c063455d9042 0x15be4d580c68abf 0x31a2dcc9fb018d 0xedc06345b78b6e) (w 0x16ee43c80c6876f 0x31a05fc0bf018d 0x18ec06345e38c7a 0xb3616680c68bcb)) (q (w 0x31a18ec31d018d 0x1c3c0634615946e 0x18ee43680c68c33 0x31a00ac015018d) (w 0xa1c52141c5838a 0x17162e280c68c7b 0x31a17cc2f9018d 0xa1c0bb43fd87fa))) (q (q (w 0xa1e55180c682ef 0x31a18dc31b018d 0x1c8c063467191d6 0xb9e17380c68d97) (w 0x31a016c02d018d 0x25e406346f1902e 0xd601a80c68e1b 0x31e3dd85070f6d)) (q (w 0xea387c129111d 0xb44151403b81f6 0xa8a07dc585039a 0x582140c28105de) (w 0x6c42d6416188ca 0x112c06d41b183ee 0xbbe4e487ae81b7 0x2a02232c2d50b65)))) (q (q (q (w 0x10e44bd4585938a 0x17dc49145b387f2 0x1bbc19d45f786f6 0xcee09a844f01ea) (w 0x113c07a86ef073d 0x1dc40354723826a 0x161438e806b84ee 0xa1c0ee87070fde)) (q (w 0x150c2fb87230b36 0x10fc1aa83f90992 0xdc00941dd901a 0x4341c1842d0022) (w 0x150c2a589a10c7a 0xde0ee83f9087e 0x2bc12582490519 0x10b428b8055058e))) (q (q (w 0x1d941bd80510a9e 0x10c2124c5a3087e 0x1d94098873509fe 0x11aa125c43f151a) (w 0xe0c0af83ad097e 0x92c2a581310672 0xe0c4b4800e82bf 0x6ea143c37b087e)) (q (w 0x77426e85a30492 0x10fc1fc84131342 0x4340af82870852 0x150c2b089a10826) (w 0x7741fc843f0496 0x12fc01b8a1082bf 0xff406083830026 0x57c0ee843f0016)))))))))) (q (q (q (q (q (q (w 0x248c0a08156806f 0x10fc3b2833b0672 0x3d422781dd07f2 0xa1a0a0c1350dde) (w 0x150c2098339025e 0x113c07a86ef0282 0x7741fc843f026a 0x11ac1ed800e81eb)) (q (w 0x10a402a84dd02e2 0xfe421f837b050e 0x152c07a803703ba 0x10fc4e285610f3a) (w 0x92c07a803701ee 0xfe407a803701ee 0x70c3ce403783ba 0x150c3b2841506b2))) (q (q (w 0x7741fc8037082e 0x31423540f5887e 0x3d400984bf1422 0x105c2a18545151a) (w 0xfe421f81dd006e 0x1c7403587ee806f 0x96c0aa406b8e0e 0xfdc4fa81850b26)) (q (w 0xc5c2b685270a4a 0x1ffc07d84ee818b 0x31432840f59026 0x15b44da40c58ada) (w 0x251c062827d01ef 0x189431385e90db6 0xe0c08783c3083e 0xc5c0c484e10fce)))) (q (q (q (w 0x117a062c5250a4e 0x7ec0aa86030972 0xaac2d4853f04fa 0x3d42938525018a) (w 0x2a741e18337080a 0x28a420c834100d6 0x74426083f9021e 0x1c1c3f3843f08da)) (q (w 0x138424a871d025a 0x15b40608a2f0fb6 0x16cc3f78383062e 0x124c2468013117e) (w 0x1d5a035c011006e 0x1ac30f85af0a2e 0xe0c18b812d0e0e 0x4c45f85b30fde))) (q (q (w 0x1ae01b8493091a 0x6242f78977125d 0x1ac38d87e50e06 0x1ab42d9849508da) (w 0x4c1c1843f025a 0xfe401b8493091a 0xe5c028882280d7 0x15341d140c18822)) (q (w 0xddc51483f90182 0xf6c02a81308183 0xddc260838300d6 0x1e5c37780c080ab) (w 0x10fc2608055026a 0x167c152806b006e 0x14f42d64037806e 0x1cb202ac88b0552))))) (q (q (q (q (w 0x1c72035c129095e 0x63c33440c18c32 0x7d409382ac818b 0x110c097814881eb) (w 0x7dc0f140fb8102 0x167c3e387bf0263 0x1dec28387c10b2a 0x1f120a0c74d0b42)) (q (w 0x12a431441558b42 0x55e26d84d507c2 0x7e10c801f13bd 0x1fca0afc59f0f89) (w 0xc1416541719472 0x14543e2418983ee 0x6ee46788d8831f 0x181a0e8c6951491))) (q (q (w 0x63c0a041dd82ae 0xd20f1c7c50283 0x11ec43587b30df6 0x1efc09a846d0906) (w 0x1f14142818f02be 0x57c3ad87be806b 0x1f1444b81e3006a 0xd40aa877a806b)) (q (w 0x556141829e806b 0x14020c7c0fd02a1 0x1a9c0ff41e39116 0x12b40908a0b0eda) (w 0x1f8a0ffc8311012 0x92e0fb82498a0a 0x96e3e2859d0f51 0x20c440484ad10c1)))) (q (q (q (w 0x12e425e848a850f 0xd560f482a28677 0x1d3a1acc1990fe1 0x863ab88a30042) (w 0xdde03e812f028d 0xe321bdc4410fd9 0x14d21d1c34307c2 0x5d2126c999049a)) (q (w 0x5d624e80b3077a 0xeb61e382dd0769 0xed63d789410f89 0xfde3598507116d) (w 0x19aa1fec4bf0d65 0x7464c3834703a2 0x107c3d784531095 0xac4a64411825e))) (q (q (w 0x104e49385828057 0x81e22e84f1040d 0x3aa20cc0730dbd 0xe4c1c6801b0086) (w 0x44c08e82f08087 0x13d423d80c681d7 0x4760ba817c818f 0x60a026c04d071d)) (q (w 0x16e204fc4bd013e 0xce417982a102c2 0x16ec15e81c50ade 0x5860828115084e) (w 0x6e40288461093d 0x4bc486814d1056 0xef421e8105022a 0x1f420bac5bb084e)))))) (q (q (q (w 0xbcc14d41b98b42 0x237c2798364838b 0x168c0dc42a18006 0x151c2a9829e8373) (w 0x3f417985c485e3 0xb9e0f582e686cb 0x41421e81750689 0x1bc43694345822a)) (q (w 0x1f6c214c811068e 0x45407e82f30aba 0x145c2d087af0f76 0x1aa221fc4cb017e) (w 0x1eec2b6845d88fa 0x10fc38e84cb017e 0x2fe0dc85a10fde 0xf941a3843310b9))) (q (q (w 0x117e48885ac887f 0x1e7222ec45d0e39 0x118622183ef0bc6 0x1ba20aac0f302a9) (w 0x11ae08a83770fee 0x1ebc23580fd08b9 0x1eec23d832b08c2 0x5543ce856d068a)) (q (w 0xb9e173811505da 0xb9c19781ad08b9 0x4541a287bb0ada 0x1f6c3f781b9006a) (w 0x5cf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,10201784453),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,532373459644927459483718492212),(15,7221270710536817952140875106910213),(16,1376296),(18,108202661339683947062591529),(19,12544200348019940556805),(20,8412152194057900466201),(21,73752444958323253210849413),(22,65289853400911828973822004),(24,125355601207437),(26,14362550358),(27,123709488275657),(28,2398355981899552555040),(29,59243416400322270162124933),(31,3468379734760782635015),(32,30528956027993187256893457),(33,6652828442469438759262264615936018),(34,10551960982613844508679),(35,106397573627092320303743008),(36,4685950412020412317725),(38,12101392912512276561927),(40,999917878961578119),(42,124833028320445410897633318),(44,9408852906269715611783),(45,64987179143083960426365063),(49,2150190462954757254221387010408473),(52,10330361346456203501573),(53,3800484196078685069350),(61,17613731421256547063769279142847102980),(66,905311496568971397),(68,1117003218775326857),(71,92914571714612),(74,779210707002597512),(76,1013422626637553797),(77,61661563169437911107043460),(78,47522051017484428944849675546773340177),(79,86442881931259165788028945),(80,14508622639543973983731720),(89,116561655931021),(91,15717068780757343856017412),(92,423374100778622995),(95,1144020419566837812),(96,614087176374703329742453899292),(97,4685936918815998222361),(98,1585336894333091869),(99,127007820882013),(100,7748474768760792842387),(102,9408956488511255027847),(106,123615801299341883471872004),(108,10367642179909597126688),(109,604182749107760623844534198420),(110,1116978479696093205),(112,14942245541958624911366),(113,391859901187923993),(117,1751936540608749572),(118,25389840558881911758618648),(119,38387896273750158592942105),(121,84122639949876),(122,170427658084359),(123,945824577209174883543120560172),(124,117107988783156),(125,7933005263191407755399),(126,86321931657268),(128,84122639835188),(129,9187478468785342161058),(130,117108257234996),(131,1585336894333091865),(132,117108525670452),(133,117107988668468),(134,5756068780064155664437),(138,106115288473652),(139,262472607915901564627768909849),(141,3468379737510031597588),(142,4543784698248191020861943228563596),(143,12618036868861837647879),(146,1787976885251268612),(149,1072088114281993257530836820006),(152,4685936918814521729065),(160,136903559659573),(170,9002857885865545457716),(171,8215247431306696731924190108074016),(175,15101247574),(176,64987621986540568125145140),(180,11806335077677747380245),(181,102266259734690),(182,38387896201692564689485856),(183,3136216726102398369804),(184,292766964684996637),(186,7933059324528877953076),(187,544751652071309446774061629493),(191,77078097834465200302645448),(192,1144037465621504206),(196,4686022494356817584169),(197,11400551763843016368132),(199,65288783381671362859958324),(216,3800470670433308672008),(220,1581152),(221,69825498677308),(222,886458768956150412175601197094),(223,15089819494550180372486),(224,53332153114689),(225,1121517267924459668),(226,7121271964953813876788),(227,126455515512999),(228,238048629981209),(229,15436906723),(231,89462466222551896017911816),(232,31133566511757490439618580),(233,3457034754751937715054166334824410208079593478),(236,11363649248705133297709),(237,11363649242107861958661),(238,3925075450783719774535147259447599909059239968),(239,463918595878305799),(240,732948758531360015135107252228),(241,15237506057474526461990),(242,92919806599220),(243,123160135065756),(244,125905692565556),(245,125905155432500),(246,1026915284316102788),(252,3300654586221377625692393813007578311145078788),(255,124826276785102179809828868),(256,69824827367462),(257,188022595969049),(258,95668787273862),(259,58488181990137625390290804571646558240),(260,126455112851590),(263,7261914757906635710466344683380773),(264,2398355985747843219478),(271,139649050722388),(272,1585320401457225760),(275,17614096561584327188257083269163991089),(276,1806001728584532012),(278,12886237208),(280,17047224511),(281,12101528027100852330564),(282,4949472509843348838667799039115412),(284,3800484176834949619737),(287,3969679664935280474793129573946818689151483950),(288,14020912671778255814701),(290,103915459944500),(291,1396172512890789910),(292,16644874342),(293,136354810109991),(294,115465624213971494951591983),(295,144296839352532795393407993016485148786696),(298,3578961117262928650265),(300,1720444883154165807),(301,16644751553),(303,314470321470415540720478142508),(305,572013232131579945),(306,208914457788467),(307,436899747228794905),(309,169328750534692),(310,119697677108546770211029024),(317,15385134050510213914643),(319,93695662009124756369096708),(320,9002853371271070253108),(321,12013690932),(322,136901614051380),(323,15237582622516415488022),(324,126035018141776923609833493),(326,9002857885867223318580),(328,1032508491654038715962998825001),(329,10920936402532599889945),(330,103916265316404),(331,101715899752500),(332,1585320400316342304),(333,846777896022474804),(334,9002839868169239298100),(335,9002857885867223187508),(336,4381532852686359835557510891380871),(337,9002857882567748780084),(338,1117016417478811854),(339,175938504720449),(344,255044967753962747923567861785),(345,106115288604724),(346,16712114228),(347,11400574276895632834582),(348,101716168220724),(349,136901614182452),(350,16443416628),(351,101715093749800),(352,101709120864280),(353,11400542751698107121737),(354,101715093651496),(356,38387195256942410758168601),(357,4686022494356817559590),(358,7859209280796557885492),(359,31133566403653505653219348),(361,14905446628856040898589),(364,414377899324776468),(367,11806488217657465446417),(371,628948500479079259958770581556),(373,38387305766268417840873500),(374,16443547700),(375,84633957858827069777190932),(376,950362887817429044),(377,106115556941876),(378,7969862720892540354612),(379,11806353092076122742801),(380,616563056195096252046170423348),(382,604180029024783579567373393972),(383,1860038328989302806),(387,8194885793540530675554462311194649),(388,11806488200064071442464),(392,210015244501051),(396,1720444884026638383),(397,5050854845789285647654875473018932),(398,65289410719590305955356724),(400,14020966714974589665325),(404,436900847008841760),(406,1769950938648330244),(408,262470492295739760873408970758),(409,262474421489161483201370275844),(410,32039670540121858879045636),(411,67),(412,887298196832829572),(413,2576128491969815615465634470051868),(414,950348591616016516),(415,436899197473046560),(418,7933059324531226910772),(420,69824827531317),(421,13134536697924534214661),(422,15385048483766427336781),(423,13134536697925339521029),(424,4685936921013209440297),(425,4021840607618468773892),(426,73752924452052736723288116),(427,3579060206902842753046),(428,175928370536508),(431,56993206157934504951763540400417611842),(432,73752592523266991143436312),(433,1026937276696404100),(434,869284898573328436),(436,15385039471619370197028),(442,812187196989031197201966637124),(443,64986551926765506207555719),(444,1040449725718405270),(445,8302034753247283191953),(449,1013428127551529110),(451,115154243088435036375621705),(452,382838957098115092),(456,1603336999258398793),(458,3800358069446904061959),(460,1878056576058302537),(461,15053020595190753755202),(462,139653010940109),(463,923326993851793540),(464,4685968447312864198697),(465,12101501008251732959302),(466,846777894210412596),(467,11400542754446886117412),(468,986377388634980484),(469,572010484828979225),(470,7708107959728160186060754448195616),(472,19647332235236435579551764),(473,75264118773201901591314632),(474,103372308125991632708026390),(475,968391031362986036),(479,74357940935342691024519315),(484,864774697848930337),(485,4501460453284643151904),(486,486445391383273513),(487,1860056471401144342),(490,9076770979996205965462),(491,126457260597391),(492,4685765755087962161160),(502,841831266642862133021270769670),(503,7933005276386017091719),(504,8052809881137044388154088483864581),(505,32038674262801896899411984),(506,126038486647587183983501353),(507,119860593524838),(509,9002997515050206601364),(510,9150598493086072553676),(511,9076811514592278274183),(513,1008885487811174433),(516,1531277205324840980),(517,3726625148993387438100),(520,9150584977884982599752),(521,940908182301838323323056390165),(522,990910679573102740),(524,22065294563942284115836945),(525,136349911621725),(526,69824827408437),(528,237503035179068),(529,1387154318989631524),(530,1121514519011033236),(531,968391031027605556),(532,55615273630184558645813300),(534,999917878962077846),(537,1032498819066385770107799896116),(543,255922914217212336339125913642531106848785),(551,990909029500002437),(553,119307279974472),(554,32039670441028920833007637),(556,73752444949314401802985605),(557,14093884496543492988990),(559,1400676115538296873),(560,614083246664772770601980952628),(561,3210116313280856506393),(562,1842030526073380910),(563,628947897159993720095716720790),(564,609131789255712095107709886614),(567,123314344747336099095494722),(569,12987079838376621506589),(572,12986944723789791436832),(576,12986944719391476154397),(583,1013431426018943123),(589,35893435875760034625076810092987433105),(592,40878426359450087458611458900663386260),(594,69825498619969),(595,119688342092277903713206338),(603,4686022485558174384160),(605,1040471),(614,38387453479834795660148768),(615,1787965337157812228),(616,58492928148270350067500758414794063878),(620,12986944728737727979552),(625,2048763558144870203021163397152785),(628,69952773394358380187920401386791182358),(629,32038895664264827327799312),(630,9187491975735597891741),(632,1585320400450560032),(636,846789374361613980964590247961),(637,12618036865013211799574),(652,1117019166727536681),(655,1589797059492626440),(656,31132238211055851418157078),(657,38387195094804027274428424),(661,1648386740299874350),(664,932341340871729288),(665,8117535783463230349364),(666,1612356293946564646),(669,250093207855174734044836995108),(672,292766964483620886),(676,25636626526),(680,8523395679932774924454),(682,4095636594410358423596),(684,8117535783463565893684),(687,8449455555407921709108),(692,572010484829003801),(693,436896996973330461),(697,1720444883154198590),(698,2150165698411241641351949769031684),(699,1878068120527716429),(700,5172559208745083154613084496306308),(706,614084758375580238029186572422),(707,12986944724889437282336),(709,210015244632158),(711,24181209923189713613799432),(715,382494994779407358908464291239632392364052),(723,1823994134176776196),(724,170432825442329),(725,1819512527466643500),(726,1612345298024710185),(727,1396172513494769689),(728,1751958533056086060),(729,1148536116775346377),(730,1783483730447679532),(731,7748326147773932134452),(732,968358592548855860),(733,990910129816936500),(734,1769972931565568044),(735,1787965337627713540),(736,3547445),(737,227053312294950),(740,11806353092076257058841),(741,29319919527918515347783700),(742,1396185707030372393),(743,16644579454),(744,69825498357785),(747,3449113),(749,3514649),(750,3547417),(752,3350811),(754,65288783381669163299807284),(755,3383583),(757,3547423),(760,262463237744553761983627837444),(764,3481897),(766,3547433),(767,64987179116064012466552977),(768,14499618272979467206722),(769,262470492037476332793191841836),(770,572024229797994543),(771,14905446628855839596585),(772,32038895664264827462058000),(774,12130544221903226470881691335905116169),(777,3578961113414436593686),(778,1112492474402897972),(781,292760366608547862),(782,154484739457046),(784,995412629462950021),(785,3800484171886341857302),(787,3547447),(788,14942340130748496445506),(789,4462664967283387205360403575185556),(790,1026900988382969956),(796,3547457),(797,1112492474402766900),(799,421967749342159459622477478531062644752388),(800,69823657410009289765077124),(801,572004985794371609),(802,954843394345042004),(805,3449161),(806,3481929),(807,66498484090639526938181777),(809,864771401797632064),(810,14610298737421724516418),(811,1143994578694602878),(812,963850593599782998),(813,1035908187637710950),(814,262470492148165809933201719312),(816,3800484180132679155720),(817,684627416702812184),(818,1535784102480298022),(819,1878051627853185084),(822,31133049971391631775154196),(824,9187437930889862127668),(826,36875964154926979623755836),(828,3514711),(830,1008886589873487968),(831,119687567288493311217205314),(832,2398355985748044546068),(836,3514721),(837,1387164214594281513),(840,229254953082957),(841,27808430027330176501858324),(842,3481957),(843,2924897),(845,119697676144776449953742892),(847,153933574250504),(848,3481959),(849,4949472509238775234883043886080148),(850,32947139744644019507281964),(852,572024229395660829),(854,8523409190731657134287),(856,15975173135897138208809),(857,136354073264332),(858,3800452665382795747381),(859,314465182133603519358027694100),(860,734167012603887640),(861,31133566511758590756855830),(862,139652338819167),(863,9371972920119111884869),(865,29319919505397767626555414),(866,421967749342159461738097653846165642330116),(867,572024229395660865),(868,604183655912936430039030988932),(869,950360687451996212),(871,3800322035702082773000),(872,421967749342211455522532582618571519180804),(874,14647043593583743614985),(875,9187469458837173674137),(887,1335320),(888,126037305551561110961291316),(889,17613995112394178078243424549562654726),(891,1441187619047546897),(901,572013784034877481),(902,73752592536779443454320692),(903,47833118318624),(905,1396172514904227881),(907,116558702321757),(912,210023768588385),(915,3726656669792195649568),(916,29319845686892426971840520),(919,572010485164671008),(920,1441221704109490201),(921,1585320401255964704),(923,4685909895569302077472),(924,1026930679424852100),(926,12986944723789992697881),(931,1765480330611507246),(938,4685909894468515135505),(941,69825498677313),(942,1148538315999994054),(943,3726679198787596525600),(944,65287897924442826694860933),(945,31133418937801602228584480),(948,1860034479557951510),(949,2150190459327278751536607739977749),(950,12618144956902162350105),(951,1148554259388358860),(954,1261054627055607827),(962,1819512527936544812),(965,1445706063625617468),(966,119311306506264),(968,4685909893919564873760),(969,170428664692761),(970,1531277205727518788),(971,8191327264457945718919),(972,170428463259667),(974,136349240836228),(977,1116979029519540358),(978,29319845709414273399390228),(982,170428463538214),(988,2150098845719447346883892655210500),(999,208914457518133),(1003,69825498357789),(1004,1585320401456832537),(1007,15089733919008555704326),(1008,227055661408321),(1012,1148538315999994006),(1017,175926223011869),(1020,34714589253342929594377348157270961020724815667232),(1021,1711554781082427469),(1022,1441187619047645213),(1023,3416421),(1024,1013428127953821748),(1025,28412966809682178847457288),(1026,3800466176181677662233),(1027,9408812373322977894598),(1028,3383639),(1029,3383607),(1031,46733606690841),(1032,25636626529),(1033,3416445),(1034,3984933619668022165536),(1036,4501460470880117825568),(1037,4685896368825353682976),(1038,3210116313278843133972),(1039,102265387180181),(1042,4685909895567288737821),(1043,53332488675393),(1044,9150274186628532019249),(1046,1531277205459083284),(1047,9408839395470833500310),(1048,3383679),(1051,572016530666463257),(1053,12544222866021097775177),(1054,119302649348120),(1056,1117016417478754461),(1057,178283314408939000453610389508),(1058,8194355942810935578127153133518870),(1059,38387453493361538668937248),(1060,1121517267924459716),(1062,169882734526524),(1063,17047543934),(1065,35738087587862),(1066,3416405),(1067,75264118746180302954217619),(1068,29319919527907518889558048),(1069,2213847997219260776468),(1071,136349642924065),(1073,3579046688406037037080),(1074,1720444884831944769),(1075,5571209478324951072800),(1076,2629943),(1079,153935990169608),(1080,436895897461628953),(1081,76774168810668620150808601),(1082,122113314174702018139258909),(1083,7933005284632488460420),(1085,1441221704109391904),(1086,136903425523796),(1087,1396185709043785766),(1088,3416373),(1089,7969822186296534294537),(1090,69825498456093),(1091,1724914395571945504),(1092,436884901539848217),(1093,3383655),(1094,8052809881137044388154088483897365),(1097,292768064196624416),(1098,3121509),(1100,1950128462002356249),(1101,7969952819276588228756),(1102,170978420686877),(1103,4685887361626099040294),(1104,9187433413538822389784),(1106,1855518784765788192),(1107,4685765761686709780512),(1108,549492485215731741),(1109,65288783381671362859958405),(1110,19647332181198188725927944),(1111,864776896872185889),(1112,29319919473868721810046984),(1113,3137847),(1114,4686022485557972975654),(1117,3449129),(1118,210015244501057),(1121,7969952819276588228761),(1122,229256362557500),(1123,1711563578248929325),(1125,13134536697924198768681),(1126,38387896215219308503482400),(1128,69825498677328),(1129,2810167),(1130,10920927384338698674214),(1131,1396185707835727910),(1132,208915732856892),(1133,69825498333222),(1134,1531274456545656883),(1136,19647332235247982129446932),(1137,572015431154835485),(1139,4501491978483175751712),(1140,463918595274252313),(1142,69825498357798),(1143,12544240884268099321929),(1144,11806353092076256960529),(1148,139654687866944),(1149,136902083592256),(1151,67103352950413652806238343),(1152,292754868647698440),(1153,292766964483596310),(1154,208913383972924),(1157,32644723813294625893433412),(1158,7969822190145161560199),(1160,2941239),(1161,15089819494548301324294),(1162,2287567419519688425480),(1163,3394583749617892139028),(1166,27808430166941764950343700),(1167,1261030437799796743),(1175,572007734573498400),(1178,10920927384338228887560),(1179,208913383784499),(1180,197366498344998),(1181,1585320401457291329),(1182,136904231075936),(1183,170428664815654),(1186,2398355979149968146454),(1189,139654687866976),(1190,9002984003701568995476),(1191,1441187618107924505),(1192,210015244443713),(1193,3210003713942310035476),(1194,571992889354297352),(1195,13134536681430517702697),(1198,9076811514592278274246),(1200,10920927384338698674184),(1202,170430141308966),(1203,122408425186410819356295234),(1205,9408852906269715513494),(1206,12101501001654058950673),(1207,4686022494356817879087),(1208,14362534021),(1209,16644841598),(1210,9371617095063800545304),(1213,9408812373322977894601),(1215,720662261773959301),(1220,4685909895569302102041),(1223,436899197472735254),(1226,208913383825467),(1227,14020966698481915109408),(1230,169328817643540),(1231,1396172513494868009),(1234,572010481137696790),(1235,73752777022235678772707524),(1236,170427591024662),(1238,170430141308981),(1239,10330613566177009647636),(1240,1711423389912408109),(1243,1612345298225864751),(1245,604182447060917304153515196564),(1246,13134568225872584286281),(1250,8117540287063193264261),(1253,175926223003680),(1254,614083548268930287712825688198),(1255,1333088032240345093),(1257,175926222913568),(1259,9408960992110882447510),(1260,9002984002601856114836),(1261,9408879927867479834831),(1262,269902968788186869195566759980),(1263,13134545706772720951337),(1264,1932114065640620064),(1265,10957937993567776972841),(1266,923325895078453384),(1268,35737684983840),(1269,11806353092076257116189),(1271,175928370536496),(1275,4685936921012739637289),(1276,175926223011865),(1278,27717001310),(1279,8302007728900203028615),(1280,7969714099905612644361),(1282,2695489),(1286,1585388571379499040),(1288,9076798003793396162710),(1290,292768064196575254),(1291,7969880750134456926341),(1293,1441187619047645216),(1295,238050777505840),(1297,1878054376632254524),(1299,1878051625705553965),(1302,2693517391279912386585),(1304,12986944727637813633041),(1305,1396172513494843433),(1306,4685864846377076596744),(1309,616561847453757594453954560153),(1311,15385039471619370270793),(1314,1711427238203236405),(1316,1603338098971279396),(1317,115464222261428487545389103),(1318,864770299802419233),(1320,15385039474368149200949),(1321,136899398729752),(1322,17114792000),(1323,136904633729126),(1324,16644841536),(1326,17114792032),(1327,16644030560),(1328,16710893632),(1329,262471398990104467996261335084),(1330,423386198090915860),(1331,9150490372056506474512),(1334,11474338740140002156585),(1335,1892424),(1338,1387137825644060713),(1339,9150274191577006022788),(1340,702645111263600673),(1341,1480744659223180397313852478398470),(1342,1035911479930707992),(1345,1031444175731146949),(1346,1035951066040311847),(1347,2150158270771006118245676664365097),(1348,1010191112170163810792387452994),(1349,1441187618040913952),(1351,1878060425154437188),(1354,13023815693936053395461),(1355,1261025489527685125),(1356,4949474987839121394242693149343949),(1357,123314344747336098625716290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753631,get4 s2753631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ea0b0c17502c1 0xb44179871d0906 0x1aa2195c7ef02eb 0xcac173432f8906) (w 0xba404e42e78372 0x1ba42c183e3062e 0x17ac409868909ae 0x61c0da871d021e)) (q (w 0x53436d86d30db2 0x114c408831d05ea 0x11ec25a84290f5e 0x5d41a283a50f76) (w 0xd408a83370ada 0x27608087e70372 0x1ebc22988770861 0x5d63ce812f0e76))) (q (q (w 0xba61a383e50f49 0x5d42a385530519 0x3cc23e819f05d2 0x185414d871d0196) (w 0x1eec0dc811506ca 0x71a0bac03502c2 0x294233805b0ace 0x104443b839d0542)) (q (w 0x4bc17487af08a6 0x1c743ce847d033e 0x132c06580fd01e6 0x5843dd873b0372) (w 0x7b411586e9006a 0xb9c27287ef013a 0x4bc3ce405b817e 0x11f421f40a5825a)))) (q (q (q (w 0x5340d684530e3a 0x16c25a8197028e 0x5843dd81b9022a 0x1ba40ba8035014a) (w 0x16e17387ef013a 0x306236847d0181 0x11a20cbc34709c5 0x16e440f81150c76)) (q (w 0x2040d6879d0802 0x65c3d7845308c2 0x7340f6822f00b6 0x294010811502ea) (w 0x2740b087bb0182 0xb9c27280350fde 0x16e37481b9017e 0x30402d82d10375))) (q (q (w 0x1fbc04e81610f76 0x2fc17384e5006a 0x10a43d7405b8372 0x1eec02d81b508c2) (w 0x1fbc173809d02c2 0x16840dc8035022a 0xbc4218405b8b3a 0x276097814d00a6)) (q (w 0xf942698a1f0d19 0x128c3d781a9017f 0x14404088290dd2 0x9bc05f405180fa) (w 0x2060c382c50f0e 0x1c7205fc2e310b1 0x20405f86e90356 0x2063c38303030e))))) (q (q (q (q (w 0x1a640bd8639054d 0xef41178a4902c6 0x1f6c01881ed0682 0x142428783970fc6) (w 0x128c3b780810f5e 0x1fa4001800b085a 0x5242b2809d0572 0x1e1c0e6812f00a2)) (q (w 0x48c42988448063 0x199431484070662 0x20418184b30952 0x1ebc3f183af03ee) (w 0xdfc43b83810d66 0xfa4151803106ce 0x4d411683370a8e 0xf4001800b0fce))) (q (q (w 0x159404e82c50fd2 0x1e1c0288149030e 0x23c43744031825e 0x1a3438e86390356) (w 0xc0c0c3893b017e 0xc62a980308103 0xc441784a30101 0x16c3c380510292)) (q (w 0x159404e82c5025e 0x1dbc4174031806a 0x14615e83f913b2 0x6c42f9853d0b85) (w 0x9bc0398303042e 0xa8c0fb86e9039a 0x154c1b387e3036e 0x190420888ff0a8e)))) (q (q (q (w 0x8b4261805912d6 0x4bc0018787026a 0x1662b2809d058a 0x1643e8847b0061) (w 0x4bc02d80510f76 0x27943744031806a 0x18e44f788f11052 0x24ec05f868d0e3a)) (q (w 0x664181847b0102 0x1463b784a30f0e 0x11ec49d83690d09 0x157c14d87db039a) (w 0x128c0288021058a 0x7341b440518f0e 0xae42af829b0fb6 0x86453d85ca80b3))) (q (q (w 0xc0c05f81bd055e 0x1f6c28287e303ee 0x159401e813506d2 0x189c342847b0332) (w 0x1a0c445868d0bfa 0x9a040c7871276 0xabc09185a7139e 0xc0c4f78607041a)) (q (w 0x265402c80210102 0x189c2fe88551026 0x24ec34686850c72 0x1f9c3c3833708f6) (w 0x16b403b4027807a 0x171c1c78a310036 0x1a1434e81d109c2 0xda43f186010c92)))))) (q (q (q (q (q (w 0xd9c1c0875f068e 0x151c17684350fb6 0x11ec01e87e7066e 0x5bc07380d48037) (w 0x1c7405782e30122 0x28c41cd86e90356 0x11ec3f3833708f2 0x164519802080ef)) (q (w 0x1dc34686850c4e 0x14c02b87e3028e 0x9d42a984350702 0xa6c0e6801b053e) (w 0x11ec097803d026a 0x1a2431787f88037 0x187c312880b1026 0x8c10a405388f6))) (q (q (w 0xabc09184cf00da 0x141439387da80af 0x7dc0f887e30b56 0x181c31988bb00ae) (w 0x11e40ab87f90caa 0xfb40cc80530606 0x265401e87e710aa 0x10a029c47b1026)) (q (w 0x1fec41d83430176 0xc8c30382e30c52 0x1a1c31c864b13de 0xfb44ca80530d1a) (w 0xf419b88551026 0x1f9c0cc830308f6 0x272c0ee89ee8087 0xb1402186310d0a)))) (q (q (q (w 0x12cc25483030036 0x4d419b8199004e 0x1e1c23d85650fce 0x1f4421e87bb00a2) (w 0xd401884530882 0x14e4462401b80b6 0x9e19182110c62 0x1c72018c4bb00b5)) (q (w 0x1f4a021c56d065e 0xc43f740518976 0x1f4a018c59d0b42 0x82029c5a30b32) (w 0x1454010405780fe 0x141c096885680b3 0x104c4ce405b888a 0xfda036c8811026))) (q (q (w 0x3fc06d40779532 0x20628787c880ff 0x3d422a812303a5 0xcdc15f88ed0556) (w 0x9dc2d087e7063e 0x1b6c2e08627062e 0x24601882d71022 0x2441f784d10f5d)) (q (w 0x20b42c1803d0f8a 0x204c34481ad0f46 0x1b4c36c871d10aa 0x1f9c18b8811104a) (w 0xc406584b50b42 0x155201ec47b0ada 0x64437f409187a2 0x664201409d8332))))) (q (q (q (q (w 0x1b740d386e4815f 0x68c0d486fe8177 0x1c740cd8706817f 0xb3c09b86608183) (w 0xa40ea82770c46 0x167c39d40d58c5a 0x167c3ce40db8672 0x145406a802081cf)) (q (w 0x196c06d867d0682 0x35619c873b0a0e 0x1bba07ac5a10f39 0xce206ac33901aa) (w 0x165439f41158d72 0x16840618724825f 0x45406a80db0cfa 0xce439d85070cb6))) (q (q (w 0x143419c873b025e 0x167c33e40c38f3a 0x36e28b802081ab 0xeca05dc0bf0175) (w 0x6ac3b040bf8a0e 0x4be15e870c822b 0xea0a6c56502fd 0x120c062403b8106)) (q (w 0x58628d86a482af 0x520b1c19113a5 0x14bc4b740158186 0x5fe15e82fc82eb) (w 0x9320cbc51b13b9 0x15b4525419f84a6 0x6c60d5849a8347 0x277203bc55b00ed)))) (q (q (q (w 0x15ec14441b5847a 0x23c27086bb137a 0x1a84326820f0042 0x1ffc524866d0cee) (w 0xd1c1f584fb0ce6 0x6de2888020811f 0x820dcc50b0041 0x22c01041bb8566)) (q (w 0x21e04380208117 0x820dec1e50041 0x82c10440218576 0x7461058204838f) (w 0xb1a0e9c20b03d9 0xb742cb41dd8416 0x1dfc287877683cb 0x81603287b883db))) (q (q (w 0x194c2ca875b0cad 0x28ec322847b0b42 0xea4061833d073e 0x167c33e81350dde) (w 0x165432b42098f3a 0x21c42d086528417 0x1e7406a82090cc6 0x83616e892e81ab)) (q (w 0x195c2d08653034e 0x19f4424846d0b2a 0x30c212810d09da 0x198c06a864507f2) (w 0x231c27540c38412 0x1e7206ac21d0432 0x3d432940c38186 0x11fc294881481eb))))))) (q (q (q (q (q (q (w 0x15a4105410d87c2 0x19f407a82090cc6 0x30c32c80e781ce 0x39c3ce40c38f3a) (w 0x195c00a875a81cf 0x16842ca867d0ca6 0x39c32c80c30b3e 0x6cc05a40158f3a)) (q (w 0x7414740e78126 0xa8a00ec0df0276 0x16843c140f5857a 0x82625a89888367) (w 0x82e28385a10f01 0x2352107ca510fa1 0x862102c935040a 0x19242fa8065009a))) (q (q (w 0x11bc161828a809b 0xf841e28279066a 0x25841c9838f0c0e 0x169c0df81d5068e) (w 0x19620580d701d2 0x75413c83a70515 0x232c26f8502842b 0x1a2c1a386170d2a)) (q (w 0xd41b587e30ace 0x85410281ef06ce 0x35c07485f505ba 0x7be19b87e70816) (w 0x19ac30b842311dd 0x11bc1ba89df0d2a 0x6fc323838b03de 0x75402680650816)))) (q (q (q (w 0x17d432482dd068e 0xa2a032c3370fce 0x19ac2e0869512ae 0xcd423784070cde) (w 0x1941c683a307ba 0x192416e804d037e 0x7541a387e7066e 0x136107840b01d2)) (q (w 0xff2032c47b1489 0xfe44d341bf8982 0x112c474870683df 0x156c0f787c50fc6) (w 0x111c3d7849306b6 0x2c20f7c1b70892 0x7ba027c0b5009e 0x4240e241ef8a0a))) (q (q (w 0xb241828238838b 0x83e31089c4840b 0x83c3ae84910af1 0x56c064420f8b66) (w 0x85618186808193 0x109a10bc1210c45 0x6f414d421d86ba 0x221c2c641018202)) (q (w 0xae017802a845b 0x142017c129011d 0x1e143d640518b2a 0x1f42047c2690c0e) (w 0x1704345405180a2 0x8e63ff89bc845f 0x4c00780090029 0x15c04380c28013))))) (q (q (q (q (w 0x4e02887be801f 0x103c16880cb0239 0x21541a080b31446 0x3400a405788f6) (w 0x22aa003c011000e 0x6bc0c7400d835a 0x204c48284088023 0x193a059c47b10aa)) (q (w 0x9141aa40c38356 0xa64103411d85da 0x4dc2f681e0831f 0x18a2075c9cf01d6) (w 0x4de399847909e2 0x786513835300c9 0x582103c3b902c1 0x5862c18581090a))) (q (q (w 0x81a122c27714e9 0x11ec0328a23132a 0x26ba032c2dd1026 0xcdc2d380e10226) (w 0x81e16e86b081c3 0x1f3a126c0710c19 0x2762112c225032e 0xaf41fc843d020a)) (q (w 0x9e60d383c884a7 0x562144c199115d 0x2f60c28183017a 0x97e12f83190c05) (w 0x2f2145c123099d 0x133436d82510bd6 0x2f6111852f04be 0x12c41ee852d108d)))) (q (q (q (w 0x3b616e80ec8447 0xb7413b81190a81 0x11ec2418863034e 0x97e44683b084a3) (w 0x97c08883f10b7d 0x175c34484f10caa 0xb742e486330c6e 0x226c3594111834e)) (q (w 0x3344bd820f0b0a 0x97e00383f90872 0x1b6432806d0da5 0xa3631882dd06b1) (w 0x136265841f0099 0x235a147c1ab0bfd 0x8bc34c429b83ee 0x1f4c2b6806c845f))) (q (q (w 0x155c2ca84a30b3e 0xb741fc81030876 0x944236887d000e 0x12f4112816080db) (w 0x91445e81a30ada 0x204c31786db127a 0x202c3138a6d1102 0xb740fb893f0c3e)) (q (w 0x16428387cb0f1e 0x1b4128848508ea 0xeec19d406d8b3e 0x217c185883702da) (w 0xb74383879b0fce 0x1b412881650ada 0x94403687d112e6 0x68c40787068347)))))) (q (q (q (q (q (w 0x6540b641a380da 0x8ac0bb42258dd2 0x13c0588143014e 0x13c4e6809713ca) (w 0x294112831f012e 0x1fbc04c856d0616 0x128c26084c3037e 0x137422081af05ba)) (q (w 0x68c027c441035e 0x1b423682510fa2 0x3043f38048814f 0x25cc03680a70e3a) (w 0x2c603682510fa2 0x1142c883d30ae9 0x18bc2f388310306 0x1ff406980e502ce))) (q (q (w 0x128c0c6830b0d6e 0x2c409a82db0fce 0x1b4053871d0912 0x1240c384dc808b) (w 0x11043f3846d008a 0x1c7412887d10162 0x1f444b9806d014e 0x1bd2022c25100da)) (q (w 0x1142d0877d0ba2 0x1de423d877c8093 0x29e1eb80ac80db 0x4e42be8a8f0ba9) (w 0x2a0c3bf811910b6 0x131426383410196 0x40c42481c304f2 0x11b43c4878100da)))) (q (q (q (w 0x1ef2056c0070a0e 0x168405640b188f6 0x2b6024804514a6 0x12405680530ef9) (w 0x17443e84049808a 0x1e1c2e780490e0e 0x180a024c049008a 0x168c0244053897a)) (q (w 0x1242cf80450f0e 0x21e04380a48093 0x5440a5812d001d 0x2b60248045057e) (w 0xf344ef857d045d 0x113c05283788183 0x1674369872081a7 0x34c31582d10522))) (q (q (w 0x1f6c05680c10fc6 0xd8420a855b0682 0xfe43c680ff035a 0x11ec24187bb0e3a) (w 0x4d4236841f0fa2 0x2b602287870092 0x2b6056804514b1 0x2b42d084830ef9)) (q (w 0x1b5c03640c1808a 0x11423680c10e22 0x167c02480ad0b42 0x21344ce4045815a) (w 0x126424880088093 0xb5c17285b4815b 0x83c24c80088183 0x1c21c825f0b66))))) (q (q (q (q (w 0x1c1c2e885ce81a7 0x22243c341438fa2 0x5de022820882cf 0x1a3426a83ad09b5) (w 0x176c2ee88130c6e 0x12a408841838baa 0x11426a82990606 0x4460d3879b0fce)) (q (w 0xb7408881c90d19 0x50c3d787d10f0e 0x5dc3c341118e0e 0x59c38e80d30fde) (w 0x34c43887ba81a7 0x1f4438381110f0e 0x1c0b540d38286 0x50e00382cc8223))) (q (q (w 0x6c2081c0070205 0x1c03f4167800e 0x1fe52c80d2800f 0x1b32024c56d0091) (w 0x166c3f788d91132 0xb7438380d3008a 0x2784312407f80fe 0x1c72069c317133e)) (q (w 0x1fba0b5c7d10fae 0x1e1c2d1816b14aa 0x15c451385f082d7 0x48c0fd863101ca) (w 0x1fcc10a88a9024e 0x114181890302e2 0x9dc16d879b0fce 0x3960b5871d0342)))) (q (q (q (w 0x1c743f388e312e5 0x1f8c07287d102d6 0x5c61ee823281cb 0x1fca0bbc1b901c9) (w 0x1f6c34588810c62 0x39438e82db0a0a 0x24ba072c16b02ee 0x3c4007416b831a)) (q (w 0x32078c14f0296 0x3c409680a5001e 0x1fc09a80ec801b 0x3e0cc80e502ca) (w 0x2d40a380930149 0xf94374808b0127 0x10f43dd803d11a2 0x3940d687af008a))) (q (q (w 0x6b4006403d80fe 0x173a006c07f01ca 0x4d4160800d007a 0x1f8a01ec78700fe) (w 0x59a01ec03d0e16 0x173a076c4a10802 0x19201ec787007a 0x18c40fd8a2714a2)) (q (w 0x9dc18183231126 0xf2032c2dd0332 0x1f8c0228065001e 0x32007c7d1007a) (w 0x1e1c03f81350582 0x1f4446d87ee801b 0x110c00681f704ee 0x29543f1807f001e)))))))) (q (q (q (q (q (q (q (w 0xf6093828a801f 0xf44098a270d35 0x238401181fb0c62 0xe44498a151436) (w 0x9dc0cc830305ba 0x1f443f3879b008a 0x27a2007c00f0fc6 0x27fa011c19903ee)) (q (w 0xb7402440398882 0x110402281490196 0x29403f80e5035e 0x654374808b01ce) (w 0x11040068045041a 0x364b980e500fe 0x168c0074049801e 0x1b34313829a80cb))) (q (q (w 0x166c16e87ef11b2 0x11402480650f0e 0x6e4007c00f0fc6 0x124026807e8093) (w 0x352026c7d10f5e 0xaac135810f1402 0x17f42e087ff1026 0xf9436d86d30c4e)) (q (w 0x7544688811062e 0x1f6c2ce87ef04ee 0x11407f843d0a0a 0x3940d6800f0fce) (w 0x1f44024878700fe 0x11542c140658f5e 0x1b4c42a881307da 0x20442b681f507ba)))) (q (q (q (w 0x173c13b88db11a2 0x1943dd87e7008a 0x1ebc3e880490f0e 0xb741fa828c80cb) (w 0x1fc21e85050fb6 0x12403287d1001e 0x13428287da8093 0x19400780490f76)) (q (w 0x742006c00d0093 0x1361ed855104ba 0x21041be84c10f2e 0x168c3c3800d009e) (w 0x39403f80490882 0x360078509001e 0x86a007c3410e51 0x1082024c1f3033e))) (q (q (w 0x13e18282dd040e 0x1b2411a800513ad 0x10ec0a6855707f2 0x1c2c3c040658a0e) (w 0x16843c480590a0e 0x98c0cc80d280ff 0x34c01187e481a7 0x8e02c807f0a0e)) (q (w 0x164011804f14c1 0x342ca80231296 0x7bc359400d808a 0x79409c402380ee) (w 0x1b543ef824e808b 0xcfc255867f0736 0x18fa03bc36d034e 0x90400e84f704f6))))) (q (q (q (q (w 0x15b413b82ad0622 0x180a00ec58b1026 0x263c40c82e501b2 0x15b409089530272) (w 0xeac1878315095a 0x189433c811e80ff 0x9042d5863f0b4e 0x33c0ff86c10c22)) (q (w 0x12b42b6827701be 0x34e1d5830f062a 0x102022c1a70089 0x17c3ef839b08fe) (w 0xca440186c307be 0x1e1c006825a80bf 0x96445985cc81ab 0x94488824681b3))) (q (q (w 0x20e0418a76804b 0x354006870f0f89 0x782072c0d50332 0xb74409866714a2) (w 0x39e23d82d901d2 0x189c36d895112e5 0x1f4400687c5135a 0x1bf206ac0d501ca)) (q (w 0x210c09e40e5806a 0x1b0c3ef8a8881e3 0x48408d839506ae 0x4342da40ff84ee) (w 0x37c06784cf00ee 0x254c1ca82b110a6 0x69c16e82770242 0x1040c180f080ef)))) (q (q (q (w 0xb741b9833308fe 0x1842020c1a7131e 0x7640fe852b03c6 0x180430184cf0d56) (w 0x3c627082770cfe 0x76436686270da1 0x11fc29282b7148a 0x21cc3f2410d84ee)) (q (w 0x23c03c81ce8237 0x17d42e382f70d8a 0x169c19686310c3e 0x9dc0ef81f701ce) (w 0x35c43882dd07d6 0x340a0407981d2 0x167c06a408f81aa 0x39e1b6841c81af))) (q (q (w 0x202414384f905fd 0x1b6400e40e9895a 0x19e42e986110c4e 0x1db4074867b0ce6) (w 0x15b425686050242 0x1e0c3b9836d003b 0x1e2406a85070f02 0x1ea093c77d011e)) (q (w 0x694120813b03b6 0xdcc36085d30c22 0x1814074830f00fe 0x4841d580d3003a) (w 0x1ddc287877f04ee 0x1e0c3c4856d024e 0x16843be87730f02 0x23c06a85070b2a)))))) (q (q (q (q (q (w 0x3fa00ec0d50b3e 0xdb403b81a7131e 0xcdc3f287eb0fa6 0x38c00e40778242) (w 0x190c00e407b811e 0x17c1f3407f811e 0x1804078865f0d86 0x2402083c3021a)) (q (w 0xc0444d83fb0fba 0x37c067844d0a1e 0x214c108871f0196 0x184c022898f0f62) (w 0x9dc0908077034e 0x1f943f582dd0aae 0x1ec03f87bd0fa6 0x165400e8507066e))) (q (q (w 0x7604780d50b3e 0x74402820b01a9 0x143c3bf4041811e 0x1ddc3c081210c46) (w 0x35428380410b42 0x354530801d011e 0x11600e82630083 0x1d4022836d1469)) (q (w 0x11600e8041011e 0x167c3d382050101 0x10402285d104c6 0x295a020c0d5003a) (w 0x104022c0d50a0e 0x23c474804480bf 0x1f72022c041003a 0x165403bc7b10a1e)))) (q (q (q (w 0x114020808f042e 0x7602f801d01aa 0x39410580e711f1 0x10606a800d003a) (w 0x1ad428384bb0fc9 0x39402086bd01aa 0x3542ca800d003a 0x11602c80d48083)) (q (w 0x182401280670249 0x8f410c82d70182 0x3641a881d5079a 0x7b40fb89f713c6) (w 0xcdc0d9820b11f2 0x1684006801d01ca 0x98c3f2402581aa 0x7a02fc0d50a0e))) (q (q (w 0xfd40c586990bea 0x1dc0ea868b0256 0x17c0fb81310fd6 0x34072802505ba) (w 0x114020801d107a 0x1ef200fc0d50b2a 0x35428387b70262 0x11400f87790b2a)) (q (w 0x4a00fc0d50b42 0x35400f80258b3e 0x104012401f801a 0x23e2012c0d5001a) (w 0x39406a85950692 0x10600f800d003a 0x17c02787eb00f1 0x11416c8025066e))))) (q (q (q (q (w 0x3400e80e508f6 0x3540208595003e 0x3400e80e500a2 0x1364314400d81ae) (w 0x76240847312ce 0x11fc54d401f8342 0x1062d186f4804b 0x52022c0330169)) (q (w 0x1d44aa404f80fa 0x162426585a480a3 0x19e171816a80bf 0x11b43e888010e3a) (w 0x17c01a800d0b76 0x73407a405f8f0e 0x12ec02f407784ea 0xc4383405f8e0e))) (q (q (w 0x20ba02fc00d00be 0x94c10e876f014a 0x34072878d07f2 0x161c543832680f3) (w 0x18bc34182211396 0x1f842578199131e 0x4a420f83370026 0x1e1c4b980138606)) (q (w 0x143c3f387af0062 0x202c02a407b801a 0x1fbc03d807880ab 0x17e383805f036e) (w 0x1e614180f90539 0x1ee00681bb0389 0x1e203ec89d0f25 0x1da44524079801a)))) (q (q (q (w 0x1ebc03a86ce80ff 0x1f440d3850f036e 0x924006805f1002 0xab403b82928103) (w 0x174c2ec880b0bf2 0x64c09e800d03ee 0x1f4408480750232 0x3438e82f31002)) (q (w 0x6dc04087870492 0x143c02f871d0f5e 0x1a34506853280ef 0x4f42c785dd0682) (w 0x20600681190326 0x7dc0ce8a2d0f5d 0xa6425387d8811f 0x3ac2df85fb0d12))) (q (q (w 0x1d419b813f00d2 0x1a600681f7033a 0x8dc1f2860f04e5 0xa4c10d84db003a) (w 0x20c42fc868d0092 0x174c2ec85dd1116 0x7dc0ce8075066e 0x74034813c803b)) (q (w 0x76241819d00ea 0x13f42de836b0e8d 0xa4c29e82370b5a 0x202c44585f9055a) (w 0x174c2ec8313061a 0x46434f89150142 0x1f9c272808f003a 0x17c03b819d00ea))))))) (q (q (q (q (q (q (w 0x6dc28787af03ee 0x239a00ec7c50492 0xf442448457036a 0x624497881b115a) (w 0xcdc171819b060a 0x1f9c52c856d03ee 0x13944b987af00ea 0x1dc28781b700be)) (q (w 0x1263e2801d0fa2 0x105c1ff814312b9 0x159c35682a50046 0x1f4421b80490fc6) (w 0xbb43e283f9003a 0x23a4124401d801a 0x17c00e87af036e 0x12d425b401d8a1e))) (q (q (w 0x178405e84648047 0x11fc238802505aa 0x12d418586c70046 0x143400e40258ada) (w 0x1264428714803b 0x17e00682c50e0d 0x743dd84a50fdd 0x9bc28f8a3080d3)) (q (w 0x15c01d407780e6 0xa0c15480150c3e 0xbb4151801b04ea 0x3f400e87bb0996) (w 0xaa201dc00d0356 0x18c44058813126e 0xec16883230c5e 0x1eec23d81990606)))) (q (q (q (w 0x14e42e1403b803a 0x1fcc45480578c5e 0xc8a047c2e30606 0x68417188a900ae) (w 0x286047871c80af 0x14c400440b58076 0x574088814513ca 0x16dc06481ab01da)) (q (w 0x54050800d0802 0xa5c14a80a50036 0x1ba405a81e903d6 0x7dc28787af00ee) (w 0x1eec282847b0fc6 0x6dc00e80690aca 0x18d4191401b801a 0x8640cc83030bf2))) (q (q (w 0x51c0aa805d05a2 0x7ac1bb80a5002a 0x3f401d81ab039a 0x1ba43ad87ef05da) (w 0x1eec23d87af00ee 0x7dc050800d003a 0x6c28785050fc6 0x6e38387c5036e)) (q (w 0xee38380310f0d 0x1eea00dc00d0036 0xec00d801d0382 0x11ec3dd401b801a) (w 0x7f44a2403b803a 0x245c1cd82271226 0x464181873310a6 0x69c26a873d078e))))) (q (q (q (q (w 0x92c037890080bb 0x1fea034c01b034e 0x187c32e88551026 0x1cf40d387930e66) (w 0x1cf426a83c700d2 0x1f9c01d824b034e 0x6c0db801d0f76 0xc1a034c385066e)) (q (w 0x247c0708995132e 0x2a5431c85dd1026 0x1be0d3868d0d0a 0x1bc03481170f5d) (w 0xec3f3801d0f76 0x1a600d8337036e 0x1e1c2e7803b020d 0x15dc38987e280df))) (q (q (w 0x15cc22d81970a0a 0x15fc2c1824305d6 0x5943f384e50ada 0x189c00e87bb0076) (w 0x20c434288130d1a 0x6dc034806f0d06 0x173c00683370036 0x18fa01dc0690f0e)) (q (w 0xbec11d81130032 0x4e409f87e30602 0x175428489eb129e 0x5bc1c486310c3e) (w 0x743dd82e30166 0x93200cc19d0fce 0xc0411d811305de 0x27ac4a78139027e)))) (q (q (q (w 0x2cc0b786310baa 0x1eec00c87af05c6 0x10a00cc19d003a 0x6452a40698076) (w 0xec38e813501ba 0x1a43f783370036 0x187200cc01d0f76 0x237200dc1390d26)) (q (w 0xee31888a710aa 0x5200cc50d0031 0x3f40d5890d0bca 0xc41444069801a) (w 0x1a4526406f801a 0xc4222805b00de 0x1eea037c00d050a 0x6400e87b50b3e))) (q (q (w 0x2860068108803b 0x3e2059c00d01e5 0x3408540b5801a 0x3060068282817b) (w 0xaf2064c00d0569 0x3445040cb801a 0x34e0068426819f 0x14ca06ac00d0865)) (q (w 0x3400040d7801a 0xa600680288003 0x16e206cc00d0ab1 0x341db40dd801a) (w 0x38600685ba81bf 0x25d205bc00d016d 0x3440040e3801a 0x3a600682f881cf)))))) (q (q (q (q (q (w 0x5fa075c00d0635 0x3433840ed801a 0x3ce00686ca81e3 0x4ba016c00d0059) (w 0x3437840f5801a 0x3fe006828481f3 0x41207ec00d01f9 0x341794105801a)) (q (w 0x4260068280820f 0xc2010c00d0041 0x341624031801a 0x43600681bc8217) (w 0x42080c00d0201 0x3408e4011801a 0x3600682528227 0x1bfc08bc59f0e0d))) (q (q (w 0x6428687d0823b 0x128c4fe862e824b 0x123c37484dd0dee 0x2cc22081af051e) (w 0x1e1c182812d0706 0x45402740b38062 0x1062027c0fd0292 0x25fc0524115832a)) (q (w 0x582027c083009e 0x9f431c88130642 0x22d416886db0da6 0x123c251817d0a92) (w 0xf5c05580a3085a 0x56c0a4811104c2 0x37409681c70226 0x1ba4027800b0182)))) (q (q (q (w 0x11042728231022a 0xc142b685890f5e 0x6bc018859f0f0e 0x121c033400b81fa) (w 0x2c041c71d009f 0x13d42b681890a5e 0x143c018878703ee 0x2e2cf89730b3e)) (q (w 0x2ae07281f70401 0x15206ec59f12e5 0x2ac06e405583ee 0x740db81250016) (w 0x762cf87868017 0x47401881250016 0x141c3e8400b8032 0x6600580190f96))) (q (q (w 0x64005859f0491 0x6601e827e8017 0xc1439888690b5d 0x14b41cd8465007b) (w 0x2ae24284750a5e 0x148442980610de5 0x4640c889550036 0x6e055830503ee)) (q (w 0x18609a809d1201 0x6442d481fb09d1 0x255206ec3050232 0xb84068824d0ed6) (w 0x24bc48b81631396 0x1eba068c3050322 0x6dc0fb850f00a2 0x2e00581250b3e))))) (q (q (q (q (w 0x174c53184bd079d 0x21bc42981f104d2 0x14608c895507b2 0x4942cf800b0491) (w 0x2e092859f12e6 0x7ec3b58a631239 0x4942cf8a588227 0x24e429a400b8016)) (q (w 0x207208ec2cb0a72 0xfac3b5811306e2 0x21c0a541138242 0x110407e81af0022) (w 0x1d6c3c340118216 0x21e38380e108da 0xb4080817302a1 0xfe406580db0d92))) (q (q (w 0x2c070843d020a 0x1f4404380e4805b 0x11c439740878f76 0x177c13881590152) (w 0x6142d882290c16 0x17ac43d87991352 0x1b6c170862f0c4e 0x22a44d28853079e)) (q (w 0x46425a88110046 0x69c2b687e7060a 0x21c3c3800b0052 0xac02240238fa2) (w 0xfe406586c9129a 0x52022c00b0142 0x1bd2043c0b5017a 0x42c01640a98052)))) (q (q (q (w 0xa3c00b80a4805b 0xc2413686e90032 0x18e4313881305be 0x20441e586db0da6) (w 0xcdc07e856d08f6 0x1f6c18287d10fce 0x20c005870701b6 0x9200bc7d10332)) (q (w 0x664012c3050446 0x31c39b408382ca 0x35205ac0830fc6 0xcdc05a40bd85a2) (w 0x2d625a83050fce 0x1b1c3428537147d 0x2d438e847d018a 0x2d600587db080a))) (q (q (w 0x31616f8a0512d9 0x14dc342834d0c51 0x206c46684d505a6 0x35623e83050f22) (w 0x1a141a6862710fd 0x7e00f89670d1a 0x7c43a82d30075 0x7dc111852f01aa)) (q (w 0x11f41a383050742 0x1ebc0cc80b4803f 0x5e3e88023002e 0x5c3e8847b0411) (w 0x5e3e287870046 0x35c0bd810d0e71 0x1eec050807b01b2 0x1cdc0a9846d08f6))))))))) (q (q (q (q (q (q (q (w 0x12d408c8317134a 0x41c01887070326 0xa62011c7d10016 0x10a01dc3910d2e) (w 0x1f4401487d10046 0x5c01887070f8a 0x8e02c80178016 0x5b4369857d0471)) (q (w 0x10e182856d117a 0x298c1b583c71215 0x138416a82e10afa 0x202c06e407b868e) (w 0x239c31786330a4e 0xc14021807b0646 0x10e0c8856d02ea 0x2fa03dc0bd0ccd))) (q (q (w 0x1b2205ac10303ce 0x3241fc843b0142 0x144c00b40bd8016 0x5440b980ea817f) (w 0xa401586f901fe 0x28407a80bf017a 0x10ec1fc80230192 0x1bb206ac00b002e)) (q (w 0x35e01486f5110a 0x35405f80490eed 0x1206ac0170b42 0x24ba002c01701fe) (w 0x54401486f50176 0x3ac1688173008a 0x11b401583d5000a 0x28407a80bd0d46)))) (q (q (q (w 0xfe42b080230192 0x3541c280170876 0x79c0c040058016 0x2d406b802b81c2) (w 0x2c00b80230b12 0x168406a8385000a 0x117c1574005802e 0x10bc215810f06ce)) (q (w 0x220c291404583ee 0x9bc0d483050a42 0x12407e80690dc6 0x1be422280ff00b6) (w 0x2fc3bb87ab0052 0x2c00b80230a0e 0x1c1404e80248093 0xa4283870302ca))) (q (q (w 0x9600580170046 0x943768a79003d 0x1bd438087050e06 0x3fc0148337019e) (w 0x1401180170a0e 0x20a00fc00b0092 0x15b419b81890a3a 0x1b9c1a380c48107)) (q (w 0x141c04187d50f6e 0x11141c2805b00d2 0x1d5437040838016 0x1a4041806f00da) (w 0x5c011844500b6 0xcdc012406d870a 0x14024801f00da 0x14011806d0152))))) (q (q (q (q (w 0x96005801f0092 0x55a036c7170eb5 0x1c441a380f90d0a 0x2c036877f0ef2) (w 0x14024801f004a 0x2192002c0170b42 0x11431384a30db6 0x43c18281f7055e)) (q (w 0x3d405683d50ada 0x13842b083f90876 0x141c00287cb0f92 0x7e0058023002e) (w 0x7dc03481150dc9 0x144c3d3805b0616 0x143e5844501fe 0x9601180170a0e))) (q (q (w 0x15b444f853f0ce9 0x1e3c00d811c808b 0x1bfc00f87b50f9a 0x7dc3be8305004a) (w 0x5c28380050f96 0xac05a401b8046 0x121c0fb8044803f 0xb8c3d3801f0f6a)) (q (w 0x1f2c3e485890a26 0x1df401180170a0e 0x2c002801b0e32 0xae171803c804b) (w 0x1c6400b85070f96 0x1df401286ff0036 0x5c2d08023000a 0xd401486fc800b)))) (q (q (q (w 0x2c00287bf0046 0x5e2d180058976 0x2c002859f0fb5 0x1e08580068037) (w 0x1eec497846d01c1 0x1c7402782e3031a 0x142cf80050022 0x1c7423680668023)) (q (w 0x8e00280e701c2 0x43c290826f14cd 0x1f8c04480150292 0x110428480fb0166) (w 0x6bc07e859f060a 0x6fc1bd4025800a 0xd607e859f0186 0x7c42aa85e7013d))) (q (q (w 0x454116862f0a46 0x1ba413786f700e6 0xc140bc8153006a 0x140d780fd0b3e) (w 0x15fc44a89bc806b 0x2c27a8518807b 0x1261be804c808b 0x6fc01c80450fc6)) (q (w 0xb5401a84971082 0x15b41e5844105a2 0x1c7401287af0036 0x167c01187bb009e) (w 0x128c26e4025800a 0x94497816d08da 0x6bc182856d0882 0x8c3dd804f0e3a)))))) (q (q (q (q (q (w 0x292012c0050b3e 0x167c1478035810a 0xf02022c1af01fa 0x6fc04c809706c6) (w 0x142cf804506f6 0x12428c404d8016 0x125c42081bf0072 0x6543748045009a)) (q (w 0x13c38e8441004a 0x142cf80230f76 0x39408b80110016 0xc400e4011800a) (w 0x4600280110082 0x1b6c2bf852501ed 0x187c31380ab1026 0xcdc2b685af0312))) (q (q (w 0x29bc3f1401d860a 0xf2c429801d0047 0x1f9c2b6885f0232 0x1401b87bb070a) (w 0x1452c80db026a 0x149c2748632803b 0x10c0ba803d01a2 0xc1419b856d0036)) (q (w 0x1f8a012c0110232 0x1eec01280398372 0x1ebc3f3800501ce 0x4d442f801b003a) (w 0x95c02940258022 0x5b424484770a4e 0x24bc473807d01de 0x214c012871d05c6)))) (q (q (q (w 0x4409a885f0232 0x1f9c19b801b0ada 0x1ec2ea4025860a 0x1eec1a3805110de) (w 0x77403a87e7066e 0xf609a885f063e 0x3bc0b681f10121 0x1c74171802b00fa)) (q (w 0xf2c429803d01ce 0x6c002885f0232 0xc142b68011026a 0x4400e87af004a) (w 0x5c3c340118036 0x46002859f0022 0x12ec008815f0009 0x1e1c0188706800b))) (q (q (w 0x5e010805e8023 0x26a00dc00b0fb5 0x18bc0b4401d8146 0x12bc13387e114ca) (w 0x2a5c00040218606 0x1f8453285d30172 0x69c09084af0042 0x3840a6849e8043)) (q (w 0x963c6800d005a 0xae07e81ab0125 0x14ac29383871361 0x183c35789b704e2) (w 0x136c1818137064a 0xac38e82e30342 0x5c451886e90116 0x18c432486850d3a))))) (q (q (q (q (w 0x1eec23d834701f2 0x132c06d87af004a 0x5c00d833709ea 0x1f1438387ef0fce) (w 0x143f78a5d000a 0x9605680d8802f 0x105c4dd80c1077d 0x560658087002a)) (q (w 0xfe42d98025019a 0x159401b843901be 0xae00287ef0f8a 0x1894348868900b9) (w 0x9a016c47b0c3e 0x1dac013c52705c2 0x245c429802d0f26 0x11ec0d381190606))) (q (q (w 0x1eec1c287e7066e 0x72c00d80170056 0x1fbc52e800b09ea 0xf94040402b800a) (w 0x24444d4402d80e2 0xb8401683f3136e 0x272c08c89f902c6 0x1ebc3e287e7034e)) (q (w 0xb600b802b0036 0x2a5c3cc81fd0001 0x46418187930272 0x18bc319880b0bae) (w 0x69c19b8405005a 0x1eea000c165002e 0x1f9c19b800100c6 0x5c01581a70f5e)))) (q (q (q (w 0xb8c0d382548003 0x297c00b80010e3a 0x32c0034001800a 0x5e20d8826800f) (w 0x1a3c2be81fb047d 0x263c429807f06ae 0x6643f0882700d6 0xdb427081290606)) (q (w 0x1f9c00d83370057 0xb600080db0f5e 0x1f44003802f0f75 0x1c1c000801b005a) (w 0x1fa003c0db0f5e 0xdb40948303031a 0x1ebc003871d05c6 0xed2003c00101b6))) (q (q (w 0x263c1ab803b06be 0x13840948199095e 0xb600287af083e 0x7f408f88d312c9) (w 0x166c3e88021095e 0x400387ef066e 0xcca017c005080a 0x19e454b87750406)) (q (w 0x187c31286910bb6 0x9c089896508c6 0xc0c0c8812110a6 0xbc3dd87e7066e) (w 0xe4003801b0002 0x1e2d980248003 0x21ba00dc3030ad5 0x843f085d3007e))))))) (q (q (q (q (q (q (w 0x1640004021895e 0x96002894a8003 0x2952013c0050fdd 0x23ec017c0270002) (w 0xba000c0050002 0x1fba000c0010b42 0x143d880050a26 0xde2ca87ba805f)) (q (w 0x1f14003c0070f5d 0x9bc0fb861a8073 0x44201ec1a90002 0x25c40e98109003a) (w 0x6ac04680950292 0x24094803d0dd2 0x20f43d783fb1186 0x1c05080cb0022))) (q (q (w 0x2c00080370072 0x52003c7070046 0x159406680df0396 0x1ebc3e2850907f2) (w 0x2c0178037107a 0x1f4400b80108013 0x1f4401780070012 0xbc2cd802f0b2a)) (q (w 0x2601b87bc800f 0x1fbc2d080210f11 0x400380290f3e 0x1fba008c00b000a) (w 0x460028011004a 0x56000800b0051 0x5600a83370041 0x165452a4007800e)))) (q (q (q (w 0x1e0038011002f 0x4400385950fa1 0x1c2cd8010800f 0x465458000800f) (w 0x1bac034801f0265 0x3b403b8003142e 0x1e40fb80f101d2 0x3fc22887e501e6)) (q (w 0x1c2407187ef0a0e 0x1f4c10f80cb070a 0xe0058001000a 0x76014884f0235) (w 0x143e983850006 0x1c22001c00b0002 0xc3c48031003a 0x1400587d3070a))) (q (q (w 0x3a001c0070002 0x1e341fc80d301da 0x41f2807301ca 0xcdc1c287e3005a) (w 0x1f6c3e886e9015e 0x1a8a007c00b0b2a 0x3943c683f913b6 0x16543f3800f0026)) (q (w 0x2c05080cb070a 0x141c53e400f8002 0x1c1c36e8303022a 0x29a007c001001e) (w 0x1164019880713b6 0xfe406986c90d46 0x1f9c00980e50f1a 0x32c1c285950356))))) (q (q (q (q (w 0x4005800f0142 0x3940158702801f 0x1bfc38380650a0e 0x28400787010e0a) (w 0x3e0058337070a 0x1e341fc814d1375 0x1f8c0fb806b01ca 0x1f6c3e880cb070a)) (q (w 0x219a009c00b0002 0xb8c4548a110a72 0xfe400689bb0ede 0x158c00d80e50f1a) (w 0x1c7414483030026 0x32c08285950fa2 0x15a006c00f063e 0xc0c283870303ee))) (q (q (w 0x3437f86ed0e0e 0xc0038001001e 0x1842838a84801b 0x1c03a80150fa2) (w 0xa003c00d0002 0x22001c007002e 0x1fba001c003000a 0x166c00180050b3e)) (q (w 0xa43e840038006 0xa003c0010016 0x6ac01a4009880a 0xc0c47886e9051e) (w 0x1032006c00101fa 0x99405b81f909ce 0x265402581230a7e 0x22ec15782a9069e)))) (q (q (q (w 0x15442a87ff1026 0x18bc31886331016 0xc0c047871d001a 0x1c9c0fb84e10fce) (w 0x1ebc383819908f6 0x2c00080030fb6 0x1ebc3c385090fc6 0x3e00c8654801b)) (q (w 0x1f44003800d0f89 0xc3e887870382 0x180c1cc8684801b 0x1c9c4e58011031e) (w 0x4001847b0332 0x103c1a580b68023 0x21543ff82af06de 0x18bc318880b00aa))) (q (q (w 0xec23d87630022 0x1f9c3f184e103ee 0x6643ed83470f36 0xc00087870606) (w 0x84c45840138016 0x4425983dd0a76 0x6643af834713de 0x3a008c0030002)) (q (w 0x1a243ca81d7008e 0x202c42a83690c96 0x18bc31886330c6e 0x31c393875f0022) (w 0x1e1c0cc83030026 0x1f6c1a3879b0fce 0x2c00480030002 0x1e2c008400f82ca)))))) (q (q (q (w 0x1e6c3f3878705c6 0xc23e87db068e 0x1c007871d0016 0x1e1c0e0800d0fa2) (w 0x9c2cd80030fa2 0x1ec3188010800f 0x2c428987b10d7e 0x107c014870901fe)) (q (w 0x143ee879f0fd6 0x2400580030002 0x1c3c480051296 0x16540034001800a) (w 0x7043e340018002 0x1f4c00180050002 0x60038595000a 0x1400088fb000d))) (w 0x42cf80068003 0x142d087ee8003 0x859d0002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h62 h64 h91 h116 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u128 (R u120 (R u116 Z2890 116) 120) 128)
  have u118 := (R u128 (R u120 (R u116 Z2896 116) 120) 128)
  have u104 := (R u128 (R u120 (R u116 Z2902 116) 120) 128)
  have u88 := (R u128 (R u120 (R u116 Z2903 116) 120) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753631 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z968,(R u121 Z2106 121),Z3519⟩,⟨Z176,(R u121 Z1268 121),Z2344,Z3756⟩,⟨Z499,(R u27 Z1558 27),(R Z2620 u59 59),Z3932⟩,⟨(R u15 Z747 15),Z1811,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4072⟩⟩,⟨⟨(R u1 Z42 1),(R Z1036 u88 88),(R (R Z2191 u44 44) u59 59),Z3575⟩,⟨(R Z323 u5 5),Z1338,(R Z2381 u126 126),Z3789⟩,⟨(R u27 Z522 27),(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3982⟩,⟨Z793,(R u101 Z1891 101),(R u128 (R u120 Z3308 120) 128),Z4102⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1083 21),Z2256,Z3639⟩,⟨(R u65 Z434 65),Z1438,Z2413,Z3873⟩,⟨Z593,Z1712,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4017⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1957 u104 104) u118 118),Z3339,Z4126⟩⟩,⟨⟨Z149,(R (R Z1180 u88 88) u119 119),(R u101 Z2304 101),Z3691⟩,⟨Z474,(R u62 Z1515 62),(R u57 Z2490 57),Z3903⟩,⟨(R (R Z668 u69 69) u79 79),Z1761,(R u121 Z3028 121),Z4039⟩,⟨Z908,Z2022,Z3449,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z986 u91 91),(R (R Z2140 u44 44) u58 58),Z3525⟩,⟨Z182,Z1296,(R u62 Z2349 62),Z3762⟩,⟨Z504,Z1562,(R u120 (R u116 Z2679 116) 120),Z3939⟩,⟨(R u15 Z778 15),Z1822,Z3211,Z4078⟩⟩,⟨⟨Z61,(R u21 (R Z1059 u5 5) 21),Z2215,Z3596⟩,⟨Z363,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u15 Z2386 15),Z3816⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R Z1632 u28 28) u64 64),(R u62 Z2773 62),Z3996⟩,⟨Z797,(R u101 Z1898 101),Z3318,Z4106⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1108 85),Z2261,Z3653⟩,⟨Z455,(R u21 Z1449 21),(R Z2432 u79 79),Z3877⟩,⟨Z613,Z1727,(R u121 Z2934 121),Z4022⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),Z3353,Z4133⟩⟩,⟨⟨Z155,Z1193,(R u101 Z2317 101),Z3710⟩,⟨Z479,(R u62 Z1520 62),(R (R Z2562 u52 52) u58 58),(R Z3915 u60 60)⟩,⟨Z684,Z1770,(R u128 (R u116 Z3095 116) 128),Z4043⟩,⟨Z927,Z2064,Z3465,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z995,Z2161,Z3563⟩,⟨Z247,(R (R Z1314 u28 28) u58 58),Z2362,Z3776⟩,⟨(R u15 Z513 15),(R u15 Z1569 15),(R u120 (R u116 Z2686 116) 120),Z3946⟩,⟨(R u15 Z783 15),(R (R Z1843 u44 44) u52 52),(R (R Z3236 u59 59) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1066 85),Z2220,Z3615⟩,⟨(R (R Z403 u88 88) u104 104),(R (R u27 Z1367 27) u59 59),Z2390,Z3825⟩,⟨(R (R Z559 u79 79) u91 91),(R u37 (R u1 Z1666 1) 37),(R Z2829 u56 56),Z4001⟩,⟨Z817,(R u37 Z1906 37),Z3323,Z4113⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1132 21),Z2265,Z3661⟩,⟨Z463,Z1500,(R (R Z2456 u44 44) u64 64),Z3881⟩,⟨Z617,Z1734,(R u121 Z2942 121),Z4027⟩,⟨Z896,(R u37 Z1972 37),Z3418,(R Z4138 u60 60)⟩⟩,⟨⟨Z159,(R Z1205 u56 56),(R u62 Z2332 62),Z3716⟩,⟨Z486,Z1537,(R (R Z2567 u52 52) u58 58),Z3922⟩,⟨Z698,Z1782,(R u62 (R u57 Z3112 57) 62),Z4049⟩,⟨(R u27 Z941 27),(R u57 Z2076 57),Z3505,(R u27 Z941 27)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1013 u28 28) u52 52),Z2167,Z3569⟩,⟨Z291,Z1331,Z2373,Z3783⟩,⟨(R u27 (R u15 Z518 15) 27),(R u15 Z1573 15),(R u116 Z2697 116),Z3952⟩,⟨(R u15 Z787 15),(R u37 Z1875 37),(R u128 Z3297 128),Z4090⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1078 21),Z2251,Z3619⟩,⟨(R u1 Z411 1),Z1434,(R u15 Z2398 15),Z3854⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),(R Z4011 u60 60)⟩,⟨Z822,(R u37 Z1911 37),Z3331,Z4119⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1144 21),(R u37 Z2287 37),Z3668⟩,⟨Z470,Z1511,(R (R Z2460 u44 44) u64 64),Z3885⟩,⟨(R Z643 u5 5),Z1753,(R u121 Z2976 121),Z4033⟩,⟨Z901,(R u101 Z1999 101),Z3436,Z4143⟩⟩,⟨⟨Z163,(R u57 Z1242 57),Z2340,Z3722⟩,⟨Z495,(R Z1550 u126 126),Z2613,Z3928⟩,⟨Z720,Z1799,(R u121 Z3143 121),Z4068⟩,⟨Z946,(R u121 Z2093 121),Z3512,Z946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z969,(R u121 Z2109 121),Z3521⟩,⟨Z178,(R u121 Z1271 121),(R u62 Z2345 62),Z3758⟩,⟨Z500,(R u27 (R u15 Z1559 15) 27),(R Z2646 u119 119),Z3933⟩,⟨(R u15 Z748 15),Z1814,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z4073⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1044 21),(R (R Z2193 u44 44) u59 59),Z3577⟩,⟨Z336,Z1339,Z2382,Z3792⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3984⟩,⟨Z794,(R u101 Z1894 101),(R u128 (R u120 Z3310 120) 128),Z4103⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1085 21),Z2258,Z3644⟩,⟨(R u65 Z437 65),Z1439,Z2414,Z3874⟩,⟨Z605,Z1723,(R u121 Z2930 121),Z4019⟩,⟨(R u21 (R u1 Z849 1) 21),Z1958,Z3341,Z4128⟩⟩,⟨⟨Z150,Z1187,(R u101 Z2310 101),Z3703⟩,⟨Z475,(R u62 Z1516 62),Z2537,Z3906⟩,⟨(R (R Z670 u69 69) u79 79),Z1762,(R u121 Z3036 121),Z4040⟩,⟨Z920,Z2026,Z3452,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z989,(R (R Z2141 u44 44) u58 58),Z3545⟩,⟨Z184,(R (R Z1310 u28 28) u58 58),Z2351,Z3763⟩,⟨Z505,(R u15 Z1563 15),(R u120 (R u116 Z2680 116) 120),Z3942⟩,⟨(R u15 Z779 15),Z1825,(R (R Z3232 u59 59) u64 64),Z4082⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1060 85),Z2217,Z3598⟩,⟨Z380,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2387,Z3820⟩,⟨(R u27 Z532 27),(R u128 Z1642 128),(R Z2776 u56 56),Z3998⟩,⟨Z814,(R u101 Z1901 101),Z3319,Z4107⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1110 85),Z2262,Z3654⟩,⟨Z459,(R u21 Z1452 21),Z2435,Z3878⟩,⟨Z614,Z1728,(R u121 Z2935 121),Z4023⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1962 37),Z3388,Z4134⟩⟩,⟨⟨Z156,Z1194,Z2325,Z3712⟩,⟨Z480,Z1521,(R (R Z2563 u52 52) u58 58),Z3917⟩,⟨Z690,Z1771,(R u128 (R u116 Z3096 116) 128),Z4044⟩,⟨Z929,(R u57 Z2067 57),Z3467,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1001,Z2164,Z3564⟩,⟨Z284,Z1319,Z2366,Z3778⟩,⟨(R u27 Z515 27),(R u27 (R u15 Z1570 15) 27),(R u120 (R u116 Z2690 116) 120),Z3948⟩,⟨(R u15 Z784 15),(R (R Z1844 u44 44) u52 52),(R Z3237 u59 59),Z4087⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1069 85),Z2221,Z3616⟩,⟨(R (R Z404 u88 88) u104 104),Z1431,(R u15 Z2391 15),Z3830⟩,⟨(R (R Z564 u79 79) u91 91),(R u37 (R u1 Z1672 1) 37),(R Z2830 u56 56),Z4002⟩,⟨Z818,(R u37 Z1907 37),Z3325,Z4114⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1133 21),Z2269,Z3663⟩,⟨Z465,Z1503,(R Z2457 u44 44),Z3882⟩,⟨Z618,Z1735,(R u121 Z2944 121),Z4028⟩,⟨Z897,(R u37 Z1974 37),Z3432,Z4140⟩⟩,⟨⟨Z160,(R Z1206 u56 56),Z2333,Z3718⟩,⟨Z488,Z1538,(R u116 Z2583 116),Z3923⟩,⟨Z713,Z1785,(R u57 Z3117 57),Z4065⟩,⟨Z943,(R u57 Z2080 57),Z3508,Z943⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1014 u28 28) u52 52),Z2168,Z3570⟩,⟨(R Z298 u69 69),Z1335,(R Z2376 u126 126),Z3784⟩,⟨(R u15 Z519 15),(R (R Z1602 u79 79) u91 91),(R u37 (R u21 Z2710 21) 37),Z3954⟩,⟨Z789,(R u37 (R Z1888 u5 5) 37),(R u128 (R u120 Z3298 120) 128),(R Z4097 u60 60)⟩⟩,⟨⟨Z87,(R u21 Z1079 21),Z2252,Z3620⟩,⟨(R u1 Z415 1),Z1435,(R u15 Z2401 15),Z3861⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),(R Z4012 u60 60)⟩,⟨(R Z824 u79 79),(R u37 Z1913 37),Z3333,(R Z4121 u60 60)⟩⟩,⟨⟨Z139,(R u21 Z1145 21),(R u37 Z2290 37),Z3670⟩,⟨Z471,Z1512,(R (R Z2461 u44 44) u64 64),Z3886⟩,⟨Z650,Z1755,(R u121 Z2980 121),Z4035⟩,⟨Z903,(R (R Z2009 u104 104) u119 119),Z3437,(R Z4145 u60 60)⟩⟩,⟨⟨Z164,(R u57 Z1245 57),(R u62 Z2341 62),Z3724⟩,⟨Z496,(R u27 Z1554 27),(R (R Z2615 u52 52) u59 59),Z3929⟩,⟨Z722,Z1800,(R u62 Z3166 62),Z4069⟩,⟨(R u27 Z954 27),(R u121 Z2096 121),Z3514,(R u27 Z954 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z983 u91 91),Z2117,Z3522⟩,⟨Z180,(R u121 Z1280 121),(R u62 Z2346 62),Z3759⟩,⟨Z501,(R u27 Z1560 27),(R u120 (R u116 Z2674 116) 120),Z3934⟩,⟨(R u15 Z749 15),Z1818,(R u62 (R Z3183 u58 58) 62),Z4074⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1046 21),(R (R Z2194 u44 44) u59 59),Z3578⟩,⟨(R (R Z350 u69 69) u79 79),Z1340,Z2383,Z3810⟩,⟨(R u27 Z528 27),(R Z1630 u64 64),(R u62 Z2770 62),Z3988⟩,⟨Z795,(R u101 Z1895 101),(R u128 (R Z3313 u126 126) 128),Z4104⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1086 21),Z2259,Z3649⟩,⟨(R u65 Z443 65),Z1440,Z2420,Z3875⟩,⟨Z611,Z1724,(R u121 Z2931 121),Z4020⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),Z3351,(R Z4130 u60 60)⟩⟩,⟨⟨Z151,Z1188,(R u101 Z2311 101),Z3707⟩,⟨Z476,(R u62 Z1518 62),Z2541,Z3909⟩,⟨Z671,Z1763,(R u121 Z3037 121),Z4041⟩,⟨Z923,Z2029,Z3458,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z990,(R Z2142 u58 58),Z3546⟩,⟨Z185,(R (R Z1311 u28 28) u58 58),Z2356,Z3764⟩,⟨Z506,(R u27 (R u15 Z1565 15) 27),(R u120 (R u116 Z2684 116) 120),Z3943⟩,⟨(R u15 Z780 15),(R (R Z1839 u44 44) u52 52),(R (R Z3233 u59 59) u64 64),Z4084⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1061 85),Z2218,Z3613⟩,⟨(R Z401 u104 104),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2388,Z3823⟩,⟨Z542,(R u128 Z1648 128),Z2823,Z3999⟩,⟨Z815,(R u101 (R Z1904 u69 69) 101),Z3321,Z4109⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1130 21),Z2263,Z3656⟩,⟨Z460,Z1470,Z2437,Z3879⟩,⟨Z615,Z1729,(R u121 Z2937 121),Z4024⟩,⟨Z883,(R u37 Z1969 37),Z3412,Z4135⟩⟩,⟨⟨Z157,Z1196,Z2329,Z3713⟩,⟨Z481,Z1527,(R (R Z2565 u52 52) u58 58),Z3918⟩,⟨Z695,Z1773,(R u62 (R u57 Z3106 57) 62),Z4045⟩,⟨Z932,(R u57 Z2070 57),Z3488,Z4161⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1010 u28 28),Z2165,Z3566⟩,⟨Z287,Z1325,Z2368,Z3780⟩,⟨Z516,(R u27 Z1571 27),(R u120 (R u116 Z2691 116) 120),Z3949⟩,⟨(R u15 Z785 15),(R u116 Z1860 116),(R u128 (R u120 Z3295 120) 128),Z4088⟩⟩,⟨⟨(R u65 Z69 65),(R u85 (R Z1075 u69 69) 85),Z2222,Z3617⟩,⟨(R (R Z405 u88 88) u104 104),Z1432,(R u15 Z2392 15),Z3835⟩,⟨Z565,(R u37 (R u1 Z1677 1) 37),(R u57 Z2923 57),Z4004⟩,⟨Z820,(R u37 Z1908 37),Z3327,Z4115⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1140 21),Z2270,Z3665⟩,⟨Z466,(R u62 Z1504 62),(R (R Z2458 u44 44) u64 64),Z3883⟩,⟨(R u15 Z621 15),Z1749,(R u121 Z2945 121),Z4029⟩,⟨Z898,(R u101 Z1995 101),Z3433,Z4141⟩⟩,⟨⟨Z161,Z1235,(R u62 Z2335 62),Z3719⟩,⟨Z489,Z1543,Z2594,Z3925⟩,⟨Z718,Z1791,(R u57 Z3118 57),Z4066⟩,⟨(R u27 Z944 27),(R u57 Z2083 57),Z3509,(R u27 Z944 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1015 u28 28) u52 52),Z2169,Z3572⟩,⟨(R u15 Z308 15),Z1336,(R Z2378 u126 126),Z3786⟩,⟨(R u27 Z520 27),(R (R Z1604 u79 79) u91 91),(R u37 (R u21 Z2716 21) 37),(R Z3958 u60 60)⟩,⟨Z790,(R u101 Z1889 101),(R u128 (R u120 Z3299 120) 128),(R Z4098 u60 60)⟩⟩,⟨⟨Z88,(R u21 Z1080 21),Z2253,Z3632⟩,⟨(R u1 Z417 1),Z1436,(R u15 Z2402 15),Z3866⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),(R u57 Z2927 57),Z4015⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1936 101),Z3334,Z4123⟩⟩,⟨⟨Z141,(R u85 Z1167 85),(R u37 Z2291 37),Z3689⟩,⟨Z472,(R u62 Z1513 62),(R Z2483 u104 104),Z3895⟩,⟨Z651,Z1758,(R u121 Z2981 121),Z4037⟩,⟨Z904,Z2016,Z3439,Z4147⟩⟩,⟨⟨Z172,(R u57 (R u27 Z1248 27) 57),Z2342,Z3735⟩,⟨Z497,(R u15 Z1556 15),(R (R Z2616 u52 52) u59 59),Z3930⟩,⟨Z723,Z1808,(R u62 Z3178 62),Z4070⟩,⟨(R u27 Z956 27),(R u121 Z2100 121),Z3515,(R u27 Z956 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z984 u91 91),(R (R Z2138 u44 44) u58 58),Z3524⟩,⟨Z181,Z1288,(R u62 Z2348 62),Z3760⟩,⟨Z503,(R u15 Z1561 15),(R u120 (R u116 Z2678 116) 120),(R Z3937 u60 60)⟩,⟨Z777,Z1819,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z4076 u60 60)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1052 21),(R (R Z2195 u44 44) u59 59),Z3579⟩,⟨(R (R Z352 u69 69) u79 79),(R u27 Z1358 27),Z2385,Z3813⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R Z1631 u28 28) u64 64),(R u62 Z2771 62),Z3992⟩,⟨Z796,(R u101 Z1896 101),Z3317,Z4105⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1107 85),Z2260,Z3651⟩,⟨(R u65 Z446 65),(R Z1445 u91 91),Z2425,Z3876⟩,⟨Z612,Z1726,(R u121 Z2933 121),Z4021⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),Z3352,Z4132⟩⟩,⟨⟨Z153,Z1190,(R u101 Z2313 101),Z3708⟩,⟨Z477,(R u62 Z1519 62),Z2560,Z3911⟩,⟨Z678,Z1765,(R u121 Z3039 121),Z4042⟩,⟨Z924,(R Z2034 u56 56),Z3460,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z992,(R (R Z2143 u44 44) u58 58),Z3550⟩,⟨Z187,(R (R Z1312 u28 28) u58 58),Z2359,Z3775⟩,⟨Z512,(R u27 Z1566 27),(R u120 (R u116 Z2685 116) 120),Z3944⟩,⟨(R u15 Z781 15),(R (R Z1842 u44 44) u52 52),(R (R Z3234 u59 59) u64 64),Z4085⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1062 85),Z2219,Z3614⟩,⟨(R (R Z402 u88 88) u104 104),(R (R (R u27 Z1366 27) u28 28) u59 59),(R u15 Z2389 15),Z3824⟩,⟨Z547,(R Z1653 u88 88),Z2824,Z4000⟩,⟨Z816,Z1905,Z3322,(R Z4111 u60 60)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1131 21),Z2264,Z3660⟩,⟨Z462,(R u85 Z1481 85),Z2439,Z3880⟩,⟨Z616,Z1732,(R u121 Z2938 121),Z4025⟩,⟨Z894,(R u37 Z1970 37),Z3417,Z4136⟩⟩,⟨⟨Z158,Z1199,Z2330,Z3715⟩,⟨Z484,Z1532,(R Z2566 u58 58),Z3921⟩,⟨Z697,Z1775,(R u62 (R u57 Z3111 57) 62),(R Z4047 u60 60)⟩,⟨Z936,(R u57 Z2074 57),Z3491,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1011 u28 28) u52 52),Z2166,Z3568⟩,⟨Z288,Z1328,Z2370,Z3782⟩,⟨(R u15 Z517 15),(R u27 (R u15 Z1572 15) 27),(R u120 (R u116 Z2692 116) 120),Z3950⟩,⟨(R u15 Z786 15),(R Z1866 u104 104),(R u128 Z3296 128),Z4089⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1077 21),Z2250,Z3618⟩,⟨(R u1 Z408 1),Z1433,(R u15 Z2395 15),Z3841⟩,⟨Z567,(R u37 (R u1 Z1678 1) 37),(R u57 Z2924 57),Z4008⟩,⟨Z821,(R u37 Z1909 37),Z3328,Z4117⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1142 21),(R u37 Z2278 37),Z3666⟩,⟨Z469,(R u62 Z1507 62),(R Z2459 u64 64),Z3884⟩,⟨(R u15 Z622 15),Z1752,(R u121 Z2975 121),(R Z4031 u60 60)⟩,⟨Z899,(R u101 Z1997 101),Z3434,Z4142⟩⟩,⟨⟨Z162,(R u57 (R u27 Z1239 27) 57),(R u62 Z2339 62),Z3721⟩,⟨Z492,(R Z1548 u126 126),Z2607,Z3927⟩,⟨Z719,Z1796,(R u57 Z3124 57),Z4067⟩,⟨(R u27 Z945 27),Z2086,Z3510,(R u27 Z945 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u116 Z1031 116),Z2170,Z3574⟩,⟨(R u15 Z309 15),Z1337,(R Z2379 u126 126),Z3787⟩,⟨Z521,Z1606,(R u37 (R u21 Z2719 21) 37),Z3960⟩,⟨Z792,(R u101 Z1890 101),(R u128 (R u120 Z3307 120) 128),Z4101⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1081 21),Z2254,Z3635⟩,⟨(R u1 Z421 1),Z1437,Z2409,Z3868⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),(R u57 Z2928 57),Z4016⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),Z3337,Z4124⟩⟩,⟨⟨Z146,(R u85 Z1169 85),Z2299,Z3690⟩,⟨Z473,Z1514,Z2488,Z3901⟩,⟨(R (R Z665 u69 69) u79 79),Z1760,(R u121 Z2982 121),Z4038⟩,⟨Z906,Z2020,Z3446,Z4148⟩⟩,⟨⟨Z175,(R u57 (R u27 Z1251 27) 57),(R u62 Z2343 62),Z3742⟩,⟨Z498,Z1557,(R (R Z2618 u52 52) u59 59),Z3931⟩,⟨(R u15 Z740 15),Z1809,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4071⟩,⟨Z959,(R u121 Z2102 121),Z3517,Z959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
