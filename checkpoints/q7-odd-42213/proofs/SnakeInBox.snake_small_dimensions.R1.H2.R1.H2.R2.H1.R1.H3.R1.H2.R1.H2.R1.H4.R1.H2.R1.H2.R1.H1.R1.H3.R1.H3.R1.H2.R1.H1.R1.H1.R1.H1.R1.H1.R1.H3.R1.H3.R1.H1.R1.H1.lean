import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2580332 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1884262) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 1695823) (lf 16980599003)) (node (lf 112710479093893) (lf 1387137825643986964) (lf 12617996332616565440534) (lf 3383707)) (node (lf 47830433718279) (lf 139100905971869) (lf 69825498701903) (lf 3260747)) (node (lf 4362346513) (lf 1630279) (lf 15638257833) (lf 92369177608216))) (node (node (lf 11074183301) (lf 12684992677) (lf 1712209) (lf 1153060609606910172)) (node (lf 10134659219) (lf 170428463464470) (lf 14967070875) (lf 3309863)) (node (lf 10330320810210796666888) (lf 8523358271) (lf 1008928926708973774) (lf 3277149)) (node (lf 123708011454621) (lf 127008023109831) (lf 69826438291535) (lf 126454307012636))) (node (node (lf 13356032135) (lf 11879702671) (lf 1008921229322190992) (lf 141304358887647)) (node (lf 29138736029701) (lf 12685107355) (lf 68725718556701) (lf 3391797)) (node (lf 102265051635858) (lf 1441187619047702560) (lf 1153045214564941984) (lf 3342701)) (node (lf 99517413499013) (lf 12101532530700077023240) (lf 679987) (lf 138550545711156))) (node (node (lf 110510650499207) (lf 106114751766697) (lf 1531274456545771540) (lf 1157564759124213952)) (node (lf 99516071190661) (lf 68723570745373) (lf 139103053717709) (lf 3408193)) (node (lf 6936696433977169445004) (lf 9445602263833815416992) (lf 61029808136231) (lf 3359103)) (node (lf 127005338427527) (lf 14631420108) (lf 17114783975) (lf 139651399532616)))) (node (node (node (node (lf 1204359) (lf 2080894) (lf 1204359) (lf 1204359)) (lf 163831125229612) (lf 5436465167) (lf 1144052860663316666)) (node (lf 5301739535) (lf 101716973740181) (lf 1108007568553951382) (lf 3375385)) (node (lf 5838659603) (lf 9298023808194401697948) (lf 6376087639) (lf 3375445)) (node (lf 53328528777241) (lf 47833655336967) (lf 1908937) (lf 123155503644696))) (node (node (lf 2617319431) (lf 15906349229) (lf 53331750395921) (lf 1153060608667254972)) (node (lf 12013723795) (lf 106115288703129) (lf 53332555817045) (lf 3457321)) (node (lf 1261025489527668744) (lf 516143) (lf 1843297) (lf 3408225)) (node (lf 123708011454609) (lf 963883583378350214) (lf 140203773452495) (lf 98967321215016))) (node (node (lf 40133852209159) (lf 16040452263) (lf 5704933395) (lf 9445881521099197104318)) (node (lf 46732801187861) (lf 35738222026805) (lf 123709890978005) (lf 3522869)) (node (lf 1286173) (lf 141300197744801) (lf 15906709701) (lf 3482023)) (node (lf 1368103) (lf 128107132035271) (lf 2023635) (lf 117660629778496))) (node (node (lf 84122371432581) (lf 1466419) (lf 117112149942421) (lf 3227907)) (node (lf 117108525670533) (lf 139101174472891) (lf 9298167940976811344076) (lf 3547567)) (node (lf 6375858209) (lf 1459208065542299652) (lf 13208364209916567142438) (lf 3506559)) (node (lf 26940786663461) (lf 7315529805) (lf 17181884648) (lf 1736788)))) (node (node (node (lf 4630585349) (lf 12483674284) (lf 14027448519) (lf 1711436586065559612)) (node (lf 6493974569610265067656) (lf 101716973625493) (lf 6376104027) (lf 3490073)) (node (lf 5838659591) (lf 4362592315) (lf 8523604047) (lf 3539285)) (node (lf 53328528744465) (lf 12027664488512367419398) (lf 1941613) (lf 139648178307096))) (node (node (lf 4765048839) (lf 3288719399) (lf 114912858284177) (lf 1720444884832075870)) (node (lf 1220629) (lf 12416622745) (lf 68725718605853) (lf 3244331)) (node (lf 828750302635278484) (lf 140200686117039) (lf 1585320401457348640) (lf 3539297)) (node (lf 29139809902597) (lf 44535120453701) (lf 139654017630414) (lf 123156577386536))) (node (node (lf 22541666230281) (lf 1450033) (lf 14698586323) (lf 141304359002337)) (node (lf 99516071190675) (lf 35738221977645) (lf 121510733455517) (lf 3473719)) (node (lf 51129505521685) (lf 141300197728417) (lf 129757943185604) (lf 3187075)) (node (lf 6912548903) (lf 936859236700815496) (lf 2056371) (lf 138551351017536))) (node (node (lf 110511187370117) (lf 417811) (lf 117112082825364) (lf 3326211)) (node (lf 1237015) (lf 106115557138605) (lf 9298167940976408625308) (lf 3227975)) (node (lf 1318945) (lf 14295834821) (lf 9076870068535266394310) (lf 105562780467216)) (node (lf 10920688686960707141640) (lf 14027432133) (lf 17181769912) (lf 126458199326806)))) (node (node (node (lf 10000343173) (lf 4094009381) (lf 16040714439) (lf 141304224768221)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 14832853203) (lf 3359007)) (node (lf 1253401) (lf 532543) (lf 140202833862871) (lf 3473751)) (node (lf 106113677893785) (lf 113812943986823) (lf 15906480301) (lf 109961632350236))) (node (node (lf 11208351879) (lf 7449600047) (lf 123709085556881) (lf 14093884496544365527102)) (node (lf 29139004465171) (lf 864792845361676440) (lf 68725987057741) (lf 3178801)) (node (lf 3959660571) (lf 35738356260913) (lf 141302345474257) (lf 3539303)) (node (lf 11611218085) (lf 57729796874309) (lf 1007699) (lf 139649252048936))) (node (node (lf 79790579942186610048679940) (lf 11215841098488869093392) (lf 14698569875) (lf 17249050849)) (node (lf 117110136283283) (lf 68723839311917) (lf 123709890928797) (lf 3522875)) (node (lf 103914654638229) (lf 9445602264933595545776) (lf 129757942939812) (lf 3416479)) (node (lf 10847144907794660253702) (lf 181425459019852) (lf 1126035161941164210) (lf 123158724870216))) (node (node (lf 110512261243017) (lf 102266662445202) (lf 1540282755446358086) (lf 3449251)) (node (lf 1677910023) (lf 139101174472877) (lf 6510338139) (lf 3457353)) (node (lf 6509830173) (lf 117111747289221) (lf 1908841) (lf 1179664)) (node (lf 101716168335525) (lf 15906480325) (lf 8389615675) (lf 126458870415456))))) (node (node (node (node (node (lf 141838207991812) (lf 138553901154406) (lf 141838207991812) (lf 141838207991812)) (lf 8560118005452542083208) (lf 5436465223) (lf 16980598971)) (node (lf 918820095555379332) (lf 1387141674136010772) (lf 118211661586583) (lf 3211529)) (node (lf 5838675991) (lf 139100905906333) (lf 6510338127) (lf 3293515)) (node (lf 6509830161) (lf 47834058006599) (lf 15638257865) (lf 98966247473176))) (node (node (lf 13221666949) (lf 11611185293) (lf 53331750412361) (lf 1153060609606910140)) (node (lf 10403094675) (lf 170427658059798) (lf 14698569883) (lf 3375401)) (node (lf 1261025489527685140) (lf 516155) (lf 1144037465621479638) (lf 3293533)) (node (lf 106113677861009) (lf 118211393151111) (lf 69826438291503) (lf 1277980))) (node (node (lf 1122313) (lf 16040468655) (lf 1728595) (lf 9445881521099734106334)) (node (lf 46730922074117) (lf 12550824091) (lf 68725718491165) (lf 3424565)) (node (lf 119857237680274) (lf 1441187619047604256) (lf 1153045214564843680) (lf 3211631)) (node (lf 12148121765) (lf 12101532530700077006856) (lf 1666398938913718322) (lf 139650057355316))) (node (node (lf 92919001325703) (lf 106114751766673) (lf 1531270608053633044) (lf 3162371)) (node (lf 117108257235077) (lf 95509714816837451367415836) (lf 121510330736797) (lf 3440961)) (node (lf 8117288054694580748428) (lf 1613893) (lf 13208364209916567371846) (lf 3383707)) (node (lf 95668787273862) (lf 1679437) (lf 17114783959) (lf 117661971955796)))) (node (node (node (node (lf 9798992004) (lf 139654889193596) (lf 9798992004) (lf 9798992004)) (lf 1433773) (lf 6375989319) (lf 2072701)) (node (lf 96216999387271) (lf 103915996995749) (lf 1108003719927611542) (lf 3408153)) (node (lf 188423) (lf 9298023808194401632412) (lf 8523604059) (lf 3391829)) (node (lf 35736342732817) (lf 56629748359175) (lf 1908905) (lf 126454038577176))) (node (node (lf 4764803079) (lf 15906218125) (lf 53331750363153) (lf 2089087)) (node (lf 12013756563) (lf 12953526453) (lf 68725987057755) (lf 3506473)) (node (lf 101715094462613) (lf 8523341871) (lf 53332690051105) (lf 3440993)) (node (lf 864779649611399312) (lf 1035941177416278150) (lf 140203773452463) (lf 105564391079976))) (node (node (lf 22541666164741) (lf 16040583343) (lf 6107619411) (lf 9445881518900173848766)) (node (lf 46732801122309) (lf 35738222026781) (lf 139103322218715) (lf 3359031)) (node (lf 18143888236565) (lf 106115557171361) (lf 15906709669) (lf 3391859)) (node (lf 3154452519) (lf 114912455614601) (lf 2023603) (lf 123158187999296))) (node (node (lf 92918464454789) (lf 434227) (lf 121510330671253) (lf 3252619)) (node (lf 117110136348821) (lf 103916399665309) (lf 8265136760400524181660) (lf 3178821)) (node (lf 10551960982613844508694) (lf 117111747322053) (lf 128108608413863) (lf 3539327)) (node (lf 22542605918217) (lf 6241755205) (lf 140753999036600) (lf 138552693194836)))) (node (node (node (lf 2483200005) (lf 3288703013) (lf 14966989007) (lf 14020088513050138345532)) (node (lf 7674566190327676371080) (lf 846777897163571364) (lf 6241869851) (lf 3522841)) (node (lf 118207768879251) (lf 4362592315) (lf 123710025195735) (lf 3359063)) (node (lf 53330676293657) (lf 12027736546106405347334) (lf 200118431744044) (lf 92369446043676))) (node (node (lf 10134560903) (lf 4228259887) (lf 123709085573265) (lf 1720444884832075838)) (node (lf 15944596496403) (lf 12953526441) (lf 53332555767885) (lf 3260715)) (node (lf 828746454143238280) (lf 105565935583406) (lf 12986944728738600452128) (lf 3359079)) (node (lf 1315075283132653572) (lf 57729259987013) (lf 131407076245678) (lf 126455112319016))) (node (node (lf 40133852274697) (lf 35737416622121) (lf 14295916691) (lf 141304359002305)) (node (lf 117108257235091) (lf 35738221977629) (lf 139103053766813) (lf 3506487)) (node (lf 51131384569877) (lf 141300197695649) (lf 129757943185572) (lf 3219847)) (node (lf 56627600613383) (lf 1044945627757707400) (lf 1859795) (lf 139650862661696))) (node (node (lf 110512261111941) (lf 12550840499) (lf 990909030104334484) (lf 3350935)) (node (lf 1677910035) (lf 106115557138589) (lf 1826911) (lf 3342663)) (node (lf 2214830105) (lf 117111478853765) (lf 9076870068535266394278) (lf 109960827043856)) (node (lf 10920940892388331929636) (lf 14832771277) (lf 2056315) (lf 1753174)))) (node (node (node (lf 11074084997) (lf 7315234853) (lf 13893165199) (lf 141304224653533)) (node (lf 7674638256168252833928) (lf 846777897163456660) (lf 16846135515) (lf 3522847)) (node (lf 18143619768341) (lf 8523358271) (lf 140202833862863) (lf 3490135)) (node (lf 123705863938201) (lf 127008023060679) (lf 139104127393965) (lf 116558702215196))) (node (node (lf 13355835527) (lf 7449468943) (lf 123709085524113) (lf 141304358985967)) (node (lf 46732801122323) (lf 4228358203) (lf 53332555702301) (lf 3211569)) (node (lf 6107144219) (lf 35738356260897) (lf 141302345474209) (lf 3178861)) (node (lf 99517145063557) (lf 44535120437257) (lf 1007667) (lf 105565196386356))) (node (node (lf 79791760533807327459983364) (lf 106114751783081) (lf 981902380739747986) (lf 17249050817)) (node (lf 86321931657349) (lf 68723839311901) (lf 139103322218701) (lf 3277117)) (node (lf 121506840682637) (lf 9445602264933595545760) (lf 1892455) (lf 3441021)) (node (lf 96218610196615) (lf 1695949) (lf 2089207) (lf 126457259802696))) (node (node (lf 7379454317793297612932) (lf 1482805) (lf 1540282755446358038) (lf 3482023)) (node (lf 204823) (lf 139101174472861) (lf 53332690001999) (lf 3162443)) (node (lf 2214797329) (lf 13758931077) (lf 57731273269289) (lf 138548129792016)) (node (lf 101716168335497) (lf 13758931085) (lf 8523833435) (lf 1835104))))) (node (node (node (node (node (lf 1106053) (lf 139653412798566) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 6376005711) (lf 17114816731)) (node (lf 918828892453707908) (lf 103916265447603) (lf 1108007568553951430) (lf 3293453)) (node (lf 188435) (lf 7084401006900703232156) (lf 8523620447) (lf 3342667)) (node (lf 6510092321) (lf 56630151028807) (lf 15638257833) (lf 105563317338136))) (node (node (lf 13221798021) (lf 15906218149) (lf 53331750412305) (lf 1153060609606779068)) (node (lf 12013707411) (lf 170428463366166) (lf 9224371956933029675162) (lf 3408169)) (node (lf 1261021641035644936) (lf 8523341883) (lf 1144037465621479630) (lf 3318163)) (node (lf 123705863905425) (lf 127007486173319) (lf 69826438094895) (lf 138548935098396))) (node (node (lf 13745036271623) (lf 12819226791) (lf 5839167571) (lf 9445881521099734106302)) (node (lf 46732801155093) (lf 9224227824150620029082) (lf 105181121531399715726917660) (lf 3473717)) (node (lf 119859250954395) (lf 1441187618913386528) (lf 1153045214430625952) (lf 3244399)) (node (lf 12148056197) (lf 114912455614661) (lf 2056439) (lf 109964048269376))) (node (node (lf 110511187370119) (lf 106114751733905) (lf 1531274456545656852) (lf 3187075)) (node (lf 117110136316053) (lf 106115557187765) (lf 139103053717661) (lf 3506497)) (node (lf 8117414155484147122316) (lf 46734412161093) (lf 13208364209916567371814) (lf 3408255)) (node (lf 126455112851590) (lf 5436448837) (lf 16577781975) (lf 123159530176596)))) (node (node (node (lf 1409359877) (lf 1532077) (lf 7449731143) (lf 1711436586065690716)) (node (lf 113809185431687) (lf 103916265447589) (lf 1108007568553853078) (lf 3424537)) (node (lf 5838659591) (lf 9298023808193998979228) (lf 6376054863) (lf 3424597)) (node (lf 53330676293661) (lf 56630687948871) (lf 15638012073) (lf 1245208))) (node (node (lf 1543626759) (lf 8707709976289488437388) (lf 12396576851988690042896) (lf 69827243532351)) (node (lf 14161240211) (lf 101716973658265) (lf 53332555816989) (lf 3162411)) (node (lf 101715631349911) (lf 1040447) (lf 1585320401457348688) (lf 3490145)) (node (lf 1351717) (lf 1035945575865442438) (lf 131407143362735) (lf 109962437656616))) (node (node (lf 40133852209157) (lf 16040452239) (lf 5839151123) (lf 9408965512754617893054)) (node (lf 83418980732527781374738436) (lf 68723839311931) (lf 123709890977949) (lf 3408183)) (node (lf 51129505521691) (lf 106115557105825) (lf 15637979301) (lf 3252619)) (node (lf 56628003282983) (lf 128106595147913) (lf 2056419) (lf 126456722931776))) (node (node (lf 110510650499205) (lf 3959857203) (lf 120960574963908) (lf 3260675)) (node (lf 117110136283269) (lf 139100906021045) (lf 9298167940976811344028) (lf 3293509)) (node (lf 10551960982613844508686) (lf 13758963909) (lf 127008828350631) (lf 83572547584016)) (node (lf 57727112241189) (lf 7315497029) (lf 17181884600) (lf 139652204838996)))) (node (node (node (lf 4630814725) (lf 4094042157) (lf 16040730831) (lf 1711436585126035516)) (node (lf 7674638247921714299016) (lf 846777897163571348) (lf 6376087635) (lf 3277083)) (node (lf 118207768879239) (lf 69823350956091) (lf 140202833862875) (lf 3408215)) (node (lf 53330676293649) (lf 118211393167559) (lf 16980484301) (lf 98966515908636))) (node (node (lf 11208302727) (lf 7449485359) (lf 123709085556937) (lf 1720444884831944766)) (node (lf 29138736029715) (lf 12953526425) (lf 68725987057749) (lf 3309867)) (node (lf 828750302635278472) (lf 139650796044462) (lf 1585320401457250336) (lf 3457383)) (node (lf 1315079681447600132) (lf 40136939708425) (lf 139654017433774) (lf 1376296))) (node (node (lf 40134926016521) (lf 35737416605737) (lf 14698602707) (lf 17249067233)) (node (lf 99516339626131) (lf 68723839311925) (lf 123709890928845) (lf 3522871)) (node (lf 88521223397525) (lf 141300197630113) (lf 127558517031076) (lf 3375485)) (node (lf 6912598055) (lf 1044949476249747592) (lf 1859763) (lf 116561655005256))) (node (node (lf 110511187435657) (lf 12148170899) (lf 120960574849172) (lf 3375365)) (node (lf 1677910035) (lf 139101174472885) (lf 53332690034775) (lf 3408201)) (node (lf 2214830097) (lf 13490495621) (lf 9076843046387410583718) (lf 117657408552976)) (node (lf 10920940888539839889416) (lf 15906513101) (lf 8523849851) (lf 138552827412566)))) (node (node (node (lf 13221568645) (lf 11879686309) (lf 16040845519) (lf 141304224653501)) (node (lf 1204243) (lf 4228276263) (lf 14832853147) (lf 3178789)) (node (lf 13745439023113) (lf 4362592303) (lf 140202699612375) (lf 3539287)) (node (lf 106113677893777) (lf 118210990497927) (lf 138554371571884) (lf 117658213859356))) (node (node (lf 11208417415) (lf 11879702695) (lf 1008921229322191048) (lf 141304358985951)) (node (lf 29139004497941) (lf 94905178124558541550665754) (lf 68725987057693) (lf 3244337)) (node (lf 10404369013426366930962) (lf 11806208975238779502624) (lf 1153045214564942032) (lf 3244397)) (node (lf 12148088997) (lf 12101424440460528091144) (lf 811091) (lf 123157382692916))) (node (node (lf 84122371432583) (lf 97318524493969) (lf 1744981) (lf 141304224555201)) (node (lf 99516339658901) (lf 68723570810925) (lf 123709890863261) (lf 3350935)) (node (lf 121508719763613) (lf 9445602264933595480224) (lf 57731273482279) (lf 3506557)) (node (lf 127005338443943) (lf 1794253) (lf 2023655) (lf 1638472))) (node (node (lf 9887797121271134814221) (lf 1387141674136125476) (lf 1540278906820018198) (lf 3514795)) (node (lf 5838675991) (lf 103915996946589) (lf 69825498701911) (lf 3195211)) (node (lf 4362346521) (lf 14295801989) (lf 1908967) (lf 139647641436176)) (node (lf 101716168319113) (lf 15906611405) (lf 8523833403) (lf 138553498501216))))) (node (node (node (node (node (lf 1204357) (lf 2064508) (lf 1204357) (lf 1204357)) (lf 385069) (lf 7449747535) (lf 17114816699)) (node (lf 3154255887) (lf 101716973740197) (lf 999917328870719638) (lf 3178773)) (node (lf 5838659603) (lf 9298023808194401697964) (lf 69825364451415) (lf 3178833)) (node (lf 35736342732825) (lf 56630687899719) (lf 128108608430249) (lf 109961363914776))) (node (node (lf 1105927) (lf 12684992653) (lf 53331750395977) (lf 1139548160517701820)) (node (lf 10403111059) (lf 1396149972701069334) (lf 1810525) (lf 3424553)) (node (lf 1261025489527685128) (lf 8523341883) (lf 1144037465621446862) (lf 3375457)) (node (lf 123708011454617) (lf 127008023044231) (lf 1648378493358686254) (lf 139648446742556))) (node (node (lf 22541666164743) (lf 11745419407) (lf 6107603027) (lf 9445881521099733975230)) (node (lf 29139004465157) (lf 1548349) (lf 105181121517887267174711324) (lf 3506485)) (node (lf 119859250946194) (lf 106115691389089) (lf 1892579) (lf 3285391)) (node (lf 810742502202318980) (lf 110514274869385) (lf 2023651) (lf 116561118134336))) (node (node (lf 110512261111943) (lf 864788446912544936) (lf 121510330785989) (lf 3195139)) (node (lf 99516339626117) (lf 106115557187741) (lf 139103053652125) (lf 3522881)) (node (lf 8117414157133615890572) (lf 46734143692805) (lf 13208337187768711561254) (lf 3441023)) (node (lf 1384489) (lf 6241787981) (lf 17248886969) (lf 126458065109076)))) (node (node (node (lf 2483101701) (lf 1532079) (lf 7449862223) (lf 1711436586065690684)) (node (lf 113811198713999) (lf 103916265447573) (lf 9076798001593970114710) (lf 3473689)) (node (lf 712727) (lf 1564735) (lf 8523604055) (lf 3490133)) (node (lf 35736342700049) (lf 56630687883271) (lf 15638012073) (lf 138548666662936))) (node (node (lf 2617434119) (lf 1433647) (lf 123709085573321) (lf 69826438225983)) (node (lf 7748434236364146507923) (lf 12416622761) (lf 68725718605909) (lf 3195179)) (node (lf 720660063086346376) (lf 140200686117051) (lf 12986944728738600452128) (lf 3514795)) (node (lf 29140078370853) (lf 1646665) (lf 140203773255855) (lf 116559507521576))) (node (node (lf 40134925950981) (lf 8781505959783715618958) (lf 14430150867) (lf 17249067261)) (node (lf 86321931657363) (lf 68723570860085) (lf 139103053766869) (lf 3424567)) (node (lf 51129237069845) (lf 141300197728433) (lf 15906414757) (lf 3449251)) (node (lf 2751782919) (lf 1044949476249747652) (lf 2056403) (lf 1572928))) (node (node (lf 92919001325701) (lf 483379) (lf 120960574963860) (lf 3293443)) (node (lf 6641530511650192507012) (lf 139100906021021) (lf 9298167940976811278492) (lf 3211591)) (node (lf 10551960982613844475918) (lf 112713432342661) (lf 131407143297191) (lf 85771570872336)) (node (lf 57727649128457) (lf 7315628109) (lf 16510681272) (lf 123159664394326)))) (node (node (node (lf 78582687194285503361908741) (lf 7315267629) (lf 14966972615) (lf 141304224768237)) (node (lf 7674638256168252850316) (lf 828761849185206420) (lf 14967087323) (lf 3326235)) (node (lf 83573018345606) (lf 4362592303) (lf 123710025162959) (lf 3424599)) (node (lf 88521223381137) (lf 127007486189767) (lf 16980484269) (lf 105563585773596))) (node (node (lf 13355786375) (lf 4228243495) (lf 114912724066449) (lf 1720444884026638398)) (node (lf 46730922074131) (lf 12416524441) (lf 53332555767837) (lf 3326251)) (node (lf 828750302635262088) (lf 1581121) (lf 1585320401323032608) (lf 3506535)) (node (lf 99517413531813) (lf 44535120453641) (lf 1007715) (lf 138549740404776))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 14430134419) (lf 17249067201)) (node (lf 117108525670547) (lf 35738221912093) (lf 139103322218709) (lf 3359035)) (node (lf 103914654638235) (lf 7121298999747529801888) (lf 129757540286628) (lf 3391869)) (node (lf 6912532487) (lf 1044949476249731208) (lf 1728691) (lf 117661166649416))) (node (node (lf 110512261177481) (lf 12550824083) (lf 1761367) (lf 3416479)) (node (lf 47830433718291) (lf 106115557073053) (lf 69825498701915) (lf 3424585)) (node (lf 4362346525) (lf 14295867589) (lf 9076870067985174806694) (lf 123154966773776)) (node (lf 10920940892388331929608) (lf 14832738501) (lf 8389615707) (lf 139652339056726)))) (node (node (node (lf 11074117765) (lf 15906250925) (lf 16040714383) (lf 141304224522429)) (node (lf 1543675923) (lf 170428463464486) (lf 16846151899) (lf 3227941)) (node (lf 10330320810210796666888) (lf 69823350956079) (lf 140202699579599) (lf 3178845)) (node (lf 123705863938193) (lf 127007083520135) (lf 1957999) (lf 123155772080156))) (node (node (lf 13355901063) (lf 12819243183) (lf 941365585509941392) (lf 141304358953199)) (node (lf 46731190542357) (lf 12819341499) (lf 68725718556749) (lf 3375413)) (node (lf 120407060603027) (lf 1441187619047702576) (lf 1013431976714698912) (lf 3309933)) (node (lf 11342749829) (lf 12101532526851584983048) (lf 811059) (lf 1474612))) (node (node (lf 92918464454791) (lf 106114751783057) (lf 1531274456545771588) (lf 17248821441)) (node (lf 117108525703317) (lf 68723570810909) (lf 139103322218653) (lf 3375425)) (node (lf 121508719730829) (lf 9445602264933327044768) (lf 57731273252903) (lf 3539325)) (node (lf 127004935774343) (lf 1794255) (lf 2023639) (lf 138551887888456))) (node (node (lf 86321394720901) (lf 1387141674136125460) (lf 1540282755446259734) (lf 3547567)) (node (lf 1677910023) (lf 139100905971885) (lf 6510338135) (lf 3244363)) (node (lf 6509830169) (lf 954875284611965060) (lf 15638257865) (lf 85772107743256)) (node (lf 8560118009301034123428) (lf 15906480269) (lf 17114833147) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20360bb83190681 0x11e2407c38708f1 0x1caa408c38d09f6 0x205634688138e9e) (w 0x6ec14d48178a62 0x17d431a41bb81ce 0x11ea40dc32d1033 0x88c0b0481d888a)) (q (w 0x16e422f481f8442 0xcc410848218c1a 0x16e431a432f865e 0x194038800a9047) (w 0x1a04389847e904b 0x20a609388278d12 0x13fc23f482b89fe 0x9ac062827e905b))) (q (q (w 0x178c28f8484905f 0x20ce3b187129063 0x1b4c2b385bf0545 0x1c6c33d867d0e6a) (w 0x15ec0e8847f0e32 0x1d8c365467b870e 0xa8441bc689106b 0x31441cc26b0246)) (q (w 0x20f6282881a9077 0x1ca441fc7590ead 0xcac0e5829e9083 0x1a7435881b30412) (w 0x198c33486650cd6 0x40c09148438006 0x2140468094908b 0x173c321408d87c2)))) (q (q (q (w 0x28c0a048478b92 0xb040a340a382aa 0x1a220a3c16302ce 0x212623d81559066) (w 0x212e31a85bb0541 0x19e433e87670da6 0x11ea426c7170e36 0x35c005484f8b82)) (q (w 0x11b4237802310a3 0x18842e7846e90a7 0x43c13582a090ab 0x21662ff862090af) (w 0xeaa42dc44508c1 0x217624384890bca 0x1d5442fc7630ec1 0x17d428786110c6a))) (q (q (w 0x1114087847c90c3 0x143c426847a90c7 0x1232432c445021e 0xe54243c4870b92) (w 0xdcc238448d8a2e 0x2f413f486781da 0x21ae2e082d310d3 0x1eaa416c0fd1059)) (q (w 0x193c42c486d856e 0x196c32c87ca90b3 0x1ff432f87d090df 0x1714310487190de) (w 0x17fc329862490e7 0x1c4c3b1870890eb 0x21e63ac86e090ef 0x1f42436c2b510d9))))) (q (q (q (q (w 0x1f4a43dc6570c9e 0x21f643d880b0cb6 0x189243fc7530df9 0x1d8c39348818bfe) (w 0x14d4442c7611107 0x222632785e8910f 0x1c62445c74f0d85 0x1afa446c7350e92)) (q (w 0x163c2f8488f906a 0x224e3ac870a9123 0x162c3d548958e52 0x225e2c487868f57) (w 0x1c4a44cc58d0aa1 0x226e23c88839106 0x1cb244ec39b0ae9 0x2286372889f8e5e))) (q (q (w 0x21e436048a38a6a 0x19dc3608280914b 0x1e041598784914f 0x1d3c38648a990da) (w 0x22b62dc86309157 0x188a457c36b08d9 0xc6c31a48b18bfe 0x22d63b186de9167)) (q (w 0x1b7a45bc6511101 0xd0c14f88b9906a 0x22f62e582949177 0xa7a45fc36b08e9) (w 0x9ac14048c18d96 0x1efc07287e89187 0x1ad43928702918b 0x17b2463c20907b2)))) (q (q (q (w 0x9d414a48c98bbe 0x233606c800a9197 0x1892467c58f0bdd 0x19cc35b48d185ea) (w 0x113c23746b78412 0x2356411847891a7 0x84246bc3010c49 0x221440d48d98c06)) (q (w 0x139423748db8a66 0x237e27183e091bb 0xfc41ea48e189a2 0x1d6436048e387a6) (w 0x239e39786c691cb 0x118c14088e98e1e 0x23b645a876091d7 0x17aa477c72f0e1d))) (q (q (w 0x17aa478c5db0c9e 0x69c3dd48f3855e 0x69c3e448f58f7a 0x1d8c39948f78fde) (w 0x23e62fd86348e67 0xf8247dc6010949 0x170423148fd89a6 0x1ad635a820891ff)) (q (w 0x235a480c5db0bd9 0xfdc1f0490389be 0x4fc2524905892e 0x208c23d413f88b2) (w 0x454089800a920f 0x66406e81369213 0x66417d83609217 0x78c1078278921b)))))) (q (q (q (q (q (w 0xd02487c2b30556 0x222c3ad49119172 0xb7c308827f1117 0x214a489c0bd097a) (w 0x222c308491591c2 0x233607688cc922f 0xa6248cc37707c1 0xfcc18583d70036)) (q (w 0x2c1b5847509c2 0x175c228845307c2 0x9d424d85d89237 0xdcc1b5800b07c2) (w 0x233448d847108de 0xdac07484749237 0x114c1f0800b09c6 0x22fa48ec91508a2))) (q (q (w 0x22fe22883e109c6 0xdac1eb83f308e9 0x114422983e1104a 0x24861b88470923f) (w 0x34c005491f923e 0x247e48f892381c6 0x24960d685910aa5 0x24541bc849b09dd)) (q (w 0x11ba1bcc47108de 0x248c482c471120a 0x127c31e8608924f 0x20d43aa463d841e) (w 0x113c49384889253 0x1844494829e9257 0x1542494c5f50636 0x10f41f8892d87ea)))) (q (q (q (w 0x4ac1bc8908887b 0x18642ec4379889e 0x4ac089846f04f2 0x22ca484c44f1256) (w 0x3c42dd885d09e6 0x1b2c3b082a5053e 0xc6c1a186df0d02 0x24c618d829e925f)) (q (w 0x24ce122823d06ad 0x24d63e386570fd9 0xa7a49bc90510b9 0x24ee18d89399222) (w 0x21e61a088790ead 0x1b8a49ec0db026d 0x167249fc6a70e9e 0xe5c48f494187f2))) (q (q (w 0x155248fc56b0082 0x3ac45f494386e2 0x82c107891b122a 0x17bc15582af03c6) (w 0x246e2e0827e917f 0x24da4a2c0a10015 0xae448780a9014a 0x83c304490f889e)) (q (w 0x251e0c28530926f 0x169c1ec887f0e85 0x245243fc31f0e87 0x252602083a9089e) (w 0x19f43b3871b11a9 0xa7c36786d30cf2 0x1c5a46ac31b09fa 0x252e3b387178e9e))))) (q (q (q (q (w 0x16ec2e088b308f2 0xd0a46ac4fd11aa 0x1bda4a6c1850642 0x190a37bc72b0e9e) (w 0x1d3c367494f8bfe 0x18d414f86cf8ece 0x254e08782a292a3 0x255634087611079)) (q (w 0x19a24abc0550ed9 0xc35889598e9a 0x25761b1855092b7 0x15442aa82250b39) (w 0x87c112820492bf 0xbfc10849618b3a 0xc8440c496385da 0xc4ac86fe92cb))) (q (q (w 0x2104308495987b2 0x1a0436582a29083 0x25a61be895e92cf 0x11e24b5c26b04f9) (w 0x1d6437a496d89fa 0x1a04460496f8e16 0x22ee18d88ba9183 0x8424b8c5050a69)) (q (w 0x16542a8497384e6 0x25de2ca855292eb 0xa4a4bcc26b053d 0xc0c108497b8386) (w 0x139c47e497d85de 0x25fe442863491fb 0xc840c285050a6a 0x19c633986709303)))) (q (q (q (w 0x8142aa821f1281 0x19ce15781bd0aa6 0x164430689550ea9 0x255602081e29283) (w 0x14c24aec95d08bd 0x1cbc38d49838e52 0xda24c3c6d3130b 0x1bec375c6650dd6)) (q (w 0xa1c15c498987b2 0x2c06a88ca9317 0x25e20ddc1bb1197 0x18042ec498d8636) (w 0x12dc0648460931f 0x264e2ca83e09323 0x25424cac5f50c21 0x17d42828997865a))) (q (q (w 0x14c445083409333 0x226e44d85309143 0x15ac4cdc5dd0bd1 0x267e2228478933b) (w 0xd0243cc8790c21 0x268e13f89a1914a 0x14c2420c8410a61 0x26960bf882d1106)) (q (w 0x8424d3c98708fd 0x1c4c41649a98c0e 0x261c15149ab8d02 0x9ac4d7c47f135b) (w 0x26ce27e89b18206 0x7241c088d50f9d 0x5fc07e882a936b 0x185441f868a9057))))))) (q (q (q (q (q (q (w 0x23544d887ba936f 0x1a4e33f86929363 0x17aa4dcc26b1331 0x2fc3ca49bb8bba) (w 0x1194455875a937b 0x15542c883630c1a 0x16e423048ab8aa6 0x19f43ad870f0c22)) (q (w 0x1c3e36186c70cf2 0x19a633586690005 0x1182335c1ad1155 0x1d6c2e086790e1a) (w 0x1c36387861104fe 0x19e4361866b0501 0x25b2335c60d0eb6 0x1b0e222846110ee))) (q (q (w 0xd623adc1c91371 0xd724dfc245047a 0x4a24e0c245047a 0x14142984817902e) (w 0x271602881269387 0x1c324e3c025038d 0x14c24e4c0c505aa 0x19e633c84f30e56)) (q (w 0x1bec332873b0b25 0x204c353472b87b2 0x1b524e5c5371027 0x9d400546d58cfe) (w 0x273e0ee8210939b 0x1542461c0c51185 0x274625a85f51282 0x230c33fc67f0d91)))) (q (q (q (w 0x22ac23281ad0e22 0x12d42fa87bf018a 0x822364c9d106c6 0x15ac364495b92b6) (w 0x2732364c78d0ada 0x274614d8295038a 0x744e9c3f906fd 0x6f433985530aaa)) (q (w 0x182410781e293ab 0x115c13a83dd0bb2 0x154c012800b06fe 0x25024ebc0410aa2) (w 0x275a4a0c5f5096a 0x1b244a08553037a 0x15b42b585dd0c56 0x1b26305839b08ba))) (q (q (w 0x95c21589cb03e1 0x1f740c980570ef2 0x2543e787b51283 0x8444e5c247047a) (w 0x17644eb86070cae 0x115c13a83f107f6 0x70c005837f00f6 0x154c01281ad037a)) (q (w 0x275e02081c90aa2 0x8441ff83f51395 0x72432b86070b3a 0x115c13a85d91012) (w 0x70c0e2800b00f6 0x181e3058041035a 0xfe40f1820b0b39 0x275c4ea86070aaa))))) (q (q (q (q (w 0x9fa303c60b0082 0x272e2dd870f8e1e 0x27264e482d5018a 0x1efc4eac4b50f9e) (w 0x276632b880893af 0x1774364860713ae 0x11743c6856d0ad6 0x181e4ce84b50736)) (q (w 0xf62358c6b10411 0xbcc0dd46c98dfe 0xbf417582108377 0x117c2dc861085d7) (w 0xbf633b870b0eae 0x202437fc64f100d 0x15ac2ee85e913af 0x1b043ac868a93b7))) (q (q (w 0x277e11081c693bb 0x2524c5c1f91315 0x941f883fb00f6 0x24bc12b87790aa2) (w 0x8f43da87cf0326 0x18041f081e3048e 0x15ac02085dd0bb2 0x181c4ed83a10ada)) (q (w 0x267432d81f91316 0x24be3c681c90736 0x15424f0c0bf0f31 0x24bc22b800b004a) (w 0x24be2b6856b0082 0x185c2ec84551325 0x15b42ee898b125e 0x24be4ce865b0742)))) (q (q (q (w 0x17ba03dc01b00f5 0x24be2b585dd125e 0xc6c461888f12f1 0xa024c5c7cf0f7e) (w 0xcb441d49e3818a 0x7244c549e581f6 0x199434e81b29317 0x3c4f3c0030cc6)) (q (w 0x3d434086890252 0x20ec16886cb01fe 0xc6c135893b1262 0x1f3c0c980c503ce) (w 0x181c4ed898b0392 0x17aa4c5c7bf0f1a 0x27ae32d89e98566 0x262c4f6c2af0bdd))) (q (q (w 0x262e2ee856b13d6 0x1a3c37cc7490df1 0x26f606289bc93d7 0xf82055c0ab04f1) (w 0x16ec45949ef92ee 0x1d8636587611262 0x14d439389f18d02 0x5fc4f249f38326)) (q (w 0x27d6169893a93cb 0xd0a4fbc07f02cd 0x11544f749f98dc6 0x25c60bf897093df) (w 0x118a4fdc5970aa5 0xa924fec55506c6 0xe6c3ee49ff81f6 0x64c0c487969403)))))) (q (q (q (q (q (w 0x28162dd86349407 0x30c07f84a912b1 0x4a40938531016e 0x1d8434086890e4e) (w 0x64c4f984270846 0xa9441b812693e7 0x13cc42e80f1140f 0x64c18d805713e6)) (q (w 0x17a432d87cf0f6a 0x15ac02081c90bba 0x276c50083a10736 0x27bc3c6898b0c0e) (w 0xe842b6856b125e 0x24be449868a90bb 0xa4c5c4b308bd 0x27fa332c6650cc6))) (q (q (w 0x217440349db865a 0x1c2c23046078c0e 0x24cc0f1485d8cee 0x1f443d282f30376) (w 0x6ee0b881930312 0xbcc3e8831b13ad 0x2c405f82950f4a 0x17742f581bb0246)) (q (w 0xaac18c87d08377 0xa9415182690376 0x1a0433e86890da6 0x40c23e87130e36) (w 0x15ac02081c90702 0x181c3fa878d088a 0x24ce41986be8377 0x111408188c308fa)))) (q (q (q (w 0x1aa63a486a893df 0x1bac33149f38d1e 0xe044f746638006 0x21140aa847c8dd7) (w 0x1c224f7c4450206 0x15541b184631356 0x11142b6856b0702 0x1f0437581ad018a)) (q (w 0x1e3430387f50376 0x1bae25b85308377 0x9ac3e0c9ad08f9 0x13fc4d249ff8206) (w 0x11844978122934b 0x28261c089a49403 0x13cc4c14a0b896a 0x282c3f949838cee))) (q (q (w 0x6ee3c686070376 0x1fdc35386790c99 0x64412b88bb03e2 0x26643fb467980a2) (w 0x1dd433c87c90cae 0x6b4005801f012a 0xa6c13485d104ea 0x91412381c9052a)) (q (w 0x16e44ae4679847a 0x1c2c30a86110b22 0x1c2e07f81268d4f 0x1f3a3bac17f024d) (w 0x6ee0dd88bb8cb6 0x1b8c346c74f0d19 0x257618c82a48e9f 0x3f438d867d0da6))))) (q (q (q (q (w 0x6ec0e48381105a 0x6ee30387f30f1a 0x25b2303c5ff0c89 0xc3c152467d888a) (w 0x282e46a87f292db 0x15ac2ee81bb0bd1 0x22d645a87128377 0x1c9a506c4fd1011)) (q (w 0xa8a4d5c5351356 0x6ec3f44a0f84d6 0x2c4253846e9423 0xd0416987be9427) (w 0xc6c3b086810dbe 0x196c28287a31406 0x1d8632d87cf0392 0x1394429844f0fe5))) (q (q (w 0xe044d880410ec2 0x196c50885050392 0x282a3b0c78d133a 0x13fc3fb48538702) (w 0x182c3b089d69363 0xe5c45f4761933a 0x282e30589d6917f 0x15ac02085dd117d)) (q (w 0x133c1f048bf8ada 0x113c238846f07ee 0x26d43f94a158752 0x196c45f8a150742) (w 0x1d845058041119a 0x2a3b0c99d1422 0x17744f649b588a6 0x71400549ed8ad6)))) (q (q (q (w 0x285e2ec8453142b 0x286623e85c10545 0x269623784a71349 0x1fca50dc9ed0f69) (w 0x1e341c085cf134a 0x28761be8554934b 0x17642298a1f8016 0x1774142828d134a)) (q (w 0x104466856d0ad6 0x269613a8a1e850b 0x285a510c8cd052e 0x15b41428a210516) (w 0x285e2ee80410ad6 0x2862510c5c108f9 0x1f72389c6cb0e26 0x1a04344812700ae))) (q (q (w 0x1fcc0c981030e26 0x285c30486570f9e 0x17741c082850bd6 0x1d843c6856b0392) (w 0xea41ef820f1436 0xc2a142c041117e 0x113c48a85ef0556 0x1042ee82850742)) (q (w 0x83c10587610ad6 0x285e13a8116850b 0xfdc1f0849b0bb2 0x241423784710912) (w 0x15b42ee83a1089e 0x2a482c041119a 0x114c14c8a19804a 0x233423784750bae)))))))) (q (q (q (q (q (q (q (w 0x2692511c2850082 0x56c04a49a5850e 0x1ec3e789410132 0x27444d28299035a) (w 0x72451184a709de 0x23343c6856d0ad6 0x286c294876113da 0xf6c142823d048e)) (q (w 0x24141d4841107be 0x19e20adc041117e 0x9423984a71412 0x9d403d88070016) (w 0x26fc14a829b0bae 0xea4208815b0556 0x177445f8285120a 0x104466878d0ade))) (q (q (w 0x1ee50d876113da 0x56e1a2874f024d 0x1044f6807b03c5 0x17d418d887880f7) (w 0x6ec03d87e8848f 0x6ee060812880f7 0x1e8a142c91112f1 0x201a33cc041122a)) (q (w 0x113c13586791226 0x3c427984888cf3 0x27d43e848bf8a62 0x24541598a030f4a) (w 0x17cc2fa85d9121e 0x113c2f786790b76 0x7242ee839b0742 0x1e342b6856b0082)))) (q (q (q (w 0x19e6508807b0ec2 0x183a482c9b30fe9 0x2412487c27d124a 0x1e343b086791372) (w 0xea233cc3810392 0x14d2482c041123a 0x16ec308491589fe 0x19dc360875704fe)) (q (w 0x24963708340923b 0x1b043268677061e 0x64c489827f0be6 0x1b024a0c0bd05aa) (w 0x64c13f89411306 0x250625e80bd05aa 0x2416482839b1291 0x243a142c2d50509))) (q (q (w 0x1c4c34086bf0eaa 0x1fcc16a826b0206 0xa14187864d0be6 0x15ac0e485dd0702) (w 0x1e340c9856d0ade 0x241433084170742 0x1c4e50887610a52 0x1e8a3b0c0fb12b9)) (q (w 0x22fc15147138e26 0x1fdc3658729089e 0x1b044ff86810cee 0x244c13f85b90d7e) (w 0x1c4c05e84bd1282 0x7242ee838105aa 0x9ac33c8a110ade 0x9fa33bc78d0326))))) (q (q (q (q (w 0x275a340c69111ce 0x27643e786790cee 0x220c29a46778cf2 0x27ac093467988fe) (w 0x1c4e1be84748d97 0x1efa45fc37108d9 0x1ee4ce807b0cee 0x1ec33bc2b10f7d)) (q (w 0x15ac2ee85ee91cf 0x1a404948e791ce 0x243e4e38550920b 0x1552489c59512ee) (w 0x9e400381c706fe 0x244c1f086010bb2 0x252622a83e09283 0x83c48489131282))) (q (q (w 0x17a415b81e30416 0x1042ee83a10bde 0x9ec03d856d0ad6 0x724429490991ce) (w 0xcb443248539212 0x214c45d85e89227 0x25e2429c56b0bba 0x253c40448bb8632)) (q (w 0xea420b885313ae 0x15bc02085dd1212 0x1c6c27f899e90a7 0xe0445d86d30e5e) (w 0x242643e87ed0fee 0xe0446a839b0fe5 0x17a4327891f1212 0x214c1cd856b0bba)))) (q (q (q (w 0x25060e4807b11ce 0x1c6c39786d312a5 0x1f243e3826b0cfa 0x193c48f89091282) (w 0xe6c2f785e9056a 0xe042ee81c910a6 0x19f6473807b0ad6 0x201a429c10f0f81)) (q (w 0x324387467d8cfa 0x268413e470f85be 0xb7c0bc88409213 0x250615b85ee923f) (w 0x24aa4a9c44f0911 0x1d6c33e492b8742 0xc640c289388eb7 0x1f4c49cc2d504d6))) (q (q (w 0x19f403d81c9056a 0x15ac2ee85ef0eb6 0x1d6436688ba8eb7 0x241603f89049307) (w 0x4da183c2c1060d 0xd124d0c2b700f2 0x261c23e49a584ae 0x43c4d74987854e)) (q (w 0x7243e4826b09fe 0x26be3ad86570702 0x26bc33e81c91271 0x1d64366895c9273) (w 0x122430880f10eae 0x91432685cf0be6 0x17bc0e482b703c6 0x1a9a3abc4b505aa)))))) (q (q (q (q (q (w 0x1ca439787590eba 0x1d5c27989470e5a 0x1a9e16a8041096a 0x24ac49383790c99) (w 0x113c15b81e3048a 0x15ac02085dd0bde 0x19f430585290ade 0x1f3a122c3a100f6)) (q (w 0x24e412287e90d4e 0x15ac2ee875b0cae 0x19f403d856f0ada 0x91615885ee80f7) (w 0x1ec47343798f7e 0x15b61bf895e80f7 0xc26184820d0619 0x17742b5807b0bd1))) (q (q (w 0xc36447827e80f7 0x15ae1a188b90549 0x154a2b7c9830d81 0x271c2a9467d87f2) (w 0xf5a353c59d12be 0x113c23846c18036 0x1d5e32a87fa8e5b 0x1d6e03d899d1012)) (q (w 0x22ca387c4c10e1d 0x43c4c3475d8a1e 0x3ec50348e7865a 0x7da495c31b124f) (w 0x16242f8493980ae 0x260e260885a92bb 0x2676311854b0525 0x17c42f685c50b96)))) (q (q (q (w 0x174410e8292935f 0x11824d9c21f0c46 0x4ec46349b98982 0x151c2ba41398272) (w 0x232209dc5dd0afa 0x145c24249bf8cbe 0x11542898484938f 0x207443b846093a3)) (q (w 0x15c028877293b3 0x27d62be85ea93db 0xb9e17382f70421 0xd8217bc5dd13e9) (w 0x27ac09049f58342 0x10642da41218782 0x2826111816693ff 0x28462d085a3118d))) (q (q (w 0x11f250dc5bd0acd 0x11141c3885b10ee 0x4dc00d829690ef 0x143c40d4a2381c2) (w 0xa9c2e08480944b 0x159a153c6d10e32 0x1c6c2df872f0e6e 0xa9a38dc47d130e)) (q (w 0xa9e196810f0a1e 0x1cd239bc2f5135d 0x13342a047358e92 0x1c449e47498a26) (w 0x21e0438138927b 0x17ba09cc54d08e1 0xa6a4c3c5dd0afa 0x252c40e4a2781ba))))) (q (q (q (q (w 0x6400d829a9453 0x1fcc1c387dc9457 0x143c5148a24945b 0xdc2ba4a29821e) (w 0x28c60728470945f 0x15d2519c5d50525 0x175414b4a358bc2 0x28e62278a30946f)) (q (w 0x151251dc2430c89 0x19c40014a3d87ea 0x28fe28c84868ce3 0x1c6a520c0550785) (w 0x1f842228a43870e 0x21823fbc7ed0fee 0x23b431b4a458642 0x292612b8778948f))) (q (q (w 0x11ea373c6e90dcd 0x17d4287875d1296 0xd401c80909297 0x292e26b846e8073) (w 0x842526c4f30a81 0x26e2527c2f905d2 0x11144ec49b98192 0x1a6e374869a93b3)) (q (w 0x18ca526c4a71499 0x17d43ae4a518bea 0x294e2e685568ebb 0x17143254a558c42) (w 0x143c40c46498c92 0x295e2ef85e88c97 0x17ba055c2c30155 0xaa448542c38bbe)))) (q (q (q (w 0x24160cb89049217 0x24aa17fc2ff1365 0x12f448f492b82fa 0x19be3378002923f) (w 0xa333c6670005 0x19d400b40038cda 0x19b63568208802f 0x82233ac6af0411)) (q (w 0x1b5c15e42098d66 0xaf636c82bc8d5b 0xf62357c6fb07b1 0x1c041ec46b38dfa) (w 0x1b6638183d88daf 0x170a1ecc70507b1 0x1d8c34c45c38e96 0x1ab63b186ac8d33))) (q (q (w 0x1a422e1c7590b85 0x1ba415e46918e5e 0x19b63a8866c857b 0x199a357c7510d5d) (w 0x1d4c33a46678ea6 0x1ace3a986b28ceb 0x1bc234fc74d0d3d 0x1d1c00146e98e9a)) (q (w 0x8263a382088007 0x1a1236bc7470dad 0x1c9437646858e4a 0x1bc639287228ddb) (w 0x1b62337c7250cdd 0x1b7434b46d98e4a 0x19ce2c586728d2f 0x1e92046c0050119))))))) (q (q (q (q (q (q (w 0xa8236ec2d305aa 0xa8237dc319021e 0x1c063b586fd8daa 0x1c0e0de8275052d) (w 0x253c323824b0665 0xe2433447058bfe 0x1c8e23d847f089a 0x5ba392c26b0df5)) (q (w 0x5bc044816b010e 0x9ac1868856810f 0x1192397c3190113 0x1d2e0948747925e) (w 0x9fa3a6c4b7017e 0x1d46472889311fe 0x18a4312821f11b1 0x1c364e5870c8ea7))) (q (q (w 0x1d660e681d312b5 0x8423b1c5ff0c8d 0x19a2131c26304be 0x13dc47c48d981ea) (w 0x23fe2e7848a91f3 0x14c24d9c4f90a61 0x12a427b88f9110a 0x272e27b8530910b)) (q (w 0x178c3b14a598952 0x26ce25489b294b7 0x2dc52ec0f30245 0x298628e83e094bf) (w 0x20d423085c10541 0x48c34586891126 0x82436d4a6381f6 0x12b44e5420985c6)))) (q (q (q (w 0x12b60e8856685c7 0x139436dc0eb08dd 0x29961fe86249397 0xa8a457c4e1115d) (w 0x1b404d4a67839e 0xc9c31a4a6980fe 0x11e023870a864f 0x49a385c0ff11b1)) (q (w 0x3ec15048d980ae 0x1dac34d816a94d7 0x1b5442f884a94db 0x14da425c7310e4e) (w 0x17e43084a6f896a 0x19362f1864c94e3 0x29ce11982350c65 0x1c1a35cc66d0d71))) (q (q (w 0x159a216c42d0d5e 0x85430a47078b7e 0x29d61668a70842b 0x29de02580c30251) (w 0x29e6205840f0ac5 0xa7a35ec6690d79 0x108c3644a7b861e 0xa642e8862494fb)) (q (w 0xc542fe863494ff 0x2a0e1cd85709503 0x18c2542c0570781 0x2a1e2808535080e) (w 0x2a2616683130681 0x852545c01303e9 0x16dc5434215842e 0x169e3a285a6951b))))) (q (q (q (q (w 0x18ca3a2c31d0685 0xfdc2774a8f8bfa 0xfa44104a9188e2 0x95435a43e587ca) (w 0x1bdc1e1482184a6 0x24fc0fb46f78a6a 0x1b9c1a0493f8686 0x74e0e985669527)) (q (w 0xd02540ca81118d 0x4a254ac68d0dc6 0x217c31b474f8e9e 0x291e5238342952f) (w 0x18c254cc1d103e9 0x20dc4ed4a9b8b3e 0xd6254ec0fb024e 0x1b3c41e4a9f861e))) (q (q (w 0x19a2551c9db1543 0x2a960238a5f14ee 0x2a9e28285f51081 0x21e2554c6d50e71) (w 0x1b6243cc4bd05b6 0x1b22555c50109ee 0x1c9a556c50109ee 0x1dac31b4a97952e)) (q (w 0x249e18c8926955f 0x49a558c64f1161 0x14c24f9c1f713e6 0xe042474ab3896a) (w 0xe541f0448f81e2 0x1b7c41a82a0956b 0x219e2278866956f 0xdbe21b836f07ad)))) (q (q (q (w 0x1861ce806107a9 0x78a218c43107a9 0x10de2ba85710492 0xdba4fcc68d13f1) (w 0x238c220406d80da 0x204c0fb436f87aa 0x204e0e8856a8883 0x24fa55cc0d908e1)) (q (w 0x22542304abb83a2 0x16ca55ec531112b 0x296c4a78abf8496 0x29965328ab094b7) (w 0x2a558c49b0c11 0x17d43184ac188ae 0x14141908a469587 0x126624c85d8958b))) (q (q (w 0x14d2563c4150b69 0x1bb439f4a7994f2 0xa7a1b4c59306d2 0x158a376c31703aa) (w 0x1cfe53c84070806 0x1212281c5030a69 0x1d6c2b94a798a3a 0x1d6e2ed862b0ae2)) (q (w 0xeaa564c2d50c1d 0x13241f04acb8832 0x13b2566c46d09aa 0x1baa276c4f107ba) (w 0x10bc2a144f1831a 0x2b3e32c85ec8dd7 0x4da568c6551201 0x11e2569c07101c2)))))) (q (q (q (q (q (w 0x11d256ac83309e6 0xdc1d54ad789ae 0x28be01a8a2e95b3 0x11ea480c6571201) (w 0x220c23d4adb8b72 0x17d448f48838a62 0x181a56ec505123f 0x1a409b4adf8ca6)) (q (w 0x2b8632d85ec80d3 0xeaa571c5890bdd 0x122c572c489082e 0x4d2573c5df08ae) (w 0x1cda574c05d022a 0xcc09b4aeb8cb6 0xd4414d4aed8262 0x2bbe00e8025026e))) (q (q (w 0x210642085b91105 0x11ca578c5c70aa9 0x17442eb86270a9e 0x152c3114af3852a) (w 0x2bde06d800a95eb 0x1ec2b94af9819e 0x61448a4afb8ae2 0x2bf6419847a922b)) (q (w 0x14b42db83b90acd 0xbf439a87270c22 0x1c5438c8833107e 0xe1c25a8445101e) (w 0x15f42a385508773 0x122a57fc5910a5b 0x3540054b01889e 0x2c161b884749607)))) (q (q (q (w 0x260439385b915f9 0x139443a49818a6a 0x25fc2984afd85f6 0x15f42a38afa92ff) (w 0x196c4644b078bba 0x67413183609613 0x2c3644685669617 0x1d8a587c44f08d9)) (q (w 0xbc44bd4b118bb6 0x2c4e32b864692f7 0x11f258ac4d70c51 0x39c5814b179066) (w 0xb6410a834481cf 0x124424a8460842b 0x2c0e081847c892b 0x9fa58cc5470bb1))) (q (q (w 0x197c2a04b1b84d6 0x11b4011846e963b 0x1d360c4874c963f 0x28623a3c7470245) (w 0x286614d829504ea 0x48a590c0bd0245 0x162c1014b238326 0x13f418d884c964b)) (q (w 0x2ca62c485e8964f 0x2342278c4fd09e1 0x23a413f4b2b8cb6 0x13fc0bc8882965b) (w 0xdcc23a4b2f821e 0xe5c2b84b3181d2 0x51a1cbc5e10b52 0x32413f40818102))))) (q (q (q (q (w 0x50e0cc8142828f 0x71a599c5e50915 0xbec3144b35844a 0x2ce617d8624966f) (w 0x2cee2ff82f90c45 0x2cea59ec30f0541 0x17fc4814b3b8b2e 0x1bf637e871c967f)) (q (w 0x1bea5a0c2b7119d 0x19644814b438daa 0x10ce21985429207 0xacc5a2c58b0be1) (w 0x122420b848a968f 0x2d2e2ef84889693 0xc6407d884b0a61 0xac414a4b4d8326))) (q (q (w 0x2d461558294969f 0x2322535c26b14d5 0x1b5442b4b53856a 0x2c463278b1096ab) (w 0x11c25abc5831335 0x11ba5acc46f07ee 0x147c5a54a919522 0x2ade55b834096b7)) (q (w 0x5fc2984b5d85aa 0x2d8612b834296bf 0x17c25b1c3190509 0x170a5b2c2b50cbe) (w 0x15f44cd45c384d6 0x29ae1968a6a96cf 0xfe242803f0911 0xfa1d1c3a3090d)))) (q (q (q (w 0x16d25b4c5df089e 0x15d42b881e1083a 0x121c209894896d7 0x177c1ea88e30916) (w 0x121a4a4c035007a 0x15d401e8a3f16d6 0x122a51fc5df074e 0x16640e34b6d807a)) (q (w 0x2dc656383d496df 0x2dce21084f30a79 0x2dd62e485490bd1 0x2b5e525885515ae) (w 0x2afe3218abf0c8d 0x1b544984b778bb6 0x9ac0e8895096f3 0x176c2f44b7b8636))) (q (q (w 0x23560e888d496fb 0x22ba5bfc4fd12c9 0x37c46e4b81889e 0x28d25c2c44f1707) (w 0x28d61cf854703be 0x2e1e2e285cf007d 0x150251eca3d0c51 0xd025c4c65d034e)) (q (w 0x2e3618c8b8b82fa 0x34413a8457015d 0x114c23740af8226 0xe8e08a83a2971f) (w 0x24825c8c22b0b39 0x151c2aa4b9388a6 0x2e5e28988fa972b 0x61c5ccc0fb0245))))))))) (q (q (q (q (q (q (q (q (w 0x2e761b883ce9737 0x11b45cfc5cf0c41 0xa825d0c3f107ea 0x16725d1c26b0636) (w 0x115401f4ba58452 0x2ea62ee8b18974f 0x10da5d5c5850bdd 0x2aba4a4c13b1292)) (q (w 0x177c4a44aaf8daa 0x25262a385830736 0x2a8a5d6c8870c6d 0x24bc0924baf83a2) (w 0x2ece15585ea9763 0x14c25dac18d0681 0xeac2424bb789fe 0x2eee07288d29773))) (q (q (w 0x12225dec371161d 0x2cd42a84bbf88aa 0x2e4a59ac5d30aaa 0x19409a4bc181a6) (w 0x2f1628784789787 0x11b25e3c64f0bd9 0x39414b4bc989ae 0x2f361ee85249797)) (q (w 0x2f3e0de80d1052d 0x71a5e8c0790269 0x40c4544bd38446 0x2f5e062884497ab) (w 0x2b025ecc84f0545 0x17942438489074e 0xc4404f895a9583 0x27e14f86ed0546)))) (q (q (q (w 0x24ec494852b12a1 0x16d24adc31b0bea 0x9cc14942438486 0x12441ec4bdb837a) (w 0xc043cb4bdd87de 0x2ec065867097bf 0x2f8e25a82fc97c3 0x2e5e2658455172d)) (q (w 0x10bc5f2c43507c1 0x8a415f8210885f 0x1fa25f3c6250c42 0x2f406287a309ca) (w 0x2fae36a871097d3 0x29e62f1845514f1 0x1a7c0888a670365 0x2fb635a86b10cde))) (q (q (w 0x16ca5f7c21b0c29 0x9f2126c24d083e 0x20fc47282dd17de 0x2fc6201839297df) (w 0x2fce36989851039 0x48a5fac857021e 0xe1c4154a95952a 0x1534518482b80ae)) (q (w 0x5dc1a0454d9796 0x22b6456847a97ef 0x27ea4d6c9ad08f5 0x113c4904bf98386) (w 0x2ff62e9894297f7 0x2322541c5471505 0x1b3c3194bff8562 0x300e05888aa9803))))) (q (q (q (q (w 0x2f2a602c7151605 0x216a5e5c5ef0b96 0x10ac29b4c07896a 0x302e20c83a89813) (w 0x5fc5db4c0d8ae6 0x77c1cf8574976f 0x30461fa83d6981f 0x1512609c4df0c49)) (q (w 0xf9c2634c158826 0x17d43af8610982f 0x256e16a895a9833 0x2b8260dc6e11719) (w 0x12d43864c1d856a 0x308628c8540983f 0x2e4251ec4db1479 0x113c5a54b9187fe))) (q (q (w 0x2cee3298b3a9697 0x2bea5e3c5db178d 0x113c5ad4afb8bba 0x2e861f98ba096b7) (w 0x2f3a589c5db1625 0xac45e542ad855a 0x2b9e0048ae69797 0x21e2532c5ff14c9)) (q (w 0x178c52d4879831a 0x2b160c28ac494b7 0x2602577c02315dd 0xf7c293498189fa) (w 0x9d415645238a46 0x149e3278a64855b 0xf92532c2a915dd 0x12cc1ec43e5897e)))) (q (q (q (w 0x255c3c34aef8952 0x19444a7495793da 0x308e1fc8628979f 0x17b42e485cb0a99) (w 0x20cc5ec454d8562 0x5545814bd9906a 0x15c612c387024a 0x48c0aa881c984f)) (q (w 0x30a6081887682ab 0x4922b1c3870ac5 0xe1c23e4c2b8206 0x42413882a2985b) (w 0x6d610981b4985f 0x4c2034c0e100d1 0x26c2618c11301a2 0x18ec2ec49b18a0a))) (q (q (w 0x60c3b7463f8c7e 0x10ac3ee4c3382f2 0x256e135895a986b 0x253a60acc150a81) (w 0xb643084c378c9e 0xf402084869873 0xcc01b84869877 0xcb408782a4987b)) (q (w 0x3f4284847a987f 0x19c437983929883 0x31162cb86209887 0x311e29a83e70a61) (w 0x2e2a624c423118d 0x6144d14b8b8642 0x312e1908505140a 0x76633786a103b1)))))) (q (q (q (q (q (w 0x305c350c6d70e41 0x5b40168670989b 0x31c0a780b902d6 0x5ac016816c989f) (w 0x305c05d8be1027a 0x1abc34b871f189e 0x14d4623840707b2 0x227c36f86990a62)) (q (w 0x15fc541402d8dca 0x312c016834082d7 0x206447c86350bfa 0x14141908637030a) (w 0x101e06289a2805b 0xf6234bc5c9117d 0x2a4c3b546af97c2 0x614190802d0e3f))) (q (q (w 0x2a0e2ed8c36805b 0x2a4e2ed85dd1009 0x2fc60bc10302a9 0xa4c51589cc9897) (w 0x27d617389f4939b 0xcba627c49707c1 0xc3c42b4c519676 0x3006600897898a7)) (q (w 0x31560ea85a30656 0x59a611c3f71845 0x121a62bc22b0452 0x279a62ccac10756) (w 0x279e13e827f0026 0x305a62dc2a915a5 0x83c1824c5d82fa 0xe9c2ba4c5f8416)))) (q (q (q (w 0x1b22630c5e503be 0x2032631c4fb09ea 0xb4c0a34c659172 0x319e1b28958828f) (w 0x31a61b980e308e9 0x31ae13581030541 0xa5450c85d71461 0x15c2518c0e515da)) (q (w 0xe4a636c5730082 0x1c6a1c9c6c90dd2 0x28409b46e9821e 0x7444bc471b826a) (w 0x2842638c6d518df 0x142e31988190a16 0x2b8a639c0c50249 0x113c5dc4c758bbe))) (q (q (w 0x158a63bc5df16d2 0x40c23f4c798b7e 0x31f607d812498f7 0x2b7a487c90f0aa5) (w 0xad44c34adf8bc2 0x13f4593847e98ff 0x65c57c812e9903 0x135c2278b1e825f)) (q (w 0x320e13a829295f3 0x17ba642c0c518b9 0xb4435b4c878bb6 0x229419f4c898592) (w 0x16845f08bdc914b 0x9fc307899503ae 0x20fc4bc86331166 0x1b8441a885f11ca))))) (q (q (q (q (w 0xc6c135833f0dbe 0x2722459c2d50bea 0x19a455649c9896a 0x1bce33886f29917) (w 0xb3616682d9118d 0x19ea646c1930685 0x1c1c14f4c8f821e 0x324636a87330e0f)) (q (w 0x2db2649c5cb0525 0x24446354b6d8082 0x213c38086369223 0x13f4081831b164e) (w 0x213c2b08950992b 0x325427e8b271902 0x24222b0c1030636 0x9ac4844c818632))) (q (q (w 0x37c0984c958636 0x32664278700992f 0x15a255dc31b1575 0xec1d54c9b9552) (w 0x327e38586b0993b 0xa7a63dc4fd18f5 0x16843184ca184de 0x12435e4ca38a02)) (q (w 0xf0a35ec259009a 0x10ec29f4ca580ae 0x1ac40e78668994f 0x5ae2f2816a9953) (w 0x231c2fc82cf0c1d 0x32b625985369957 0x32be32e84df166d 0x1c92658c0e90e25)))) (q (q (q (w 0x16dc2b24cb38daa 0x43c42786fa996b 0x19a265bc83309fe 0x7a413e4cb98222) (w 0x1b5433f833f12f2 0x66464b41e98dce 0x32ee0ca8b60992f 0x2fc265ec0cb0cd1)) (q (w 0x2cfc40246f38de6 0x200e3fc87a11006 0x131636b87210989 0xf8236bc2f517bd) (w 0x18c2390c4cd09ba 0xc6c3194b3f8be6 0x7d40da81f697bf 0x441da8988836b))) (q (q (w 0x125423e81250816 0x118423183eb103a 0x3143df41f5888a 0x2fc628a83e0876b) (w 0x25661b3838312b1 0x32fe17a865d06c1 0xa0a006c00d1515 0xc9a545c1af05a2)) (q (w 0x6bc42143278bfa 0x12bc364484384d6 0xc743584cc1897e 0xfac33143138626) (w 0xa6a18ec46108c6 0xe244ac46638552 0x7c5e9495986ca 0x2f4e168833e803f))))))) (q (q (q (q (q (q (w 0x15a2661c10d08f9 0xe24661456983a2 0x33162cb81c69987 0x54e0a981510681) (w 0x331e0cc81a70f3d 0xf82664c3170d69 0xd6a665c4cb09b6 0xed43c64ccd865e)) (q (w 0x23d40648cc6876b 0x331e16a861491eb 0x2e52667c5bb04f9 0x84c19f4b958b02) (w 0x1ad24f3c27d13ce 0x1ef2668c2c905a2 0x1842669c789018a 0x3243c14ccf999e))) (q (q (w 0x49a3c1c9bd0efe 0x66c3cb4045808a 0x10643214cd5834e 0x181c20e852099af) (w 0x5418e45218ec6 0x39e073877e863b 0xc76231831d0501 0x19c2633c36718cd)) (q (w 0x330266cc0b70186 0x117c05d80cb0cd2 0x18c0054cdb88c6 0x1614606857499bb) (w 0x337e4ff8572981b 0x4c2446c88d1859 0x2fc3c84ce18336 0x3c44a54ce38f4e)))) (q (q (q (w 0xfac2624ce5888a 0x13c425b8894898b 0x12d44ec44f1888a 0x11144a5489589fa) (w 0x2206327888099cf 0x2eda609c6591825 0x12d423088930e52 0x33a62c289ba976f)) (q (w 0xf82675c1b913f5 0x24bc4224ced8872 0x3022677c44508c6 0x2c345814c09832a) (w 0x13fc0c28882961b 0x2072679c10f19e3 0x220a67ac4fd164e 0x26140fa4cf782fe))) (q (q (w 0x1b3436988930d22 0x289e1808a2699f3 0x84267dc5970421 0x258c5ed8a3313f6) (w 0x80e1018205047a 0x8f60c3831b1529 0x19ca54ac06f19b9 0x2a542c582450b8e)) (q (w 0x6f41014673855a 0x162c1568a950407 0x1b5459e42ad8ce6 0x2a5636682a08ce7) (w 0x274a59ec5dd1755 0x8e2aa85530046 0x274e2e385cb052e 0x11742c581bd0bde))))) (q (q (q (q (w 0x176c32788f29757 0x33f625a8a0097b7 0x33fe3e686571009 0x196c59585c50bd5) (w 0x154c1b68ba49657 0x171c64985551a03 0x2eac0de858f119e 0x340e32c8890919f)) (q (w 0x1e2427e84b71141 0x39c3c2831b0316 0x1db438182c705ea 0x6f43c8800b139a) (w 0x1e7c11e87ca81cf 0x2c406a82c705ea 0x40c13a87030526 0x62e0de87ff0016))) (q (q (w 0x1e9a11ec7030015 0x40c67a800b01aa 0x35425b8b2e81ab 0x232c3cb40d5888a) (w 0x129c25b8b2b0dae 0x1c0e17a8c828527 0x64436b88cb0edd 0x1c0c00546d78312)) (q (w 0x1b5c44184fd0fa6 0x8f406a82930206 0x1dc68180e70316 0x80c5ed806700e6) (w 0x2eac2c781bd119e 0x1de3df82ad088a 0x2a06ac4ff19ed 0x2ec2073c93d0e36)))) (q (q (q (w 0x339a0c5c463001e 0x27e409342038206 0x1de1578076847b 0x176c149c6550bd1) (w 0x1de03b87be855b 0x162c0de89d311e5 0x1fec56888088daf 0x1b5e15786d68e07)) (q (w 0x1b5439a8c790541 0x167c616871d0e32 0x176c5888c37061e 0x1db60be81228e37) (w 0xf4c1eb84110759 0x40c67c8c6a8edf 0x26840cd87a69107 0x9fa450c0b10192))) (q (q (w 0x330c4f348cb909e 0x20d447289850dbe 0xc6405d86cd0da6 0x9ac222872f0df6) (w 0x1a4447781f4919f 0x7d635f86c71066 0x24f606288f3905e 0x79c67288cf0fc1)) (q (w 0x1cba4e6c07705aa 0x24f43c848a19142 0x3c44e68ce51142 0x339a450c07705aa) (w 0x337409a493d821e 0x33840cd80db019e 0x40c47940cf856e 0x33c3c888f3818a)))))) (q (q (q (q (q (w 0x24f4135870f0f4e 0x195403b82d51142 0x1c3e18d8864819f 0x33e32a80cf1016) (w 0x33ca405c0f119e1 0x13fc4a34865896a 0x24f64ee81229143 0x51a278c0c909e1)) (q (w 0x233c3ec48e991d2 0x28a43ff85db1682 0x233e03b82d503ce 0x1e2413f810303e9) (w 0x9ec13588cf19a6 0x233e03b82d5019e 0x33ca4a3c21f0b39 0x219446749cd888a))) (q (q (w 0x13fc62e4865888a 0x279e5a1871c919f 0x27e627f831917e9 0x1dc43280cf0ffa) (w 0x1ff62c585ee819f 0x1a740d980150315 0x33c3e7418b8cda 0x6ce5148808819f)) (q (w 0x33e40380cf0cae 0x19b60628445176d 0x11e41c1895919b5 0x1d9c25788930e2e) (w 0x2914083810d0eca 0x1c5e4a5875d0a1e 0x2d523b3c2c7105d 0x2764500871102d2)))) (q (q (q (w 0x3f4062844508c2 0x1b34253885c90cb 0x1a2441a87249297 0x3f40be81230e4b) (w 0x291615b8b4492b3 0x218a067c78d019e 0x8dc0c5486393ce 0xb744618c6b0546)) (q (w 0x23cc0fa8cf9059e 0x79c222826b0206 0x33e03b80cf018a 0x62e0be83191075) (w 0x303211bc58b0bd5 0x2a7c63549e78bba 0x40c4798cf9058e 0x33c4034a9f818a))) (q (q (w 0x102411d8a80819f 0x1a6c3b4816f0c6e 0x20741f3871d130a 0x13f4222898119e2) (w 0x5be1908185110a 0xc7647288930639 0x43c27f8bf30df5 0x28d62c68a348813)) (q (w 0xf8237ec6fd1039 0xe3c3e04a81882a 0xb440b7438f83ae 0x1a640b6416f805a) (w 0x332209ec13d0dbe 0xe1c431416d8622 0x137c4be88b68d33 0x2cae12d875290c7))))) (q (q (q (q (w 0x2f5a5a0c40b0989 0x9ac0c3814713ba 0x1adc168882e9687 0x2bbc188831711ca) (w 0x13ec41d8a010d16 0x1ffa5aac1931646 0x196430588710e1e 0x28325d5c0cf0c9e)) (q (w 0x28360678bab0c9e 0x1c7436a8ba30f9d 0x2834067865b103a 0x21743664a0d80ee) (w 0x28360878a0c90bb 0x9ac506840910f9 0x2eac067860b00ee 0x2eae0c98c16941b))) (q (q (w 0x48c23181870989 0x1c7438a86931126 0x13162228c2d10ee 0x131243bc2b7159d) (w 0x31407e85090a1a 0x142607e876c898b 0x2dda286c97d0c49 0x1e422d7cc370b5e)) (q (w 0x1e0a3b6c7ff10ee 0x1fe2431ccd310c6 0x21de15b8ad119d2 0x17a25d8c2c70e5d) (w 0x1db443b878b0b0a 0x29143c8476d9526 0x2916135869890ef 0x17a415b858f0f0d)))) (q (q (q (w 0x21dc2ed86990bda 0x33c204826b0eda 0x1dc135870f141a 0x15541b18cee8d33) (w 0x18940d6833b0b9a 0xb1c2c588c318d6 0x137c47981f519f2 0x40c5a187a7018a)) (q (w 0x3142228b548677 0x1ffa3b6c103190a 0x2c0a19dc76d0676 0x118c23084951682) (w 0x1b343698893130a 0x176c3b1830f18d6 0x2d0c279876d0676 0x1c3c34c80c5190a))) (q (q (w 0x33c3058077088a 0x22a45a240cf941a 0x2c9219dca0d03ce 0x230c0e48043035a) (w 0x1a4c33f82a3024a 0x111423d871d0daa 0x1256081826b018a 0x26c234cc58f11e1)) (q (w 0x1a643e2470f9202 0x27ba34cc70f0fa6 0x1a641c38c290a56 0x31423b849509fa) (w 0x11dc38784948d33 0x1a6634c8ce90f9a 0x8643128a11167d 0x1da441788c3058e)))))))) (q (q (q (q (q (q (q (w 0x12cc38e89850cfe 0x11ec19284a70952 0x111427e86fd13b2 0x1d9a10cc26b018a) (w 0x129c38e86250cfe 0x31422289d908f6 0x31ac295885c8e1f 0x13cc323830f1076)) (q (w 0x11142ff85db0e1e 0x2a6c57d476d818a 0x17342f985850ed2 0x11ec38787cd130a) (w 0x1db43e984fd0432 0x111434c82b317aa 0x143c24a421983ce 0x1f822f9c0770676))) (q (q (w 0x2caa34cc8911202 0x23cc2538a9f058e 0x31450686991852 0x1c6c3e9469980ee) (w 0x17cc44886990f8a 0x12542798103088a 0x17ce03b8a0d0676 0x143c25388b71009)) (q (w 0x1fe447982c710ca 0xcec10c84950be6 0x8665068ce900ee 0x17a42e2850f0e1d) (w 0x6b44fe44958b1e 0x189446188930b9a 0x129c3d581f50e2a 0x3142228c29185a)))) (q (q (q (w 0x12543e288f3058e 0xcec50681e717aa 0x17ce03b82190566 0x25dc4f3800506fd) (w 0xa8c0d681c9172a 0x7d467c85471186 0x12542f987cd0b0a 0xcec062847708ba)) (q (w 0x9ac0f38bd5141a 0x125603b82190566 0x92c635894b17cd 0x13cc3218647061e) (w 0x1f4c2ff85db0e1e 0x8641598bd5092a 0x1dc506833b018a 0x1eb210cc44503ce))) (q (q (w 0x6c4421433b92ba 0x7ce12881f3092b 0xcec0e8810f1359 0x17ce135844509fa) (w 0x118c00083eb1311 0x141c449831d08c2 0x1f044d686cd071a 0x1114087838f0546)) (q (w 0xe3a000c1d104d6 0x143c4d6431d8222 0x225c47a813101e2 0xcec0e880010162) (w 0x86422285f30be2 0x1d4a000c26b04f6 0xcee1b0835b047e 0x9fc23082c7094e))))) (q (q (q (q (w 0x1ed40e888e686c3 0x8642228001070e 0xbdc3fc400184d6 0x11ec5268460871b) (w 0x1afc363883311de 0x19cc1ad438f888a 0x9fc1b082c70e22 0x11140d3810f071e)) (q (w 0xbdc3c5436184d6 0x304a1b0c38d06c2 0x17743d0838f85f6 0x3241c68acf0b8a) (w 0xcb437e436186c2 0xd8427e810f071b 0x15ca000c00104d6 0x1e321b0c5ad1382))) (q (q (w 0x60008507856a 0x1f3a2f9c5830bd1 0x10ac52040018002 0x2cec19785208ce7) (w 0x134c2ff8c130bb6 0x1e0c23b82fb10ea 0xbec43a469984f6 0x2644253877f0dfb)) (q (w 0x176c2f9471b88c2 0x8bc2d9476d8f0e 0x6bc0d8841d17da 0x9fc32287630576) (w 0x314c6378c2f0502 0x9ac2ff86d50cfe 0xab2117c78b03a2 0x1c4438d87890b12)))) (q (q (q (w 0x176c222876d045e 0x15f42f442bb8f0e 0x1c7423c471b8bb6 0x1c6c3c5822f070e) (w 0x2cec197876309e6 0x1a6415d85db088a 0x410c87810f22 0xaee0cc8ccc845f)) (q (w 0x30742ed895d0fc1 0x125c3b14699856a 0x2cec15d84eb065e 0xad4567852710ea) (w 0xaec17d87a28577 0x1c6e064845d1012 0xe1c13581d110a5 0x1db62ed8a930f72))) (q (q (w 0x86422286990e36 0xf7c24b8b768e37 0x13fc40747ab89d6 0x1184421c7091066) (w 0xd6c11f8753094e 0x8fe222890d0332 0x1c2441989b1101d 0x8fc429c7a71322)) (q (w 0x214a11fc44508ee 0x15f4402823f05f6 0x1a6422284770ffe 0x8fe15a8acf0bd6) (w 0xad42f5857d1001 0x1c6439a856890a7 0x1d8c2cf84f308f2 0x17fc222832f0c8a)))))) (q (q (q (q (q (w 0x117415d838705f2 0x1d8c56a870890bb 0x1ec43c9832f1322 0xaec17c82fb10ba) (w 0x2b3c11f8853070e 0x1a6415a844508ba 0x1a643b682190e36 0x410c8445045e)) (q (w 0x191420e87628003 0x43e7422f8bfe 0x2d3c2e88af48003 0xbd43df423f8536) (w 0xbe645e87be8577 0x84430182731339 0x2cbc3d042ff85fe 0x1a6608787f68c8b))) (q (q (w 0xaec15a89af0f7d 0x1eaa000c0010f1a 0x149c312823f01ba 0x8fe2be85ff0562) (w 0x10da000c0010f9d 0x244c43e471b9816 0x2712000c60b0002 0x5fc0aa41918322)) (q (w 0x314441415581fa 0x1a4c0f581248edb 0x7d44d6871d1186 0x1114081826b103a) (w 0x132c1f041eb818a 0x32fc12f82fe8f57 0xe320d4c2f50352 0x13fc0aa42ff8a1e)))) (q (q (q (w 0x41c6c0c502ab 0x1f0c17a8b508fef 0x26f2429c5d10bfe 0xf8242ec2fb05ea) (w 0x26f419784d3045e 0x152c14d48658f86 0x165c43282ab1766 0x196c312862307fa)) (q (w 0x165e42e80b110a6 0x188e32d82ab135d 0xcbc3b1822f189d 0x1f0c29388751676) (w 0x305a311c65b0c46 0xbd43ca818909fe 0x42cb862305f6 0x552311c7f71226))) (q (q (w 0x1f0c17a8b510162 0x188c2e585db071a 0x27ba0aac9130002 0x201409d81690702) (w 0xa8c3b181c903a2 0xc3c0f58cf909e6 0x196c081826b0eda 0x5a600080c51226)) (q (w 0x27b43ee8c251009 0x2ecc0d4895d0afa 0x196c3ff87c30556 0x5cc2798c4a8353) (w 0xe3c19787950ec6 0x7ae2ff865b0f7a 0x2cec0f582ab0e6d 0x111408185970352))))) (q (q (q (q (w 0x554489865b0002 0x33e4151416982d2 0x7ae08181a984d6 0xaac4ae8c270fc1) (w 0x1e9c05f81eb0f86 0x1ffc0e8838f0206 0x5a42e285db1526 0x244c32d8001088a)) (q (w 0x1d9c45b416982aa 0x23942228461094e 0x5cc091868b1126 0x3f41c78793017e) (w 0x17b217ac7b10bfe 0x176c17a87a90556 0x244c0aa81690f72 0x1f3c00082190cb6))) (q (q (w 0x55606281ea8003 0x17ac15a838d0f19 0x1efc00085790cb6 0x42bc865b1766) (w 0x21bc2f441698f9e 0x5a6000857902d2 0x5540fa81ed1185 0x5563df80c50206)) (q (w 0x42bc85070be1 0x244c54941eb8cb6 0x556155815483db 0x157c2ae85c31809) (w 0x33e463582a30c5a 0x40c062826b0e1e 0xacc0aa87b90f52 0x176c2e284450556)))) (q (q (q (w 0x17c20aac1ed0cb6 0x7ac0aa85790cb6 0x63e781690002 0x556135810f05fd) (w 0x5a62a88cc50aa9 0x7ae1ba81c50aa9 0x22c201ec03d0ae9 0x16ac56f41ed9326)) (q (w 0x2fd20facc51149e 0x16ac2b94219861e 0xdd40df8b9485eb 0xe3666f857485ff) (w 0x178410889cf05e9 0x141e1b6897485eb 0x4f22aec2b91375 0x1a54562894d0476))) (q (q (w 0x19bc00188210d6a 0xb441648885021a 0xc84016818502de 0x2ec06584f109fa) (w 0x4f64768a048007 0x8ee48782210aa5 0x71a2afc1870f3d 0xb1c0164597800a)) (q (w 0x243c10e85528b87 0x1786169872e843b 0x18d431883151421 0x17f450885628c47) (w 0x1da454586230b6e 0x12cc254867f0e6a 0x1b0c38e8719130a 0x17f61c388d48ac7))))))) (q (q (q (q (q (q (w 0x2311c4df116d 0xe1c5e2462d93f2 0x8ae11581608d2b 0x99a2d9c5b30c0d) (w 0x24e04d80930482 0x1f74404858916f9 0x181e3018cfa8483 0x196432789f90ffd)) (q (w 0x1882120c0010482 0x1502273c59509ce 0x902387cc1517e2 0x125413e424182aa) (w 0x90612087be892b 0x216a397c19b0a89 0x2f9c253826b11d2 0x189430386288e6f))) (q (q (w 0x2ec4609460792fa 0x1d9e2ff80010ff6 0x66c60a8bf10e09 0x304c17784df0bb6) (w 0x16ca177c5ff09ce 0x1cdc3d045b3845e 0x11e4638871c8e0b 0x16cc1878705070e)) (q (w 0x176c2ff8001088a 0x203c2f087a088f3 0x129c42d87091066 0x111423c8c5f116e) (w 0x11e63fd8001066e 0x311439bc2bf0609 0x1c123b4c5ff116e 0x216c38886d518de)))) (q (q (q (w 0xc3c1258769094e 0x11e42798c371622 0x419b87670ff6 0x2fc223cc5db0bfe) (w 0x8642ed8b11045e 0x16ba10cc5ff09ce 0x17fc431821909e6 0x1fec17787fb0bb6)) (q (w 0x86623c8001066e 0x32410c8a450f41 0x45b3880908f2 0x131464242198c5a) (w 0xcdc30582ef0f02 0x1e4a23cc7b10002 0x2d9c3d984790bc2 0x8643dc862d0002))) (q (q (w 0x1e04177879288f3 0x1ec423c80c50192 0xcdc31682190f72 0x5a210cc1550002) (w 0x15f42ae42ef86fe 0x131600382ee88f3 0x5a2aec26b028d 0x1f402781b106ce)) (q (w 0x12cc42f86850cde 0x95c12986370d6a 0x41c16882c9157a 0x5bc5628321021a) (w 0x2c1c2cf802d030a 0x1fec22284f109fa 0x158c40740178002 0x5c400857b070e))))) (q (q (q (q (w 0x1fec27e8001088a 0x196400087fb0006 0x18da001c2191416 0xc3da40178642) (w 0x13e26f86068007 0xe12080030f7d 0x27da03ec1af04f9 0x4f44d1410781b6)) (q (w 0x2b4251845a821b 0xc6c452827e815b 0x177c567413d84d6 0x8660d28ca682df) (w 0x3102120c2b717a1 0x6144c0445b8896 0x62e07d818a8947 0x2bca043c175010d))) (q (q (w 0xc04075829b09ca 0x11b42a485f089e3 0x171426b86210b92 0x3522b1c6590bda) (w 0x129c50040d581fa 0x9cc24c83e08b5f 0x258c10885270c4a 0x16ac32785ff0bba)) (q (w 0x2f9a24cc75b0b52 0x15c61545af8b5e 0x151c5fc84988bc3 0x1eaa24cc8090afa) (w 0x18b64b188b70a4e 0x1a6224cc4990005 0x2342c4770632 0x92c2d74699919e)))) (q (q (q (w 0x64c2798a830ec6 0x422287f91756 0x40c32785ff0bb6 0x1d8c41a896c8b5f) (w 0x2c8c382c4f30d12 0x1fec08180011756 0x16bc2ed864f03a2 0x176c59487da8b5f)) (q (w 0x1c1460b47638c9e 0x2ca43cc8187108a 0x16bc481876303a2 0x17fc2ed80010206) (w 0x235c3bf45af8c9e 0x1e1a382c4a7096e 0x193c2ed85af1652 0x16bc59487ac8b5f))) (q (q (w 0x1264404864f0bb6 0xac45e345af8006 0xc40485af0ec7 0x15ec18c86e88b5f) (w 0x111440081d1070e 0x240c3c946e98002 0x1a644f787b1030e 0x33ca34cc5ff0002)) (q (w 0x8fc1808793096e 0xac456888f10f62 0x1ecc1c386990f02 0x202432785af0dd2) (w 0x4222845d0932 0xac42f8423f8006 0x8fe489823e8933 0xbda2d7c57b1001)))))) (q (q (q (q (q (w 0x33c00042f78cb2 0x202211fc23f019f 0x223c637469991e2 0x1d9e15a895c8dd3) (w 0x310a3b4c06507a9 0x3244384476d839e 0x2aa42b347958e22 0x1ea60c381228acf)) (q (w 0xa023d5c9670d11 0x146c37547b38362 0x43608683408a37 0x1bae0c681930efd) (w 0x40c58685bf0f81 0xe7c0f0813a8f7b 0x1440c7823c8f87 0x63e489880880a3))) (q (q (w 0x111446b84a719e5 0x8f632780010bfe 0x1dfa3fbc0bf0f45 0x8f43fb8705165e) (w 0xc2ff823f088a 0xc3b1818f0c9e 0x22d41a1423d831e 0x61418c810f109e)) (q (w 0x1d6a204c40909fe 0x1c162a3857d0b52 0x1e1a11ec23d0ff5 0x2fc3c9476393c2) (w 0x17142f447818f02 0x18a42a586591206 0x196426f830114fe 0x7442bd8a428603)))) (q (q (q (w 0xc044898ce28a97 0xc11e823f0162 0x20140e886848603 0x244c2bc845d0f72) (w 0xac42f8895d130e 0x411e86590602 0x16ac31643018006 0x151c2be87050eb6)) (q (w 0x200c05f878a8c5b 0xc64087854b0c5a 0x111430587810ec6 0x240c31580010a52) (w 0x176c32c8b290bfe 0x41588ad08003 0x8f411f80030602 0x16cc15f83328003))) (q (q (w 0x1cd4383400398be 0x8f638e87190daa 0xc6c2d18aaf0dd9 0xc062ed8888847f) (w 0x822000c0cf0001 0xe7c00540cf84aa 0x152e2e686248413 0x208c3188a8710fd)) (q (w 0x16e4398876b188e 0x3dc42481228b9b 0x209c09140f7889a 0x18b632c85e8889b) (w 0x8458246858ff6 0x17a42a881690c36 0xf82383c3711286 0x2372270c4cf09c2))))) (q (q (q (q (w 0x48a38cc0d708a6 0x139459b4763902a 0x7d60fa88748f03 0x28743c9c02108e9) (w 0x97c3a947b986fa 0x15fc4a1425f86ba 0x112c2e6435d8a8e 0x18b22e6c4fd08f6)) (q (w 0x33a23a9c5dd0b0a 0x28723fbc2b30cb6 0x1e6a401c547037e 0x1ad240ac4d709be) (w 0x1f3a165c2cb05ae 0xacc674482792b2 0x209e3fb8826908b 0x212618c817d1221))) (q (q (w 0x17ba413c8270f7d 0x17843ec884f8b06 0x1ec62ee87b10e4a 0x1ec408187251645) (w 0x1f3c41382b905ee 0x1c9632d8b6685ef 0x17cc3d642f785ee 0xbdc3df45f38bba)) (q (w 0x19645b342f78f1a 0x1436272850c8f5b 0x22b4391840d0b4d 0x8e4411440d88fe) (w 0x103620688ad08f6 0x11bc1cf83731369 0x11fe2c183d507ae 0x174c2298a2f0015)))) (q (q (q (w 0x11fc2378475003a 0x7c223fc5dd0b06 0x1eb43fd41f1835e 0x64c36a85cc8b4f) (w 0x156c3e78ba3164e 0x2b1a2e6c7f70206 0xdac2b883e10b5a 0x11d41e285d308a2)) (q (w 0x1f14272847f11ba 0x241a1b5c5dd0f2e 0xc6c5d18b270d9e 0x217c206447f89fa) (w 0x1a243ba440d9066 0x156c3da8057081a 0x173427e81030182 0xdac2c187c4881b))) (q (q (w 0x2f643b68c7a86d7 0x1c8e27e81031066 0x97c19a824b160d 0x1a240c88773033a) (w 0x308c1f084010e46 0x173c301860108e6 0x1e6427282fb0c4a 0xdac32d8b570be6)) (q (w 0x169c23f85cd081a 0x2f431580b10ab6 0x40c17b80b50182 0x16541b083e084bf) (w 0x152c300857d009e 0xbec1c78caf0342 0x196440a875308f2 0x2f43cd85dd0fca)))))))))) (q (q (q (q (q (w 0xcd612f800105ee 0xcd423f87250f8d 0x97e000825f0206 0xd141a083151041) (w 0x97e12f87be866b 0x202209fc13f07c1 0x21243e5436184be 0x2c1c2d5850c86d7)) (q (w 0xb1c1b585ff0c9e 0x1e8c2728afd0c4a 0x1eb41b085ff0c9e 0x1f1a1b0c2f7017a) (w 0x188c1c782c71092 0x7d21b5c5ff0002 0xc3c3e3852109a6 0x423b8c6b0df6))) (q (q (w 0xedc37941f584d6 0x49c41685350056 0x1b4c3488985113e 0x1f940bf84ff03ea) (w 0x1e6c32780fd06d6 0x156c00083610fda 0x2d406080bd04be 0x1efc015c5dd05ee)) (q (w 0x199434380cc83eb 0x14d41718a7c819b 0x7d43c6425f988e 0xcac0e5897883eb) (w 0xcae52487b485ef 0x2a02045c08b0121 0x444533409187e2 0xd862c483008223)))) (q (q (q (w 0xdae15a82b10f75 0xe3e158854d0be1 0x133c1dbc45108d9 0x8be628822e8803) (w 0x2c6a206c1d117b1 0x11e6091847393ba 0x62405e86810245 0x232a23fc26b0206)) (q (w 0x1a2c34488e51066 0x43c20644cf8246 0x43c4d38856881b 0x269c37d44d3865a) (w 0x642286c26b021e 0x20d465b41918206 0x152e22885d88a43 0xcca2a6c2b3046d))) (q (q (w 0x2ce2199c20b041a 0x1b2c1e045cd89ca 0xa8c2de85668be7 0x1ef42e085678f82) (w 0x134e28784d28c47 0x7441c381030c45 0x2c02e808a8c47 0x7841d2857680bb)) (q (w 0x284077408b8b5a 0xc361868c6a8aef 0xc3c19281f306bd 0x1a062e78bc883e7) (w 0x18b2343c3870899 0x135c56b46cb8b8a 0x18942a486808de7 0x2f22340c4d7162a))))) (q (q (q (q (w 0x135c48c8993173e 0x189434086ca8df7 0x16bc3ee468189ae 0x188a365c7b50b5f) (w 0x108c1ec46238af6 0x12ec29b4723884e 0x94c1a144bb884e 0x213464c89068ea7)) (q (w 0x22823b6c32d021e 0x1d4a3b9c5210e4e 0x5e43cb4753863e 0x1db6287876c8eeb) (w 0x6ea350c6a1098d 0x9541a247b18096 0x15fc1eb42d785ae 0x1ef60e88a1a8f77))) (q (q (w 0xf623e0c45107c1 0x42465c47f7884e 0x20560818b208213 0x208e06080b50ce1) (w 0x1e2a413c58d1285 0x38c59a41f583ea 0x21361698bf6905b 0x303a429c19f194d)) (q (w 0x161e2e985c90b0e 0xa6211dc61d0475 0x634484461d8a9e 0x1ae412c485785a6) (w 0x15845938ada8d73 0x231a2b0c4fd0206 0x19545b3485d862a 0x2196227848490c7)))) (q (q (w 0x21be3af86e71715 0x15c243acac905aa 0x68458e48778afa 0x21fe48d846090fb) (w 0x32a2441c0c50245 0x17e44bc81cb8396 0x330425880cc8bf3 0xa92258c6690d92)) (q (w 0x1cec0e586650216 0xfbc0a785930d5a 0x31c2fc8ac90c22 0x213436f88350172) (w 0x9ac0bb8909035e 0x20fc0bb826b1346 0x2fcc84d0dc2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,5192928284428498097113735378665628),(6,10920940888539839766533),(11,1720444884026638401),(15,98967322140813),(17,8560307180278673342613),(21,76473081297118850762317849),(22,572010483352567861),(28,6494006103054195196039),(30,74357498236005667501695111),(31,1108007568553951367),(34,10330320810210796642311),(35,1261030437799796743),(39,1153060607928680605),(40,19647332181198187853430801),(46,435807790236709231395010084996),(48,8560257638483815964807),(52,6789217058628868120709),(54,1044947826981871749),(59,92914571714612),(61,127006949040225),(62,11363464594523139973161),(64,544759511306622050728527675525),(67,708130115032182807599855616017),(68,391847256468660244),(69,9076838540037728886919),(70,4422080338314117699579800034803847),(72,131406270963909),(73,515041091128496350622567727240),(79,6287802012427000061084647896956932),(81,102265387180181),(85,12081062043),(86,117661972979867),(87,968373436022988947),(102,25388475337673277540712452),(103,2515179741496173037654963013361692),(106,436899747228958745),(115,60755311558116503454810246),(123,3468379716618840866835),(131,66497856775238581711151237),(132,218258896773124),(134,314465182133603519358027694100),(136,1396163716596441095),(144,2109568691251538281200733216997384),(151,5792966772360890876038),(156,1049455825259896980),(157,15503769766),(158,4685765761686911189012),(159,75566055071188231870718099),(161,8043649699386536173714),(163,11363577191111095369757),(169,11806335077677747380245),(170,69824827531317),(173,19647258394216945212899336),(180,76473118397796776538341508),(181,130857387614409),(182,222105711403052),(183,139103322169528),(197,46733606690841),(199,17046364245),(200,10330613578272711319569),(212,26297272761822387823099924),(217,139646366048341),(218,732948758678933967724783665156),(221,10330415389651463372805),(229,2140020493476518051844),(233,108202698242201285109817351),(236,30829305680793252013326340),(244,130868618329269356206637097),(245,1044959371854258309),(246,9445881522747122237628),(248,89462466222551896017911816),(249,231996580512209646855947754486353074592011585564327942),(250,9334863232799689334808),(257,4686035992510108016665),(260,1040442028197036164),(266,114859759342597481028755488),(268,8302034753246343667857),(270,8707908162161353302184),(277,71635791567149200395419796),(279,9445881522749001294017),(283,140753998643369),(285,77682819007700592556933288),(286,12654934865555545899046),(287,4685936917165254262831),(288,905316444572688534),(289,139654017433777),(290,135255500955801),(291,4686035995257544867872),(294,16040902799),(303,980554901272057160655507292189),(305,106115355779217),(322,4611978786491584528416),(329,140204243222753),(339,1909596066832498726),(342,17114661089),(349,139101174472756),(350,130870721258093759498174490),(353,15571017912),(357,1819489987679600669),(358,37782252628212986168188974),(363,11806208965891655467037),(369,12987079838376621506589),(371,106115557081245),(373,103915996954781),(375,5132024102214232180264296217116804),(378,77077581330138582339649705),(379,1396185707030372393),(380,1112492474402766900),(382,15385147558010427047996),(383,127007083274373),(384,17114833128),(387,9298023808193998979227),(388,1135012671898681500),(390,26296424243128442590273556),(393,217707664891948),(398,463918595878305799),(403,210015244501051),(405,92368640942129),(407,140200686117036),(409,12886466733),(410,122113314269277611589181472),(413,77380587498735597725876384),(430,127007888842916),(432,17114833097),(436,4021732521227411881988),(437,101715093749812),(439,70125962606845551457730696),(444,135255500726324),(454,76775866388575340004229286),(455,140751784026265),(457,30830929165428868883472390),(459,9408884439714182586569),(465,999917328669024391),(474,98966247743509),(475,120960977641668),(476,2535556245424471096730552237522982),(492,224306412503116),(498,14021056788617746849869),(512,139102919499972),(515,210469454010749894714980565017),(516,436896998315532336),(518,1860043277261791273),(534,3320778767723590647824),(535,123709689569481),(536,8560221605838304977032),(537,9445746397715132317841),(539,74357498236005667501834374),(542,8560307186876347433160),(544,13023869716791220813832),(550,28412966809682178847457300),(557,188022595969049),(569,154485410668564),(572,2213847997219260776468),(575,3579060196456140087321),(579,122060220711062),(582,1013428127551529110),(583,9076798001593969074199),(586,51513832133278320795354939422358519814),(588,140753059094681),(593,4685909891720206098454),(598,13208337187768711561257),(600,2535531480880623379406947543465988),(605,12986944719391476154397),(610,5132024102214232180264296217116819),(615,232759023736076107084845989908),(617,69824827408437),(624,139103053717710),(627,1153060609606656157),(630,1135030266232471708),(632,1139527816062607517),(641,1585320400517718048),(643,1139538264241840329),(644,1261055728781828116),(645,7748194943148349920961368431214636),(646,423386198426787893),(653,9445881507353221210272),(656,227055661408321),(657,139653010940118),(659,140204712763580),(662,15839584452),(677,9224480046622621474994),(678,140753998717097),(686,1387155418836803613),(687,8264843959344669401113),(688,4685936918815998222361),(689,139103322153144),(691,31435871731111196553953302),(692,13208364209916567142441),(693,2398355979149968146454),(694,76170886942901916948562052),(695,169878909001766),(699,6641530511650326749316),(707,1040447525889581191),(715,810742502202318983),(723,16980435040),(727,126457259827241),(729,77380661434359820144066734),(737,851250155071479861),(742,9445872513898264404125),(752,10330568534579856220180),(761,257515709381291294091886379016),(764,37781330218942909754187805),(766,38387195238940657974779945),(771,1153060607593136285),(782,8744644003431160627348),(785,463918595274252313),(790,139104731594977),(798,1157563659545469103),(799,9482775003198496850098),(802,69518990471412669406175314),(804,1153061708313116862),(805,1720444885033214014),(806,9408965508355497582782),(817,7121289988698641997972),(818,213856219611140),(819,216055242866692),(820,218254266122244),(821,38552196011854871635480629561312821268),(822,4612122915425703338009),(823,222652312633348),(824,224851335888900),(825,99135754568056224505733137),(826,216057927548972),(827,12416393268),(828,29319919505397767626555414),(829,3800452665382795550742),(830,1044959372122824868),(831,3547445),(832,1153060607929000124),(834,139104731594848),(835,255044061059611529606949158932),(838,3449113),(840,3514649),(841,3547417),(842,12618144960200697331785),(843,135804451725513),(844,139103791677566),(845,3547423),(847,3252517),(848,37480131907821365579317276),(851,76170886942897517291208872),(852,3481897),(854,124826092160020613624643610),(855,27203967239144242988359686),(856,217707194990636),(857,216060075294796),(858,222105241501740),(859,224854020571180),(860,2140043014223769698320),(862,1480737233094692327419541605974025),(864,8560226109437798293637),(865,38386973855493776128655380),(868,217709342736460),(869,126457260343401),(871,3137847),(874,3547447),(875,1153038066262646953),(876,222657145061452),(877,990909030104211613),(878,1134992872366907445),(883,3547457),(884,1391668913867497513),(885,702645111263600673),(886,1396172513696170031),(888,3318109),(889,1153060607929000084),(891,257520848090832965900827885576),(892,3481929),(893,9445872500154704765134),(894,1148557007965921437),(895,17249067132),(896,210560637878294),(897,12349063264),(898,17114652879),(899,626472017376615899621697683624),(901,218254736023556),(902,4612100396326377136148),(903,9445881507354093650080),(905,120960574455941),(907,2576175530970856381356046849376309),(908,139102516387987),(909,4990064567963310287404148496597126),(911,1724914395572043808),(912,123709890871453),(913,1837521980321570889),(914,16980435137),(917,490941842641748012),(918,118211795779732),(919,9445746396615687774361),(921,3383655),(922,3481959),(923,7084410015749225414812),(927,886471457437845056170932953120),(929,4095636601008770613294),(930,1441187618108071968),(931,27808430103891370167156756),(932,9445746396066401747101),(933,27808430103891370167140360),(934,3579051193653321211912),(935,1445673074249859080),(936,15384967400829514850324),(937,11806488200064071442464),(939,17249067104),(940,31131979875570177766735876),(941,1148548762434330850),(942,1720444885033214017),(944,170428664692761),(945,1589788262325731348),(947,140750978818201),(948,8560226109437932413063),(950,1040471),(951,70126184003803232857030790),(953,53332488675393),(954,864776896872185889),(960,9445872506201683009693),(961,810733705034899477),(969,990909029164556421),(970,12581147889260707692582),(980,10330469431197724491796),(981,154484739457046),(982,16980435169),(984,10330415394599735599109),(985,11363433067675876753413),(988,1044959373129588869),(989,1040445876622360712),(990,13208337187767704928297),(992,117112150016204),(993,127007083323527),(1019,15052980062794308763721),(1022,16510288041),(1025,1044962121438535813),(1029,5571353610007513546817),(1030,175926223011869),(1031,12618036868861838114889),(1032,12618036870511105556559),(1033,31132238211055851418157078),(1034,10330568523584135995417),(1035,29319919527889374464344072),(1036,1720444885033271358),(1037,210015244755038),(1038,1540282755446382614),(1039,6383316631413488566420),(1040,1819489987478298665),(1041,1842001386330562566),(1042,110511187443849),(1043,1017930627264356516),(1044,28412966809682178847457288),(1045,3800466176181677662233),(1046,574468561313719730156464185493),(1047,1387155418501259289),(1048,1148536116574019782),(1049,3383639),(1050,3383607),(1051,2547993),(1052,2287634973514098982932),(1053,3136225744846726570006),(1054,210015244755041),(1055,3416445),(1056,309514329740872988338164072470),(1057,12581143382363686453321),(1058,140752992084137),(1059,1153061708313116883),(1060,391848905736101913),(1061,1589840493758890006),(1063,135255434010808),(1064,959353042293014660),(1065,8302034753246343700625),(1066,9445872506202152935572),(1067,29318849481636657039179805),(1068,140204713017564),(1069,1531274456680013844),(1070,314463973687462303789534789676),(1071,3383679),(1072,4686035995259021279292),(1073,17114652897),(1074,1108007568553976006),(1075,968391031363379333),(1076,11363464594523139842073),(1077,11363568183911840456729),(1078,101715093749800),(1079,1715941281379090457),(1080,141295566454848),(1081,1153060609405583580),(1082,38388007008281436214435865),(1083,1108016365720846534),(1084,4612235510912603635741),(1085,141304357945408),(1086,1013431976714576029),(1087,102770058275970783923052564),(1088,140204712886460),(1089,10330559516384881221654),(1090,4685909893919564873760),(1091,1724931989905735712),(1093,3121461),(1094,13245226163519336554518),(1096,140750978744489),(1097,3416405),(1098,38388006895679902000005140),(1100,1062973770363863209),(1101,29319919527919614859722784),(1102,74357498236005668642955430),(1103,3514721),(1105,1445708813008764960),(1107,1878030185027371028),(1109,574472488588319747308102787092),(1111,1139527817807634633),(1113,38388006922700398910677040),(1116,2629943),(1117,170428664815654),(1119,120960574963913),(1120,227053312294950),(1121,1387155418031357977),(1122,84122639433780),(1123,3320765255823988736044),(1124,17181630648),(1126,117110136283270),(1128,9445872513898734166197),(1129,120960709206164),(1132,10330505466592283009046),(1133,38388006895683750760939552),(1135,995415378712182941),(1136,121510330744989),(1137,1044947826982305928),(1138,3416373),(1141,25692699239112873404039188),(1142,3137857),(1143,3514709),(1147,7895931627206777421888),(1148,1720444883154198590),(1149,9335052421375286984858),(1150,139103053660317),(1151,1130538760830238870),(1152,17114341560),(1154,7674552683927042113669),(1156,19647332235247982129479712),(1157,869294244422164616),(1159,8707908162161353261224),(1160,26296534932603932594405401),(1162,1585320400987488321),(1163,1391681012522254396),(1164,119861063303365),(1166,15385147558008749203476),(1167,4686035998008270037021),(1168,117112082866324),(1169,117108257235078),(1170,1873533183275270176),(1171,292754868647698440),(1172,38388006873149807557754918),(1173,571992889354297352),(1174,1044959372391325892),(1175,2793753),(1176,1396185707835703334),(1177,2810165),(1178,1157541660923166784),(1179,1144052860663316655),(1180,89464347903039054343880729),(1181,4685765761686709780512),(1182,1391629878721429524),(1183,257511175503540295367743766536),(1184,135255500857497),(1185,1044959372659728548),(1186,83023128215684),(1187,138554371571889),(1188,127008023060648),(1190,1441221706257014832),(1191,9445881522749001547998),(1192,4686022485557972975654),(1193,1108007568553975958),(1194,109413085282471),(1195,900803498021822473),(1197,4686035998006323879974),(1198,17181515960),(1199,1135034664614461636),(1200,76171071437359852419358856),(1202,1720444885033271361),(1204,9298203972522273767557),(1205,169328817643556),(1207,2793801),(1208,1585336894332993561),(1209,99517816225964),(1212,170428463489062),(1213,869295895300423853),(1215,38387896215219308503482400),(1217,12544348967910376710164),(1218,3514711),(1219,1892536),(1220,3320765255824928448516),(1221,12544222866021097775172),(1222,1396185707835727910),(1223,9335160511064878760114),(1225,139104127500494),(1226,1711437685778513980),(1227,572024229193990182),(1228,572025878662758438),(1229,17181769959),(1231,1540282755446382662),(1232,905316444572688532),(1233,19647332235247982129446932),(1234,11806208974137992675345),(1236,140204578291884),(1237,29319919505397767626555417),(1241,1585320401255964704),(1242,117112149426308),(1243,1265580222016356412),(1244,12544348966810663952413),(1247,123709488111800),(1249,1585336894333091872),(1251,9076811512392852299974),(1252,4612122914324849532953),(1253,1139527817807437981),(1254,436899747228983361),(1255,1040433780048076967),(1256,1108009218089869510),(1257,74659729605326637284892836),(1258,7084112727589907767321),(1259,17248010364),(1260,3468402264857574031380),(1261,170432825442329),(1262,2531609),(1263,851279296895164548),(1265,11363577184513824161817),(1266,572010484694687769),(1268,1153056760107901097),(1269,2695449),(1272,1860056471401144358),(1273,257506036793998641153001570312),(1274,77379554359465331444269213),(1277,1139538264241578148),(1279,139654017376430),(1280,27808430166941764950343700),(1281,864776896871931929),(1283,2287567419519688425480),(1284,66497856833789775383339156),(1286,141298586280021),(1287,170427859386390),(1288,38387490413869084560539692),(1289,117112081981461),(1290,99516876472454),(1291,815249949046530182),(1292,7268863942938726662278),(1294,1044959372659425413),(1295,8560307180826013089926),(1296,1540278906014556182),(1297,6789217068524942598277),(1298,210015244755031),(1299,9334881263145278742681),(1300,69827377684565),(1301,846777897163235461),(1302,117661166788679),(1303,9076843046387410083975),(1304,7859159753297432412313),(1305,1022420481855627428),(1306,1148544912062750855),(1307,1022418282630906004),(1308,968391031027835033),(1309,77380661420849018577494191),(1310,9445872500153832145056),(1311,8560329705975069728903),(1315,38387453479834795660148768),(1316,79169199677481),(1317,1139534415078768788),(1319,139101174472878),(1320,1720444885033402430),(1321,138004548583588),(1322,9445872506202152796324),(1323,17181769943),(1324,12987079838376621940768),(1325,77380661434351023514378446),(1326,1261025489527668755),(1327,1261054627055607827),(1328,1148540514956067020),(1329,3394583749617892139028),(1330,9482513769128321556613),(1332,62871559003799854209179781),(1333,170432825565209),(1334,14130629332913497522198),(1335,12987070831176964505632),(1336,1711436584052031547),(1337,1720444884831576111),(1338,1711436584052072507),(1339,10330559509787811454981),(1340,140202431144134),(1341,170437120507942),(1346,99135754491495030974652441),(1348,1441220604597854240),(1350,115465402853036562720612384),(1351,1720444884026376251),(1352,76170591758968490734878868),(1353,16576921702),(1354,228702579736598),(1355,1589840494832894014),(1356,10920940922624901677064),(1358,571978045544669192),(1360,170982581968993),(1361,572025878662660121),(1362,14647975849153043628057),(1363,4686035998008135876640),(1365,1824027674583752780),(1366,1783495277937418316),(1368,1144052860663341242),(1369,12987070831177568526368),(1370,981902929958609095),(1371,2398355985747843219478),(1372,959382182505652371),(1373,314468205850118609733897420808),(1374,29319919527918515347783700),(1375,77380661420849021262217422),(1376,1040453574142902404),(1377,1720444885033402462),(1378,572017632325673008),(1379,139654017458350),(1380,14020088513050138124341),(1381,1076486768202145926),(1382,1013427028241268932),(1383,139104731537592),(1384,17114603704),(1385,7416419879479216906373),(1388,1035941177416278153),(1390,572025878662783005),(1392,139104731275448),(1393,16510427320),(1394,609136020496080754009288392838),(1395,1035946125218201747),(1396,7932928701997742432391),(1397,139101174431925),(1398,828750302635262087),(1399,1837521980522930254),(1400,135805256892580),(1403,707149264137109638),(1404,1139534415213011077),(1406,1148557007496159389),(1407,15503753325),(1408,1108003720128938134),(1409,1540278906820018201),(1411,15973802081),(1412,139102650900664),(1413,77378373745327715944472721),(1415,120960709206212),(1417,1148555358832697534),(1419,1860034480363323414),(1420,1126035162276708530),(1421,169328817643540),(1423,120960574963845),(1425,10330613566177009647636),(1428,17181884617),(1430,1535760461839351828),(1431,436899747228958749),(1432,990909029500035205),(1433,1040449725517054102),(1434,8560239617486827618436),(1438,15503655081),(1443,17181450409),(1444,1108003719927685270),(1445,122060220833942),(1446,4685909895569302102041),(1447,846776247694598292),(1448,869298094323679380),(1449,140751918342297),(1451,17181761737),(1452,117112082899092),(1453,1148536116775346326),(1454,37781330218939061262090262),(1455,1585320401457348633),(1456,11806208975237504303121),(1457,562985691106295840),(1458,127558449897625),(1459,2097383),(1460,122060220833927),(1461,628947897455209185317934907527),(1462,1108003719927357575),(1463,8744680027829260558468),(1464,76775608134141813517041800),(1465,1153045214429700177),(1466,140753394884805),(1467,9445881521098660233422),(1468,1950128462002274342),(1469,38387896242240904455692329),(1471,14093884498192760496193),(1472,1139528917520589001),(1473,1139527817807241369),(1474,1139528917520195737),(1475,138003609215111),(1476,9335065933273747693721),(1477,1441221704109490201),(1478,175926223011865),(1479,120960574455955),(1480,16913375373),(1481,117111478452371),(1483,1139534415481462938),(1484,153933775577108),(1485,1261043631738003476),(1486,1044952225498603718),(1488,1153060607123661005),(1490,138554371571901),(1491,1108007568822427783),(1492,137454457340082),(1494,38387453493361538668937248),(1495,4686036001307006148633),(1498,11806353092076257116189),(1500,609136020754357694537387278470),(1501,990910129817165977),(1502,120960709206217),(1503,1108007568822427798),(1504,117111478493331),(1505,7416419867933875028103),(1507,17114833080),(1508,1139534415078768836),(1509,1044952223686361241),(1510,1144037465621381325),(1511,9408979023553500029150),(1513,11806208975238309740589),(1515,10330568541177731350553),(1518,1837528577726980174),(1519,1720444884832075841),(1520,1842018980395655174),(1521,15385147560759206117436),(1522,1013429776953229513),(1523,9445872513898734149806),(1524,1139532205316579349),(1525,2793783),(1527,15385147558008279416877),(1533,118211795820692),(1534,1044952225699930276),(1535,140751918243993),(1536,4686022494354066022438),(1537,574472488588427835350440443989),(1539,12544348973408069525524),(1540,12986944727637813633041),(1544,8744801638765309755528),(1546,1153045214430617760),(1548,1945624866401779772),(1549,228702781145113),(1551,4612122914324513988628),(1552,9445881507354093740192),(1556,31133234447846165530746900),(1558,12618036865013211799574),(1559,170430141087763),(1560,7932928713543084351635),(1561,85771571437601),(1562,109957673000977),(1564,14020088513049064382509),(1565,122060220457095),(1566,122060220211335),(1567,170432825843750),(1570,1153060609606779053),(1571,1585320401457225760),(1572,240187571441019956135555612716),(1574,307037240588872628475169177628),(1578,572024229797994543),(1579,8744747577974843482260),(1580,67103316016415098771914884),(1581,7416460411875863240837),(1583,864795044384989340),(1584,8560329705974398263431),(1585,1783478785128718412),(1586,170978420686877),(1587,27203967239142594794635270),(1588,990909029500002437),(1589,1396163717401845785),(1590,9076870068535266394247),(1591,1396172513494868009),(1593,10330559516384411435016),(1594,14430052536),(1595,8486502191235465855176),(1597,12618144956902162350105),(1598,153933305774088),(1599,15503728793),(1600,2398346974700297814048),(1603,17114661048),(1604,1842007985816510510),(1605,38386973868998523199995908),(1606,11806353092076257017881),(1607,463922444504735785),(1609,1112492474403037348),(1610,4685765761686911090720),(1611,7859182271293958594710),(1613,11474370266987869290534),(1614,1035941177416278159),(1615,2140029502324100751364),(1616,170428463538214),(1617,14093884496543895789647),(1618,99135754491495030840434713),(1621,7707625167041774001019491640000556),(1622,12986944723789992796192),(1624,120960574529669),(1625,238050106417205),(1626,13208422760010325221414),(1629,11806353092076256960529),(1630,14647097629632178044934),(1635,14020088505352482988085),(1637,139103322218702),(1639,114859316620739711664037924),(1640,1819489987679658030),(1642,1013398437112578076),(1643,77380661420849020725223623),(1644,1842018978516606982),(1653,1139538264241578153),(1654,1013429776953229457),(1662,309514329408786528776199782420),(1663,1157551556527964224),(1664,76170886942895869164757156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2580332,get4 s2580332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2580332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ec35681af0395 0x54c0a886df1212 0x31c05c826b029e 0x19fc15e8494829f) (w 0x1d7c0a581cf0daa 0x53c4ca82471252 0x52e2fa826b0172 0xfbc0a686ad118d)) (q (w 0x26545648491081e 0x217c3af89650c66 0x1afc33f825304aa 0x52c4d1827f027a) (w 0x9ac32a88090bea 0x1b743d188070ff6 0x4f615b87b50cee 0x52e23a882d08d9))) (q (q (w 0x17e209ec3190279 0xadc3da87a30632 0x18ac33b89d70dba 0xad409e85290cc2) (w 0x5361f68592827b 0x53e2b989550ae1 0x130413f888b0c25 0x26e20a8c2df0192)) (q (w 0x257a0a9c0c9165a 0x194452d41cf8b8e 0xb040ab814084ff 0xaf631280a7814e) (w 0x18940ab8b970fe5 0x10ec0d580010c02 0x132c2a083370a7a 0xc141468132892b)))) (q (q (q (w 0x311416085550146 0xf141e483cb0c4a 0xaf424484870b8e 0x14f43008455172e) (w 0xa3626585410336 0x419b84950fe6 0x2e2414688f6860b 0xa3626585410a52)) (q (w 0x1e321e5c0010fe5 0xa0c36386911732 0x155416381ad0f7e 0x171c1e283c90c4a) (w 0x234424484870f06 0x15040b881ab057a 0x18920d5c53d0876 0x11545cb81ab02ae))) (q (q (w 0x1804182828d0796 0x55e26580010a82 0x50424380090755 0x29e31282c1014e) (w 0x29c2f282bd177d 0x10fc0cf83cb172e 0x18041ee83df02ae 0x29e26585410a7a)) (q (w 0x292c25282c10145 0x1fa4265860108a2 0x132c2a086010c4a 0x5ec3b840a3814e) (w 0xe5424240a782fa 0x16541a586288283 0x154c111890e82af 0x50628b81408357))))) (q (q (q (q (w 0x2f3a146c1730f31 0x10441f042bd8bc6 0xc1615a816e8583 0x28a1cac5170865) (w 0x171447f43c58a26 0x1408b44338c42 0x4a40088464892b 0x224c39886930186)) (q (w 0xb7c23f44cb8e52 0x155400e820088ff 0x151c43b45f9837e 0x135423646138bba) (w 0x1f2310c3e11232 0x28dc50e407d85ba 0x3ac4694629838a 0x172c2eb84848d5b))) (q (q (w 0x1b76169802c8b97 0xd6a39dc57d0aa9 0x2582173c1a105ce 0x9ac186435b803a) (w 0x20cc4358c2c861b 0x1ea4345868911ca 0x147c5304771817a 0x20b62ef87fc8f53)) (q (w 0xaf2426c4c91231 0xddc2ce42bd8a32 0x21de05d8cbc90d7 0x3232444c325151d) (w 0xacc448488b9172 0x2c0a44bc65f111f 0x136423a48a19266 0x22a628c8952914b)))) (q (q (q (w 0x4ec2b982ad13fd 0x1ab2456c5dd0afa 0x12bc30846ad89b2 0x22d61358b5c9163) (w 0x19ba45bc59f0c25 0x16d245cc0b70186 0x22f62ba85710492 0x10da465c05718e5)) (q (w 0x16244af48cf8b06 0x235626c846c91a3 0x17b2467c5dd119d 0x257a46bc2ab0cbe) (w 0x88450448dd8b16 0x23a628b803e91cf 0x11f2478c513007d 0x18142a5447d8b72))) (q (q (w 0x82c198830a8a97 0x24b44af42bf857e 0x11c247ac3cf11e7 0x14545f248f781c6) (w 0x19542a08c150a8a 0x1114450882e91ff 0x240e0ca89a49143 0x241e472883f199d)) (q (w 0x54a2dbc5b70c21 0x2dd442a415385be 0x213a42ac46f08ea 0x12e429b484f8bba) (w 0x148434444b9884e 0x24360e88a0e8a43 0x2cd23c9c0250f25 0x22fc2c4891386e2)))))) (q (q (q (q (q (w 0x277409347938f26 0x248248dc10312d6 0xb5448449139226 0x7441c385669213) (w 0x13ec21186788acf 0x75c3d58126925b 0x3f434341d78092 0x5a601081688d0f)) (q (w 0xb02499c5130c41 0x15042a184c909aa 0x125c20b89189297 0x17942278ac10916) (w 0x15c420e8484882f 0x107424349538bca 0x15c54c441d8832 0xf601e843692ab))) (q (q (w 0x25662f283a1138d 0xe4a4b0c4531571 0x11412c43938816 0x19d433786bb0202) (w 0xd141a082330d6a 0x58c1838166808b 0x58e2898bbe8203 0x23da12cc5470e75)) (q (w 0x1344237430786e6 0x24842e985548817 0x229233ac3710b12 0x36423746bb81be) (w 0x1eec1d6473b88a6 0x268a038c00500e2 0xeb61358187017a 0x12c44b2840f0c65)))) (q (q (q (w 0x4c05c802f10be 0x268c55b84c30dbe 0x24ec12383411212 0xc6c1d685f504d6) (w 0x744da402f85b6 0x1aec576813708de 0x2d8205cc19b09b2 0x20843a244b18302)) (q (w 0x109c21186d9118e 0x29d410a85371366 0x1a4c41f86e50e62 0x130e25a868b0d22) (w 0x17dc3068c390b25 0x12d421384230d92 0xd0a2c9c83f0e7a 0x1cc437382150626))) (q (q (w 0x29d441085930a6e 0x1c8a189c4b5107e 0xc4c39485371366 0x236407c866f0ce2) (w 0x130c5528a5f14ee 0x1ad2189c4b50326 0x13ba261c7531556 0x2e722c9c3db07be)) (q (w 0x2845fd46b58b12 0x1cf63678c3e8e47 0x14f40968411090d 0x2023a2c517182a) (w 0x261a040c3dd09ba 0x15c3a647bb8cee 0x23de1598ae0914b 0x1e02077c00501dd))))) (q (q (q (q (w 0xd6a2a4ca570a92 0x6fc2a9855507f2 0x1e0627e89d886b7 0x35622284b501a9) (w 0x2d9a49dc26f0395 0x24bc42d49638cbe 0x127c2ec485b8bc2 0x28605080a50912)) (q (w 0x126c20b80a90bb1 0x113c050846f08e2 0x14da050c5470bca 0x2e9c1d540a98ec6) (w 0x124334441794f2 0x141446d449b809a 0x104442388308cd3 0x177c4324763882a))) (q (q (w 0xdc42e988d091b7 0x236c27448d19242 0x13a61f983df0822 0xf3a117c5e3045d) (w 0x24be5c08371156a 0x17624b3c653045d 0x9242ba45d98156 0x17941cd85470afe)) (q (w 0x9fa4b5c5b10b6a 0xf6c5e6427f8a32 0x25d61b2898a92db 0x3182113c2270109) (w 0x2cca4bbc5470b02 0x3a4428497d874e 0x2da44a28b4a81d3 0x251626a83e090a3)))) (q (q (q (w 0x3ba4c0c50516bd 0x14744c940ef8012 0x26463028abe9317 0x191c5f3824b129d) (w 0x2144469499d8bfe 0x140a4d2c44f163e 0xc6c65d45038846 0x2640cb8084934f)) (q (w 0x92c2da4099812a 0x1c06d80808497 0x160467540818336 0xf1c12c40db8a8e) (w 0x16240fd81fd0aea 0x8020fdc5dd0a8e 0xf3456c43c7928e 0xa621e6cb490916))) (q (q (w 0x15d60e185530452 0x263a4a3ca15143d 0x152c1f0498f88aa 0x29243e7454b8b52) (w 0x26b648c85508b53 0x1e8c3f9844502a5 0x9624d7c7e9100e 0x151c48c89ad16de)) (q (w 0xfec29649b18afa 0x24dc4ff43fb87fe 0x1c603881c687ff 0x185411983e9118d) (w 0x85453a83450682 0xfa62f188a88467 0x14c429a84ab1891 0x19444ce48a9988e))))))) (q (q (q (q (q (q (w 0xcfc10b860e926f 0x8e4561421785b2 0x9ac4cb42399032 0xcfe2c0880285b3) (w 0x9122c0c65b16a5 0xaac4df48038bbe 0x41e0cb8106932f 0x1a02379c6590de5)) (q (w 0x3b431446818cb2 0x23c622a88f08c53 0x254a3b1c51f0ec5 0x104c27449538742) (w 0x22b62a388ac89d3 0x25521c1c3831259 0x95c028492d8af6 0xf9e1f38c4c80a3))) (q (q (w 0x75a2b3c57b0acd 0xc18441d781fe 0x28d417f800a8007 0x404110816685ff) (w 0x315c0804167803e 0x32458d41019722 0x88600088068193 0x1842184c4bd10c1)) (q (w 0x24da430c5f70922 0x23b45c549378a32 0x3fc66c475d8eba 0x126c476c129024e) (w 0x140455683d912ab 0x26e62138cac936b 0x1243388cd914b9 0x21a2024c8ed009a)))) (q (q (q (w 0xdd42aa486985be 0x45400548ed8afe 0x151c2bf889c9377 0x384331457f8bca) (w 0x11d41fe895e8bcb 0x146401f489d8a8e 0x1c7c5ef49bd8bc6 0x2e3a38fc1870636)) (q (w 0x7441c949c181ae 0x2c0c23d84bf095e 0x20cc23081110546 0x1a2c3448893106a) (w 0x3141358103088a 0xe4e15589868223 0x49223dc2af1679 0x72a025c04b0186))) (q (q (w 0x9bc2dd829d042e 0x33b42a2426f84e2 0x137c14ec749072a 0x10d41d54395833e) (w 0xf6c29e8b87090a 0xa924e2c5cf0b8a 0x9be18d82a104de 0x150a158c2b10bd9)) (q (w 0x177c59449c78ec6 0x150a4eec65513b3 0x268a2a0c54107e6 0xff4296454384d6) (w 0x15cc2cf8bde93c3 0x27b6087856693cf 0x2d9a4f7c29106b9 0x136459849f790e2))))) (q (q (q (q (w 0x114426488be93f3 0x40c0e881a893fb 0xf6c002856c8353 0x28162a388bd086e) (w 0x24fa504c3a9086d 0x21ec11b4a0b84ae 0x8de15983370bb6 0x2a047c08f012d)) (q (w 0x3f4226409795da 0x111c2248c66889b 0x2f0a43dc46508c2 0x6c0054a15822a) (w 0x2854618800a8037 0x24e250dc2a918b6 0x205a49cc8210396 0x2854073481780ae))) (q (q (w 0x28760c98a6e81cf 0x20d44198a210541 0x7f41fa8558943f 0x7f61b688e3079e) (w 0xc840c2850512fd 0xe7403a812e8ab3 0x11b43c98bfc825f 0x170444684ac8f27)) (q (w 0x1c2446c5670b7e 0x257c47a822507ea 0x321a038c2590a5a 0xc6c5da48e38b12) (w 0x2b605685d89443 0x112e27a844b1135 0x297c1ec89550d91 0x14d621185348bb3)))) (q (q (q (w 0x26cc4dc85030bb1 0x1b2625385588a07 0xf0a281c17f0a05 0xf7c4c8404d809a) (w 0x106e20d8c9c8787 0x2fe3d180bf0f19 0x226e13a80d116a1 0xf824aac3f50581)) (q (w 0x23a41f0451b8a36 0x1db43fa48e991e2 0x264625b87ea8feb 0x4c082810b0199) (w 0x9ac48489a3156e 0x103c39540138632 0x1d7c40c86331592 0x33635f867f10be))) (q (q (w 0x24ea082c11512f9 0xad4471410b84e2 0x2b743d142718fba 0x201c32f87fb0332) (w 0x9c440487670cb6 0x22543f448198fba 0x90405880df01e2 0x7444cc42419342)) (q (w 0x90613582410f6a 0x13f4120891f0f45 0x261c63a88010fe6 0x196c3fd88071032) (w 0x1f7415a87670cbe 0x1fea120c2711012 0xc243b3c95d0cbe 0xad408983098fe6)))))) (q (q (q (q (q (w 0x2c50a83089033 0xad43df8ad31032 0x1e043b34309865a 0x285457687f30162) (w 0x226c3f4800b0982 0x1d9e15a8ad31462 0xb1c17983090f45 0x37457643098f7e)) (q (w 0x226c3b3800b0f46 0xad43df8ad30612 0x19409a830981e2 0x2bac40382711012) (w 0x1f7415a82410f7e 0x34418481308ecf 0x202456987670016 0x1efc575880704e2))) (q (q (w 0x3463ee82b50482 0x17d404382e10c21 0x19a4214832d0a0a 0x20fc3b5869b097a) (w 0x1fca043c83d0eca 0x21c08782e198ea 0x6643fd87790f46 0x3440b881a70346)) (q (w 0x9043df8aeb100e 0x9c440487dd056a 0x31d43b687f2810f 0x1f7415589011012) (w 0x2f22120c7bf01a3 0x1fa440385c906e2 0x23940d488691652 0x2f40e882a30d9a)))) (q (q (q (w 0x2002138c10304d6 0x1e34138830996ae 0x21c12082718f46 0x1f7444b87b50cbe) (w 0x10d44fe83e08853 0x1fa426c8545182a 0x197c120842902aa 0x133428d44298fba)) (q (w 0x23fc138843589ba 0x90404384291012 0x1f7444b87b50cbe 0x1fcc32f89d88853) (w 0xf0a214c7dd0852 0x5a447a44cd8a3a 0x1fa41b889211286 0x13f463d881d0702))) (q (q (w 0x171c2e485db1012 0x1b4c4c285891652 0x1ed413d81d10546 0x20020b4c10304d6) (w 0x27643f9816916ce 0x13763fd888f0f1a 0x1ed40e889491001 0x20243b687f31546)) (q (w 0x137432d88070cae 0x21c3c684290ff6 0x202228dc7dd0482 0x1a6e32b86698eda) (w 0xb82132c2650409 0x137428d82b30d36 0x90404387dd0852 0x10a60628c1e85c3))))) (q (q (q (q (w 0x29aa26ec76d0fc5 0x24f4434451b9542 0x3ec3b2c26b017a 0x1e063b687ec8ecf) (w 0x229a088c11117ad 0x220c67e868b0b82 0x163c1614819818a 0x1a6c448481d8566)) (q (w 0x1a6e159881d0fe6 0x20042b181690ff5 0x196c000802b0fd2 0x15420b4c7bf0f1a) (w 0x1e4c2e381cf07fa 0x1fa42c48ae306e2 0x5c40b488070222 0x3443df869b0f6a))) (q (q (w 0xb843ee80870f1a 0x1ed40d082708223 0xac40041698d36 0x21a4151880703a2) (w 0x1a2c34488e5106a 0x40c3df826b102a 0x103418442718f1a 0x1de427f81910d12)) (q (w 0x1fec13887a3033a 0x5c4088835302d2 0x3443df869b0f6a 0xb843ee80870f1a) (w 0x31d41a98b2881a3 0x1f7406887f30bbe 0x43f440d185c2 0x5a61678b1a8223)))) (q (q (q (w 0x206a0c8cccb126d 0xda20ceca6b0d9e 0x29e41f0427187da 0x178c28e8bbe85c3) (w 0xd4e50c872c8613 0xa0a1b4c72b1955 0x7042f2421b8436 0x12d425e879a8383)) (q (w 0x6600c800a87db 0x21d2206c6570b69 0x21ac2a945e58bea 0x1a6e2be854704b2) (w 0x1a6a367c6e11715 0x8a41154793838e 0x2812114c81f0aa6 0x27fc56381e30ed2))) (q (q (w 0x151c2ee814f115a 0x8ae5b386550afa 0xdc4148889d0a59 0x1da64c3857d06ba) (w 0x20561d3803d12f9 0x20762da820b121d 0x16d240fc96f08c9 0x94105837f07b6)) (q (w 0xcd2012c551121e 0x278219ac75319a2 0x151c3dc896906fa 0x11645d447b98afa) (w 0x1fa2302c60510d7 0x21d63c688071392 0xf82441c6590789 0x834304437b86f6)))))))) (q (q (q (q (q (q (q (w 0x43f7488f9752 0x1d7616a875c8fdf 0x1512448c6571089 0x174c01e44398872) (w 0xe8428b8959090e 0x1e6c000879c912b 0x95412988a88f37 0x13fc0c28a89068a)) (q (w 0x1414451894c84a7 0x22764708b1e912f 0x2dc2422c65f1089 0x4ec4678249006a) (w 0xd8c12c42498a8e 0x22e41d989389147 0x29d410a80c3016e 0x201c222885b08be))) (q (q (w 0x20fc44983890002 0x1b9434786a90d16 0x301c40340b78d22 0x19644cd43898002) (w 0x117e4728c1a8767 0x20ba281c89f0a05 0x3b415c445f88be 0x261a42dcc6908ea)) (q (w 0x112453c1190572 0x144c48c40458426 0x233e1598b3c9153 0x3232471ca650f7d) (w 0x1141a248f59042 0x239434886df04fa 0x64c36686d3106a 0x11616a80c1016a)))) (q (q (q (w 0x1adc5648bdd0c21 0x13ec41f883308fa 0x20a434586890426 0xc4093891b02b6) (w 0x11415181d90052 0xb5448883170622 0x2d413581930206 0x21243e740298182)) (q (w 0xc644458c6a8063 0x116c20183e6808b 0x1dcc27f850d122a 0x31ac3698985113e) (w 0x31401880450672 0x156c0f387cf0052 0x14845914029817a 0xa63e780290206))) (q (q (w 0xc6014847b0f7d 0x27a2022c3af01a1 0x20242ee80310cae 0x25043c640318b0a) (w 0x4a05ac5850bba 0x279a0adc2d5030a 0x24a43aa81c910be 0x2ada0ecc5f5132a)) (q (w 0xf2c40343398632 0x180c13b8ba88807 0x116c4e7857e88b7 0x36c003845706fe) (w 0x31fc4b1878888fb 0x14863f787e48a1b 0x17740a789ff0491 0x1caa3f7c57d0a8e))))) (q (q (q (q (w 0xa92103c743040e 0x53a085c2a10216 0x2022150c20b0b6a 0xc643e542a5865a) (w 0xa9628682a510c6 0x81a0f4c26b03d1 0x18cc24883ef081e 0x292419e420792ca)) (q (w 0x2b220d2c171034a 0x1d7c3b58995040e 0x81e16a85f503d2 0x81c19ec8631011) (w 0x1fec3d688070ab6 0x81e05a87b5054a 0x2b021f7cae90015 0x81c3dd440f9376))) (q (q (w 0x840b342078f1a 0x9643cb8cd5038e 0x16441fc83fd02a2 0x8ac105890f0d4e) (w 0x9ac13d860b08ba 0x30020b3c57d0a8e 0x22b40a781c90b3e 0x1f1c3dc87930416)) (q (w 0x15f4156880902ce 0x182c15285dd0a8e 0x1fec05a820704f6 0xcf20b3c50d0f1a) (w 0x59e3fd81670bea 0x1e340b3836b130d 0x59e10389f7040e 0x2c7c06981050015)))) (q (q (q (w 0x1efa082c44f11a6 0x1db43e4420786a6 0x160c12280708457 0x9e2038c5470bba) (w 0x44c56042a5841a 0x166410e4353881e 0x25a04dc0930136 0x3741798c311456)) (q (w 0x25fa04bc1991216 0x666282832d02f2 0x26c21b5cc7f0f9d 0x83413c854b07ba) (w 0x103e105879287f3 0x102a1b5c36b0f19 0x87c10e440b88a2 0x9145c881aa843b))) (q (q (w 0x6ae2be85470bba 0x19843c982a50a95 0x9641bf8bcb0bd2 0xcdc29480b50bba) (w 0x2c1c2be854706d6 0x2dfa10fc00902ce 0x9f440486bf10be 0x15b42a5826b05aa)) (q (w 0x8340e182790f7e 0x151c305836b0bba 0x240b38b070afa 0x9140e3420d835a) (w 0x2d42ee821f041a 0x18fa106c57d0c16 0x96210fc5ab12e6 0x2d3c3df427d8cfa)))))) (q (q (q (q (q (w 0xdbc0cb8038854b 0x1774517839f0276 0x320201cc57d0a8e 0x331c2c88553035a) (w 0x129c0c28cb30ebe 0x87401c800b027e 0x1c41b683750d4e 0x190431d826b05aa)) (q (w 0x198409e87bf0e0a 0x2d5c42781ab048a 0xcdc29480b50bba 0x151c3c6836b0c16) (w 0xe60b38b070afa 0x1ed43f48a490811 0x65c1f6877280e3 0x2d44d880710136))) (q (q (w 0xfec1ee836b066e 0x59c29483db087a 0x83412285470afa 0xe438d8005145e) (w 0x151c3c680b50bba 0x1fcc0b38b070afa 0x164425a86148073 0x1b842a987e9107e)) (q (w 0xd4c1a081ad0f72 0x190413582d51212 0x2d9c40186610f7e 0x14a42a3857d160e) (w 0x61418c860b066e 0xe43c6816706d6 0xe437f8b668073 0x26411189fa80e3)))) (q (q (q (w 0x2b141288a49012a 0x4ec21b8035000a 0x201c3da85470afa 0x167c20f8419082a) (w 0x202401c80b50bba 0x1e340b3836b00e2 0x2560b38b0707b6 0x207204cc185112d)) (q (w 0x15f42a385dd048a 0x2d433085950137 0xdac03883370a52 0x1e345b38167160e) (w 0x257a04ac09507c2 0x4fe1ee83710e0e 0x2b4294852311f5 0xf7c04d861b0c02))) (q (q (w 0x91409f880716ae 0x177404a85470afa 0x2d43c680710072 0x1e6a0d5c167160e) (w 0x6b400f816510ae 0x116400588ed0042 0x8ec056861b0356 0x4fc40386010136)) (q (w 0x9141cf87bf04d6 0x2d42ee8b570492 0x1c4404831b0072 0x2541ef878d06d6) (w 0x59c583857d0a8e 0x83c13c8ba8803f 0x180417785b508a2 0x15f42a383dd07be))))) (q (q (q (q (w 0x202401c82450fea 0x59c583878d00e2 0x7c50480050012 0x2541ef85470afa) (w 0x9e200fc5dd016a 0x186c1078105098a 0x177404d898f0b6a 0x2541ee83df00e2)) (q (w 0x25240b38b070a8e 0x2d9c2be8803016a 0x2d9c330878d003e 0xcdc0b3852900e2) (w 0x193c4ce401f86d6 0xe623d89488043 0x2c300827510d5 0x141c3e185ad07c2))) (q (q (w 0x151c58381eb0fde 0x14842c1830108f6 0x1c65ab86590072 0x1fcc3f480d5003d) (w 0x2563df8071100e 0x26e2c182490c25 0x1fcc4038a290fd1 0x1c63df80711012)) (q (w 0x1a2436a804b04dd 0x287c38e86df0eaa 0x111418d81031606 0x2543ab80708097) (w 0xe63df803916ae 0x1c618d832b0ad5 0x251a04ac2db0e3d 0x2d622985d30b06)))) (q (q (q (w 0x2d41cf8a2f07a5 0x17742c185d308ce 0xdc44668470816b 0x1da205ac0b5073e) (w 0x11ec04d8b570c9e 0x26e3df8039016a 0x15c205ac37310b5 0x11d42e984510122)) (q (w 0x17742f789ef08de 0x2d410486b50b06 0xaac01c809b0e76 0x11ec2ee85830bde) (w 0x3b438940398f7e 0x1982048c73b0016 0x18fc5d485530c2e 0x266c23782890522))) (q (q (w 0x151c2ee85ef0556 0x175c234861c8137 0x11d41488258816b 0xbb405a862681ab) (w 0x15d42a582110cc2 0x175c06a846906ee 0x4ec0f0809b0b9e 0x266c15585470c26)) (q (w 0x2442ee857d0bde 0x261c48c80d4816b 0x24405a83a508a2 0x15f404d8572820b) (w 0x2d402081050a8e 0x1a6a048c5dd0122 0x1144105846f0522 0xe940208919115a))))))) (q (q (q (q (q (q (w 0x35439d8547128e 0x1062be83b3130e 0xa44144888f0d35 0x1f2204dc98708de) (w 0x2562fa879d012a 0x25408180710f9d 0x1c4115408d811a 0x99c046819f01f6)) (q (w 0x26c2eb84690aea 0x167c0e4853f02e2 0x2dac1ef808b082a 0x10445e86130276) (w 0xab415588071012 0xddc51f8a2f0766 0x15f44a3898701aa 0x1cec00f85dd0a8e))) (q (q (w 0x3292020c09108f6 0x1efa038c5e113d6 0x83c55840418082 0x1c6c13a814f1752) (w 0x15f42a385dd0016 0x24c053808c8123 0x28bc00f8267010a 0x15f42a38c6d0b3e)) (q (w 0x1dac51240858bba 0x25407d82a30daa 0x724042857504d2 0x22c63688ad0b3e) (w 0x11ac48c89590122 0x15f43dc895f08ce 0x14e429d88090a8e 0x11ec00f85dd0caa)))) (q (q (q (w 0x201c26c84d50992 0x177446b8b6709ae 0x2c62045c7fb010b 0x14b42a98467050e) (w 0x151c2ee86190c36 0xff44d6408d8afa 0xa1c10f854b08a2 0x49a048c5470386)) (q (w 0x15c16d8103136e 0x1f7440387a30fe6 0x154c2c887cf003e 0x151c25385dd0122) (w 0x280c583808d0afa 0x9d458c4091803e 0x2445b4844f0016 0x22c58386410c76))) (q (q (w 0xe4c33085930bba 0x2d9c04687b9010a 0x1044c3847b0f6a 0x2462045c7bf0072) (w 0x2d9c4af86610e0a 0xa62046c5470afa 0x190c42385d10272 0x1344271808c8123)) (q (w 0x2141c9808b09ca 0x10601c87bf0082 0xa72042c19f0871 0x2dc58b408b833e) (w 0x111408188d90d12 0x1fa43f98193096a 0x1ed400f87cf0ff6 0x10440387bf08f6))))) (q (q (q (q (w 0x1fca046c0390fba 0x10404680938222 0x202402084dc811b 0x2562be808d055a) (w 0x177402583811409 0x202423d80390f6a 0xecc40387bf055a 0x7c020857d011a)) (q (w 0x12e3f987cf012a 0x18fa046c03d090d 0x96204ac483142e 0x2b0404dc1c506f6) (w 0x25205ac7050612 0x190404680b5074e 0x7c08c85dd0eb6 0x2362a3899b08f6))) (q (q (w 0x2ea431e83ff029d 0x2c62c827508ae 0x22544cd81630136 0x151c51f85dd08f6) (w 0x1824107814e812b 0x9d41ee8ba907fe 0x28142a3800b0ada 0xa842ce40b58bba)) (q (w 0x71404d855307ba 0x28fc04a8483016a 0x2343308a05112a 0x266c23d85dd0a8e) (w 0x1efc2be80410072 0x108c5d6404b8096 0x1244da83d9011b 0x9542614095910a)))) (q (q (q (w 0x1b944448637191a 0xc6c344869110be 0x3d404a409b8326 0x64c18d809b11b2) (w 0x1d4c44480ce812b 0x1b9c42f8c8d0682 0xd943988727114a 0x167c3f480951372)) (q (w 0x182c00f8b070326 0xc6c01c80410fba 0x15f402583011012 0x12c4cd86590ff6) (w 0x1efc23d87b50afa 0xe8401e841c8073 0xe4c01c87ce807b 0x151c13e40398f7e))) (q (q (w 0x30d43bc40418afa 0x25654b85308097 0x78a04dc2d30759 0x16b409d81f90b2e) (w 0x2d601c827b0832 0x151c002833f1411 0x11443008b18816f 0x33c4c989ac819f)) (q (w 0x114c22d40cf84f2 0x278c5ef87c681ab 0x1a2c34488e510be 0x27943e3410584d6) (w 0x4e65f584628223 0x49636986910249 0x266c2f685850571 0x9ec00f81190bba)))))) (q (q (q (q (q (w 0xb244d1413f8072 0xcb44258970829f 0x24620b1c0fb0a0a 0x596587800b0142) (w 0x141c05a840107c1 0x15f42a3835d06e2 0x33a0b3c0db130e 0x16d41d4820f0012)) (q (w 0x2a067c547117a 0xe3410881df01aa 0x9ec2ee80cf0b5a 0x36c2be85470072) (w 0x592067c167067e 0x113c4a9897709c2 0x2c1c15c833f019e 0x193c2a3857d130e))) (q (q (w 0x4642d38725027e 0x1fa401c827b003e 0xa8c1b18138819f 0x110c07882590392) (w 0x254c20e80b50276 0x33c062826b0742 0xae406d857d0a8e 0xe413d8b670cb6)) (q (w 0x2d600f8119130e 0x11943e2852b1369 0x217c4778bdf0c62 0x111c35f86c7020a) (w 0x6b447588c30b72 0xd8c23e83e30082 0x167c062845d04d6 0x2c04e896b1012)))) (q (q (q (w 0x22f403d82430bf2 0xc040678b07016a 0x25dc2a3857d0bba 0x9ec5b3865b0572) (w 0x7c08c89870072 0x13cc00b8110813b 0x2ac35f84a510be 0x6b41f08ba91186)) (q (w 0x9642ca861b0c2e 0x2c22b809d0a5a 0x22f4121807b0bf2 0x11742ee8977016a) (w 0x2c1c2cf8547019e 0xae42be83011012 0xe413d8b670cb6 0x1fcc00f8119130e))) (q (q (w 0xe408c827b0056 0x20dc4654017803e 0x1c2c03dc2a30057 0x27613586b10396) (w 0xae07d802b14d5 0x7c01c827b114d 0x21c40c580ce8157 0x5c00f80390c16)) (q (w 0x2b1a00bc725027e 0x7741ea841505c2 0x5ac2bf81fd03f6 0x261c2c1839b1292) (w 0x33e0628746816b 0x33c3f280290fc5 0x13b4114817101f6 0x9dc25282f5094e))))) (q (q (q (q (w 0x181422c80ad014a 0x23741f0836306e2 0xe5c05a80170bba 0x151c3ad86410c76) (w 0x195c15c82ff0b06 0x261c01c827b16ce 0x14b2014c01f0232 0x7ec014836d1822)) (q (w 0x7c08c86570572 0x261c2c1803904f6 0x1b040e3402996ce 0x243c1b6804107ea) (w 0x233c3f7820b0d4e 0xe413d80290cc2 0x2d9c2a38583002e 0xbe0c3802e8053))) (q (q (w 0x2ac3e38a0d16cd 0x212400f40a58f92 0x5c403803905aa 0x2ac22f87e28157) (w 0x7c01c80a505aa 0x2a052c017100e 0x2704058846f0b0e 0x1e8c18684d913f2)) (q (w 0xb5418d809b0fe6 0xab415c88090f9e 0x7c08c80a5109e 0xa4403858304f6) (w 0x258c05a8039002e 0x1d9c01c40298052 0x14da04dc01f0312 0x227c09484650776)))) (q (q (q (w 0x1f7c00f869111de 0x992052c0170052 0x1edc3bd85850566 0x7c021805700a6) (w 0x2ae00b80290fbe 0x6b405588a30e99 0x1b1c0a388c30fa2 0x26c3f584b7014a)) (q (w 0x2f400b826b0312 0x542052c039003e 0x11942dc836315fe 0x31f2055c4c102a6) (w 0x21a43638691017a 0xe41358017100e 0x2f405540ad803e 0x9ac43486c711de))) (q (q (w 0x1f1a055c01f0072 0x15c3d788451736 0x2b405587e50faa 0x1b1c34880bd0052) (w 0x5c052880710d2 0x29600f803904d6 0x25644d2884d1599 0x256449980ab889e)) (q (w 0xbc3e440ad889e 0x7c0568b670cbe 0xbe19e80a50072 0x2d9c32b880d0f95) (w 0x21a447286e105be 0xe41358017100e 0x29ac40440a5803e 0x21a435f8835014a))))))))) (q (q (q (q (q (q (q (q (w 0xe41358017100e 0x5c403802f003e 0xbc04d8806805f 0x45c5a4402f802e) (w 0x17740038005113a 0x26e227801f0232 0x7a052c017100d 0x2b6052803913aa)) (q (w 0x2c05088df1381 0x26b41fe8b0e816b 0x2c050891907c2 0x151c227833f12a6) (w 0x1fa4050c9770afa 0xae416140ad815a 0x9ec08c857d015a 0x1032056c01f0072))) (q (q (w 0x2d9c3dc803d081e 0x17742a3857d160e 0x233c00b803904f6 0x11240d7809c807b) (w 0x280440c83230652 0x31407d817f14c6 0x5c45cc40cf896a 0x9ec012855281ab)) (q (w 0x15f42a380290072 0x36e01e87e8804b 0x5fc06783670e8d 0x33e25a80c501f6) (w 0x942fa85910cd5 0x15f42a3826b1012 0xe400f80c5160e 0x33c06d4025896a)))) (q (q (q (w 0x33e00f80a50072 0x36e06788910f69 0x90c34880d506ad 0xa041ed86c70496) (w 0xd6c0d682c70ada 0x17d415988ab0852 0x12d406d8809004a 0x29400b826b018a)) (q (w 0x7c014803d0072 0x96583857d0a8e 0x1ebc2a6851b1269 0xe400f85dd004a) (w 0x33c01e8337014a 0x1fea012c0ad01a2 0x674404403d92c6 0x7c05584f30a32))) (q (q (w 0x205405a40ab8072 0x1774227809b0142 0x1f92050c57d0a8e 0x7c38280a108be) (w 0xf43e582d50f3e 0x28600b88070072 0x334370875f042d 0x12fc25788e50cfe)) (q (w 0xc6c2fa82d5105e 0xae44bb800a815b 0x1f9404d82c31382 0x20240ec84a7015a) (w 0x1e7c3e582d50142 0x9ac13d81190bba 0xe400b8807003e 0x26e2be8547007a))))) (q (q (q (q (w 0x1040d6817d1211 0x7c01c826b0ada 0xc6c2a38029002e 0x2862be82ad1012) (w 0x183c0e48b790ebd 0x154c00e8591078e 0x2840df82590082 0x5c13582d50156)) (q (w 0x20242fa85470072 0xae43e7857d055a 0x201c01e809b130e 0x9ec00f8119004a) (w 0x1fcc01780170072 0x3ec18c88b4803b 0x1c3a017c193004b 0x241fc403d810a))) (q (q (w 0x1c1405b8a090f26 0x1dac45b86388013 0x143c26986d50702 0x7c01c8a6b065a) (w 0x29440485f5003a 0x151c0048b068083 0x5c13d85dd0fd2 0x19b42be84770052)) (q (w 0x7c01880a50072 0x2600e80410c56 0x15f400482930ff5 0x2afa004c0410bba) (w 0x10d447f401799ae 0xabc3df401d8caa 0x1f5400087d6803f 0xeda014c56302de)))) (q (q (q (w 0x196405140318992 0x106239811e8073 0x216135831b1345 0x9143b780051225) (w 0x2423885c9104a 0x26e5e083710b12 0x2860008983100d 0x1efa051c5df13a1)) (q (w 0xaac3df40a585e6 0x2b64a588da8157 0x242ed85150785 0x2de0b98764816b) (w 0x1efa066c6d512f1 0x246458740cf871e 0x253a06dc4e101ab 0x178c28f88310832))) (q (q (w 0x4461be872c820b 0x248208bc6af10f5 0x2184119411f81be 0x4ee1b8814a8273) (w 0x1efa09fc6ad0f7d 0x12ac22540eb81d6 0x37606e87be8297 0x105a0a8c2d50e19)) (q (w 0x1efa0a9c3df0a3a 0x224c4ba416584ea 0x5ae15487be82cf 0x1efa0b9c1b70f7d) (w 0xa543df41ab852e 0x6fe17287be836f 0x1efa0e4c2f10f7d 0xa643df40e581ca)))))) (q (q (q (q (q (w 0x76614d87be8397 0x1efa06cc0d90f7d 0xa3c3df40e181c2 0x3b607687be83bb) (w 0x1efa0efc28b0f7d 0x6f43df41e184e6 0x70e0e187be837b 0xae20e2c1c50f7d)) (q (w 0x9ec0e341e384f6 0x7ae17587be838f 0x1efa0fcca390f7d 0x28cc3df41fb9446) (w 0x82651b87be83fb 0x1efa106c9cb0f7d 0x2d443df4217919a 0x87e50c87be843b))) (q (q (w 0x1efa057c0af0f7d 0x219c3df422397fe 0x8ae5dd87be8453 0x1efa119cc310f7d) (w 0x324c3df406980d2 0x90e13d8c5e8477 0xed2122c27b0f05 0x274c3df424984f6)) (q (w 0x96651387be8497 0x1efa132c6d70f7d 0x12643df426789e2 0xe13d800284df) (w 0x7d2139c27b0e6d 0x18a43df41f584f6 0x9de13d857684eb 0x1efa13cc6630f7d)))) (q (q (q (w 0x9ec4ef427d9006 0xa1e4cb87be8503 0x1efa144c9610f7d 0x9ec077428b928e) (w 0x40613d810081df 0x1efa147ca1b0f7d 0x226c3df41c18382 0xa4e15887be8523)) (q (w 0x1efa04bc0970f7d 0x1b6c3df40918122 0xa5e4bd87be852b 0x278a09dc27b0275) (w 0x4400784630b82 0x4600487e6801f 0x327a13dc1af0505 0xa6613582a305ee))) (q (q (w 0xa6e23085bd0ac9 0x1ea092c1250545 0x3043d9407b81f6 0x25e41928298853b) (w 0x24b40d8c1b1035e 0x1afc36288350d52 0x28f460a83e08533 0x12740a242a18cba)) (q (w 0xa2c2e98920828b 0xf3c1eb8037042e 0x8242aa42178512 0xafc1a6824e8513) (w 0x1c4a107c20f0616 0x2cc07b40e381c6 0x3de2fa850a8167 0x13241f087230919))))) (q (q (q (q (w 0x62145cbbd09aa 0xdc449083d1187a 0x3443e74019889e 0x2ad428b80188553) (w 0x135426483e1085e 0x12b200cc28b177a 0xa2e399829f0b7e 0x270a14fc519138d)) (q (w 0x224c43f42ab82f2 0xb4c55b42af91ca 0x6b433a42b184d6 0x7444ad42b98162) (w 0x74436a8a0e857f 0x9ac2b781468587 0xb5c42e414783a2 0xb5e0c68bb50ea6))) (q (q (w 0xaa2170c0dd026d 0x16241eb42e5875e 0x2f04412837105d7 0xbbe1f984ee85db) (w 0x10bc17785890275 0x167209dc45105da 0x209c44c81b907ea 0x6e617685d306e2)) (q (w 0x113c09d80df0135 0x25541e9413b8372 0x174c1b8858d1132 0xbb45e0882508a2) (w 0xf4c28382c08373 0xdc409d85890ba6 0x2f0422882ed104a 0x4ec072809a8277)))) (q (q (q (w 0xaa204dc44f0372 0x2b8c1d78b29027a 0xf2420884e1039e 0x22fc1f98371023e) (w 0x16241e9411f8136 0x2f040058065023e 0xbac1b8809b060e 0xdc45e0800b00ca)) (q (w 0x2e4a032c09b060e 0x364005409b81ae 0x36a06bcbfb0452 0x43c15840db820a) (w 0x176c010411f8632 0x4ee28f898a8043 0x177c05188f10755 0x14f44e282c08147))) (q (q (w 0x32d209ec5cf090a 0x28a0dcca730462 0x212051c00907be 0x162413e41cf85a6) (w 0x101416a81388453 0x16242ef862c8273 0x1e00384948563 0x158c60a834b0d01)) (q (w 0x24a160c4d70cba 0x1e341608093860a 0x1ed411b878085d7 0xa43f980010c46) (w 0xbac16080450c16 0x1ed431187d48053 0xa43f982b30002 0xa617582c1008a))))))) (q (q (q (q (q (q (w 0x744135807b0fd1 0x6c60d888c280f7 0xacc3da807b0fb9 0x5bc17582c1008a) (w 0xac3da40298052 0x177c11788f7100a 0x197400487f10fb6 0x4400082eb008a)) (q (w 0x1882000c2c10052 0x1b2a008c44f078a 0x11432e8009168e 0xf7432e86fa8053) (w 0x1c4146407b8002 0x19ec0fa4071899e 0x43c21080710f0e 0x151427987b506c6))) (q (q (w 0x2c4159834b0062 0xb1c37985630072 0xf8430085cd0c4a 0x11432e87f300f6) (w 0x4426b80290002 0x5ba008c0010cba 0xa626d865d02ae 0x11401480a307c1)) (q (w 0xeac21940298002 0x29541408005000e 0x28f42ca854507e2 0x220c47b83e109b6) (w 0x11432e80090bbe 0x1fa41e580290002 0x180415040078022 0x332c0d3865d0c4a)))) (q (q (q (w 0x1a014c001000e 0x34c02e40318126 0x89c3e082631496 0x15140718ba1087e) (w 0xba417d8a4f0062 0x1c0d38ccb0052 0x6022865d0002 0x1fa400082bb0d01)) (q (w 0xa6474800a800f 0x1a000c001050d 0x47a003c0010796 0x90c312403182ee) (w 0x20e201cc5ff0b66 0x1760bf80fb065a 0x1c63d8866f0669 0x22c203dca130c21))) (q (q (w 0x15450540938bee 0x3d407f866481a7 0xfb44c887a481c7 0x1fa425b87a282af) (w 0x1fac40d87ec83eb 0x111416a8716844f 0x8de2e08a00845f 0x18d20dec1bd0f69)) (q (w 0x514057424394da 0x87c00580a5037e 0x3940b581f90456 0xbe415d84ee815f) (w 0xdc61e8b01092e 0x2bb40998c97034e 0xfdc072816b022a 0x88a0a2c22b03f2))))) (q (q (q (q (w 0x8143da41f98cae 0x3840e28278840b 0x1fcc14387fa81c3 0x87e2eb81b6838b) (w 0x20220e0c1c90381 0x1e620ccc7a30332 0x2ba140c7d5096e 0x1a41f740af828a)) (q (w 0x5160b581a30466 0x1c9c42f8abd044d 0x12c0ab8c330a66 0x30f422184f30347) (w 0x2bb409a80b1079a 0xa3c119800b022a 0x89e057816b012e 0x8b2119c1e10589))) (q (q (w 0x20c11982110386 0x25b4250849f049e 0x164401d85250b62 0x2db42458b490912) (w 0x20e2dc84430c1a 0x87409985d70799 0x9f42ef800902d6 0x1ca441f8082843b)) (q (w 0x55c29485330346 0xa5c10840838096 0x175c119803b049e 0x2e1c24385b10286) (w 0xe8c5d3803f1876 0x177c63a808309e6 0x25c2c088070012 0x5c4057814502d6)))) (q (q (q (w 0x874058834906aa 0xd44148800b022a 0x16042ef82270446 0xee0a2800904fa) (w 0xf6c4b683ab0b95 0x17540ef85570b3a 0x3841a8828f03f6 0xec00281c111c6)) (q (w 0x5ac00485810446 0x7e40e285290fe6 0x87c24540058fe6 0xde08a8133006e) (w 0xd6201dc5d1036d 0x70c19782111476 0xa940f0816b0cae 0x9e40b5803b05f2))) (q (q (w 0xfe27f87e48077 0x1e8c2fa84bd0331 0x1ed2041c8090ff6 0x19a400240978ffa) (w 0x6c09b403b8076 0x1db4002401b95da 0x33c0d987e8815f 0x140b589010cbe)) (q (w 0x38601d82bb100e 0x1f643cc8281165d 0x323a0a1c44508ba 0x1fec1f6864509fe) (w 0x117415d8807014a 0x50c0028009088a 0x38405280050f6a 0x11422e82650076)))))) (q (q (q (q (q (w 0xfb40878840808b 0xb1c00287e5007e 0x33c15d8807014a 0x5ac1af8171007f) (w 0x1140e4832f01c2 0x5d43bb40cf8076 0x29401f8c330f3e 0x33c0df826301c2)) (q (w 0x20a01fc03b008a 0xec15d8807014a 0x195c01f803b81c2 0x5ac381403b8076) (w 0x1e52022c529007f 0x7444cf85690c5e 0x1c243da88330e66 0x1fa43d180a100ee))) (q (q (w 0x2d941208579070e 0x39406e80b1000a 0xea022c0450076 0xfb43614077918a) (w 0x20cc34a40838442 0x20c3cf80a10e12 0xec07280dd0162 0xe1c0228077088a)) (q (w 0xe22022c005010e 0x2c4022803f1086 0x1403b84450076 0x18c3da4005810e) (w 0x33fc54982928077 0xcdc0028009015e 0xfe0048800800b 0x1162ed86570a99)))) (q (q (q (w 0x153413585670f69 0x176c32b8005021e 0x1ed2031c087007e 0x18c0c74045808a) (w 0xad4480880880c7 0x240898ae680ef 0x2860e882d88107 0x1dc2fa80050a0a)) (q (w 0x20b400487b51002 0x1fcc15a89bf0ff6 0x1604403406380c6 0x18c11087f300ef) (w 0x21c4f6880080c7 0x1413587f30012 0x2d1a03bc0770f6a 0x1de03b88070cb6))) (q (q (w 0x2c6a031c0630fd1 0x1ee472883f00f6 0x2be03b8add0009 0x9ac19687011079) (w 0x2bc3d18c9701e2 0x1dc03182b5000a 0x2e606f80b8815f 0x8f439a87bd0901)) (q (w 0x744287832d054e 0x4c40788b470f6a 0x26fc51687f30cbe 0x69c04383af007e) (w 0x1fec5b28579056a 0x30bc0f94087815e 0x1b1441a86a918de 0xfc0e88b1b0d7e))))) (q (q (q (q (w 0x26fc3f9865f034e 0x1e8c16f8b650af2 0xad405787fb0172 0x9c058800500ee) (w 0x1603180871246 0x14013c58b0f69 0x202405787fb16ca 0x1ada002c2b51202)) (q (w 0xd041a2831504aa 0x1dfa031c7531912 0x1e2203bc17702fa 0x1e22043c18502fa) (w 0x2d2057c6eb0abe 0x2463b40b58caa 0x3862f184cc819f 0x2dda098c5e302a5))) (q (q (w 0x67c01e41438012 0x51611a81b8807b 0x83a0a9c3b90441 0x30c007416b8416) (w 0x4f62e2813c801f 0x1ed20bac2b70f69 0x5cc3da418f84c2 0x66612d87b482e7)) (q (w 0x1ed20d1c58f0f69 0x9743da41a78566 0x1e603c87b48367 0x1ed2037c06f0f69) (w 0x17c3da406b80d6 0x19e03387b480bf 0x1ed20dbc1db0f69 0x7c3da407380e6)))) (q (q (q (w 0x6e60ff87b4803f 0x7920e0c2010f69 0x79c0e341c383ce 0x71e0f381e2838b) (w 0x15442aa82250389 0x76e0ba85ee8393 0x9f40e481df8bbe 0x78e16a824683c3)) (q (w 0x1f320f2c5051699 0x79e004878b000a 0x7620f9c4b5198d 0xc642a141f9858e) (w 0x77e01381de83f7 0x2a0ffc1c718e9 0x36a033c07300ce 0x16dc2564073889e))) (q (q (w 0x1afc33f87330ebe 0x16fc53d864c81b7 0x1ccc2b484ad0b3e 0x76a100c1d1106a) (w 0x2c020edc0270bb6 0xcc580420b95ca 0x2ac4804033873a 0x7262e981c8841f)) (q (w 0x17aa105c44f0415 0x8bc110421d804e 0x20840b68ca0843f 0x68c2f7422584aa) (w 0xc7c2d18a50844f 0xdc40e4846c845b 0x5cc10241c98b12 0xd60db80350422)))))))) (q (q (q (q (q (q (q (w 0x2ee20b9c0070f8d 0x10642f18519137a 0x146422788650c92 0xd601a81b8840b) (w 0xee01d806f0015 0x173c5c38acb0909 0x1be2f186470c92 0x7b20dcc19b05c1)) (q (w 0xaec329896701c2 0xd7c0cc82e681c3 0x13e408b41998342 0x173c1c08200822f) (w 0x3c42f18489090e 0xa7c13f41ed921a 0xca435842118ca2 0xf82085c10b0646))) (q (q (w 0x8a119c541053e 0x10740c8402383fa 0x6d20c8c5e3057a 0x34071811d0d3a) (w 0x2fbc13881f2801b 0x2f8c0a6861481c7 0x1f208ec4b5107e 0xb3c538407d84d6)) (q (w 0x22e407a8b22829b 0xb540f4423d8cde 0x187c01b82068483 0x1af201bc22b01ca) (w 0x1ac005405380a6 0x123c100405f80be 0x2d62035c5e3121a 0x1dd2072c44f01ca)))) (q (q (q (w 0x18c5774201830a 0x53a031c5010a56 0x1a34281414f84da 0x1ea2103c6e30dca) (w 0x193c115c5ff09ce 0x5d45e3424f8042 0x1bb212dc18b0f1a 0x232024c049106e)) (q (w 0xb4416488c71422 0x14140168185047e 0x200412d88090636 0x12cc254826b0012) (w 0xa0c00a8988811b 0x1ae200ac8e50ea2 0x2eb411f8a47084a 0x326a11fc31b0a02))) (q (q (w 0x1bbc37681d50722 0x284411f86b3118e 0x20ec0a782d101fe 0x1e3418d8193080e) (w 0x20040ba88090492 0x242ef85ef0602 0x2343ee826b0346 0x23625984a908ee)) (q (w 0x291c3b582310199 0xc6c28085a50c6e 0x108c2d08bac819b 0x2a3439f41d58a02) (w 0x8c639887390ed6 0x2bbc64480151249 0x1ae200ac4b30952 0x434523842505a2))))) (q (q (q (q (w 0x5428085a1175a 0x96c4044015829e 0x231c024878c821b 0x284411f81df15de) (w 0x12cc25488010fba 0xb416882c90012 0x6ea024c26b021a 0x23944498691001e)) (q (w 0x2bbc36686d30ce2 0x3d407f80cd0dda 0x9ac18d883b002a 0x200440482490f1a) (w 0xebc18085ef02ea 0x177c00485790092 0x82007c185011a 0x1fa200ac8590276))) (q (q (w 0x10c41f0400f801e 0x275c1154049956a 0x2364d2860b1012 0x2345c2805d0f19) (w 0x129c00788d30162 0x3fe5de87dc819b 0x1ea401c859b04e5 0x216401088810c9e)) (q (w 0x82a010c5df0012 0xe613b80ef177a 0x113c4698b1f03be 0x33400485df001e) (w 0xb54009400f894e 0x9ac07d83388027 0x21c16a81fa819b 0x234c06f80b10a52)))) (q (q (q (w 0xcdc10081fa810f 0xb5446980b1010e 0x77c3c74087894e 0x21e043880681df) (w 0x6140a480250025 0x3c0438157096a 0x1fac0c580ee8027 0x3e0078013010e)) (q (w 0x12d425e802f02b5 0x1bc441080988027 0x9635084c70846 0x941f383eb0ded) (w 0x1b9c3498070804b 0x90c3b580f901e6 0x942fd849311f2 0xb419082c903aa))) (q (q (w 0x14142bd80570326 0x1c618181c4804b 0x21e046824f0fd9 0x2e143c6802501fd) (w 0x129c40380870292 0x1b743d140258fd2 0x129c19b80211012 0x4c0078025100e)) (q (w 0x93c4044025807e 0x2f4a043c807094e 0xc9c31b8a1104aa 0x1b5436f876b00c6) (w 0x74418d898d106a 0x1e8c25984a9010e 0x4c0078025096e 0x2c7c01c400f807e)))))) (q (q (q (q (q (w 0x177c004844f11a6 0x177c01386848027 0xe6013862c804b 0x26943fd85171151) (w 0x4f40a14063961e 0x2d428c853d0ec6 0x18c3f440878caa 0x23632a8c2080c7)) (q (w 0x26600784a700c5 0x71a05ac00f0ff5 0x294a077c16f066e 0x139c1f88a3d00e2) (w 0x1d141f080810b2a 0x5bc077819b0e5e 0x18b401386591106 0x1c62ef84a7016a))) (q (q (w 0x5f45c580570e9d 0x1e3406281ff0fba 0x21a040c2d5066e 0x20440480878012) (w 0x2640388807094e 0x1d7c1b44081816a 0x31540f4851104aa 0xb545bd83191166)) (q (w 0x12bc00488010bea 0x23440440ef897e 0x129c040819b01de 0x2d403888070132) (w 0x23622f87908103 0x217c472821b01ed 0x2e2c0a786df0dc2 0x1e340be83210bca)))) (q (q (q (w 0x2440082d50492 0x3bc043808c81df 0x1e4073408d85aa 0x4dc08a8af681cf) (w 0x39c041803b026a 0x204046819b02ea 0x1c440384bf016a 0x1fa2038c4a70132)) (q (w 0x2143ff40818026 0x130416988070042 0xcdc253879f015e 0x71c0b74085848a) (w 0x2360428337100e 0x23404cc4c10f45 0x177c01c8806811b 0x20404c808d010a))) (q (q (w 0xe6038800f094e 0x19643a2888301a9 0xc6c374408182de 0x20043d180858aba) (w 0x51c402408d8012 0x21c004808d0f4e 0x18c0ef84a70ff6 0x3c25380710072)) (q (w 0x1f1c4f28784801f 0x74414c40398f96 0x1f3c32d854880c7 0x3c2538b0f0026) (w 0x2364f287e880e3 0x69c10e40af80e2 0x2be057878c816b 0x196c4ec802b0fb1))))) (q (q (q (q (w 0x2bc05a87890fca 0x3c03880390cb6 0x3c3e7402b8bbe 0x1c628d88068073) (w 0x1e2c3c785f50141 0x2694279800900e2 0x1c63fd802b094e 0x1c4050c1a7012d)) (q (w 0x1fa2038c0390bbe 0x9ea057c807096a 0x2bc3fd40e785ba 0x82015c02b00e2) (w 0x7d2010c7d3049e 0x129c40486fd0026 0x8600784a70042 0x26941bb87a91011))) (q (q (w 0x2bc2538071961e 0x3de0d185f081df 0x3ba07cc6570439 0x863fd802b0042) (w 0xae21188871945 0x20e41678329118d 0x3ec1ec882308f2 0x208c16e847881df)) (q (w 0x3be07d83d901de 0x356289851701a9 0x3ba026c3670099 0x3ec0eb8121070a) (w 0x2d2077c26b02f6 0x8405ac5df0cbe 0x1fa207fc00f0f9e 0x1c40380130132)))) (q (q (q (w 0x1df2009c021094e 0x67440287e101de 0x1e3425785af018a 0xf8c4ab8b0f0fd2) (w 0xf84210842f07e2 0x30542a2874909e6 0x4c0d0887d0116 0x2432f8007100e)) (q (w 0x8407f84a7010e 0xe2003c00f0f9e 0x2c6a003c007000a 0xb74358400f922e) (w 0x4e429b4013859e 0x20fc37287310a62 0x8634586910d26 0x4a411a80f300a5))) (q (q (w 0x1b9c34983430246 0x260416880950e62 0x64c01683210a0a 0x12e43954039800e) (w 0x20fc39880e70c1a 0x1404345869311ca 0x15c40b812909ee 0x8e400940538bea)) (q (w 0x1a4c42f88d90e16 0x260455387310e4e 0x4e0bf80c10a0a 0x10616f80bd0081) (w 0x1361b3881f0099 0x2652020c0fb0081 0x45a045c2d510de 0x14bc1b2838b070a))))))) (q (q (q (q (w 0x1be444f86730782 0x1b3436886d31126 0x60c21580550af6 0x168c0b388c68133) (w 0xb240ea85b90e52 0x2214298809505a2 0x141401683210ab2 0x7445b1402d830a)) (q (w 0x2c448e4095830a 0x7340a281f68183 0x11241c58c8a81cf 0x1cc42308a850a5e) (w 0x1a3c34988930df2 0x1d2c09483650d16 0x74a026c04d00ae 0x1ccc230887b0b7a))) (q (q (w 0x1a2c34484231126 0x1d2c094804d0762 0x6c2026c17f00ae 0x3be33f86d503a2) (w 0x1aa079c1a701f1 0xb1c22185270f52 0x224c157883508c2 0x17fc094868b0d12)) (q (w 0x20040bf80c500ae 0x1ae00485af0fd2 0x234a050c5df0141 0xe407cc0b117d2) (w 0xb601687e88073 0xfc40487cf0072 0x17a201cc0070142 0xe433080ff804e)))) (q (q (q (w 0x1e3405085290bbe 0x177c32780fe8073 0xbc3e740a18072 0x28440385df01e6) (w 0x1ca01cc78d0072 0x17440440738c9e 0x4c4039405d81f2 0x176004805d0143)) (q (w 0x314004804d1001 0x3cc035880881e7 0x242d7805d0fd2 0x4c0bf805280bb) (w 0x13cc41a81ec8027 0x15c09488170d12 0x242d780091002 0x27ac46c405382fe))) (q (w 0x2d6c1c080f1077e 0x11c41b189191062 0x4c40bf80530162 0x242d780131012) (w 0x4e227880700ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139103322169537),(1,633902378211949151103434850357),(2,1581209),(3,14429167669),(4,231),(6,732891937246901155241738297365),(7,4612235508163488948244),(8,9335065928324133093429),(9,41875043112712541711246521224722194457),(10,140204712886487),(11,77380661420849021262217415),(12,123709488275657),(13,6789145001034830217362),(14,1148541613527793821),(15,12415565864),(16,84931650950845872663339040),(17,574468258676400430279296196660),(18,139102650105896),(19,1908776),(20,74357239909522245839634564),(21,314473646016451016044577366048),(22,524924963852240179963982520373),(23,563003284097769497),(24,47833118318621),(25,9076766475296462413959),(26,574460400068223070638363279400),(27,636377653827542561888771711028),(28,7932784552169680838696),(29,84122438541352),(30,9445881507354093265041),(31,102),(32,4611924726801770946568),(34,17114341416),(35,1261030437799796743),(36,70125741286450713058222216),(37,109960827248721),(38,21103604058729287194569774648600502292),(39,1153060607928680605),(40,2398355975300804952081),(41,42373503578914314117757464897764139028),(46,5131982004390635394229921036705817),(47,80274080735272),(48,8560257638483815964807),(49,93394205502135723322843161),(50,14295834777),(51,110510717607976),(52,6789122479187865673780),(54,1044947826981871749),(55,77380661330763833568460990),(56,120960709206142),(57,1148557007831883989),(59,85772108046369),(60,110511187370024),(61,126038375953625141144420405),(62,1387177408263987241),(64,9335065932173900685465),(65,118210923012243),(66,38387195184885366476054557),(67,140202833838295),(68,391847256468660244),(69,4686035995257544810521),(70,954832946500902937),(71,62871780364736985262334092),(72,42540468488704678120736752740846436404),(73,1711436583985127484),(74,4612149942519683522601),(75,16510287912),(76,6308084431703607999594648471674897),(77,117111478526099),(78,14124528214732862243056539596235096068),(79,6287802012427000061084647896956932),(80,9408979014755863404744),(81,123709756727496),(82,106115556941876),(83,105562780213273),(84,29319845686869884097708052),(85,12953526324),(86,9445746397715669622944),(87,138552692973661),(89,3468379716619109343251),(90,123709488111656),(91,562979092425809942),(92,1013427026496037017),(95,85772108210197),(96,15385255662543895494709),(100,1387155418501259293),(102,292766964684947481),(103,999917329072111816),(104,1581128),(105,257513593465923039463133675537),(106,1013432526470570197),(107,968391031362994228),(108,117107988783156),(109,765084727047614655724807225385),(110,86321931657268),(112,9408979014755863240756),(113,4650222623862509807152185874222300039483899908),(114,968391031631585332),(115,7748766923128263027132948168384520),(116,117108525670534),(117,117108525670452),(118,117107988668468),(119,130870905910195824808501273),(123,140750978744360),(127,17181884456),(128,623993416772075996859885322293),(130,9445881522746920943823),(131,8117414155484079988869),(132,218258896773124),(133,14611217446454457188356),(136,118211795386501),(142,126043946487514037456699436),(143,391848905266167837),(146,1844845557902167146504),(151,64987179291706597158600849),(152,1148544363515273416),(159,1013428127953821748),(160,9076811512392852299977),(165,4612122917624860950560),(166,1711436584052023349),(168,4612100396326712680468),(169,255044968012293737145826770982),(170,69824827531317),(173,37782510909645567746605080),(177,69825498578969),(178,12013690932),(180,1387177408666705940),(181,5172638442649035714316601402818702),(182,222105711403052),(183,139103322169528),(185,1139534415010627648),(186,12416393256),(199,106114751766568),(200,1148557008301645974),(204,77379554359468630515884072),(209,15638011944),(210,792349633160537377042269175849),(211,12953526312),(212,31133049971380634846961684),(213,828760198978109492),(217,97318524297256),(218,732948758678933967724783665156),(219,96218475716648),(220,8301863581822665949236),(222,11073388584),(223,106115557187636),(224,8560081975006121230376),(225,126455045472297),(226,774709854475821097),(227,864792843481686057),(228,8117526769662610022441),(229,846774597487591476),(231,4685765757837211050004),(234,38387195238936259928244256),(235,3800358069446904061959),(236,846777896022474804),(237,17114013736),(238,103916265185332),(239,14429659176),(240,8560307181927672258692),(241,4686035995257544810528),(242,572010485164548121),(243,6845628440),(245,103915527053364),(248,89462466222551896017911816),(249,114852565035850290759737397),(252,828752501322260532),(254,1022420481855488052),(255,7933005280783525912617),(256,105563586043937),(257,4686035992510108016665),(258,5192928282312287594472423474921662),(259,1445708812404727833),(260,1022418281489924148),(262,1139527817807241268),(263,17114341428),(264,9408979014756534509728),(266,114859759342597481028755488),(267,8560248631284561641524),(268,8302034753246343667857),(270,140753998643240),(271,4685864854623951003701),(272,8322211925),(273,140751918014516),(274,14906365363179219132454),(275,135253420605480),(276,118210990121012),(278,14093884498193162969135),(279,38388006850642805409718325),(280,130568674459805665699946528),(281,77380661308245835633057952),(283,27808430027330176501858324),(285,1112492474402897972),(286,1002816060207582238714305232900),(288,15975443353524182097961),(291,4686035995257544867872),(292,83568588398613),(293,74659729605326637284753460),(294,16040902799),(297,7140200499893041555766133372977193),(300,9334881253798960111668),(303,980554901272057160655507292189),(307,1139527816062410804),(311,140753058865204),(314,1044952223887433780),(318,127557778481204),(322,4611978786491584528416),(323,123709488111668),(324,8560172056894273388596),(325,1022632168038130917407990292518),(329,140753998389300),(330,990909030104014900),(333,7261944470583309496451026114625556),(334,11363433067675876794373),(335,9445881507353758130336),(340,589888),(341,1585336894333091869),(342,17114661089),(344,139103322169545),(348,117111477542933),(351,38388006922706995980443689),(353,1950115267057360918),(357,1819489987679600669),(358,37782252628212986168188974),(363,53171695937603870008635611007513075741),(369,12987079838376621506589),(370,1646656),(382,15385147558010427047996),(384,17114833128),(393,37782510914153566225899545),(398,463918595878305799),(407,140200686117036),(409,12886466733),(413,77380587498735597725876384),(432,17114833097),(444,135255500726324),(449,3579060206902842753046),(458,9445872500154502979729),(465,999917328669024391),(498,14021056788617746849869),(500,1148541614467752086),(512,139102919499972),(513,14362312789),(517,120410818715796),(525,126457260597391),(534,3320778767723590647824),(535,123709689569481),(544,13023869716791220813832),(550,3468379737510031597588),(575,4612122915423555657753),(579,122060220711062),(589,1787969185918369801),(593,4685909891720206098454),(600,1441187619047546897),(604,12987070831176427577376),(605,12986944719391476154397),(613,13023815693936053395461),(624,139103053717710),(627,1153060609606656157),(628,9298167940976609992911),(644,1261055728781828116),(659,140204712763580),(666,12986944728737727979552),(684,572024229395660865),(688,4685936918815998222361),(689,139103322153144),(691,3800421132487279058966),(693,2398355979149968146454),(713,1135030266232430748),(724,105562780344361),(727,126457259827241),(737,851250155071479861),(742,9445872513898264404125),(748,693273625967052098187840192537),(761,257515709381291294091886379016),(766,38387195238940657974779945),(771,1153060607593136285),(785,463918595274252313),(790,139104731594977),(805,1720444885033214014),(819,216055242866692),(823,222652312633348),(827,12416393268),(828,29319919505397767626555414),(832,139103322153148),(835,31133308234815860547723284),(838,3449113),(840,3514649),(841,3547417),(843,135804451725513),(844,139103791677566),(847,3252517),(852,3481897),(856,217707194990636),(861,1013427027301343385),(868,995365344825319489),(871,1873567268337057817),(874,3547447),(876,222657145061452),(878,572010483352510493),(883,3547457),(889,139103322153108),(895,17249067132),(897,12349063264),(908,139102516387987),(912,123709890871453),(917,490941842641748012),(921,3383655),(926,210565000257574),(940,31131979875570177766735876),(942,4686035992508765741081),(944,170428664692761),(945,1153061706769506511),(950,1040471),(951,70126184003803232857030790),(952,255041944922882352690147565590),(980,140202699579596),(981,154484739457046),(1019,15052980062794308763721),(1029,5571353610007513546817),(1030,175926223011869),(1031,12618036868861838114889),(1032,12618036870511105556559),(1033,31132238211055851418157078),(1035,240188780772654411993527296020),(1041,1842001386330562566),(1044,28412966809682178847457288),(1045,3800466176181677662233),(1049,3383639),(1050,3383607),(1052,2287634973514098982932),(1055,3416445),(1059,1153061708313116883),(1064,999917329071644804),(1065,8302034753246343700625),(1066,1153060607593455764),(1071,3383679),(1078,101715093749800),(1080,141295566454848),(1081,1153060609405583580),(1082,9298113859840010362933),(1083,1787975784867209222),(1084,4612235510912603635741),(1088,140204712886460),(1090,4685909893919564873760),(1094,31435871731112847163596822),(1097,3416405),(1103,3514721),(1104,3210116313280722411545),(1111,1139527817807634633),(1113,38388006922700398910677040),(1117,170428664815654),(1120,227053312294950),(1124,17181630648),(1128,1135024217777578132),(1129,120960709206164),(1130,1013427028241186973),(1132,10330505466592283009046),(1133,122060220833990),(1136,121510330744989),(1138,3416373),(1139,8117346605888185802900),(1145,1135034664614502596),(1146,1000352269387117550816654073881),(1148,1720444883154198590),(1150,139103053660317),(1153,11806353092076122742801),(1154,7674552683927042113669),(1155,15385147558008749203492),(1164,119861063303365),(1166,15385147558008749203476),(1168,117112082866324),(1171,292754868647698440),(1173,571992889354297352),(1174,10920936402532599889945),(1175,76473118361778427094761673),(1176,1396185707835703334),(1183,257511175503540295367743766536),(1186,1013431426824708302),(1192,4686022485557972975654),(1202,1720444885033271361),(1210,12544222866021097775177),(1234,122060556394709),(1235,11806488217657465446417),(1236,140204578291884),(1237,29319919505397767626555417),(1239,9298122900028573261874),(1241,1585320401255964704),(1244,12986944723789791436832),(1252,4612122914324849532953),(1254,436899747228983361),(1259,17248010364),(1260,17181630665),(1261,170432825442329),(1262,140202833797321),(1270,463918595274326057),(1272,1860056471401144358),(1273,257506036793998641153001570312),(1274,77379554359465331444269213),(1278,123709756711113),(1280,27808430166941764950343700),(1281,864776896871931929),(1283,2287567419519688425480),(1294,106390084249001693230407705),(1296,11806488217657465602077),(1302,117661166788679),(1316,79169199677481),(1317,1139534415078768788),(1324,12987079838376621940768),(1329,3394583749617892139028),(1332,62871559003799854209179781),(1338,1711436584052072507),(1352,76170591758968490734878868),(1354,228702579736598),(1358,571978045544669192),(1361,572025878662660121),(1363,4686035998008135876640),(1365,1824027674583752780),(1369,12987070831177568526368),(1370,981902929958609095),(1373,314468205850118609733897420808),(1383,139104731537592),(1384,17114603704),(1398,828750302635262087),(1400,135805256892580),(1404,1139534415213011077),(1406,1148557007496159389),(1412,139102650900664),(1413,77378373745327715944472721),(1417,1148555358832697534),(1421,169328817643540),(1428,17181884617),(1432,990909029500035205),(1444,1108003719927685270),(1445,122060220833942),(1460,122060220833927),(1465,1153045214429700177),(1468,1950128462002274342),(1473,1139527817807241369),(1474,1139528917520195737),(1478,175926223011865),(1490,138554371571901),(1495,4686036001307006148633),(1502,120960709206217),(1507,17114833080),(1520,1842018980395655174),(1527,15385147558008279416877),(1537,574472488588427835350440443989),(1540,12986944727637813633041),(1546,1153045214430617760),(1548,1945624866401779772),(1556,31133234447846165530746900),(1585,1783478785128718412),(1586,170978420686877),(1587,27203967239142594794635270),(1594,14430052536),(1597,12618144956902162350105),(1610,4685765761686911090720),(1624,120960574529669),(1664,76170886942895869164757156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2580332 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x314029804d1011 0x17440080130fd2 0xe43c680090b5e 0x94009c7dd000e) (w 0x1ec08d8a94804b 0x17d40f1831b001e 0x1f3a007c2d504d6 0x1fec40480b50116)) (q (w 0xab201cc8070f1a 0xe43fd804d804e 0x960128013000e 0x2be426b80d510a1) (w 0xe622787fb1496 0x14e28b894501a9 0x2b40b880410f45 0x14c4d284d90cbe))) (q (q (w 0x202400787ce8083 0x15c22780070082 0xe440387fb0146 0x1d7a007c0250026) (w 0xb7c2fa86110586 0x135c078877f100e 0x14c4d28b4b09b2 0x28c004878b0f12)) (q (w 0x1c00787890f22 0xa6a007c0250026 0x3bc0e887110e72 0x2b3c00081c68083) (w 0x4c01287fb0bbe 0xa7407a809c8003 0x4942d1807d02d2 0x9ac0e8804100c6)))) (q (q (q (w 0x20243f480c500ae 0x1c00088071002 0x3c00480250b5e 0x1fea000c7dd0f1a) (w 0xd1c119400f8026 0x195403788c9038e 0x3c00481310a32 0x77c000c0250002)) (q (w 0x4e26b8080801f 0xc6c16a82411831 0x1061698a20804b 0x1043d18b850059) (w 0x201c49888350dbe 0x200413582bf03a2 0x1fec00287cf0012 0xe543bc402d9012))) (q (q (w 0x1fa404284b10f46 0x1b7c18d86590026 0x20040e88931106a 0x143e7826b0012) (w 0x4c01288068027 0x3c00380050f9e 0x1c01680011012 0x149a009c00f0002)) (q (w 0x193c00484eb0006 0x84409681908007 0xfa409680ac805b 0x2412020c6550a32) (w 0x1de4423800b049a 0x41428f87630746 0xc45d88fd0132 0x5403981d10fd2))))) (q (q (q (q (w 0x4c404185df0c9e 0x143e780091002 0x25440040038ff6 0x243fd8003100e) (w 0x1c82001c0050f9e 0x3240d287a3053e 0x20d416a88e50dbe 0x22ec40387e90d9a)) (q (w 0x2b44187802d0082 0x21c28c865500de 0x20043e781d10006 0x1400480070026) (w 0x63ee800f0002 0x24bc55a841311b5 0xdc45de840109c2 0x201c0d1844f115e))) (q (q (w 0xebc154819303c6 0x202404680070002 0x1b3a001c78d0ff6 0x1fa416a8249123a) (w 0xc00c862d100e 0x1c3c688090552 0x40d183af0bbe 0x69c32b80f68007)) (q (w 0x1fec0178806801f 0xc0400787cf0f1a 0x40d18003055a 0x3e17280008007) (w 0xc007833703fd 0x4bc24540038002 0x58424e8048801f 0x2c03f806d020e)))) (q (q (q (w 0x3c08981150256 0x782007c5df032e 0x1154024836d00da 0x162463a800f0ba6) (w 0x269c3bc85c300ea 0x1fec49888350dbe 0xac413581d10f46 0x20243f48807010a)) (q (w 0x94404400f80ca 0xb940ef803f001e 0x200404a86fe801f 0x2ca400789dd0ff6) (w 0xb940ef85df0012 0x600380010006 0xbf2001c1090d61 0x32c16a883f01c6))) (q (q (w 0xfa003c4b502a2 0x1f3a007c0bd0d0e 0x3c3c640138dba 0x3e00087f309fa) (w 0x1e8c00781890f19 0x3e3fd88090fba 0x1f4a009c0050025 0x1e8c0098005023e)) (q (w 0x1f3c0c680010fe6 0x3c3fd87a3000a 0x13cc58987ce801f 0x20e42268771061e) (w 0x1e3451680bd0206 0x17fc3f980091002 0x1e8c0bc800f0002 0x47c0f340138fba)))))) (q (q (q (q (q (w 0x5600087f30232 0x176c2f689ed10d9 0x9ac00087f30c9e 0x1fcc009800f023e) (w 0x80400980150002 0x563d18013000a 0x1e643e2818d023d 0x1fcc0098005002a)) (q (w 0x1fca009c7fb0002 0x76c3c640158002 0x31c001401988fe 0x2c6c03e83170622) (w 0x7442b380db050a 0x1f3c0c680190b5e 0x12f423f878d000a 0x20044038a2d05be))) (q (q (w 0x54007800104d6 0x1f743d180090026 0x1a5c2f440038ff6 0x325415c81ce801f) (w 0xaa440487e905a6 0x541108003075e 0x660c682a88027 0x4e00183af0026)) (q (w 0xc0098361100d 0xb612388088027 0x12f405e80210a11 0x9ac03289ae8043) (w 0x417280210f1a 0x54009860b0006 0x1e8c00183af0032 0x9c2f840038ff6)))) (q (q (q (w 0x176c3b687d28027 0x158c43881a701fe 0x201c00a822102e6 0x71a00cc0030a52) (w 0x158c08c80190022 0x201c00a822102e6 0x69c00940038006 0x40c05b40138cbe)) (q (w 0x42001c0150006 0x1e32008c807000a 0xc00ac7cf000a 0x401887f28007) (w 0x68c00740038006 0xe00187a2801f 0x2c2c0b8804b1355 0x196c17d81a70676))) (q (q (w 0x180c40484fd0c46 0x139432d85cd15fa 0x201c3f483af070e 0xaa43fd87cf002a) (w 0x88400180091002 0x70200cc0010fe6 0x8601386070366 0xbe44082c70199)) (q (w 0xf5c23685d311e5 0x2cc40e4403186e2 0x158401788088083 0x64c40380091002) (w 0xc11087e909ca 0x1fcc00c87fb100e 0x12c251402f8002 0x4dc099819701e2))))) (q (q (q (q (w 0x37c0ba803b044e 0x17f403287dc8077 0x21542e489d70076 0x1e3406f87191706) (w 0x201c3f484e5005e 0x2400c88010ff6 0x43f982210006 0x153c02f80208033)) (q (w 0x151427388d5087e 0x17142e48873182a 0x13c07f8159036e 0x196426f800f0d02) (w 0x3e37980e90e32 0x3c00880df038d 0x1fa440385630de6 0x43f982210032))) (q (q (w 0xe64470400f8006 0x19c01883d30ede 0x68c00483710136 0x19e441187f68023) (w 0x40c22681d70706 0x24400814b04d6 0x202200cc4ff0fba 0x5fc00c4021808a)) (q (w 0x427f87f28033 0x3c5168018805f 0x43f980091002 0xc00080110ff6) (w 0x1f72008c00f0c16 0x1fcc00488011056 0x30439440198002 0x129c271853111a2)))) (q (q (q (w 0x64c017860b0082 0x641d782a905aa 0x3c00180110ff6 0x11740a4815a8023) (w 0xbe13589ec8033 0xc00780190029 0x662008c0110ff6 0x2e200cc65f034e)) (q (w 0x239c0e2403182ea 0x246460a85e70aa6 0x11bc2e9840b1962 0x1aec05c810109b2) (w 0x4a01dc0df0336 0x20043e780150c46 0x2022009c7dd0012 0xc43c6875d009a))) (q (q (w 0x4400087f30026 0x20a2022c00f0006 0x29c07e85f316e6 0xf626c8655007a) (w 0xf4024c75d1011 0x1e3201ec33700ae 0x1142d7803d0076 0x28b43ee8013066e)) (q (w 0x4426c800f0c16 0x1fcc00488010006 0x1243c640138002 0xaa40d18031055a) (w 0x1fcc0098041075e 0xc000801109b2 0x3146144011801e 0x2440082a9002a))))))) (q (q (q (q (q (q (w 0x2bc3f480010fe6 0x44007860b0ff6 0x16421383bc8027 0x302427a8c6318ce) (w 0x1c54394880f1022 0x199c34184450dea 0xc45f7811c8063 0xc745f088770e82)) (q (w 0x272416a844504d6 0x1f740a880cb0176 0x2bc0048801145a 0x4c00087f30fd2) (w 0x44007860b0ff6 0x2c440581328063 0x5d4018807902a2 0x1fcc3f48445015e))) (q (q (w 0x1fec00988750002 0xc6008800f0c16 0x1cac3ac84fb02a5 0x7cc0a68093035e) (w 0x224c41f890712ea 0x32c05d82d5088a 0x1ca4129403b82a2 0x20043ee803b0dc2)) (q (w 0x1fcc3f480af0012 0x182c3fd82d50002 0x4c0188011001e 0x89402d81f08077) (w 0x1a943418903013e 0x19bc33386e10d9a 0x9ac18e81d1000e 0x2ec4e482d5088a)))) (q (q (q (w 0x54401d83af0196 0x1fa405780130062 0x440087f30ff6 0x44007860b0012) (w 0xcc40c789f4800f 0x197c0d38019065e 0x1f3c0aa88090352 0x4e06280091002)) (q (w 0x1fcc00887e90eba 0xc00780070002 0x200451688a08033 0x1fa400982d50012) (w 0x3c00087f30022 0x176c59480070006 0x1c00c88090caa 0x6610f80148027))) (q (q (w 0x4dc18d80b10111 0x5400c87dd00f2 0x202200cc78d02ea 0x1e340cd801903b6) (w 0x5411787dc8033 0x292427982188063 0xc6c45984a712a2 0xc4135802503a2)) (q (w 0x1e3400488010bea 0x4c00a82d50032 0x43f980110fd2 0x960038003001e) (w 0x202400e802f0fb9 0xb540cd8019004a 0x1fa400980150f1a 0x4400388010fe6))))) (q (q (q (q (w 0x240008003001e 0xe280802a8003 0x1b62003c49b04bd 0x12ec1718aab0a6a) (w 0x2d24270400f831a 0x3c16582d68023 0x19dc2ef8036801f 0x4e40380010446)) (q (w 0x1db433b8bc71011 0x201c00980010fe6 0x7c04b40138f1a 0x15c49540198002) (w 0x162401983d2803b 0x177c1b880d7073a 0x177c00c40258002 0xbe07681108057))) (q (q (w 0xc601280090141 0x39c17184bb001d 0x1aa437287310462 0x1a44349873310be) (w 0x3e2bd86890d1e 0x234a019c0250fb9 0x236405880f10022 0x20043e7800f0252)) (q (w 0xcc02b87a31012 0x113c10685df1406 0xe400080090062 0x3e01588070026) (w 0x201c00780ab1611 0x774340400f8002 0x4600086f30ac6 0x6f41b88af1044d)))) (q (q (q (w 0xc60008027003e 0x20cc4148727000d 0x2cc1c38c7b0206 0x1e8c40084fd0312) (w 0x99c01887dd0ff6 0x1fcc0098009003e 0x44038011001e 0x20042b082a8800f)) (q (w 0xc600887fb0012 0x1fec004882b1001 0x1fcc00980070062 0x1e4038011001e) (w 0x1f742c483011011 0x7c01386988023 0x1c00880010c46 0x3c3f988070026))) (q (q (w 0x85a003c0091002 0x72a007c9fd085e 0xa2a008c269035a 0x3640d54013906a) (w 0x4017403182ca 0xd0425c82cc805f 0x1b94398822d11f2 0x1a24348869310be)) (q (w 0x1d82001c5f50006 0x4018403398ca 0x89425c8aaa8063 0x1aac41a89f1113e) (w 0x281c094800d0d46 0x7442bd8abb0006 0x418d819300ae 0x15c0e889268007)))))) (q (q (q (q (q (w 0xa8c008892c801b 0x1a2434788350d52 0x5fc093800103a2 0x2a008c05701f6) (w 0x20c07287a916d2 0x1e443308292806f 0x401b40398002 0x3940148660806f)) (q (w 0x18ac3c682930106 0x113c01780070c16 0x5419b80250bbe 0xdc3c640298002) (w 0xbc003860b0072 0x5419b80250bbe 0x20c3c640298052 0x28c0298b690016))) (q (q (w 0x1fcc01780250052 0x1f6c5d787d88053 0x113c3648294806f 0x21e43d040398002) (w 0xc6c2fa80030072 0x1fe40e8892a8007 0x2401b80570006 0xe003802b004a)) (q (w 0x1dc12382db0f45 0x4fc02989a5094e 0x46400380030146 0x32001c001004a) (w 0x20043ee87fb0326 0xb6c01940378012 0x40e8813f0f46 0x2440b589a88067)))) (q (q (q (w 0x17a405680170666 0x4fc2ef8655040a 0x236c20c80090836 0x201200bc001019e) (w 0x21440e180170066 0xdc051805316d2 0x94015802f0006 0xcdc00480070c16)) (q (w 0x154c1bb8ba48007 0x6411d85c715e2 0x182c0de801f004e 0x1fca019c001000e) (w 0xd2001c0290006 0x17c411d834f037e 0x2c000801f0bde 0x9c01887c904ea))) (q (q (w 0x40de802b003e 0x1f6455187e08063 0x1f6c143820f03a2 0xd600080090f8a) (w 0x1fec0e88aa3000d 0x1f3a01bc0091002 0xde0008037050e 0x574128808f0b51)) (q (w 0x27cc0f580a502be 0x3ec0bf801109d2 0x242d780eb11c2 0x429481d100ae) (w 0x13cc0bf88168023 0x33c24b8a910162 0x1c425380110b26 0xd4227860b0a52))))) (q (q (q (q (w 0x4601b8007004a 0x43ff820f0f95 0x21440e18016806b 0x28c02987d316d2) (w 0x24003860b050e 0x5e000802f004a 0x443e6820f1009 0x2401b8017006a)) (q (w 0x400180310052 0x162400740038fe6 0x1e32007c00106e2 0xe1c446401180ca) (w 0x442d787dd021e 0x200400180090066 0x129c05440118012 0x174c490846d0162))) (q (q (w 0x162410b842111e6 0x4003860b06e2 0x188c08181930fba 0x1e00180330022) (w 0x1c3ee800f0ff5 0xcc00180110c46 0x1f3a003c0091002 0x188c154400f8042)) (q (w 0xcc0018011000e 0x1cc2001c0091002 0x156415585bb16f2 0x6540694007896e) (w 0x95c2208c088023 0x16ec460401780aa 0xc6440688790dbe 0x29642ec402185b6)))) (q (q (q (w 0x7640fe8c02804b 0x20fc1f240298002 0x26cc366842d1126 0xbe50e81930ec2) (w 0x29d410a816d11e9 0x1a4c41f8047047a 0x1cc439484cb0dce 0x8dc3d540318326)) (q (w 0x9f420140338246 0x9c01ac78d0fd2 0xd201bc0010006 0xd600080030b12) (w 0x6a01cc0030fd1 0x412c80dd032e 0x6c00387a28037 0x202418d80110ef2))) (q (q (w 0x19dc5e3808303a2 0x1e3440087dd0b5e 0xdc4038009002a 0xe411087f3006a) (w 0x27343f940078002 0x19842ed83788023 0x1624068878d04de 0x1c3058529075e)) (q (w 0x77c008401b8002 0x1c00a860b015e 0x4600187e90f1a 0x65c57680690015) (w 0x1e8a01ac00101ba 0x1fcc04180350042 0x15ec00b8779139a 0x2bc33b801103a2)))))))) (q (q (q (q (q (w 0x1e343f488010fba 0x1c305801b002a 0x1e00080090006 0x46163802303b1) (w 0x3ec18c8051005d 0xc45598a1d080a 0x560e88193096a 0x298c5c680b103f1)) (q (w 0x40c982070632 0x84c34f810a802f 0x20d4354892d036a 0x27cc344868f0186) (w 0x15c07d88d90066 0x6e000857b03a2 0x7bc36a82310859 0x24ac4ed856b00a2))) (q (q (w 0x7440c980fb02c6 0x7c25982a90636 0x200418d888518ea 0xebc15481930012) (w 0x8843f989d913ae 0x79400080030fd2 0x8843f989d913ae 0xebc15480030fd2)) (q (w 0x82468082888043 0x111450080b103b2 0x7c63a87f30206 0x162400187e9037a) (w 0x182c25a80150002 0xebc15481930042 0xc3f480091002 0x227c4dc8024802b)))) (q (q (q (w 0x64c37186e50d1a 0x8400883408043 0x3fc4eb831b03aa 0xc0de801f004e) (w 0x64c11087f30bbe 0x20040c9800d0002 0x1fa400a87dd0012 0x2a74404400d8006)) (q (w 0x543ee805701c2 0x1f3c32d80ff03a2 0x1fcc2ef8807001a 0x200400187e90442) (w 0x360bf80010012 0x1f740de801f002d 0xc3f484b5002a 0xc4c0008007001a))) (q (q (w 0x1c00680150fba 0x2a9a008c0030fd2 0x3c2fa8029058e 0x3425a81bd004e) (w 0x2ac00187e9000e 0x6c00080110f9e 0x543ee80091002 0x1fa4003800d096a)) (q (w 0x1e003817f0006 0xde2006c0010155 0x411d400f8002 0x56000824a8023) (w 0x19da00bc001050d 0x4114401b8002 0x7e000801e8043 0x6e2011c0010379))))) (q (q (q (q (w 0x6c0b740018002 0x1c3fd878d0fe6 0x9601c8221100e 0x4a014c73d0c95) (w 0x3404578401383a2 0x3c2e380150022 0x5d40118003004e 0x3e3c680250c16)) (q (w 0x16a43bc8181127d 0x1f3c00080350086 0x5dc0164001800a 0x43d184c105b6) (w 0x2b4401080830b5e 0x6c381831b0ff6 0x600287cf000e 0xc6c00080290fe5))) (q (q (w 0x3c0e8801b0e06 0x943c680050f9e 0x601c80070ab6 0xfa002c0070ff5) (w 0x50439040018002 0x2c279845710a6 0x10ec534806112ca 0x944524876b033e)) (q (w 0x5f43b088130daa 0x201c0e8831b01f6 0xb6c0c3802c800f 0x201c00387a30982) (w 0x177c1588589003e 0x1fa4002800118ea 0x4a003c62b0006 0x3c434484870702)))) (q (q (q (w 0x2fc0c38a070252 0x2e0e881190f46 0x1f7401581d10039 0x1e01f8001000e) (w 0x1400380170f9d 0xa7c0b88926800f 0xc3c0e8800b0e42 0x20042d787cf00ae)) (q (w 0x5c00c806f0fba 0x195428c89dd0012 0x1c40485db010e 0xc3f480050002) (w 0x1fa41018220800f 0x9c00a400b8006 0xebc311821d0046 0x1f3c154800d0cbe))) (q (q (w 0xe00180091002 0x3fc59486230fb9 0x2c40485db0caa 0x1fcc00488010006) (w 0x8005000e 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h56 h58 h59 h64 h91 h108 h114 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2580332 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4150 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,Z1958,(R u121 Z3137 121)⟩,⟨Z291,(R (R Z1312 u28 28) u58 58),(R Z2196 u59 59),Z3341⟩,⟨Z521,Z1545,Z2390,Z3666⟩,⟨(R u15 Z785 15),Z1765,(R u114 Z2677 114),Z3922⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1107 85),Z2011,(R Z3205 u122 122)⟩,⟨(R u65 Z434 65),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2317 101),Z3505⟩,⟨(R Z587 u44 44),(R u15 Z1563 15),(R Z2430 u79 79),Z3746⟩,⟨Z819,Z1808,Z2823,Z3954⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1158 85),(R Z2061 u120 120),Z3245⟩,⟨Z473,(R u85 Z1481 85),Z2348,Z3564⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z1629 u28 28) u64 64),(R Z2484 u108 108),Z3817⟩,⟨Z926,(R Z1843 u44 44),(R u57 Z2928 57),Z4048⟩⟩,⟨⟨Z174,Z1219,(R (R Z2140 u44 44) u58 58),(R Z3314 u120 120)⟩,⟨Z499,Z1520,Z2372,Z3615⟩,⟨Z718,Z1658,Z2613,Z3880⟩,⟨Z981,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3036 121),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4164 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1962 37),(R Z3155 u117 117)⟩,⟨(R u15 Z309 15),Z1317,(R Z2219 u108 108),Z3432⟩,⟨(R u27 Z528 27),Z1549,(R u15 Z2395 15),Z3707⟩,⟨Z790,Z1774,(R u124 (R u114 Z2687 114) 124),Z3931⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1111 85),Z2026,(R Z3210 u122 122)⟩,⟨(R u65 Z446 65),Z1432,Z2330,Z3512⟩,⟨(R (R Z591 u28 28) u44 44),(R u27 (R u15 Z1570 15) 27),Z2435,Z3759⟩,⟨Z823,(R Z1813 u97 97),Z2849,Z4017⟩⟩,⟨⟨Z150,(R u85 Z1168 85),(R u57 Z2074 57),Z3261⟩,⟨Z478,Z1501,Z2356,Z3570⟩,⟨Z671,Z1642,(R u114 Z2579 114),Z3830⟩,⟨Z936,Z1850,(R u121 Z2937 121),Z4069⟩⟩,⟨⟨Z178,Z1235,Z2152,Z3321⟩,⟨Z503,Z1530,Z2376,Z3620⟩,⟨(R u15 Z734 15),(R (R Z1735 u33 33) u50 50),(R Z2619 u59 59),Z3885⟩,⟨Z990,(R u37 Z1908 37),(R u124 (R (R Z3099 u108 108) u122 122) 124),(R (R Z4120 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1985 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z400,Z1328,(R u37 Z2278 37),Z3437⟩,⟨(R u27 Z532 27),(R u27 Z1554 27),(R u15 Z2402 15),Z3715⟩,⟨Z795,(R Z1787 u33 33),Z2753,Z3939⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1130 21),Z2044,(R (R Z3232 u59 59) u64 64)⟩,⟨Z459,(R u124 Z1436 124),Z2339,Z3521⟩,⟨(R Z614 u108 108),Z1588,(R (R Z2458 u44 44) u64 64),Z3764⟩,⟨Z897,Z1819,(R (R Z2853 u117 117) u120 120),Z4025⟩⟩,⟨⟨Z158,Z1182,(R u121 Z2096 121),Z3293⟩,⟨Z488,Z1511,Z2362,Z3577⟩,⟨Z684,Z1648,(R (R u114 Z2588 114) u122 122),Z3866⟩,⟨(R u27 Z945 27),(R Z1866 u108 108),(R u121 Z2941 121),Z4077⟩⟩,⟨⟨Z182,(R u57 (R u27 Z1251 27) 57),(R (R Z2167 u108 108) u122 122),Z3327⟩,⟨Z512,Z1537,Z2381,Z3645⟩,⟨Z777,(R u114 Z1752 114),Z2641,Z3903⟩,⟨(R Z1010 u28 28),(R u101 Z1932 101),(R u124 (R (R Z3104 u108 108) u122 122) 124),Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1081 21),(R u101 Z1996 101),Z3187⟩,⟨Z404,(R Z1339 u122 122),(R u101 Z2307 101),Z3460⟩,⟨Z565,(R u27 (R u15 Z1559 15) 27),Z2414,Z3721⟩,⟨Z815,Z1798,(R u114 Z2798 114),Z3949⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),Z2052,(R Z3237 u59 59)⟩,⟨Z465,(R Z1441 u91 91),Z2343,Z3545⟩,⟨(R u15 Z621 15),Z1608,Z2475,Z3792⟩,⟨(R u114 Z922 114),Z1830,(R u57 Z2924 57),Z4033⟩⟩,⟨⟨Z162,(R Z1205 u56 56),(R u121 Z2109 121),(R u124 Z3302 124)⟩,⟨Z495,Z1515,Z2368,Z3596⟩,⟨Z709,Z1654,(R (R u114 Z2593 114) u122 122),Z3875⟩,⟨(R Z959 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u121 Z2945 121) u122 122),Z4105⟩⟩,⟨⟨Z187,(R (R Z1282 u81 81) u91 91),(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨(R u15 Z517 15),Z1541,(R u15 Z2386 15),Z3656⟩,⟨(R u15 Z781 15),Z1756,Z2647,(R (R Z3914 u56 56) u120 120)⟩,⟨Z1017,(R u101 Z1937 101),(R u57 Z3112 57),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4152,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1039,(R u37 Z1959 37),(R u121 Z3138 121)⟩,⟨(R Z295 u69 69),(R (R Z1314 u28 28) u58 58),Z2211,Z3352⟩,⟨(R u27 Z522 27),Z1546,(R u15 Z2391 15),Z3668⟩,⟨(R u15 Z786 15),Z1770,(R u124 Z2681 124),Z3923⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1108 85),Z2016,(R Z3206 u122 122)⟩,⟨(R u65 Z437 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2320 101),Z3508⟩,⟨(R (R Z588 u28 28) u44 44),(R u27 (R u15 Z1565 15) 27),(R Z2431 u79 79),Z3747⟩,⟨Z820,Z1809,Z2824,(R (R Z3957 u56 56) u120 120)⟩⟩,⟨⟨Z141,(R u85 Z1159 85),Z2064,Z3258⟩,⟨Z474,(R u85 Z1490 85),Z2349,Z3566⟩,⟨(R (R Z666 u69 69) u79 79),(R (R Z1631 u28 28) u64 64),(R Z2486 u108 108),Z3820⟩,⟨(R u114 Z927 114),(R Z1844 u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4049⟩⟩,⟨⟨Z175,Z1222,(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨Z500,Z1525,Z2373,Z3616⟩,⟨Z719,Z1712,(R Z2615 u59 59),Z3881⟩,⟨(R (R Z983 u81 81) u91 91),Z1905,(R u121 Z3037 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4167,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1060 85),(R u37 Z1969 37),Z3158⟩,⟨Z332,Z1319,(R Z2220 u108 108),Z3433⟩,⟨(R u27 (R u15 Z529 15) 27),Z1550,(R u15 Z2398 15),Z3708⟩,⟨Z791,Z1775,(R u124 (R u114 Z2688 114) 124),Z3933⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1112 85),Z2029,Z3211⟩,⟨(R u65 Z449 65),(R u124 Z1433 124),Z2332,Z3514⟩,⟨Z594,(R u27 Z1571 27),Z2439,Z3760⟩,⟨(R Z824 u79 79),(R Z1814 u97 97),Z2850,Z4019⟩⟩,⟨⟨Z155,(R u85 Z1170 85),(R u57 Z2076 57),Z3262⟩,⟨Z479,Z1503,Z2358,Z3572⟩,⟨Z672,Z1644,(R u114 Z2580 114),Z3835⟩,⟨(R u27 Z941 27),Z1851,(R u121 Z2938 121),Z4070⟩⟩,⟨⟨Z179,(R u57 (R u27 Z1239 27) 57),Z2161,Z3322⟩,⟨Z504,Z1532,Z2377,Z3632⟩,⟨(R u15 Z747 15),Z1749,Z2630,Z3886⟩,⟨Z992,(R u37 Z1910 37),(R u124 (R Z3100 u122 122) 124),Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1077 21),(R u101 Z1986 101),(R Z3183 u58 58)⟩,⟨Z401,(R Z1336 u122 122),(R u37 Z2285 37),Z3439⟩,⟨Z542,(R u15 Z1556 15),Z2409,Z3716⟩,⟨Z796,(R Z1788 u33 33),(R (R (R Z2776 u50 50) u53 53) u56 56),Z3943⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),Z2046,(R (R Z3233 u59 59) u64 64)⟩,⟨Z460,(R u124 Z1438 124),Z2340,Z3522⟩,⟨(R Z615 u108 108),(R (R Z1600 u79 79) u91 91),(R Z2459 u64 64),Z3784⟩,⟨(R (R Z906 u17 17) u50 50),Z1821,(R (R Z2855 u117 117) u120 120),Z4027⟩⟩,⟨⟨Z159,Z1187,(R u121 Z2100 121),Z3294⟩,⟨Z489,Z1512,Z2365,Z3578⟩,⟨Z690,Z1651,(R (R u114 Z2589 114) u122 122),Z3868⟩,⟨Z946,(R Z1868 u108 108),(R u121 Z2942 121),Z4078⟩⟩,⟨⟨Z183,(R u121 Z1268 121),(R Z2168 u122 122),Z3328⟩,⟨(R u15 Z513 15),Z1538,Z2382,Z3651⟩,⟨(R u15 Z778 15),Z1753,Z2642,Z3906⟩,⟨(R Z1011 u28 28),(R u101 Z1933 101),Z3105,(R (R Z4129 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1083 21),(R u101 Z1997 101),Z3198⟩,⟨Z405,(R Z1340 u122 122),(R u101 Z2310 101),Z3467⟩,⟨Z566,(R u27 Z1560 27),Z2416,Z3722⟩,⟨Z816,Z1799,Z2799,Z3950⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1145 21),Z2055,Z3239⟩,⟨Z469,(R u21 Z1449 21),Z2344,Z3546⟩,⟨(R u15 Z622 15),Z1609,Z2477,Z3810⟩,⟨Z923,Z1831,(R u57 Z2925 57),Z4035⟩⟩,⟨⟨Z163,Z1213,(R Z2112 u97 97),(R u124 Z3303 124)⟩,⟨Z496,Z1516,Z2369,Z3602⟩,⟨Z712,Z1655,Z2594,Z3876⟩,⟨Z968,(R u101 Z1889 101),(R u124 (R u121 Z3026 121) 124),Z4107⟩⟩,⟨⟨Z191,Z1288,(R (R Z2193 u44 44) u59 59),Z3335⟩,⟨(R u27 (R u15 Z518 15) 27),Z1542,Z2387,Z3661⟩,⟨(R u15 Z782 15),(R u114 Z1757 114),Z2657,Z3916⟩,⟨Z1023,(R u101 Z1938 101),(R u57 Z3117 57),(R (R Z4137 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4153,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1041,(R u37 Z1960 37),(R u121 Z3143 121)⟩,⟨(R Z298 u69 69),Z1315,(R Z2217 u108 108),Z3378⟩,⟨(R u27 (R u15 Z524 15) 27),Z1547,(R u15 Z2392 15),Z3670⟩,⟨(R u15 Z787 15),Z1771,(R u124 Z2682 124),Z3925⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),Z2020,(R Z3207 u122 122)⟩,⟨(R u65 Z440 65),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2325,Z3509⟩,⟨(R (R Z589 u28 28) u44 44),(R u27 Z1566 27),(R Z2432 u79 79),Z3756⟩,⟨Z821,Z1810,Z2826,Z3959⟩⟩,⟨⟨Z146,(R u85 Z1166 85),(R u57 Z2067 57),Z3259⟩,⟨Z475,Z1496,Z2353,Z3568⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1632 u28 28) u64 64),(R Z2487 u108 108),Z3821⟩,⟨(R u114 Z929 114),Z1845,(R u121 Z2935 121),Z4067⟩⟩,⟨⟨Z176,Z1225,(R (R Z2143 u44 44) u58 58),Z3318⟩,⟨Z501,Z1527,Z2374,Z3618⟩,⟨Z722,Z1723,(R Z2616 u59 59),Z3882⟩,⟨(R (R Z986 u81 81) u91 91),(R u37 Z1906 37),(R u121 Z3039 121),Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1062 85),(R u37 Z1970 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z333,Z1325,(R Z2221 u108 108),Z3434⟩,⟨(R u15 Z530 15),Z1552,(R u15 Z2400 15),Z3710⟩,⟨Z793,Z1782,(R u114 Z2689 114),(R (R Z3936 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z99 1),Z1128,(R Z2034 u56 56),Z3227⟩,⟨(R u65 Z450 65),Z1434,Z2333,Z3517⟩,⟨Z597,(R u27 (R u15 Z1572 15) 27),(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨Z883,(R Z1817 u97 97),Z2851,Z4022⟩⟩,⟨⟨Z156,(R u85 Z1171 85),(R u57 Z2080 57),Z3263⟩,⟨Z481,Z1504,Z2359,Z3574⟩,⟨Z675,Z1646,(R u114 Z2583 114),Z3854⟩,⟨Z943,Z1854,(R u121 Z2939 121),Z4072⟩⟩,⟨⟨Z180,(R u57 Z1242 57),(R (R Z2164 u108 108) u122 122),Z3323⟩,⟨Z505,Z1533,Z2378,Z3639⟩,⟨(R u15 Z748 15),(R u114 Z1750 114),Z2636,Z3895⟩,⟨Z993,(R u37 Z1911 37),(R u124 (R (R Z3101 u108 108) u122 122) 124),Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1078 21),(R u101 Z1987 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z402,(R Z1337 u122 122),(R u37 Z2287 37),Z3446⟩,⟨Z547,Z1557,Z2411,Z3718⟩,⟨Z797,Z1796,(R u114 Z2796 114),Z3944⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),Z2048,(R (R Z3234 u59 59) u64 64)⟩,⟨Z462,(R u124 Z1439 124),Z2341,Z3524⟩,⟨(R Z616 u108 108),(R (R Z1605 u79 79) u91 91),(R (R Z2460 u44 44) u64 64),Z3789⟩,⟨(R (R Z908 u17 17) u50 50),Z1822,(R (R Z2856 u117 117) u120 120),(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨Z160,Z1193,(R u121 Z2102 121),(R u124 Z3296 124)⟩,⟨Z491,Z1513,Z2366,Z3579⟩,⟨Z698,Z1652,(R (R u114 Z2591 114) u122 122),Z3873⟩,⟨(R u27 Z954 27),(R Z1869 u108 108),(R u121 Z2943 121),Z4103⟩⟩,⟨⟨Z185,(R u121 Z1271 121),(R (R Z2169 u108 108) u122 122),Z3329⟩,⟨(R u27 Z515 27),Z1539,Z2383,Z3653⟩,⟨(R u15 Z779 15),(R u114 Z1754 114),Z2644,Z3908⟩,⟨(R Z1013 u28 28),(R u101 Z1934 101),(R u57 Z3106 57),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1103 85),(R u101 Z1998 101),Z3199⟩,⟨Z406,(R u27 Z1352 27),(R u101 Z2311 101),Z3488⟩,⟨Z567,(R u15 Z1561 15),Z2420,Z3724⟩,⟨Z817,Z1800,(R (R Z2803 u117 117) u120 120),Z3951⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1156 85),(R Z2058 u120 120),Z3240⟩,⟨Z471,Z1470,Z2345,Z3547⟩,⟨(R Z643 u5 5),(R Z1627 u28 28),(R Z2482 u108 108),Z3813⟩,⟨(R u114 Z924 114),(R Z1840 u44 44),(R u57 Z2926 57),Z4041⟩⟩,⟨⟨Z172,Z1214,Z2117,Z3306⟩,⟨Z497,Z1518,Z2370,Z3613⟩,⟨Z713,Z1656,Z2598,Z3878⟩,⟨Z969,(R u101 Z1891 101),(R u124 (R u121 Z3027 121) 124),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨(R Z271 u5 5),(R (R Z1310 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨(R u15 Z519 15),Z1543,Z2388,Z3663⟩,⟨(R u15 Z783 15),(R u114 Z1758 114),(R u124 (R u114 Z2675 114) 124),Z3917⟩,⟨Z1029,(R u101 Z1939 101),(R u57 Z3118 57),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4163 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1044 21),(R u37 Z1961 37),(R u121 Z3144 121)⟩,⟨(R u15 Z308 15),Z1316,(R Z2218 u108 108),Z3412⟩,⟨(R u15 Z525 15),Z1548,Z2394,Z3689⟩,⟨Z789,Z1773,Z2683,Z3928⟩⟩,⟨⟨Z88,(R u85 Z1110 85),Z2022,(R Z3209 u122 122)⟩,⟨(R u65 Z443 65),(R (R u27 Z1367 27) u59 59),Z2329,Z3510⟩,⟨(R (R Z590 u28 28) u44 44),(R u15 Z1569 15),(R Z2433 u79 79),Z3758⟩,⟨Z822,Z1811,(R (R Z2829 u53 53) u56 56),Z3960⟩⟩,⟨⟨Z149,(R u85 Z1167 85),(R u57 Z2070 57),Z3260⟩,⟨Z476,Z1500,Z2354,Z3569⟩,⟨(R (R Z670 u69 69) u79 79),Z1638,(R u121 (R u114 Z2516 114) 121),Z3823⟩,⟨(R Z930 u81 81),Z1848,(R u121 Z2936 121),Z4068⟩⟩,⟨⟨Z177,(R Z1230 u120 120),Z2148,Z3319⟩,⟨Z502,Z1529,Z2375,Z3619⟩,⟨Z723,Z1727,(R Z2618 u59 59),Z3883⟩,⟨Z989,(R u37 Z1907 37),(R u124 Z3096 124),Z4117⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1066 85),(R u37 Z1972 37),(R (R Z3180 u58 58) u64 64)⟩,⟨Z336,Z1326,Z2222,Z3436⟩,⟨(R u27 (R u15 Z531 15) 27),Z1553,(R u15 Z2401 15),Z3713⟩,⟨Z794,Z1785,(R u124 Z2693 124),Z3938⟩⟩,⟨⟨(R u1 Z102 1),Z1129,Z2042,Z3231⟩,⟨Z455,(R u124 Z1435 124),Z2335,Z3519⟩,⟨(R Z613 u108 108),Z1583,(R Z2457 u44 44),Z3763⟩,⟨Z894,Z1818,Z2852,Z4023⟩⟩,⟨⟨Z157,Z1180,(R u121 Z2093 121),(R u124 Z3291 124)⟩,⟨Z486,Z1507,Z2361,Z3575⟩,⟨Z678,Z1647,(R u114 Z2586 114),Z3861⟩,⟨(R u27 Z944 27),(R Z1865 u108 108),(R u121 Z2940 121),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨Z181,(R u57 (R u27 Z1248 27) 57),(R (R Z2166 u108 108) u122 122),Z3325⟩,⟨Z506,Z1536,Z2379,Z3644⟩,⟨(R u15 Z749 15),Z1751,Z2639,Z3896⟩,⟨Z1008,(R u37 Z1913 37),(R u124 (R (R Z3102 u108 108) u122 122) 124),Z4124⟩⟩⟩,⟨⟨⟨Z61,(R u21 Z1080 21),(R u101 Z1995 101),Z3186⟩,⟨Z403,(R Z1338 u122 122),(R u101 Z2304 101),Z3449⟩,⟨(R (R Z559 u79 79) u91 91),(R u27 Z1558 27),Z2413,Z3719⟩,⟨Z814,Z1797,(R u114 Z2797 114),Z3946⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),Z2050,(R (R Z3236 u59 59) u64 64)⟩,⟨Z463,(R u124 Z1440 124),Z2342,Z3525⟩,⟨(R Z617 u108 108),Z1606,(R (R Z2461 u44 44) u64 64),Z3791⟩,⟨Z920,Z1825,(R u57 Z2923 57),Z4032⟩⟩,⟨⟨Z161,Z1199,(R u121 Z2106 121),(R u124 Z3297 124)⟩,⟨Z492,Z1514,Z2367,Z3589⟩,⟨Z700,Z1653,(R (R u114 Z2592 114) u122 122),Z3874⟩,⟨(R u27 Z956 27),(R Z1870 u108 108),(R u121 Z2944 121),Z4104⟩⟩,⟨⟨Z186,(R u121 Z1280 121),Z2170,Z3331⟩,⟨Z516,Z1540,Z2385,Z3654⟩,⟨(R u15 Z780 15),(R u114 Z1755 114),Z2646,Z3909⟩,⟨(R Z1014 u28 28),(R u101 Z1936 101),(R u57 Z3111 57),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1106 85),(R u101 Z2000 101),Z3200⟩,⟨(R u1 Z408 1),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2316 101),Z3491⟩,⟨(R Z586 u28 28),Z1562,Z2425,Z3742⟩,⟨Z818,Z1801,Z2806,Z3952⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1157 85),(R Z2060 u120 120),Z3242⟩,⟨Z472,(R u85 Z1475 85),Z2346,Z3563⟩,⟨Z651,(R (R Z1628 u28 28) u64 64),(R Z2483 u108 108),Z3816⟩,⟨(R u114 Z925 114),(R Z1842 u44 44),(R u57 Z2927 57),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨Z173,Z1216,(R (R Z2138 u44 44) u58 58),(R u124 Z3309 124)⟩,⟨Z498,Z1519,Z2371,Z3614⟩,⟨Z717,Z1657,Z2604,Z3879⟩,⟨Z972,(R u101 Z1895 101),(R u124 (R u121 Z3028 121) 124),Z4112⟩⟩,⟨⟨Z284,(R (R Z1311 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨(R u27 Z520 27),Z1544,(R u15 Z2389 15),Z3665⟩,⟨(R u15 Z784 15),(R Z1760 u97 97),(R u114 Z2676 114),Z3918⟩,⟨Z1037,(R u101 Z1941 101),(R u121 Z3132 121),Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
