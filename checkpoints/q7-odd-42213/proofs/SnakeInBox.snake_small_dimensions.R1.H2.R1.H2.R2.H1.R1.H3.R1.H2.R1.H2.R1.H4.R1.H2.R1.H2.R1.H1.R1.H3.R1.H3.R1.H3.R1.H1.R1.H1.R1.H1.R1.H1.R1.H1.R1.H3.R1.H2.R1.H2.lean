import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2721076 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (lf 127005338443943) (lf 1044949476048404616) (lf 62129856897103)) (node (node (lf 95118293082253) (lf 1376291) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 5839151123) (lf 17114783975)) (node (node (lf 7822230218758660702340) (lf 117659958689846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1107989974220161174) (lf 139103053766869) (lf 3252619)) (node (node (lf 10551816850932691550222) (lf 15772418144) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 140200551866551) (lf 61029942616103) (lf 3440961))) (node (node (node (lf 1409359877) (lf 98965710602256) (lf 1409359877) (lf 1409359877)) (lf 1044928033423917192) (lf 7315497029) (lf 8855513644349823500462)) (node (node (lf 7674638256168252850316) (lf 15033720928) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833321) (lf 14295916693) (lf 17114816699)) (node (node (lf 100615582834835) (lf 126456722931776) (lf 100615582834835) (lf 100615582834835)) (lf 35738222026781) (lf 69825498701911) (lf 3277077)) (node (node (lf 53330676293661) (lf 16108052592) (lf 53330676293661) (lf 53330676293661)) (lf 869299194305052832) (lf 1908841) (lf 3342667))) (node (node (node (lf 4764803079) (lf 100065759117336) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 5436465167) (lf 132507192107185)) (node (node (lf 1220629) (lf 12886278208) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 2040023) (lf 141304358985919)) (node (node (lf 1261025489527685128) (lf 1925187) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139101174472885) (lf 1144037465621446862) (lf 3309861)) (node (lf 303139) (lf 11953868503918561476612) (lf 136904835899561) (lf 3277149))) (node (node (node (lf 1188959098322862084) (lf 11275567132) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4228259887) (lf 62128917192781) (lf 1666398938913718322)) (node (node (lf 83417800140907063963435012) (lf 13087703092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996881045) (lf 6376087635) (lf 141304358969537)) (node (node (lf 120407060603027) (lf 131955623329876) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956087) (lf 1876069) (lf 3375413)) (node (lf 125905692598437) (lf 13893165191) (lf 62129722662989) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3309947) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 1679555) (lf 69826438291535)) (node (node (lf 1171471) (lf 12214255651) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 14698602707) (lf 16577781943)) (node (node (lf 47830433718291) (lf 12214689846) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 139103322218653) (lf 3350935)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (lf 1144019321196298414) (lf 13208364209916567371814) (lf 3547567))) (node (node (node (lf 4630814725) (lf 116557896908816) (lf 4630814725) (lf 4630814725)) (lf 385059) (lf 14027432077) (lf 62129856913489)) (node (node (lf 1543675923) (lf 1335403) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 990909030104334484) (lf 1153060609606910172)) (node (node (lf 118209782145171) (lf 16644571200) (lf 118209782145171) (lf 118209782145171)) (lf 35738221912093) (lf 8523620447) (lf 3473689)) (node (node (lf 53330676293649) (lf 2064619) (lf 53330676293649) (lf 53330676293649)) (lf 1153027620231053472) (lf 15638257893) (lf 3391829))) (node (node (node (lf 4764917767) (lf 116558433779736) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 7449862223) (lf 9445818464107210014928)) (node (node (lf 29139004465171) (lf 14362673238) (lf 29139004465171) (lf 29139004465171)) (lf 6863008549520194945170) (lf 2040021) (lf 9445881521099734106334)) (node (node (lf 88520954929289) (lf 2031683) (lf 88520954929289) (lf 88520954929289)) (lf 103915996946589) (lf 53332555735073) (lf 3326247)) (node (lf 1351843) (lf 15369674949) (lf 16175145129) (lf 3440993))) (node (node (node (lf 92918464454789) (lf 10469531676) (lf 92918464454789) (lf 92918464454789)) (lf 3154436111) (lf 16174948559) (lf 2023603)) (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 141304224751809)) (node (node (lf 51129505521685) (lf 123159664394326) (lf 51129505521685) (lf 51129505521685)) (lf 4228341815) (lf 13134568226422340206628) (lf 3522869)) (node (lf 125906229502117) (lf 127008023109831) (lf 139104396091621) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 1794255) (lf 140203907735783)) (node (node (lf 26939175854089) (lf 548899) (lf 26939175854089) (lf 26939175854089)) (lf 106114751783081) (lf 1744981) (lf 8523833435)) (node (node (lf 30238247673863) (lf 16912924726) (lf 30238247673863) (lf 30238247673863)) (lf 8254873627) (lf 139103053652125) (lf 3547567)) (node (node (lf 2214797329) (lf 16913301604) (lf 2214797329) (lf 2214797329)) (lf 1441187619047702560) (lf 128108608413863) (lf 3227975))) (node (node (node (lf 13221601413) (lf 16644177936) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 15906611405) (lf 13577312605488510992464)) (node (node (lf 10134659219) (lf 2031651) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320592) (lf 1540278906820018198) (lf 1153060608667254972)) (node (node (lf 963870386017198226) (lf 14228676692) (lf 963870386017198226) (lf 963870386017198226)) (lf 106115557187765) (lf 6376054863) (lf 3277083)) (node (node (lf 123708011454621) (lf 16913399920) (lf 123708011454621) (lf 123708011454621)) (lf 680003) (lf 132506789404841) (lf 3539285))) (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 16040730831) (lf 9445818464106941382832)) (node (node (lf 46731190542357) (lf 1925288) (lf 46731190542357) (lf 46731190542357)) (lf 11363464594523139899412) (lf 16711950489) (lf 9445881518900173848766)) (node (node (lf 10268876937) (lf 17046683715) (lf 10268876937) (lf 10268876937)) (lf 9298023808194401697964) (lf 12986944728738600452128) (lf 3260715)) (node (lf 1351717) (lf 8412670172895966150788) (lf 909419) (lf 3539297))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 91277957943850287122137102) (lf 16175079633) (lf 1859795)) (node (node (lf 99516339658901) (lf 131953475846196) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973036711974) (lf 51133398294557) (lf 141303956250817)) (node (node (lf 121506840682651) (lf 15772336214) (lf 121506840682651) (lf 121506840682651)) (lf 69823216672815) (lf 1062977070778040516) (lf 3473719)) (node (lf 8412526040113556504708) (lf 1712327) (lf 139104127590605) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 128104984289445) (lf 1679437) (lf 132507191861423)) (node (node (lf 114910844559501) (lf 14228414548) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607919) (lf 1531274456545771540) (lf 17114833147)) (node (node (lf 47832446984211) (lf 116561118134336) (lf 47832446984211) (lf 47832446984211)) (lf 16845889723) (lf 53332690034775) (lf 3326217)) (node (node (lf 6509830161) (lf 16644882534) (lf 6509830161) (lf 6509830161)) (lf 106115691421873) (lf 8781695141208057757862) (lf 3195211))) (node (node (node (lf 1105927) (lf 10200834072) (lf 1105927) (lf 1105927)) (lf 1532067) (lf 1695823) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 17046683683) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 1761493) (lf 1720444884832075838)) (node (node (lf 18143619768341) (lf 15033983072) (lf 18143619768341) (lf 18143619768341)) (lf 139100906021045) (lf 140202699579599) (lf 3359007)) (node (node (lf 1008894837687255184) (lf 17047715966) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1859779) (lf 136905372803301) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 16644243480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 16040714383) (lf 1007667)) (node (node (lf 29139004465157) (lf 17047027838) (lf 29139004465157) (lf 29139004465157)) (lf 11363464594523139899412) (lf 6376104027) (lf 141304359002337)) (node (node (lf 3959660571) (lf 125358553464916) (lf 3959660571) (lf 3959660571)) (lf 4362592315) (lf 9445746397716005126304) (lf 3178801)) (node (lf 55528894275589) (lf 12027664488512300269574) (lf 1958123) (lf 3506533))) (node (node (node (lf 24740957921293) (lf 131951865233436) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 5839167571) (lf 17114800375)) (node (node (lf 117110136348821) (lf 105565330604086) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 51132995575837) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 139652339056726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200686117051) (lf 1062977070777794724) (lf 3277117)) (node (lf 10846928735012479320070) (lf 1908933) (lf 9298240007368015970476) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (lf 100616656707719) (lf 745549) (lf 62129856897071)) (node (node (lf 112710479126669) (lf 1376419) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 14430150867) (lf 17114783959)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 1107986125593821334) (lf 139103053766813) (lf 3260675)) (node (node (lf 10551960982613844508694) (lf 131956428636256) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 140200551833775) (lf 57731273252903) (lf 3473729))) (node (node (node (lf 2483101701) (lf 100065222246416) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957384) (lf 7315628109) (lf 9372026984762365821102)) (node (node (lf 7674638256168252850312) (lf 15436374118) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 14832803989) (lf 141304224768189)) (node (node (lf 118207768879251) (lf 12885778496) (lf 118207768879251) (lf 118207768879251)) (lf 33539064504349) (lf 6510338135) (lf 3375385)) (node (node (lf 35736342700049) (lf 2031723) (lf 35736342700049) (lf 35736342700049)) (lf 1153027620231151792) (lf 62129454243941) (lf 3440975))) (node (node (node (lf 1543626759) (lf 105563317338136) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 6375989319) (lf 141303419363505)) (node (node (lf 15944596496403) (lf 1376323) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 1761433) (lf 141304358887647)) (node (node (lf 1261025489527668744) (lf 1925315) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115557073053) (lf 1843297) (lf 3211559)) (node (lf 319523) (lf 11953940561512599404548) (lf 15638241449) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 98966515908636) (lf 92918464454791) (lf 92918464454791)) (lf 3288719375) (lf 53331750395921) (lf 2056439)) (node (node (lf 83418980840616371454885892) (lf 116560312827956) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103366241173668) (lf 6376087579) (lf 141304358904001)) (node (node (lf 1286173) (lf 16644735060) (lf 1286173) (lf 1286173)) (lf 4362592303) (lf 57731139018789) (lf 3391797)) (node (lf 99517145063557) (lf 15503909063) (lf 62129722662957) (lf 3506535)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 1794253) (lf 69826438291503)) (node (node (lf 1140973575) (lf 12215148598) (lf 1140973575) (lf 1140973575)) (lf 62126769446957) (lf 14430134419) (lf 16577650871)) (node (node (lf 1677910023) (lf 15772074038) (lf 1677910023) (lf 1677910023)) (lf 4228358203) (lf 139103053717709) (lf 3416479)) (node (node (lf 2214830105) (lf 126459138850916) (lf 2214830105) (lf 2214830105)) (lf 1581121) (lf 13208337187768711561254) (lf 3178821))) (node (node (node (lf 10000343173) (lf 117657408552976) (lf 10000343173) (lf 10000343173)) (lf 876591) (lf 14832738501) (lf 62129856716849)) (node (node (lf 1812111379) (lf 1925283) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 1761367) (lf 1153060609606910140)) (node (node (lf 118209782145159) (lf 16913006656) (lf 118209782145159) (lf 118209782145159)) (lf 33538661785629) (lf 69825364451415) (lf 3490073)) (node (node (lf 88521223381137) (lf 17046683755) (lf 88521223381137) (lf 88521223381137)) (lf 1153027620096835744) (lf 128108608659625) (lf 3424597))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 7449731087) (lf 9445818464107210014896)) (node (node (lf 46731190509587) (lf 15033761888) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 1745049) (lf 9445881521099734106302)) (node (node (lf 10268893321) (lf 2031811) (lf 10268893321) (lf 10268893321)) (lf 139100905971885) (lf 1585320401457348688) (lf 3162411)) (node (lf 1368227) (lf 15369543813) (lf 16712016041) (lf 3473761))) (node (node (node (lf 9731907717) (lf 13087506460) (lf 9731907717) (lf 9731907717)) (lf 7449468967) (lf 14027448465) (lf 2056419)) (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (lf 103366241058964) (lf 1810525) (lf 141304224686305)) (node (node (lf 51131384602653) (lf 125358687682646) (lf 51131384602653) (lf 51131384602653)) (lf 69823216705591) (lf 13134550210374361710628) (lf 3359031)) (node (lf 125906229436549) (lf 127008023044231) (lf 132507057823949) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 1794243) (lf 132507192058031)) (node (node (lf 44531361898505) (lf 1597475) (lf 44531361898505) (lf 44531361898505)) (lf 97318524493969) (lf 51132995510293) (lf 8523833403)) (node (node (lf 47830433718279) (lf 139650191573046) (lf 47830433718279) (lf 47830433718279)) (lf 12819341499) (lf 8265136760400524181660) (lf 3383707)) (node (node (lf 4362346521) (lf 139653278580836) (lf 4362346521) (lf 4362346521)) (lf 11806208975238779502624) (lf 131407143526599) (lf 3293511))) (node (node (node (lf 11074183301) (lf 16912613392) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 14832738445) (lf 13577312605488510992432)) (node (node (lf 10403094675) (lf 2031779) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 963870386017198214) (lf 14362001475) (lf 963870386017198214) (lf 963870386017198214)) (lf 106115557187741) (lf 8523604055) (lf 3326235)) (node (node (lf 106113677861009) (lf 139654083887216) (lf 106113677861009) (lf 106113677861009)) (lf 1614019) (lf 16712016103) (lf 3359063))) (node (node (node (lf 11208417415) (lf 10201423896) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 14966972615) (lf 9445818463007429755056)) (node (node (lf 29138736029701) (lf 16107503728) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136125476) (lf 2039961) (lf 9408965512754617893054)) (node (node (lf 720660063086346376) (lf 17047249022) (lf 720660063086346376) (lf 720660063086346376)) (lf 9298023808194401632412) (lf 1585320401457250336) (lf 3309867)) (node (lf 29140078338053) (lf 1630279) (lf 876643) (lf 3375461))) (node (node (node (lf 11342585993) (lf 125354795368476) (lf 11342585993) (lf 11342585993)) (lf 11879702695) (lf 15101206673) (lf 1859763)) (node (node (lf 99516071190661) (lf 16644472884) (lf 99516071190661) (lf 99516071190661)) (lf 1396149973036711958) (lf 53332555767885) (lf 141303956119745)) (node (node (lf 121506840682645) (lf 131955757547606) (lf 121506840682645) (lf 121506840682645)) (lf 8523341879) (lf 1062977070778040484) (lf 3506487)) (node (lf 1368103) (lf 1908935) (lf 139104127590573) (lf 3375473)))) (node (node (node (node (lf 873787397950718084) (lf 83572547584016) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 5436448837) (lf 140203773452495)) (node (node (lf 114910844690577) (lf 14362001443) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849681) (lf 1531270608053633044) (lf 16980599003)) (node (node (lf 5838659591) (lf 117660629778496) (lf 5838659591) (lf 5838659591)) (lf 9224227824150620029082) (lf 69825498701915) (lf 3326223)) (node (node (lf 6510092321) (lf 16913317990) (lf 6510092321) (lf 6510092321)) (lf 141300197744817) (lf 9076843046387410583718) (lf 3244363))) (node (node (node (lf 1006706695) (lf 10939990040) (lf 1006706695) (lf 1006706695)) (lf 1925307) (lf 5436465223) (lf 132507192107241)) (node (node (lf 12013723795) (lf 17046986878) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 16711868629) (lf 1720444884831944766)) (node (node (lf 10330320810210796666888) (lf 15435874371) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100906021021) (lf 9371954918371161194702) (lf 3408159)) (node (lf 1008911880453062808) (lf 1613893) (lf 16175145189) (lf 3490135))) (node (node (node (lf 1122313) (lf 16912678936) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 1712209) (lf 811091)) (node (node (lf 46731190509573) (lf 100067638165556) (lf 46731190509573) (lf 46731190509573)) (lf 1387141674136010772) (lf 6241869907) (lf 141304359002305)) (node (node (lf 6107144219) (lf 126458065109076) (lf 6107144219) (lf 6107144219)) (lf 69823350956091) (lf 6913040483) (lf 3211569)) (node (lf 10773348923200854310916) (lf 12027736546106338197510) (lf 1925347) (lf 3359079))) (node (node (node (lf 42333143965709) (lf 16644276252) (lf 42333143965709) (lf 42333143965709)) (lf 16040452263) (lf 6107603027) (lf 16712130791)) (node (node (lf 117110136283269) (lf 12214362166) (lf 117110136283269) (lf 117110136283269)) (lf 105015642742935) (lf 12839366271999406604316) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 125359358771296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691372719) (lf 1892455) (lf 3350935)) (node (lf 10847144907794593103878) (lf 1613961) (lf 9298226494919463764140) (lf 3506545))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (lf 127005875314855) (lf 12175328519692063703106) (lf 69826572574799)) (node (node (lf 918828891648401540) (lf 12080021539) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622097) (lf 14698586323) (lf 17114783927)) (node (node (lf 1677910035) (lf 125356540198966) (lf 1677910035) (lf 1677910035)) (lf 1107989974220062870) (lf 139103322218709) (lf 3293443)) (node (node (lf 10551960982613844508686) (lf 16644833376) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 864796144299327662) (lf 61029808136231) (lf 3506497))) (node (node (node (lf 4630585349) (lf 105562780467216) (lf 4630585349) (lf 4630585349)) (lf 1044931881915941000) (lf 14832771277) (lf 9372022478413690945710)) (node (node (lf 7674638256168252833928) (lf 876579) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 14295802005) (lf 141304224653501)) (node (node (lf 100615582834823) (lf 15772155968) (lf 100615582834823) (lf 100615582834823)) (lf 35738221977645) (lf 69825498701903) (lf 3408153)) (node (node (lf 53328528744465) (lf 2031851) (lf 53328528744465) (lf 53328528744465)) (lf 1153027620231151776) (lf 197919610052710) (lf 3178833))) (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 7449731143) (lf 141303419347121)) (node (node (lf 29138736029715) (lf 1597608) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 1843413) (lf 141304358887615)) (node (node (lf 84122774184073) (lf 16107044931) (lf 84122774184073) (lf 84122774184073)) (lf 139101174472877) (lf 53332690051153) (lf 3227943)) (node (lf 417827) (lf 14295867589) (lf 16712081641) (lf 3375457))) (node (node (node (lf 92919001325703) (lf 100066027552796) (lf 92919001325703) (lf 92919001325703)) (lf 7449485359) (lf 62128917192721) (lf 2023651)) (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (lf 103366241173652) (lf 14967087323) (lf 141304224751857)) (node (node (lf 51129237069845) (lf 16913170516) (lf 51129237069845) (lf 51129237069845)) (lf 69823350956079) (lf 59930162274341) (lf 3424565)) (node (lf 125906229469349) (lf 14430036103) (lf 13429734148749316948012) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 1925325) (lf 69826438094895)) (node (node (lf 3154255887) (lf 12885426211) (lf 3154255887) (lf 3154255887)) (lf 62126769446929) (lf 14698569875) (lf 140754200477928)) (node (node (lf 3691192343) (lf 131953610063926) (lf 3691192343) (lf 3691192343)) (lf 4094124083) (lf 121510330736797) (lf 3449251)) (node (node (lf 4362346525) (lf 15772450916) (lf 4362346525) (lf 4362346525)) (lf 11806208975238779502624) (lf 13208364209916567142438) (lf 3227973))) (node (node (node (lf 11074084997) (lf 123154966773776) (lf 11074084997) (lf 11074084997)) (lf 483363) (lf 15906480325) (lf 62129722499121)) (node (node (lf 1812127763) (lf 16107044899) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 1540282755446358086) (lf 1153060609606779068)) (node (node (lf 819738705199775878) (lf 139650862661696) (lf 819738705199775878) (lf 819738705199775878)) (lf 11658630518499585654812) (lf 6376087639) (lf 3522841)) (node (node (lf 106113677893785) (lf 17047576702) (lf 106113677893785) (lf 106113677893785)) (lf 565315) (lf 136905372803303) (lf 3473749))) (node (node (node (lf 9597689991) (lf 123155503644696) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 100949364644900102929432590) (lf 8892402629997261095088)) (node (node (lf 46732801122323) (lf 15436415078) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 2040033) (lf 9445881521099733975230)) (node (node (lf 88520954912905) (lf 2064451) (lf 88520954912905) (lf 88520954912905)) (lf 139100905971869) (lf 12986944728738600452128) (lf 3195179)) (node (lf 1466531) (lf 125908377247941) (lf 1925227) (lf 3490145))) (node (node (node (lf 92919001325701) (lf 116558702215196) (lf 92919001325701) (lf 92919001325701)) (lf 4228243471) (lf 16174948557) (lf 2056403)) (node (node (lf 117110136283283) (lf 12080472116) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 53332555817045) (lf 141304224686273)) (node (node (lf 51131384569877) (lf 126458199326806) (lf 51131384569877) (lf 51131384569877)) (lf 8523341883) (lf 13134568224772871192612) (lf 3408183)) (node (lf 6641602578041397330052) (lf 8486466157489704943750) (lf 139104396091597) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 1925339) (lf 140203907735759)) (node (node (lf 44533509398543) (lf 1597603) (lf 44533509398543) (lf 44533509398543)) (lf 132503030849705) (lf 1531274456545771588) (lf 8255135803)) (node (node (lf 47832447000599) (lf 12885450816) (lf 47832447000599) (lf 47832447000599)) (lf 16845873339) (lf 9298167940976811278492) (lf 3178761)) (node (node (lf 6509830169) (lf 15435915366) (lf 6509830169) (lf 6509830169)) (lf 1441187619047604256) (lf 9076870068535266394310) (lf 3342663))) (node (node (node (lf 13221666949) (lf 139647641436176) (lf 13221666949) (lf 13221666949)) (lf 1433763) (lf 15906480269) (lf 13577312605488510795824)) (node (node (lf 12013707411) (lf 2064419) (lf 12013707411) (lf 12013707411)) (lf 3691421747) (lf 14967038103) (lf 69827243532351)) (node (node (lf 963870385950048390) (lf 14362894422) (lf 963870385950048390) (lf 963870385950048390)) (lf 139101174472891) (lf 140202833862863) (lf 3440925)) (node (node (lf 123708011454617) (lf 2064632) (lf 123708011454617) (lf 123708011454617)) (lf 1630403) (lf 136904835915945) (lf 3408215))) (node (node (node (lf 13355901063) (lf 15771828248) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 16040714439) (lf 1007715)) (node (node (lf 46730922074117) (lf 2031784) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136125460) (lf 1117015867253227672) (lf 141304359002361)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 1585320401323032608) (lf 3326251)) (node (lf 55528894341157) (lf 56630687948871) (lf 1007723) (lf 3391845))) (node (node (node (lf 11342651529) (lf 126454307012636) (lf 11342651529) (lf 11342651529)) (lf 12819243183) (lf 16174948497) (lf 1728691)) (node (node (lf 99516339626117) (lf 16912908340) (lf 99516339626117) (lf 99516339626117)) (lf 1396146124410372118) (lf 53332555767837) (lf 9482770506746634698944)) (node (node (lf 121506840682637) (lf 16644751446) (lf 121506840682637) (lf 121506840682637)) (lf 8523341871) (lf 1044961022799544484) (lf 3522871)) (node (lf 56628540203047) (lf 1630345) (lf 139104127393965) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 6241787981) (lf 140203773452463)) (node (node (lf 6493974569610265067656) (lf 14362632278) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766697) (lf 12544200348022960848916) (lf 16980598971)) (node (node (lf 5838921751) (lf 123158187999296) (lf 5838921751) (lf 5838921751)) (lf 1548349) (lf 6510338139) (lf 3522835)) (node (node (lf 35736342732825) (lf 139653412798566) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744801) (lf 9076870068535266164902) (lf 3260747))) (node (node (node (lf 1543577607) (lf 11275534360) (lf 1543577607) (lf 1543577607)) (lf 1053944579064430754) (lf 6376005711) (lf 141303419363565)) (node (node (lf 14161207443) (lf 12080971828) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 1843415) (lf 1720444884026638398)) (node (node (lf 1261025489527685140) (lf 15436636262) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115557138605) (lf 1008928926708973774) (lf 3490079)) (node (lf 1008911880453030032) (lf 55531042086981) (lf 132506789388457) (lf 3539287))) (node (node (node (lf 13745036271623) (lf 139648178307096) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 62128917192783) (lf 811059)) (node (node (lf 46732801187861) (lf 105565196386356) (lf 46732801187861) (lf 46732801187861)) (lf 103915996995749) (lf 8255152219) (lf 141304358969585)) (node (node (lf 10404369013426366930962) (lf 14227955796) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738356211759) (lf 15504023779) (lf 3244337)) (node (lf 99517413531813) (lf 14430101703) (lf 2056427) (lf 3408231))) (node (node (node (lf 86321394720901) (lf 16912711708) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 5704933395) (lf 16712130775)) (node (node (lf 6641530511650192507012) (lf 13087719478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855784546461073558) (lf 12839352759550854397980) (lf 3195139)) (node (node (lf 6375858209) (lf 126458870415456) (lf 6375858209) (lf 6375858209)) (lf 140200686117047) (lf 57731273482279) (lf 3375425)) (node (lf 100617059377319) (lf 1712265) (lf 1957999) (lf 3359091))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 1695949) (lf 69826572574767)) (node (node (lf 918828892453707908) (lf 12080930868) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446959) (lf 14295916691) (lf 16577781975)) (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 9076653868811560468630) (lf 139103322218701) (lf 3326211)) (node (node (lf 10551960982613844475918) (lf 16913268832) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 1144019871287689390) (lf 13208364209916567371846) (lf 3522881))) (node (node (node (lf 4630683653) (lf 13087408144) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 15906513101) (lf 1974385)) (node (node (lf 1204243) (lf 1925155) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 121510330671253) (lf 139104127525053)) (node (node (lf 118209782161559) (lf 131954281152576) (lf 118209782161559) (lf 118209782161559)) (lf 35738221977629) (lf 6510338127) (lf 3424537)) (node (node (lf 53330676293657) (lf 2064491) (lf 53330676293657) (lf 53330676293657)) (lf 9445602264933595480224) (lf 136904835916005) (lf 3375445))) (node (node (node (lf 4764852231) (lf 13087473688) (lf 4764852231) (lf 4764852231)) (lf 4094009381) (lf 5302181903) (lf 141303419117745)) (node (node (lf 46730922074131) (lf 14228455508) (lf 46730922074131) (lf 46730922074131)) (lf 12282388627) (lf 16711950549) (lf 140203773386943)) (node (node (lf 10268893333) (lf 16107724912) (lf 10268893333) (lf 10268893333)) (lf 139101174472861) (lf 53332690051105) (lf 3309863)) (node (lf 811043) (lf 15369609413) (lf 136905372803241) (lf 3408225))) (node (node (node (lf 11342520455) (lf 105563585773596) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 12396716465226540220432) (lf 2023635)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 99517749035156) (lf 14967070931) (lf 141304224751841)) (node (node (lf 51131384569883) (lf 139652204838996) (lf 51131384569883) (lf 51131384569883)) (lf 8523358271) (lf 13134568226422340206660) (lf 3506485)) (node (lf 125905424130181) (lf 15503777927) (lf 13429720636300764741676) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 1695939) (lf 110620845065368920025317422)) (node (node (lf 9961593105863934074886) (lf 12886237248) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11216124826914795126800) (lf 8043744303020015894674) (lf 2056315)) (node (node (lf 5838675991) (lf 16644489270) (lf 5838675991) (lf 5838675991)) (lf 4094124059) (lf 139103053717661) (lf 3514795)) (node (node (lf 6509830173) (lf 16644866148) (lf 6509830173) (lf 6509830173)) (lf 1441187619047702576) (lf 131407277777063) (lf 3211591))) (node (node (node (lf 13221568645) (lf 126453501706256) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 13758931085) (lf 62129454063665)) (node (node (lf 82814444134824463330082835) (lf 16107462768) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607889) (lf 1540282755446358038) (lf 1139548160517701820)) (node (node (lf 963853893275631750) (lf 14227767363) (lf 963853893275631750) (lf 963853893275631750)) (lf 11658617006051033448476) (lf 69825364418639) (lf 3244315)) (node (node (lf 106113677893777) (lf 16644964464) (lf 106113677893777) (lf 106113677893777)) (lf 581699) (lf 16175145191) (lf 3490133))) (node (node (node (lf 10134560903) (lf 125354526933016) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 29139004497941) (lf 1376363) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 1843353) (lf 9445881521099197104318)) (node (node (lf 10805780629) (lf 2064579) (lf 10805780629) (lf 10805780629)) (lf 139100905906333) (lf 1585320401457348640) (lf 3244331)) (node (lf 1859747) (lf 125908377182341) (lf 893035) (lf 3514795))) (node (node (node (lf 11342520453) (lf 117658213859356) (lf 11342520453) (lf 11342520453)) (lf 7449468943) (lf 14027432081) (lf 2056371)) (node (node (lf 86321931657349) (lf 15772057652) (lf 86321931657349) (lf 86321931657349)) (lf 34638307581975) (lf 53332555816989) (lf 141304224555201)) (node (node (lf 85837127663781805736230924) (lf 14362173526) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4228309039) (lf 130307497435301) (lf 3424567)) (node (lf 8412490009117514285188) (lf 1630405) (lf 139104396091565) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 1053962173398220994) (lf 140203907735727)) (node (node (lf 44533509398537) (lf 14227767331) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783057) (lf 12544200348022960848916) (lf 13946306040904549089338)) (node (node (lf 5838659603) (lf 13087801408) (lf 5838659603) (lf 5838659603)) (lf 12819325083) (lf 1826911) (lf 3227913)) (node (node (lf 4362346513) (lf 15772467302) (lf 4362346513) (lf 4362346513)) (lf 1441187618913386528) (lf 9076870068535266394278) (lf 3162443))) (node (node (node (lf 13221798021) (lf 85772107743256) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 8707854109071898083468) (lf 13577312605488242360368)) (node (node (lf 14161191059) (lf 2064547) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 9076798001593970114710) (lf 1720444884832075870)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 140202699612375) (lf 3522845)) (node (node (lf 123708011454609) (lf 17047683198) (lf 123708011454609) (lf 123708011454609)) (lf 1728707) (lf 15638257833) (lf 3424599))) (node (node (node (lf 13356032135) (lf 131951596797976) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 16040845519) (lf 1007699)) (node (node (lf 46732801155093) (lf 2064552) (lf 46732801155093) (lf 46732801155093)) (lf 1387137825643986964) (lf 1794139) (lf 141304359002353)) (node (node (lf 1946378259) (lf 123159530176596) (lf 1946378259) (lf 1946378259)) (lf 35738356244535) (lf 15101304993) (lf 3457327)) (node (lf 55528357404677) (lf 56630687883271) (lf 1941739) (lf 3457381))) (node (node (node (lf 15944059559941) (lf 10469859356) (lf 15944059559941) (lf 15944059559941)) (lf 16040468655) (lf 1728595) (lf 1126035161941164210)) (node (node (lf 117108525670533) (lf 139650057355316) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036613654) (lf 53332555702301) (lf 9482770504547611443392)) (node (node (lf 8117414157133615939724) (lf 16913186902) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691405495) (lf 1062975421309026468) (lf 3178813)) (node (lf 56628540137479) (lf 1712325) (lf 8855504637150434525356) (lf 3457393)))) (node (node (node (node (lf 872488965) (lf 10939924496) (lf 872488965) (lf 872488965)) (lf 8560081976655523119240) (lf 6241755205) (lf 9372026984762366017742)) (node (node (lf 7674638247921714299016) (lf 15033172003) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 1531274456545656852) (lf 17114816731)) (node (node (lf 47832446984199) (lf 125357211287616) (lf 47832446984199) (lf 47832446984199)) (lf 35738222026805) (lf 53332690001999) (lf 3178773)) (node (node (lf 53328528777241) (lf 16107044971) (lf 53328528777241) (lf 53328528777241)) (lf 141300197728433) (lf 9076870067985174806694) (lf 3293515))) (node (node (node (lf 2617319431) (lf 98966247473176) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 7449747535) (lf 132507192107217)) (node (node (lf 7748434236364146507923) (lf 12215189558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 16711950551) (lf 14093884496544365527102)) (node (node (lf 1261021641035644936) (lf 876611) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557138589) (lf 1144037465621479638) (lf 3522847)) (node (lf 1335331) (lf 55531042021381) (lf 16712016101) (lf 3178845))) (node (node (node (lf 13745036271621) (lf 10940022812) (lf 13745036271621) (lf 13745036271621)) (lf 3288719399) (lf 53331750412305) (lf 679987)) (node (node (lf 46732801122309) (lf 12080144436) (lf 46732801122309) (lf 46732801122309)) (lf 103915996995733) (lf 6241869851) (lf 141304358969569)) (node (node (lf 102814874558611) (lf 15772319828) (lf 102814874558611) (lf 102814874558611)) (lf 4362592311) (lf 8634112179769926238370) (lf 3326257)) (node (lf 95119098552453) (lf 15503843527) (lf 1941613) (lf 3424615))) (node (node (node (lf 112709673787525) (lf 139648446742556) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 6107619411) (lf 16712130743)) (node (node (lf 7822122132367603810436) (lf 116560447045686) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1107989974220161190) (lf 139103322218715) (lf 3227907)) (node (node (lf 6375858199) (lf 15033262176) (lf 6375858199) (lf 6375858199)) (lf 140200686117039) (lf 61029942616135) (lf 3408193)) (node (lf 96218610196615) (lf 1908873) (lf 69826572574823) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12b234bc5d50d2d 0x21ea4ddc3d50a3e 0xc7419386af0a1e 0xbf43348304937b) (w 0x1c9c40187c885fb 0x1f2615f8300860b 0x26fe07a81e305d5 0x8f24e0c479095d)) (q (w 0x1aea4e1c37906fe 0x16dc20049c58cae 0x1f5640587d4938f 0x1ecc25949c98fea) (w 0x5044e5c7230e26 0x273e2178084939b 0xb524e8c5230965 0x275615a89d381ae))) (q (q (w 0x1daa4ebc80f0f65 0x276e39189d9901e 0xad409e89dd85e6 0x5e24f0c0d713bf) (w 0x165a0bcc42f0856 0x4f2217c6690ce6 0x275c39149e3822a 0xbca4f3c4af13cb)) (q (w 0x1dcc4f4c6bb0cb2 0x1eec386870f1026 0x197c25749eb8f6e 0x47415a82f293db) (w 0x27c634c86a893df 0x12ba4f9c80f1019 0x11e408e853313d6 0x274608789d093eb)))) (q (q (q (w 0x27de37486e71239 0x27dc4c386f31255 0x27e633186a88de7 0x238a4fdc55b0b0d) (w 0x24624fec8f30992 0x258a4ffc9290992 0x2122500c4d30996 0x280e50088590992)) (q (w 0x134c502c4cf1309 0x2164266884c940f 0x1b6c3564a09940e 0x203c3d34a0b8d32) (w 0x200c39a4a0d8f66 0xb46168816f0eca 0x1ff433047658656 0x202c3bf47fd8e26))) (q (q (w 0x1b8436a892a941f 0x26e4374892c9423 0x201c3cc4a139422 0x285e34c86ac942b) (w 0x1f1250cc3411415 0x28764068a1b901e 0x283424d4a1f8aa6 0x288e3e385509443)) (q (w 0x154a24bc479092d 0x28963c2870f0f9a 0x1b6c494438d871a 0x289e50989b5136e) (w 0x28a63f087f90f71 0x1ea2515c9d90ec1 0x28be3e38a2d9016 0x28c642785bf10b1))))) (q (q (q (q (w 0x155250dca1b0f65 0x28ce3d4870b0f8e 0x1af251aca1b0959 0x28de3e28713101a) (w 0x1e143e6c7cf0f99 0x28ee50787629473 0x127439a88030f55 0x1d9c16b449d82de)) (q (w 0x1ada39ac7af0e1e 0x287c35d47ab8cae 0x28fe34c86aa947b 0x7740f2898d0479) (w 0xd8435d4a418392 0x2916407877c9487 0xe52523c6d9142d 0x20343898a498efa))) (q (q (w 0x138c26f85509497 0x29364ec877c89c7 0xb92527c1dd0479 0xa7411e4a518cd2) (w 0x295626988f294a7 0x9b6136826905e1 0x1aba52bc2ab0755 0xad416b4a59886a)) (q (w 0x249c372892a94b7 0x25e252ec6bd0bfe 0x1ac252fc6790cfa 0x19bc3554a618bd2) (w 0x2996526839494c7 0x1e7a533c1e505c5 0x8bc20287530f86 0x29ae30b823c94d3)))) (q (q (q (w 0xb92536c2030605 0x29c60768a6f8586 0x1ab2539c2ab0745 0x1c243aa4a758682) (w 0x1a141804755845e 0x29e64e284ac94ef 0xe8a53dc20305f9 0x29f61a081dd1386)) (q (w 0x16253fc2c70601 0xd343564a818406 0x2a1634e823c9507 0xb92543c5ff0d79) (w 0x92c11e4a89857e 0x2a3640587629517 0x252e459894b0035 0x2a3e28885ed0d61))) (q (q (w 0x1ebc548c7cf0ecd 0xad439a849a9527 0x2a5626989748e6b 0x1fe43d64a978986) (w 0x15ac24d8a998fae 0x814344859c9537 0x2a7e1a682e4953b 0x8f2550c1fd05f9)) (q (w 0x29144064aa38702 0x292e52586bc954b 0x1a323d7c7cf0f5d 0x892553c6790daa) (w 0x72c1104aa98556 0x203c3ed4aab8392 0x2ab634886ba8fb7 0x2abe33386750605)))))) (q (q (q (q (q (w 0x126a558c6850605 0x1d4c1174ab38cbe 0x16dc10382228ea7 0x2ade2848a82956b) (w 0xac255cc4550c49 0x88c11083830496 0x2af61028abb85fa 0x586246816109d1)) (q (w 0x123614e81dd0449 0x13a62f782a10ca5 0x192a55fc9c5095d 0x2b062e4822504aa) (w 0x6a54fc2bf153d 0x88a561c1250242 0x244a562c5c90556 0xeaa561c9531586))) (q (q (w 0xe42563c1ad068e 0x8144644a4d949a 0xbc2565c9011593 0x9cc1d04acd86c2) (w 0x29341784acf84f2 0x8144634ad186c2 0x2b5621685f895a7 0xb5256bc3c90ae9)) (q (w 0x148c2564ad98cbe 0x101450a87ec95b7 0x29e23f6c3650c1e 0x1c3438788130f76) (w 0x1484178876f0ee6 0x200c3db470d86c2 0x12b450ac8130f6f 0x1c3432c865f1486)))) (q (q (q (w 0xd9c1ca470d8a42 0x1a643644a798336 0x204c401876e95bb 0x2b7e35d82f10edf) (w 0x1d3c570c8010dfd 0x9542fc4ae3800e 0x892572c5710aea 0x2b9e2fc824f04aa)) (q (w 0x8f2574c6e910b5 0x1e6a575c3390696 0x2b86202800715c2 0x20f2527ca4f05cd) (w 0x1e6a576c841040a 0xafc1734aef9002 0x2bce29084ac95e3 0xe5257aca2f0929))) (q (q (w 0x19741784af786c2 0x2bee15a82f095f3 0x2bf619d834f0479 0x28f257fca1d0d75) (w 0x28f61b3819b0a52 0x2b52383c7090e0d 0x8942ba824f0c8a 0x19da384c1e50ae6)) (q (w 0x1f342a54ad5858a 0x2c0e3e787ba9603 0x3a45374b058ee6 0x2c264df801b160f) (w 0x2a7a585c3d30e19 0x1a3c35d4b0d81d2 0x2c46162823c961f 0x2bb2589c0f5153d))))) (q (q (q (q (w 0x216c36a885d1616 0x212c0f98ae91086 0xd8457d4ae987c6 0x2c2e34d867695db) (w 0x2c5627a80dd0931 0x164458bc67b0d19 0xe42574cae91633 0x153a58dc54f1472)) (q (w 0x1dcc17b4a35946a 0x2c7e517854e963b 0x2c8616a8a3b0721 0x12ca591ca1b0a9d) (w 0x1a8411e4b25960a 0x2ca658282f4964f 0x2cae08a82b50966 0x1cb2596c8f911ba))) (q (q (w 0x11942a9472d8e22 0x2cc60688862965f 0x1c04599c6ff000d 0x2cde18e89d4966b) (w 0x11e424c8a0d15e5 0x9e413983a29673 0xb5c32f84989677 0x17ea3b1c7630f52)) (q (w 0x17ee3258651084e 0x2cf646d82051179 0x19da59fc2bf05c5 0x1c443ba4b418632) (w 0x26fc161801a8eeb 0x80411e4b4385ca 0x2d1e1a48337168b 0x1da252dc0d714b5)))) (q (q (q (w 0x2b8c11747118e22 0x2b8e3a7822e8ed3 0x2d2646c82051225 0x2c225a5c79b0809) (w 0xcc411e4b4d867e 0xd2419b823c969f 0x219a5a1cb4316a3 0x293a5a9c92516a2)) (q (w 0x293e2ee866f062a 0x1f2c3fbc7f90fed 0x2d5e2aa863916ab 0x2d664c886d51325) (w 0x2d6e36a86dd1361 0x2d6c4dc86e51365 0x2d76119838496b7 0x4f25a3cb4711ad))) (q (q (w 0x34443c4b5f821a 0x2d8e01982e496c3 0xb5a5b2c25105c9 0xdcc4f04b6781ae) (w 0x1b943464b69821a 0x2db6374868c96d7 0x29961b08a651599 0x290a598c0d71661)) (q (w 0x6545b44b6f8cb2 0x2dce2f9857296e3 0x50a5bac10d05ed 0x2dde06b8afb13b6) (w 0x2de60d3819f10cd 0x5025bdc6590d75 0x28b43924b7d93b6 0x1bec37c800696ff))))))) (q (q (q (q (q (q (w 0x2e0e10288d69703 0xdcc5ba4b859222 0x1c2c3d48498970f 0x21f427a84989713) (w 0x2b3c1064b8b8182 0x24ac43e833f169a 0x72c0c481a7033e 0xb945a3887c959f)) (q (w 0x2b3c09e80c101a2 0xbd415989a90396 0x1c4c38787230ee6 0x45425887b30f76) (w 0x7cc1e983b51222 0x19da567c47900ae 0x2e0c5674b47817a 0x2b3e1f1897715d2))) (q (q (w 0x12c25a6c9d70ec1 0x11e408a89e313ca 0x2e0e0d38b8513cb 0x284c2908b2b1709) (w 0x2e0c33d868d03e6 0xf4c56788f501ae 0xf8c4bb8ae90b22 0x2cae27a854e959f)) (q (w 0x12ca5c1cb290961 0x17745934b858206 0x12645bf813c964f 0x2e3e5bf8498971b) (w 0x2e460e081c516cd 0x219c0e58b430419 0x1e9c24c80c101a2 0x45425887b30e26)))) (q (q (q (w 0xf4c1da88f9124a 0x2302106c47900ae 0x8044604b43840a 0x14840f98b2d041a) (w 0x2c24460420d87a6 0x83427a8867069a 0x7cc0e583b5165a 0x284c2908ae900ae)) (q (w 0x2b3c37483e31236 0x2b3c3748b4307a6 0x1bec38a8060841b 0x1d8c3a58023165b) (w 0xa34143870b045e 0x1db4088831f064a 0x2ddc4f08ad114ca 0x24041b082b5159a))) (q (q (w 0x226c4b789731592 0x1b940f983d31672 0x2d223b1c0d7034e 0xf4c3b1897913ca) (w 0x1d8e06b81a70daa 0x69c4f286d51691 0x10125a1c3d301ae 0x184232845f133e)) (q (w 0x1bec38087150f36 0xeb400386f90dfe 0x154c0848113004a 0x4f40a18b910936) (w 0x1c8c3b087a70f8a 0x148457987b30e26 0x1b941e984791686 0x13b427980d7034e))))) (q (q (q (q (w 0x8c59946f98ec6 0x1d843a78a5b0e02 0xc941438713045e 0x1dac0838111063e) (w 0x2ddc4f08ad114ca 0x1bee1b082b5159a 0x1e0437fc8030e4d 0xe54393c13d0e03)) (q (w 0x25cc37d8aca8e9f 0x24cc44d896f12f2 0x1b9436a81f30df2 0x1c3459e46f9834e) (w 0x7cc1e988e511ee 0x2c34589801a8df7 0x72c1da820510c2 0x1c3443f476380ae))) (q (q (w 0xd7c17b479b90ca 0x1c3c3b988bf14cb 0x2c244e8810f0f76 0xed43b1879b069a) (w 0x15c0f981cb07a6 0x1b5410686f90df6 0x1c3e57483e3159e 0x1d8e2908b2315e5)) (q (w 0x13d406889e51692 0x69c1e984790e1e 0x2ba456786d5041a 0x1e6e1f18ac90e1f) (w 0x1f1c1ca862b0aa9 0x1ae43d4870b0efe 0xd8456686590932 0x69c0f9879b1202)))) (q (q (q (w 0x25cc36a8979041a 0x2b3c37283e30e1e 0x1dac57480d109ea 0x2b34565470b901a) (w 0x8340f9870b0cbe 0xf8c38786d512f2 0x1e5a385c76b159e 0x11842328405165a)) (q (w 0xf401285250a36 0x50c24f854f0aaa 0x1c8c3d387c5027a 0x13d4068870b0e26) (w 0x24cc574820d034e 0x25cc36a897912de 0x2b3c37283e30e1e 0xd3458488c88e17))) (q (q (w 0x1bec387870b10de 0xed436a820d0df2 0xf8c56780570396 0x1a64365420d95d2) (w 0x1bee23c8af28df3 0x1a32385ca0f0f51 0x8362c8867b041a 0x1eca2c8c4c9118d)) (q (w 0x13244aa470f948a 0x834569471387c6 0x23fc38687128ed7 0xf4c48c89670ed6) (w 0x1b54374820d03e6 0x154a386c4c91632 0x148c4bc47138c56 0x1e6e1e785748ed7)))))) (q (q (q (q (q (w 0x1c061cb87010281 0x25923d9c0d30285 0x154a106c70d041a 0x1dfc1c8470d8a46) (w 0x1cac54882d48f77 0x286c2a9480d827a 0xb1c33b4a0f8966 0x13241064a45890e)) (q (w 0x2a4651c8554841b 0x2ce2106c4d30419 0x27d2564c0dd09ea 0x28cc58a4acb86e6) (w 0x1262519c47909ea 0x2a6424c4acf8182 0x18b41cb4ad38ad2 0x2ba60cd854e8c5b))) (q (q (w 0xd4a584c33d169d 0x2f42474b0d84a2 0x262437389b8965b 0x2792599cb19041a) (w 0xe5a59cc0d1033a 0x1b7c4c34b3d8e4e 0x83458c8b330daa 0x14cc1b386ba9633)) (q (w 0x1944213864a9667 0x2d265be8b749687 0x2d3e2c386550d7d 0x176c4a18b2d0ced) (w 0x4ba4a1c5dd082a 0x2192596c0170026 0x2c407f4b7581a2 0xe942f989c296ef)))) (q (q (q (w 0x2df634c83410d56 0x1aac337824b05c5 0x17fc35b4b91849e 0x5640ad8a689727) (w 0x2e56401881282b3 0x2e5e4e08a150d7d 0x2e661188233070d 0x2e6e0058009025d)) (q (w 0x2d8e15f8b63167d 0x12625cec1291295 0x2c22506c9c1141a 0x8f25cfc3411352) (w 0x4ea199c3330686 0x28a42584343971e 0x7bc171458d8b1a 0x1f725c7c2330582))) (q (q (w 0x15c1814ba19016 0x1154311405780aa 0x18243058a689747 0x2e9e32d858a974b) (w 0x18ca5d4c55d0b2d 0xa641d44bab9392 0xeac1bd8332975b 0x19542c34baf8752)) (q (w 0x2a6654c85669763 0x1f825cacb950fbd 0x2e843d447e18ff2 0x2e861e9859e8f53) (w 0x14cc4dc4bb38bfa 0x1fe43eb4bb592ee 0xb941898b0c8faf 0x3c41754b0d85ce))))) (q (q (q (q (w 0x2ee613983a8976f 0x1ab45ddc66f05c9 0x125424d84eb0182 0xdec152823c977b) (w 0x2efe1d283ab06ee 0x27025d3cba70961 0xdf417f4bc1942a 0xb41754bc38d0a)) (q (w 0x17a43554bc58056 0x25842ff895a978f 0x2f2e3778ab69793 0xb04545c2751515) (w 0x2f361d582e505d6 0xb8a5e7c02f0ae9 0x19cc1734bd18ce6 0x16ec238865097a7))) (q (q (w 0x1c1e383800697ab 0x2f5e18e83550749 0x2c225ecc2991611 0x2f6e1d583a906f6) (w 0x2a8a5eec313070d 0x9ec17f4aa38706 0x1a641c186cb17bf 0x9e41814be18d0a)) (q (w 0x1af25f1c2bf0f92 0x2f962ff8393154a 0x198c34e8be30479 0x2fa62ad858897cf) (w 0x2f725f5c6890f91 0xb9a5f6c7c917c6 0x2409a4b6596ca 0xd5417e4bef8016)))) (q (q (q (w 0x2fce35e8bf183e6 0x1e1a5fac5fd0da5 0xd5417f47878f12 0x2fe613982fc97ef) (w 0x12ba5fdcaa30f91 0x14cc5998a15942a 0xafc5f682e497fb 0x2fee3428bfa97db)) (q (w 0x2ffe1be86850f91 0x300615f8be115d5 0x19da601cb270d95 0x440984c05816e) (w 0x14c17f41318266 0x301e5ca86bc8267 0x8f23efc8030fbd 0x1be2401c345066a))) (q (q (w 0x1b2a604c80304ee 0x2fe41d44c0b8cde 0x11e45064bf986f6 0x1cfe3c4873e941b) (w 0x1b443668617164d 0x1014577878c981b 0x2f645df4aef8786 0xa941d54bd997b6)) (q (w 0x19ac2bb4bdb867a 0x19bc2eb86aa8aef 0xd041d282e5179a 0x1b3c33186d0979b) (w 0xafc16181348d9f 0xc601889ce826b 0x1892164c1cd0591 0x176430f46258bb2)))))))) (q (q (q (q (q (q (q (w 0xfb61da83ec8c3f 0x157a310c5d90c41 0xedc247455f8772 0xf461d983d0891f) (w 0x83a108c1cb0421 0x1764311420f8396 0x17de2eb85f68c47 0x7ba2fcc5d70bf1)) (q (w 0x7240f641ef8392 0x7c60e481f083db 0x1f22368c5d91571 0x19fc34649cf8cfe) (w 0x2a2e0e48a8a9573 0x179a5d1c5d91745 0x173c2f245e78b9e 0x7e60e181f88bcb))) (q (q (w 0xf0a0fdc1c303f5 0xebc1ec43c3875a 0xf6e1d783da87b3 0x183a1e0c3ad0781) (w 0x7040ed460f8ba2 0x2ad60338ab483b7 0x2d4a561c8bb1585 0x4745324b53911e)) (q (w 0x2e461a58b90981f 0x2b9a560c2a11581 0x8e45c74ae78bae 0xe7e1cf8c08971f) (w 0x29f25d2c5d11749 0x1c140034a7d8392 0x1bf637e80068e0b 0x2ba003c703000d)))) (q (q (q (w 0x1d2c11740af8e3a 0x1c763a6822e8e07 0x9c2117c751045d 0x1e5c20242718eae) (w 0x1d363cc84048e97 0x10123a8c79d0809 0x1e8420247578f3e 0x11363d1844c880b)) (q (w 0x1a5a330c7ff0cc1 0x203c39c46979012 0x198640586608e73 0x1caa138c7f904e1) (w 0x1f3c39e472b8f9e 0x1cde3c487368e7b 0x1c0a057c789015d 0x20143a54703900a))) (q (q (w 0x1bf640386fc8e97 0x1d3238ec8070e39 0x200438b474d900e 0x1d1640087448e2f) (w 0x1e423c4c8010f19 0x1fbc003478d9002 0x8be3f7822e800f 0x1e4a3a8c7ef0ea1)) (q (w 0x1f0c38247918f86 0x1d5e3e187568e0b 0x1cca38dc77b0e35 0x1dec3a447338ef6) (w 0x1c663bd87188e93 0x6a3afc77b0ebd 0xedc00d440f881e 0xece1d9801a876f))))) (q (q (q (q (w 0x6a3bdc8930035 0xee400d43b5876a 0x1026204801a8773 0x6a209c4130035) (w 0x24c400d4793918a 0x1e6648b801a8f2f 0x6a3cec94f0035 0x251c00d479f92a6)) (q (w 0x1e8e49a801a8f43 0x6a3e1c8fd0035 0x211c00d47cf927a 0x1fe649c801a8fdf) (w 0x6a3ffc8e10035 0x21ac00d4801904e 0x6600c84168037 0x105a402c895082d))) (q (q (w 0x5420b400f801e 0x105e4558804802b 0x1dea2afc1cf0abd 0x73c1dc477b837e) (w 0x1e4e44187928773 0x1e623cbc8990f2d 0x22dc3ce4799911e 0x1e7e45d879e8f3b)) (q (w 0x1e8a3d0c8af0f41 0x222c3e147a3913a 0x1f3e45187ce8f87 0x1fe23f7c83b0fdd) (w 0x221c3ff47f99142 0x200640f88008fff 0xe7a00dc85f0035 0x170438443998732)))) (q (q (q (w 0x1c2636d8b7c873f 0x201609281210f31 0x1da615c82b70ed1 0x3c00a80191295) (w 0x4844a54807934a 0x4741794809824a 0x1a242cd480b86be 0x1dd4179480f840a)) (q (w 0xbfa413c819103f 0x2fcc5f44847961a 0x95c356486b8bfe 0xac244ac5f71127) (w 0x92c0f848ab84ea 0x81c2db8ab50442 0x2d941a982e4918b 0xb9a350c66f0d42))) (q (q (w 0x29da470c1e50586 0x108453448fd9546 0x15a42b585cf048a 0x1b3413f8384922f) (w 0x1d5a1c2c69915ba 0x23aa498c5310a5a 0x202a49ac8f10bfe 0x78c1734939856a)) (q (w 0xeda4a3c2bf127b 0x1aa24a7caaf0406 0xe045454895912a 0x10bc111822105fe) (w 0x81434286110b62 0x2abe4f589c092a7 0x2df630882050b2d 0x200c1cc837f0751)))))) (q (q (q (q (q (w 0x2fce1bd83a88733 0xb8a1ccc3990749 0x2e3c1608c098066 0x2e4413a823d171f) (w 0x30465e683ab074a 0x2b82609c78b0781 0x127a60ac47d08f6 0x9542fb4c1796fe)) (q (w 0x1ab41718c198862 0x306e33186690d56 0x2a345168ab305a9 0x1ab41278a84983b) (w 0x1a643664a858d62 0x30461a08c10983f 0xb94019825503dd 0x1ac4356866f05c6))) (q (q (w 0xb045c782e49843 0xa8c14b823c971f 0xa8e0838b34852f 0x2ab2611c3550741) (w 0x11842024aad8a36 0x17843184c2588ba 0x30a628e854e984f 0x179e3ab87eb0bcd)) (q (w 0x146c5568a1d0a9d 0xaf417947eb89da 0x1252616c1071857 0x146c2a74c2f89da) (w 0x307a619c4ed1863 0x13b46144c358d06 0x31c082813c9853 0x30e621885f6986f)))) (q (q (q (w 0x28b44f989c50931 0x30ee2a787c70f8a 0x115c61ec537100d 0x30fe34186f9186a) (w 0x276424c865f05e5 0x4f43928723145a 0x1a743564c41821a 0xcbc11787789887)) (q (w 0x1e0038720865f 0x1af2390c4ef1861 0x1ab2618c3730a52 0x28fc61f8c458862) (w 0x14044034c478d32 0x1a6451f86ad0862 0x156c2ff85869893 0x5400c87989897))) (q (q (w 0x19641784c4d801e 0x1f403580a4989f 0x314636d8c1e80d7 0x1aea629c4610aa9) (w 0x444151436d86da 0x315608682f28547 0x1f143ba89f313d1 0x4ac5ce49e98fa2)) (q (w 0x98413286b8973b 0xec41d6849498af 0x316e36d8a3e98b3 0x173c3a587e90bc9) (w 0x97c6278c568bcb 0x1c0c3ac47e984c2 0x119c3a587a4989f 0x1e9636b8adc88cf))))) (q (q (q (q (w 0x30d262bc5d30ad1 0x9ec5754c358dae 0x1e7262ec1cb0bb2 0x101262fc12b0252) (w 0x1c071475f8ebe 0x127c1de8c14800f 0x161a071cc590932 0x21f2224c4430892)) (q (w 0x2a22630c341067e 0x2cd43ae4c638682 0x31960ae81848ebb 0x13f2633c341167d) (w 0x2cd43e080c70186 0x1ada061cb4b0ea2 0x1aea634c5d50ba2 0x26aa635c35b0d26))) (q (q (w 0x31b64d389231432 0x60a637c4230acd 0xf8c2ca4c7182ba 0x31d623a840098e7) (w 0x1ada63bc5df0d51 0x31e62928553087e 0xeca62bc5cf18ad 0x98c6324c7b806e)) (q (w 0x31f62f781ee98cb 0x31ea63fc3550d75 0x24946264c7b8392 0x32061b18394989b) (w 0x28fa641c6930d71 0x285a642c34b0bde 0x641da4c878dae 0x184c10485969913)))) (q (q (q (w 0x323636b8c849917 0x6400780150f45 0xdec1d14c8f92e2 0x324e33586d29923) (w 0xe42635cc6b14d1 0x1aba64ac6ff0f02 0x1cf40c34c978d3a 0x27cc5b782f29933)) (q (w 0x270c6014b6f93b2 0x300e37182a50532 0x201a64dc5fd0d6d 0x1aaa64ec46908da) (w 0x10f42a74c9f8d3a 0x2cfc5b181ee9943 0x3296309859c9947 0x8f457585ef0d55))) (q (q (w 0x32a62758176994f 0x1f92655c01518f5 0x146c3ab4cad8eea 0x276c17b4caf8a4a) (w 0x149428d8b4a9963 0x13d40688c3a8a37 0x30be23d8c2e9967 0x32d6372834d151d)) (q (w 0x310265bc6d5147d 0x118c2aa4cb981a2 0xa6411e446389e6 0x72417142a5854a) (w 0x32144e14cbb839a 0x32f60b980fe990b 0x154a65cc4f51971 0xbaa65fc143060a))))))) (q (q (q (q (q (q (w 0xcfc65d4cc1867e 0xf94644485f90be 0x276417943e587ba 0x3b41da4c898efa) (w 0x2dbe1b08b6e9987 0x29222afc5db0abd 0x1262524c36116de 0x33162a78a2f945e)) (q (w 0x2e22604cc0905c9 0x9fc3104cc781a2 0x332e6228cb69993 0x2192666c5fd17d1) (w 0x333e27584f51506 0x28762a78a1d0d6d 0x33462f6850b13e1 0xb92669cc011945))) (q (q (w 0x2cfa66ac0f916a2 0x300466986ab04aa 0x292a669c6d50d32 0xb8a66bc52906ce) (w 0x19a43558c0918fa 0x11443114c7d8cc6 0x32061428c8099b3 0xbca62ccc59125d)) (q (w 0x154a66dc10d06be 0x12c1ec44498892 0x1f643d7849487b3 0x328665085548fb3) (w 0x3376086835f030d 0xbd2627cc4f051d 0x2b8c38282a303ee 0x10ec2c34cdf8ea6)))) (q (q (q (w 0x154a224c449087e 0x7cc1114ce18a4e 0x7f417f4ce380e6 0x2df62d88b7c99cb) (w 0x127a532c10d14c9 0x165a673c3bf01aa 0x19e435985951632 0x33a605e848e9633)) (q (w 0xbf2595c1a11655 0x3c41724ceb8206 0x33be22983ec99db 0x1aa2678c6850df1) (w 0x1a141cc4cf38bd2 0xa945f9439986fa 0x2efe5df83351006 0x300a67ac8170d79))) (q (q (w 0x12ba601c6810c22 0x33e63e28cf793ae 0x153a67dc657095d 0x177c2b34cf999f2) (w 0xe8c3208c5a99fb 0x190637c86171006 0x1be21ccc6db0731 0x1bb45df4cff8db6)) (q (w 0x340627a8a0c977f 0x18e2681c9d71381 0x11945ab4d0588ca 0x19e446c4b57851a) (w 0xd9c2948a869a0f 0x2f6c4e183a49a13 0x31f663e8c1a9a17 0x15d2686c65719f1))))) (q (q (q (q (w 0x1e2c1e14d0f97a6 0x1a4c534478b9702 0x1af435d84450c0e 0x34464eb89f3095a) (w 0x1a32689c11d1419 0x28ca68ac67b0b5a 0x8342cb4a338342 0x66c3864d178b2a)) (q (w 0x34662dc868c8e1b 0x9fc5ef4d1b8dba 0x19fc09989ce97bf 0x1b9468c4133857e) (w 0x1f1432b8cf69a33 0x190267bc553147a 0x302c5e14d1d990a 0x83a605c2090c3a))) (q (q (w 0x143c505405380a6 0x2bfc2a74d1f868e 0x169c2ae8d1695ff 0x181435b4d218cf6) (w 0x349612783a29a47 0x349e2598a290b0d 0x27e62f489f91a31 0x231a514ca290b15)) (q (w 0x19e460f4d199382 0x1b345ef8b269a53 0x235a695caa30d9e 0x340c3914d2d9432) (w 0x2cfc1bb8a8a9a07 0x34c60b381829a5f 0x15a2699ca990935 0x33e269ac55b0b46)))) (q (q (q (w 0x138424c4d3788fe 0x45425844e189b2 0x305e60b813c9a73 0x34ee068819f09ea) (w 0x31ea69ec6d51299 0x31ee17582e50586 0x4f269fc0cf0279 0x31ec2544d41834e)) (q (w 0x350e373894c98f7 0x27926a2c35f0729 0x13d424f4d4781a2 0xd844f54d4981a2) (w 0x24544a88d4b8a42 0x34e408a86e90daa 0x25426a6c3af0762 0x17f46904d3d9a7a))) (q (q (w 0xec41d78d389a9f 0x2cae2908b2a9aa3 0x354e356834111bd 0x2cba6aac6e914e9) (w 0x63c67c41998332 0x356608e8d578a46 0x1b226adc1e505d5 0x31ca6aec6810c22)) (q (w 0x37416a4d5f8d0e 0x358e1a386ac9ac3 0x1aaa6b2c50f0d5d 0x359e2f98699068a) (w 0x1ef26b4c1af0145 0x1b9c55b481f903e 0x4344f4854e9ad7 0xb526b6c1a706be)))))) (q (q (q (q (q (w 0x31526b7c7fd0ec2 0x1b546944c55856a 0x1dfc5168d489a53 0xd3459c88689ae3) (w 0x1ef438889d511be 0x2ce618e83af1aa2 0xe42461c5cb1185 0x6542a74c899912)) (q (w 0x31561b98c549ae7 0x35c5104d758eea 0x131c499892f1aa2 0x28861d683b1097e) (w 0xe526bbc42d0bed 0x19f43464d798336 0x35f639e87729af7 0x43466d835f0306))) (q (q (w 0x3606156821e9aff 0x18c26c1c5e90ae5 0x2ef24e4c5671392 0x126c0688869069a) (w 0xeb41d88a2111be 0x35443da8a2d129a 0x288649b84d1108a 0xeb41d880d70935)) (q (w 0x36162d9868c977b 0x28864978d431441 0x1b326a1c68f0cc1 0x361e33c86c91992) (w 0x2cba6c4c2ad0ca1 0xad43304d8b834a 0x363e0ce83909b1b 0xd7c6c8c1930721)))) (q (q (q (w 0x36563ba880a9b27 0x39c161848b017d 0x17a464f41238246 0x193e13a864e993f) (w 0x29d26cbc55d0ae9 0xf8c2ce4d998dde 0xd841794d9b8d0e 0x367e08a8d9d856a)) (q (w 0x12fc2638a211265 0x288647d85431292 0x24bc2758bbd1aa5 0x132448a8c59129a) (w 0x28b440b86bd06c2 0x23ec6a887b51606 0x288449b85210cc6 0x24ec33c89510bfe))) (q (q (w 0x24ee461868d0cf6 0x24ec4a8c4d31089 0x24ec6bd89329277 0x1ba44a648c39186) (w 0x35344a8493b9186 0x288449b86b30dea 0x24ec47d88c30c4e 0x24ca461c8c31a7a)) (q (w 0x1af2461c8c30982 0x2944346493b943e 0x2ce406080d711be 0x211449781a713ca) (w 0x253437284d30992 0x288449b88fb075e 0x24cc46189450b8a 0x17143464b398982))))) (q (q (q (q (w 0x2ce448a86f118b3 0x125a461c8c3128a 0xcfc17284eb0182 0x352446f88691aaa) (w 0x198c334892f177a 0x28b44a688c30992 0x23ec1d68d510f6a 0x13044998a21126e)) (q (w 0x125e4a88b39122a 0x21a634c834d178d 0x230e32984510c95 0x23ee49f8891189d) (w 0x192a24bc4971291 0x6841c8493f8c32 0x2886291854e92a3 0x88259cc2070441))) (q (q (w 0x1e1c1cb4c4f840a 0x353626989489a7b 0x1a642f486d70d51 0xec41d78ada9aa3) (w 0x159c2758c7695b7 0x354e102830298ef 0x2daa692cd25147d 0x79457845ad8b5a)) (q (w 0x368603782209af7 0xbd26d1c0d713c5 0x643cb4da593da 0x369e4af8015001e) (w 0xb8a6d4c2770c45 0x1bea6d5c1e50582 0xa445294dad87aa 0x184c14a864a94a7)))) (q (q (q (w 0xbfa6d7c6b115fa 0x129c1e84db18d12 0x63c58f44a7806a 0x16526d9c4f5162a) (w 0x1a2456a4db58d02 0xdac1b88a6895ab 0xde01b81ec9b6f 0x7e20f6c34d10cd)) (q (w 0x36e62c3858b04d6 0x325a6ddc55d101d 0x1c1a6dec23d15fa 0x1fba6dfc0cd01be) (w 0x215400780150032 0x33c65518cf09b83 0x276408a89ed05e5 0xc4c11e4dc393ae))) (q (q (w 0x371635686a904ae 0x371e17581730755 0x86a6e4c18b1a7d 0xb52019c0330056) (w 0x16ac6dd47698ed2 0xa0422c86209b77 0x116621d83da8503 0xd846e5c521157d)) (q (w 0x1dcc58189c09b9b 0x37464f7811d1b9f 0x8f26e9c4eb1419 0x86434e82551922) (w 0x128c35686b11842 0x1ba41a0868d18ce 0x19fc45381bf18c6 0x12bc32b8b328433))))))))) (q (q (q (q (q (q (q (q (w 0x1dea6eac9d713e6 0x2bac5b182e50162 0x273c09982ff03fa 0x19fc15f88a7037e) (w 0x59c04a83929baf 0x60c04ac08f02ba 0x1cc438d873f030e 0x12bc3a884050f7a)) (q (w 0x1af44e28aad087e 0x8b411480050006 0x375c1aa88a51122 0x153c2a9841d0efa) (w 0x59e2908dd50f8a 0x1014398871b0129 0x107422084df0ea2 0x1400185530a9e))) (q (q (w 0x2294448822d0452 0x1cfc3e681870306 0x66c40c88170f0e 0xcc4a340058a52) (w 0x8a62e58222812b 0x140b3422d809e 0x172c34686e7113e 0x20e40c980058cfe)) (q (w 0x1dec09481211136 0x22040818095045a 0x9d41c1888d1172 0x19fc1bd8be304f2) (w 0x145c7409586aa 0xd541c58193070e 0x226c09288390206 0xb94058877b0256)))) (q (q (q (w 0x2545758b63057e 0x1635981bf114e 0x3fc11681731841 0x1ba410c8d2f0756) (w 0x49417d8005111a 0xafc17280b10ef6 0x229c04a8aeb16c6 0x7746694005837e)) (q (w 0x25457582e31546 0x59e15f81bf114e 0x157c10cc3191809 0x80c102823d0ef6) (w 0xafc45381bf03ba 0x1418188810cfe 0x2d8c33f81671172 0x25457582e305ca))) (q (q (w 0x1615f81bf114e 0xb8c00281e51101 0x229c0df809515d6 0x375c4404005857e) (w 0x325409e4005800a 0x59e1bd8ce4812b 0x24f2002c0051169 0x4ac53641bf81f6)) (q (w 0x1600288b0845b 0x882398c0f3128d 0x4ba3bdc1e30056 0xbfc18d82030172) (w 0x24f64f989c4914f 0x30ea536c2091751 0x63e27a8529031e 0xb9a3d5c7ab095d))))) (q (q (q (q (w 0x17dc3554ba98cea 0x13344584c058a0e 0x34be08a82f4992b 0x1484594cb29095d) (w 0x225c08a88b908f2 0x1a34264889b0cf2 0x7140e185cb0982 0x325444f80051112)) (q (w 0x375426988389bab 0x1a0437c4dd59102 0x37544584dd78c22 0x376636a88b09bab) (w 0x22c2639c55d18e5 0x130444d4ddb8dd2 0x373408a88389bbb 0x227c260889b09a6))) (q (q (w 0x20643b98b03192a 0x70c0e28acd0eea 0x22e445880051112 0x226e6ed8dd4800b) (w 0x226c4468dd90009 0x301c2c440059baa 0x1600288b49137 0x2b362e386dd0d19)) (q (w 0x301e33c86df0d19 0x70e0e281c31a5d 0x329264ac6e10d19 0xcc46d54ca58402) (w 0x2c244e18bac8663 0x54a584cd0b17b6 0x12a25d6c12500ca 0x6545104bdb8792)))) (q (q (q (w 0x342e0ca85529443 0x88a697c2c505fd 0x28ac0e14dd58552 0x1444281c114b6) (w 0x10d412c85f68387 0x10d603a815284b3 0x13cc6294a2b8206 0x20e426988b098a7)) (q (w 0x172c34641c38386 0x22046edc67f1bb3 0x70e45881c31112 0x154c03087191849) (w 0x1f343488143165e 0x1d843b387fd0e56 0x20e406b81a705ae 0x7040018001038a))) (q (q (w 0x11e44528891038e 0x14844568005110a 0x227c374888d1172 0x22d436a86e50dce) (w 0x22c426988b10386 0xe28486ac8003 0x600084c9112d 0x200a002c50f0d59)) (q (w 0x107427e41c18c2e 0x10ec32b8af28387 0x1a2453641c598f2 0x600088b0838f) (w 0x20e6342837d19fd 0x22062598bb30f55 0x3772442c24f0bed 0x114431240018002)))))) (q (q (q (q (q (w 0x1ac2228c64b0ca6 0xd1c5e348898bde 0x22461a38a8e911b 0x22c244bcb951725) (w 0x353442240018002 0x129e21584a6908b 0x359a44fcbbd1089 0x1b5c6eb48a58db6)) (q (w 0x22c633c8c94915b 0x345a448c6ed1121 0x1a045be48b58cf6 0x27e637289f89173) (w 0x21a2116c68b0459 0x16c465248698dae 0x2df62d18c4a94db 0x3372350c6990d41))) (q (q (w 0x1a646654bb38326 0x312e0cb8c80977b 0x231253ec6db14f9 0x173c2f348c58012) (w 0x32060cd8cd68bcf 0x3212584c6e31611 0x1a246054c858dc6 0x32560c98d7e9817)) (q (w 0x34aa652c33f1b8d 0x67c6594ccb8d0a 0x335e2908cf69967 0x190266ec6e31a39) (w 0x16c46d746418db6 0x14fc208854099ef 0x1664332859c8a7f 0x166633c8d1a8a83)))) (q (q (q (w 0x23122cec6d51779 0xe0c60548c580ce 0x23540398830977b 0x2354033894a9817) (w 0x319e0ee8c669a2f 0x32f600480111979 0x346e27684f30809 0x2a0a655c0191955)) (q (w 0x143c07c834d1776 0x34ae0ec82d69a3b 0x194a3c5c0010f15 0x2832153c5ef054e) (w 0x353647c8843022a 0x694328829b1049 0x11a411e813d0c32 0x1a743588c4d0bde))) (q (q (w 0x2a0c65a834d0d36 0x353427584f510ce 0x1ef43968925111e 0x133448e85231382) (w 0x23e42698843022a 0x130448d85c51572 0x140c541429b93fe 0x171c5b54c4d8d36)) (q (w 0x29843318c211acf 0x35fe1a686e51506 0x35326d7c5c71181 0x246c06080f10a46) (w 0x2ae4346867d14a2 0x35361a686e51b5e 0x24626d7c55f0ced 0x1424287891d1a9a))))) (q (q (q (q (w 0x36926a6cd7f09d6 0xa6a6bfc9d913ae 0x132448c80d10dca 0x134c4218d4d10ce) (w 0x35362e38ab88537 0x2012681cd030279 0x170410e4da581e6 0xa3c47d875c9b8f)) (q (w 0x2be42c4475d8002 0x19da47dc26504c2 0x1ac257cc6990d0a 0x12ba6ebc5ef0696) (w 0x80c1104ddd8212 0xf545704ddf80ca 0x44e084ad0212 0x159e2f0856695c3))) (q (q (w 0x12a2661c0fb1985 0x378e6618de187de 0x12de3418489096d 0x45c0871f01c1) (w 0x1c7e294876a81c3 0x3823b5c61d0a81 0x38608a8119023e 0x179a691c6571a45)) (q (w 0x9163188637048a 0x29a250fca1f1725 0x15ac2b484210bc6 0x14ac35b44218002) (w 0x14b42574de58d22 0x1e541ed4de7821e 0x274e15b89d29bd3 0x5026f5c6710951)))) (q (q (q (w 0x37be0878ded8326 0x37c62a9841d0a9d 0x2e920acc00102b1 0x448b4ba58002) (w 0x2e060008b80922f 0x305237ec0010df9 0x43834c158002 0x2cd60008b348e0f)) (q (w 0x1d4a382c0010e09 0x43aa47538002 0x2b8e0008ae28eab 0x1c72381c0010e05) (w 0x4117471d8002 0x38e00080e2845f 0x29a2635c00118d5 0x41974a698002))) (q (q (w 0x30e00080c2865f 0xa8a003c001000d 0x466f42a38002 0x34460008d1099bf) (w 0x1da26dbc0011b6d 0x46df47698002 0x36fe22d86528003 0x252a6c8c3671b21)) (q (w 0x80c1114df381ca 0x2e640f84df580ca 0x259437289609bef 0x37ee3728d4c9bf3) (w 0x14a45bd819b1641 0x37c42024dfd86ce 0x1c143a381fa9bff 0x380e3a887c09c03))))))) (q (q (q (q (q (q (w 0x10c3834e058386 0x5940648183030a 0x10c0c240c981b2 0x334000815d0306) (w 0x1ccc3df80c90386 0x37c421f84050e96 0x1ce42e8854f0aa6 0x63c287cd0efa)) (q (w 0x2021c5a918e5 0x1af40cd83911292 0x14a435d8693155a 0x7e2064cdfd06ce) (w 0xa2453441658e8e 0x154c6f881c388ce 0x216c33f8b6a8513 0x46c25747bf9082))) (q (q (w 0x24cc25d892e98e7 0x275c5168adb113e 0xe443be877f0002 0x1aec3498dfd0192) (w 0xd9c35e819b155a 0x10bc18140018a52 0x12ee06b8b208193 0x157410285ab0b2d)) (q (w 0x20643c3839095b7 0x66c1b380011bfb 0x19bc0fe83028003 0x381e3578dbd0cc6) (w 0x1a7418181fd0479 0x226a704c6630cde 0x382e2ad85ff0b46 0x38360308b810e29)))) (q (q (q (w 0x1cbc6324e0f9a56 0x31963828b350ea6 0x2ae434686791225 0x2b8c3a281f89c23) (w 0x38562908c3a9c27 0x385e28c84ed1989 0x386633c867b1339 0x1fe270dc1151a05)) (q (w 0x260400c800f002a 0x17b423686489c3b 0x388638384049c3f 0xef405480490876) (w 0x12b44e0854b004e 0x1edc3e68499092a 0x20444098817145a 0x3702054c52108f2))) (q (q (w 0x1fba711c5110a06 0x38961718bc50586 0x194a713ca731079 0x1a6c2894e298bd2) (w 0x33fa715c6ab0d62 0x1bc3f741c18382 0x16dc55a82231c5b 0x88c016821c9c5f)) (q (w 0x38ce33786a89c63 0x165a71ac18b16d1 0x38de33986690b6e 0x340a5a2c1cb1689) (w 0x38ee0c98e39821e 0x38f628f85191695 0xc04588c1fd1621 0x23f271fc67f05fa))))) (q (q (q (q (w 0x1b4a588c2fd1622 0xc9c6b04e419546 0x354e3448d529ac3 0x390e15a811505e5) (w 0x39162eb85dd0d55 0x27ba723c68915b5 0x1e341ed4e498eea 0x9ac0fd43db9696)) (q (w 0x3936396813e9c97 0x1b2a3fdcb010ff5 0xc02580c9ad0cf2 0x144a029c2ff00a6) (w 0x105420684cd0992 0x393e08a84b2881b 0x2e126f4c7071bd1 0x167c5c2c30707a6))) (q (q (w 0xdc2b84e518d12 0x3bc0a940378ae6 0x33fe3408cfe9ca7 0x14840d381151491) (w 0x14846a584b29493 0x263452085729cab 0x176c2eb823b046e 0x29062f18e128477)) (q (w 0x15a272bc2bf05fd 0xb8a2b4c2470492 0x35c71d4e598586 0xafc4a183029cb7) (w 0xc943aa4e5d8cfe 0x28ec1c74e5f863e 0xf5c08f8ba69477 0x39860d38394974f)))) (q (q (q (w 0x2342731c10f1381 0x19a417148d18b96 0x85c10985789ccb 0x176c2eb85728427) (w 0x29365268e42842f 0x17741aa83611601 0xd1c2064b018bb2 0x17744d48e450d52)) (q (w 0x14844b8440d8bae 0x19e433e8b1b135a 0x1aa4346831d09d6 0x69c2eb85dd1c8a) (w 0x249458084d310aa 0x2602206c9a9081a 0x242a206c40d099a 0x26a2206c40d1572))) (q (q (w 0x1af233ec40d0dd2 0xd846a589ed104e 0x8ea580c521022a 0x441aa820f1c16) (w 0x250c0f9848f139e 0x177415f8e5d0cee 0x1b544d68415046e 0x22d44cb86e51342)) (q (w 0x176420686e71302 0x383a11bc67f0bb6 0x1c443e68143165e 0x19643f287e30e5a) (w 0x8ee2d18b9310d6 0x13cc24d83bf15c1 0x204c0548a2d0f6e 0x25042e6823b1022)))))) (q (q (q (q (q (w 0x44c08184791c2e 0x148406b8d030212 0x2d9c32c8b928477 0x1ec43d3871113e6) (w 0x85c1dd81d10936 0x35c11d898d0ae2 0x257c23c823711de 0x1484580890b0992)) (q (w 0x265c2ff85d70956 0x26842ed85d9116a 0x69c36a89ad0dca 0x19f449284d310aa) (w 0x85e20686e71302 0x26a410b84c112e1 0x27b42c28ade842f 0x2c042908d4b1caa))) (q (q (w 0x1af211bc11506c2 0x234410b423b86ce 0x178c2f08a68842f 0x10564f68826881b) (w 0x393a2e6c5c90c95 0x16c11145d78a42 0x42408987068bb3 0x18438b8ae28bb7)) (q (w 0x11cc2ac45dd848e 0xd941ad875288e7 0x2e4c32a85888ab3 0x1b4729467d8bfe) (w 0x4744f6880a8e2f 0x2e9a3f2c9d70a46 0x197c58a482783ee 0x21563888a2d1ac2)))) (q (q (q (w 0x12c210bc2171349 0x21ae2ed870707ae 0x1252468c6eb156d 0x182477c3bd18de) (w 0x1f0427d490b8346 0x116425644fb8ea2 0x7b61a081ec8ea3 0x1abc3e0c68f0d6d)) (q (w 0x25061b086b8924b 0x4fc221802515dd 0x107c4e084e10962 0x12c623c84990936) (w 0x1de2270c32705b5 0xb6a117c32d045e 0x242a3bcc32503aa 0x3c454f490b8082))) (q (q (w 0xd0437783aa9287 0x19f45f88a8692bf 0x26063838d1a92e3 0x166a4c6c21717cd) (w 0x72c11e49978416 0xc04181837706f6 0x1a4c1b649a1842e 0x1114348840486db)) (q (w 0x2102222c6bd0d76 0x1aea4d2c83f18c6 0xc1a4d4c6930616 0x16ec2bc49ad8d0a) (w 0xd8c5714adf8bd2 0x1a543fe4b1b86b2 0x107c3c5469595c6 0x23b25d3c4990936))))) (q (q (q (q (w 0x22344784be798da 0xc4c535488d90c6 0x9443328c0d15ba 0x16ec56f85710392) (w 0x85c34c8bc70bd2 0x1a141be8c5094d7 0x7340e582fe97e3 0x1a141be86cc98db)) (q (w 0x383e092879c98df 0x1ff2722c66b0ae1 0x46461546b58d6a 0x1ad615e86b51857) (w 0x5a60b681690721 0x8f20b6c2171385 0x85c53e423d842e 0xe7e10b839e9387))) (q (q (w 0x2bf22fdc2170bf5 0x85c5a84a7d842e 0x2b9610b8ae495fb 0x1c22199c2170665) (w 0x85c5d74709842e 0x2ebe10b8bd896a3 0x2a8a545c2171515 0x85c4014aa3842e)) (q (w 0x2bae10b8aea9007 0x2fea5ecc2171801 0x85c47e4bfb842e 0x254e10b895291fb) (w 0x3042007c217001d 0x85c5424c01842e 0xa5e10b8296950b 0x6200ac2170029)))) (q (q (q (w 0x85c6534019842e 0x329e10b8cd49823 0x190266ac21719b9 0x85c1524641842e) (w 0x334e10b8cd2854b 0x3212584c2171611 0x85c6014c85842e 0x2efe10b8bbe9807)) (q (w 0xf921ccc2170731 0x85c66543e5842e 0x337610b8dc49997 0x294a678c21719e1) (w 0x85c67b4a53842e 0x36f610b8dbc99ef 0x38fa655c2171955 0x85c7034dc5842e))) (q (q (w 0x38fe10b8e409c0f 0x7025a2c2171689 0x85c58841c1842e 0x85e10b8e089623) (w 0x1d4a704cb9f05d5 0x2f7c71f4e4186ba 0x38260f18e089c9f 0x5b2057c157015d)) (q (w 0x394e1d283ab053a 0x395642d80d711e9 0x39760e681c905cd 0x294a733c523130d) (w 0xbac17289c30582 0x29ca4e1c3411976 0x294c1d44c85990a 0x394c1a2833502da)))))))) (q (q (q (q (q (q (q (w 0x1b6c6424e698db6 0x86a642c3411976 0x77424686210b1e 0x17dc3648231053a) (w 0x144c2088c851836 0x394c21881b5029a 0x270c65d8c5b01e2 0x1b6c34c83411432)) (q (w 0x294c0b683a2829b 0x5341988cbb114a 0x30120a6c6db0682 0x294c54283310d3a) (w 0x257c52b82911722 0xddc529458f8682 0x2fca4afc3ab074a 0x257c19a880314a6))) (q (q (w 0x2e465ec8a889387 0x2fce33482c10709 0x2102602cb9105ca 0x229a735c8db01ae) (w 0x1a14588823d058a 0x7942e18d0e914f 0x39b603984009a1f 0x1d4a737c5ab1b2d)) (q (w 0x239a738c31f064a 0x2baa739c84d01ae 0x156c2b54e758c2e 0x39e60ff82209cef) (w 0x393e34c86851c9d 0x23c2535c6d714d5 0x20fa73dc85701ae 0x39f6598883701ba)))) (q (q (q (w 0x1abc04080830bed 0xf7c4e34e7f82f6 0x29f435843df88d6 0x2d947278aea9d03) (w 0x393e15f8a891cba 0x88a696cd2d1181 0x39ba156c2ad0b92 0x2a8c6724e8383ca)) (q (w 0xafc1a48b531d0b 0x2bf25a9c88f0d0a 0xd2654483491d0a 0x3a160e58b2d0605) (w 0x239a743c2031561 0xe0c66e4e898a46 0x29ea746c6cd1d17 0xa8411e4a7b824a))) (q (q (w 0x14c427d4e8f852a 0x3722748c41f09b2 0x2fc44604e93821e 0x2cfa74ac8d7117e) (w 0x7744d04e9783ca 0x39fa74cc2eb14a2 0xb94175866f03ca 0xa744534e7f869a)) (q (w 0x229e1be83a30522 0xfb422984550d91 0x1be422b853c9d37 0x2a8c5884e9d983e) (w 0x3a7e2f789f09623 0x18fe31f86171d01 0x1aac329827715d5 0x387e2f6846d1c3e))))) (q (q (q (q (w 0x2cfa740c6d71d3d 0x6a45974e9f83ba 0x89412886b09d43 0x1b5c2e482a10bde) (w 0x2dd65ba88409d47 0x1ab2752c10f107d 0x2ac44454ea795d6 0x1fba558c1cd0396)) (q (w 0x3aa641b80e901ea 0x1942755c0670801 0x2442756c4710b92 0x80c3ce4e0f9c1e) (w 0x3ac658184ac9d5f 0x2ba5d3c029174d 0x200c1d140af8572 0xc940ea82d29d67))) (q (q (w 0x3ad6027821a85a7 0x16c430882a10c95 0x3ae61bb823c9d6f 0x2fe64af8bf91005) (w 0x3040688a9f10fd 0x3af615f8d529d77 0x16dc6a98673101d 0x210c4d2885a9d7f)) (q (w 0x176c21d8404934b 0x3542a98c331be2 0x4e61d785210272 0x23e44958a9f10cd) (w 0x2143378a589d83 0x5ec1728e7f03ba 0x19f2042c9bf05d6 0x36c252cca8705de)))) (q (q (q (w 0x1bbc2c74e7f840a 0x3b0e0f9867c8b1f 0x2b4e27585df15a5 0x4ec0fe82950bb1) (w 0x3b1674782228bb3 0xcc42e18a530449 0xb0c3cc4ec783ca 0x3b2617582e503c6)) (q (w 0x23aa1bdc37b1d71 0x1d240fd4eb9950e 0x31c06a870683f7 0xa242b483929d97) (w 0x156c35e860b174a 0x28b42ad88ee8513 0x7946cb4ecd8faa 0x36ec5d18ada9b2f))) (q (q (w 0xb147624adb8d12 0x81475f8d5307ea 0x2040f84ec58b92 0x3b4630386329d9f) (w 0x228a0bdca7d02f5 0x3912769c1cd1aa6 0x391667985bd0bd2 0x1d160fc87451695)) (q (w 0x2bee57d8e4b0d79 0x2cd457183710889 0x26a401482470e0e 0x126c16b82d5083e) (w 0x392e1768497056a 0x257c5a882910665 0xafc423495f835a 0x7245788886908f)))))) (q (q (q (q (q (w 0x3b565d1859696a3 0x3b5e43d80d110b1 0x3b6647984d11cf9 0xd2205cc0b90635) (w 0xd2615f89b70d0a 0x332a76dc0570b35 0xd245b289b90dbe 0x3a2a76ec2bf153e)) (q (w 0x34a436c86990a12 0x3b7447988f711ea 0x1c7c4c44e8b96a2 0x2bf40fe82ff0706) (w 0xafc1a4867f05ca 0x3b7e1dd84009dbb 0x1b4c24784110c41 0x2d5431b448f8cee))) (q (q (w 0x3a2c76e8e888da7 0x3a2e28b8b510956 0xbfc10d824d1545 0x393c4da4edd8d0a) (w 0x1e7a770c0c1136e 0x157c6038677017a 0x4cc1028215062a 0x2c344238353139e)) (q (w 0x2d94172867f1af6 0x3b8e57881e3057e 0x13447278ebb10b9 0xe2c0608ee11dc6) (w 0x3b8e29189849dc3 0x3b9643f80d110b9 0x3041768bed1586 0x157c5a3848e9587)))) (q (q (q (w 0x211c36e8bdf040a 0x2fec5518ccb1c7e 0x78c56186a11c9e 0x3b8c33f8af116ca) (w 0x124415f8d7b1dc2 0x145c1c580c10956 0x123c76c8e88891f 0x3045a885331d16)) (q (w 0x1b7654f89b4891f 0x1cc44044b478182 0x1c1c1b384448e63 0x28d40248ecd13e6) (w 0x13d467c87c70f8a 0x10d44c281891656 0x1cc475e8999099e 0x21ec76b80db0196))) (q (q (w 0x11e44a4898f168e 0x2d1e0608d7b091e 0x133442d8a21130d 0x19542b5849309a6) (w 0xbfc1aa86bb1322 0x2d4454f8afd03fa 0xafc172867f1af6 0x332e0608af103a2)) (q (w 0x38fe43e8b2b130d 0x4843fc8b2b0035 0x3444264e89824a 0x18ac1c94ed990e2) (w 0x2cac0cd870d10f2 0xd5435e8e891db2 0x37ec57581fd05fe 0x205c66584cd1c7e))))) (q (q (q (q (w 0x2c0c3c387d50f8a 0x27043de87b513ae 0x2fb40f1831d0206 0x2d1c33f8af105ca) (w 0xe2c0608b51057e 0x23ca5a3c6b3091e 0x38fe5a38ccb899a 0x1ccc1b3836d18e1)) (q (w 0x69c2a98c33184a 0x205c269883f018e 0x275c581873f0f8a 0x237c08189c10f7a) (w 0x23d46fd88f102c6 0xbf413f8ba298e3 0x81475f8d531c6e 0x270409c84ac9d13))) (q (q (w 0x4e623c8b030f9a 0x4e440b87e312e1 0x295441f8e8911d6 0x23d46fd88f118e2) (w 0x1acc2478e3f11ce 0x39f2247cb4711e6 0x2d1c479848f09a6 0xbfc1c189b8891f)) (q (w 0x19fc1728afd03fa 0x2d1e15f8a9f0692 0x26dc76b880917f5 0x30415f8b65128e) (w 0x19dc05e83b698e3 0xbfc1028e3f8abe 0x1a845fd8aa30266 0x2bc45b281e31586)))) (q (q (q (w 0x35ec5a38c710cfe 0x2b0e1c580c1057e 0x23d2638c19b19f1 0xbb42e58e110daa) (w 0x2b0c4798ee191ee 0x123e0608b51091e 0x24a4561cc631369 0xcfc4954ee78182)) (q (w 0x3ba615f82e5153e 0x4940908c630f39 0x26845f64eeb900a 0x3baa776c2bf16ca) (w 0x219a775caf103c6 0x3bac4d280d118c2 0x19fc1728ee91dda 0x30417682bf1dce))) (q (q (w 0x1ba46ed49a58d66 0x3b9e47988dd11ea 0x7f470449a5934a 0x3b5c5ff8bc31012) (w 0x3044db83491252 0x2d4c4964bff857e 0x210a5a9c163067e 0x219c5fd80d1100a)) (q (w 0x59c5cf4805925a 0x78c5a988051c13 0x19fc57882e516ca 0x201606082bf17fe) (w 0x237447b86e11bb5 0x123c4d2880511e6 0x13ea247c0c116a2 0x1af422584df083e))))))) (q (q (q (q (q (q (w 0x205c0c381830936 0xd9c0c9873f145a 0x27043de87b51606 0x252423c8103141a) (w 0x205c4b889ae900b 0x1ee458188d10fc2 0x198c08789c1136a 0x201475e83031332)) (q (w 0x58c15f85430a66 0x21644a584d50406 0x1b7407880e901ea 0x1b7624784ab0922) (w 0x11e459584f5145d 0x112c32a8916900b 0x26964028a04922f 0x55c225803b1c41))) (q (q (w 0x61c24d86bd004a 0x28b440b813b0306 0x1ed4581872d0e7e 0x270427c84f10f7a) (w 0x14cc1b3810f141a 0x21ec4d28859033a 0x252424784790dba 0x26960ee82e28dbb)) (q (w 0xbfc1c18aa315fa 0x3a407a894b0406 0x1a1445982bf0692 0x2c421a4c6dd136e) (w 0xafc3988a0596ca 0x3a1c4a547319166 0x1cc407980e71012 0x139c6744731857e)))) (q (q (q (w 0x157c4da86771c9e 0x1a1415f84ab0922 0x2bac4da44e79af6 0x8146d88383145f) (w 0x281445982bf09ce 0x1a8454488b3057e 0x2e6c07f44e78716 0x12ac24880b1140b)) (q (w 0xb8c4598a2e96a7 0x2d4c5888be303ba 0x1a141a4873109ce 0xafc45986dd136e) (w 0x139e0908e0e8693 0x2bc457e81e317c6 0x3c44a18ced16a2 0x1b7633f82bf05da))) (q (q (w 0xdb435e84df122d 0xe4c0c181871666 0x1e1c39f87d5102e 0x64c3de87b51606) (w 0x25345da8a0d1382 0xbfc1aa885b1322 0xc7457e825d03fa 0x2a7c57882e503a2)) (q (w 0xafc2558b511af6 0x1cc635986dd0cfe 0xbfc13a8eb5025d 0x19fc15f8afd03fa) (w 0xd3417088b7122f 0x1082517c0e90956 0x195434886070c0a 0x2ccc1b686bd16a7))))) (q (q (q (q (w 0x1ed458187d5102e 0x37ec29988571382 0x2ffe422885b109e 0x1c6c66b8093011d) (w 0xeb420f840509f6 0x1af426f826f0896 0x4ec0c181870936 0x1cb439f8a2d102e)) (q (w 0x27043de87b51606 0x11e42998193141a 0x101c1e883de811f 0x88c2a088ab1b52) (w 0xd540478bfe89bf 0x74409780390266 0x3a45178b3f1d2e 0x123c25581030e62))) (q (q (w 0x1c6e1a486dd02c6 0xe1c4a783b91681 0x80c77680e901ea 0x273c5f183030396) (w 0xe2c15f86b30e36 0x2d1a38dc3490cfe 0xb8448b473196a2 0x191c37a494f81d2)) (q (w 0x13342008e110446 0x156c54d83bb0b96 0x190c26686f4945f 0x16d470882230a82) (w 0x190e4c98a2f133a 0x26c04c8ca91419 0x2a2c455871f062e 0x133420082231312)))) (q (q (q (w 0x156c54d83bb0b96 0x2660e884790956 0x2644ce85b509bd 0x2a8c4c986431bf6) (w 0x4cc1018057009e 0x3a5c0e881dd025e 0x12ac248894f167e 0x19fc15f82ed08f2)) (q (w 0x2cb408180f501d2 0x7745fd40998956 0x80c57e879f167e 0x2645f183030396) (w 0x1c6c39880e901ea 0xe2c15f848f0dba 0x63a04dc3490cfe 0x134400d87f906ce))) (q (q (w 0x2bc40f18121024a 0x14cc5e08b32831f 0x19fc2af86770d1e 0x150226fc2bf1af6) (w 0x190e2da822307ea 0x12ac09780bd09be 0xeb471044df8206 0x1af401281570896)) (q (w 0x4ec0c181870936 0x1cb439f8a2d102e 0x13c43de87b51606 0x23c50689c109f2) (w 0x137c01c85330326 0x2bac5458bff17be 0xd5417d8b0d0626 0x40c33f838b08f2)))))) (q (q (q (q (q (w 0x74415f82e51af6 0xd2404d818f15e2 0x293c71f4157891e 0xbfc0c7c1fd040a) (w 0xb940f181570266 0x19fc15f8d7b15e2 0x51c50241578692 0x12ac24881570162)) (q (w 0xe1c63641578136 0xe2c0ab82350472 0x55e35983490cfe 0x103c40284d11c39) (w 0x39c00d84130812 0x13344c3401b81e6 0x8e643e8805046b 0x157c05b898d0ced))) (q (q (w 0x2cfc74b80ff03ba 0x6c11c8aeb16c6 0xc0c0e582031dda 0x1acc0ab8ebd17c6) (w 0x19fc15f848f0922 0x376a00dc09b0692 0xafc2af86770d46 0x2f7c05e86430cfe)) (q (w 0x2a8c5758a8b0f3e 0x35ec17f88470626 0x78c15f8b6505ca 0x19fc0c7867f15e2) (w 0x78c15f82e51af6 0x2a2c114415795e2 0x4cc101804f0626 0x2d4457882e502ae)))) (q (q (q (w 0x3b743cf4157857e 0x2c415f80f3028a 0x516058812f05c2 0x2cfc3cf81dd1545) (w 0xafc17f814516c6 0x2e6a0a2c0b10cfe 0x2bac3ce818f81e6 0x55c0a281fd0162)) (q (w 0xd2404d801b0716 0x2be43ce41458956 0x2d8c3cf83b9076e 0x55c05882bf028a) (w 0xe2c1a4809b0036 0x2409280fe828b 0x51c07f42298162 0x8a40a2800d0473))) (q (q (w 0xe2c24881570162 0x51600d809b0692 0x137e1728aeb1619 0x892321c38b1731) (w 0x1b762e0857907f6 0x157c33b86c11bb5 0xafc05b86430dba 0x3abc18146438cfe)) (q (w 0xac2e582248d83 0x93412b86430d82 0xb841898aeb047a 0xc0c0e584df1d7a) (w 0xe2c4e7867f17c6 0x8643cf42e1857e 0x7742af8b11047a 0xb845b18b3f1d2e))))) (q (q (q (q (w 0xc0c0e5820309be 0x51475e89cf17c6 0xd2433f809b0036 0x290200dc2bf0716) (w 0x2a1c33e8d3506ea 0x7741bd8db11332 0x2b144d782e303a2 0x1f543f0881706da)) (q (w 0x27043da87b91606 0x13c5e189b70a66 0x3a44a580390406 0xafc17681031586) (w 0x3a5c4c789bf1166 0xafc74c409b867e 0x8660ee837a828b 0x80c18182fd1cca))) (q (q (w 0x26c0a280e91296 0x22cc494833f137e 0x2974490409b857e 0x172c2fe8ab90a82) (w 0x270458188170d7a 0x80c02a83550a66 0x51608187990266 0xb861bd8133025d)) (q (w 0x5160ee84ab028a 0x7740a282e10131 0x3c4255894f167e 0x223a04cc0f501d2) (w 0x8643cc414590be 0xc0c57e8203167e 0x51404c89cf17c6 0x19fc77480e901ea)))) (q (q (q (w 0xafc24781630136 0x63c4a540998036 0x12ac24880b10452 0x2a8204dc9291586) (w 0x51619e8b9f06f6 0x80c18d80b31295 0x198c55082fd047a 0x2cfc0ee89a106f6)) (q (w 0x2b0c04d81451812 0x26e15f88b31252 0x283427a84cd1239 0x219c08181570a66) (w 0x2c4114812e8167 0x12ac24880b31b4a 0xdec67240b38136 0xafc1728b65173e))) (q (q (w 0xafc70441458cfe 0x55c5b1823882af 0x124405981450162 0x3972059c09b0cfe) (w 0x2cc00b800d0472 0x2bac49540b38922 0x2dc5a0823c828b 0x3a5c3cc81dd0abe)) (q (w 0x137c0a28b63167e 0x72c5f189cf1d7a 0x26c33f83030406 0x3a7c4d04145857e) (w 0xc0c0e5814502ae 0x26404d867f0166 0x6e24782bf0036 0x1cfc09d803b030d)))))))))) (q (q (q (q (q (w 0x23c4e087bd0e5a 0x2661aa81930a66 0x26404dc4d3107d 0x23d204cc10302c6) (w 0x23dc55180b3869e 0x6c44388f30132 0x286c5974099891e 0x69c41081459382)) (q (w 0x38c447382930a42 0x63e47985cb099a 0x40c01c8367011d 0x63e0c788f0811f) (w 0x134c41f808f0ffe 0x123c1a8823d1bf6 0xe2c00d88f3110e 0xb14163810302c6))) (q (q (w 0x9342e5821c8433 0xbfc10c823984a2 0x26400d88f30cfe 0x7f453e88f48433) (w 0x6c443821905c3 0xd4436a8dda8433 0x19fc17f82c50166 0x86447b82e111e6)) (q (w 0xe2c00d88870132 0x15a414583928133 0x13ec53488e90336 0x181c32a84dd1c8e) (w 0x107c2fe89350c0a 0x126c35e86bb06da 0x1e1c51687d5102e 0x27043de87b51606)))) (q (q (q (w 0x237c23c8533141a 0x23cc47a8dfb11e2 0x58c00d848f06aa 0x38c210cc1030167) (w 0x23cc0c785c7052a 0x77c2e58da0831f 0x23c3ff818f047a 0xb1c16284d3107e)) (q (w 0x221c247821905fe 0x58c00d88f30cfe 0x1b5450b408f8206 0x283427588f5031f) (w 0xb8674588f70433 0x6c479848f011e 0x19f2047c0990206 0x1ee458187e1102e))) (q (q (w 0x23c447385211382 0x23d455c8dfb0dce 0xb8447981030b96 0x23c0f9820511d6) (w 0x40c00d88f3091e 0x2e6c080408f8132 0x6c2558491028e 0xa047c08f0162)) (q (w 0x2cc17e40038dce 0x3b145d14099811e 0x16d4217880f04fe 0x19fc181867305fa) (w 0x116c73688208167 0xeec1e98553165e 0x20fc24d84ad034e 0x134c51687b70f9a))))) (q (q (q (w 0x204440988170b96 0x40623c8521150e 0x40447384d11d49 0x23d41aa8dfb11e2) (w 0x1acc05988eb0132 0x6c4798887091e 0x86204cc08f05fa 0x133447342198472)) (q (w 0x23cc10c85230473 0x864087809a8433 0x23dc58888f711e6 0x6c443848f0132) (w 0x8fc5344099811e 0xd941ad84f31b8a 0x40467c8e1706aa 0x20fc47381a70a42))) (q (w 0x2ae452a83d50dce 0x237c23c85cb0b1a 0x24d447888eb110e 0x23c0f988f51bf6) (w 0x26410288f3091e 0x9b8036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,572010483352567861),(1,9335178538108174434461),(2,9445872513898264363165),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,453140764507263678238008451124),(24,108313439240333),(25,792726454291046533),(27,71335183677961894102401192),(33,1108016365720871127),(41,74357424264358147099312296),(43,1107994922022486151),(53,7674638256169058181253),(66,5132043907440586469611377580548244),(71,30409518519561780921454257981182451764),(74,19647332235236435579551764),(76,30409518541846515017320524873128747060),(77,249114775712190688186667583128651486887958),(84,63639366426696328461942222926344003650),(87,130869245478018421174206483),(89,628948804112464204020376158358),(92,75564874335441879278215315),(97,17614157431096058850378155918396276740),(100,74357719601440899416244374),(112,215421516141055859897210675204),(113,6896281739058667973788143892611076),(128,22746626528082028245782400444908063614846428938260),(145,968373436022988947),(152,117659959230615),(153,1121500773102297223),(154,963869838073323654),(156,8701468188776658409987367395074069),(162,279803768798001342641057480721),(166,631425892784943803456917151897),(171,74356059200793093166407842),(172,262466865186185465618499870747),(176,9224371956933029240979),(178,1819483939358957574),(179,9076667379610442653865),(180,11806335077677747380245),(182,1148524020670759074),(188,7564052382712138514580),(189,626464157218677832465591206028),(199,1148557009912299708),(204,1585329197751713809),(223,959366238378991749),(224,631425893670518123384773517474),(225,152464114477142015958780054190553332850734),(226,7748752081750438496603893685411872),(227,8781695141208258961583),(237,1315106069726666756),(246,1139514621720789020),(247,1026915284316102788),(248,1026919682631049348),(252,1324087980348203014),(253,1842028325774876678),(262,1121523314164293729),(263,1035923583082487942),(264,1035927981531652230),(265,8707894634869595381927),(267,76473819180403598646591638),(276,7822243731756700311687),(278,968374537145360519),(279,32038895677780574146494492),(282,16913473632),(283,314473646016451012195346997273),(284,136901278040116),(285,1720444884026638401),(286,102266259734690),(290,61146779990769587196180854342714753090),(300,131957302001805),(310,1396146124410445839),(312,128452426897000134244352014),(320,131957436235919),(324,86401583352571010039574069620688032354601839206468394493666107519224951291936),(331,869296994543485073),(333,9335174030108285902912),(337,14647012062339038109700),(338,1085473625552068770),(339,77380587593332631719485585),(342,1085460430070096008),(356,837769598330101906),(360,1866130252360779871084523250941964),(361,11363649248705133297709),(382,104465886920854),(386,2892057),(407,32038784983802034472189980),(408,1031430430090764457),(409,869298643609600157),(417,227806659927586938473215590408),(438,210015244501051),(445,869299743725289634),(450,633902378470275642222282490038),(454,240188780329896536974230421536),(460,9408978994412750389408),(463,636377351706831180215142916232),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(480,1459212463857246212),(481,1459221259950268420),(488,1026937276964839556),(492,1468220762757849127),(493,262474119257666047147430658054),(495,8523328114940160647304),(498,8043748802220791185540),(502,1035945575865442438),(514,15053020595190753755202),(516,923326993851793540),(518,2292182188181463838263381710028846),(519,932334193106534532),(521,986377388634980484),(522,115767265224433358701256726),(523,119860593524899),(528,3969686470582679748221268326546125840978395172),(535,1071984270166614182),(538,761196308224721044),(546,8276168942867201469388755357417534),(548,886471457437845056170932953120),(550,126941269766614630185615374),(552,633902075796053850299794063534),(556,1468229559052197894),(561,12986944723789791100945),(563,277330608654923736974124138512),(569,9445746397716004733073),(582,8560158544446727987336),(583,453137135405506064517842763797),(587,1491011),(590,1866192158128120523177374324523020),(595,125359158239381),(600,465562775817001839479646700767038520082452),(603,9408839397120100843670),(605,210469454010749894714980565017),(623,475426707971995715189270085780),(624,11363487112520337170452),(625,12986944727088527310875),(627,9297983256004196859958),(628,77380587593332631719485609),(637,262472305979671133941301526556),(653,119688342092277903713206338),(671,139653010940118),(672,1071984270166769830),(684,14905541226988472623148),(687,15436906723),(691,107598567378292548068548676),(699,1130533264211607716),(711,76472859994752709825937568),(712,16711483476),(716,140204444623077),(718,1148557009912176828),(726,1139547611433148647),(742,9445818464107209556137),(747,103367843486942513972305945),(748,46527868487646028645990786964541063188),(749,15089828501747556081668),(750,2150086464202991532840833551220740),(754,33853944744784538091667500),(755,32946918338680239438708780),(763,1080994217999302828),(764,1135039063399170220),(765,633901471333153050184327233708),(775,13503521126143398363182),(783,1144046262788341966),(784,1080995317645164718),(785,1144046262788145326),(786,1144045712428351662),(790,96718235024267886302036000),(799,5192928284428313670220789434302621),(800,77078356160951919358492834),(807,77380144857966262831538351),(816,1878068121400131634),(830,945894393560867997995703713830),(842,8377615646859404097766704512614444),(843,1819523526945357882),(848,9408969986663605567636),(858,8377402727519507583353374466564115),(871,1153061708313116862),(872,1144045712428294318),(873,13023910283276955811888),(878,9187541524125310066852),(889,141303955062848),(892,9445881522749001547966),(893,12618144956902162473030),(894,1769950938648330244),(895,3449113),(896,19647258394216945212899336),(897,1751958533056086060),(898,1823994134176776196),(899,1842008532686258180),(900,77078356084364336608592032),(901,2793793),(902,1585320400987488321),(903,2810177),(904,3547445),(905,106389641590200916993515552),(907,6235720159176139391109),(908,3350793),(910,1769972931565568044),(911,139652338819167),(912,12987079838376621506589),(915,1445673074249875476),(917,3514649),(918,3547417),(921,3350811),(922,25692699239113973116993556),(923,3547421),(924,3383583),(926,3514655),(927,3547423),(930,2150158270771006118239628545024006),(932,3350823),(933,14352044320389790793794),(934,14499618272979467206722),(935,19647332181193240051105812),(936,846849518089057877544720277510),(937,1819512527466643500),(938,1842030525603495980),(939,14942340130748496445506),(942,2271773491464582780496249394085892),(943,11252991316006586122306),(945,38386973855493775927328800),(946,1866112920293351043608965686657036),(948,51177427936563469212387987540404125700),(949,9408884439712303276198),(951,3137847),(954,3547447),(956,11363649248705133256724),(957,8560104494653659848837),(963,3547457),(964,3252549),(965,30225949706249592599789572),(966,3252551),(968,3318087),(969,92368775725188),(971,954843394345042004),(972,864771401797632064),(973,8560320698775009263749),(974,138548264091780),(975,1143994578694602878),(976,1080944183911415920),(977,963850593599782998),(978,9408979023553701462238),(980,2941269),(981,115465033918161135642271766),(983,3514709),(985,10330415389651463372805),(987,3449175),(989,1873533183275270176),(991,9187564043771102806040),(992,1720513054888542302),(993,819735405523927094),(996,1107989974220185750),(998,3514721),(999,1035908187637710950),(1002,3416421),(1003,3481957),(1004,1607835650211070020),(1005,3383655),(1007,3449191),(1008,3481959),(1010,15238406774100727439415),(1012,14094708658021262041135),(1013,4685909893919564873760),(1014,172882053839387668386208036979474164097087),(1015,684627416702812184),(1019,3481969),(1020,1008886589873487968),(1021,1661881595122647120),(1022,1860053722890649650),(1023,810728206269186100),(1024,657604719426961424),(1025,1139516821281816738),(1026,38386973832974677137661972),(1027,136354073264332),(1028,1116993323170717828),(1029,1396163717603188786),(1030,18135842874288826065534996),(1031,8560329705973257527465),(1039,1544768760739938326),(1043,108211478896886720403791879),(1052,1148557009173881015),(1058,548888),(1066,130881604994736979389620253),(1076,9408979020804116619421),(1077,8296352310013454361379438493581316),(1088,63477573991950504935607605853692813334),(1090,1080994217999302833),(1092,9445872508950931800237),(1094,5192923331761019234943369325477916),(1096,1139543210634780829),(1097,9445872513899875238061),(1098,77380587633869427754893516),(1099,13245334269153927553118),(1101,314470019275912684102266372134),(1103,186922681524277),(1106,1148557008569901229),(1107,42540468498600943404209442386947096728),(1110,1148557009375518910),(1112,140204444549313),(1114,9187550532977523703905),(1116,9408924972110828724393),(1121,9445818463007429746864),(1122,1040456870329131143),(1128,9335178533710127866013),(1136,1031423831812767891),(1143,881516070503235683983752314957),(1149,886458763716739078921877053478),(1150,9408663734191759048854),(1157,79791723824976111685672964),(1163,2776734090329870434007404715096809981537869970),(1170,945862663279975253389777682526),(1176,14942340133497879494722),(1178,8855473082259450224692),(1180,1396163717603188789),(1181,38387453493361538668937248),(1182,1860056471401291838),(1183,77380144848956864486310063),(1184,14093884496544365289527),(1185,1139511323186667673),(1187,824258248953725061),(1189,136349240836228),(1192,11806353092076257116189),(1193,9408924972107942928520),(1199,77378373722800370482389145),(1208,7748766888976957276835357435682910),(1216,2150175606465360032561454028734468),(1222,76473819180408546650243222),(1227,74357498236005667501957255),(1232,9076667379610442629270),(1234,846776247694762153),(1236,1720444882952626235),(1238,9408695262138332397718),(1245,12618036870511105556559),(1246,626473226892776360596723966005),(1247,846776247090651269),(1248,1540282755446382614),(1249,77380587377132908953485472),(1250,1720444882952806462),(1251,8523332619641111781512),(1252,279807698323500494243930701892),(1253,1265563178176659478),(1254,28412966809682178847457288),(1255,1121500773102297238),(1256,1540284404713701401),(1257,11363577188362718978073),(1258,11363577188362450542617),(1259,3383639),(1260,3383607),(1261,2547993),(1262,1265545583842967574),(1263,18740379584583234373206036),(1264,25691961310803128658108438),(1265,10330568524683647590420),(1266,26297272838392927807021076),(1267,1265563178176757782),(1268,13023973324872827199510),(1269,12655038443398636167190),(1270,1540282755446104086),(1271,1396163717401862197),(1272,1153061709319864540),(1273,3383679),(1274,572004987136622647),(1275,1157564209166024768),(1276,1139547611097506012),(1277,13208364209916567396422),(1278,12080283700),(1279,12885590080),(1280,1253460),(1281,688152),(1283,1253472),(1284,786456),(1285,1148557007965921468),(1286,3468402264857574031380),(1287,29319919505397767626555414),(1288,141304358969408),(1289,141303955308608),(1290,1724930340168548374),(1292,1148557007965921461),(1294,38387896273767753061204000),(1295,314473646385412920766806753312),(1296,1585320401323089945),(1297,15348127970173423058976),(1298,1445708813008764960),(1299,17248010304),(1300,12654934865557425012774),(1301,761196308224704535),(1302,3416405),(1304,128103306002456),(1305,29319661241973536102719517),(1306,29319919527919614859722784),(1307,1589840494832894014),(1308,2892097),(1309,1391648023146627120),(1310,572024229395562561),(1311,1153061709319864508),(1313,14093884496543291547703),(1314,9224480046622218576019),(1315,1148557008301686972),(1316,38386973832963681350451225),(1317,38387453479834795660148768),(1318,215421214167891416914290016281),(1320,135802303979668),(1321,869296994543542434),(1322,12080848948),(1323,9445818439364976648352),(1324,7748766872050630639580804823834647),(1325,11363577185613537116185),(1327,136905774579798),(1328,9445872508951536042172),(1329,1153060608666992819),(1330,1396151622304055321),(1331,1031427680909017257),(1332,262470492037476332793191841836),(1333,9408979020804116955332),(1334,9076883578782177681577),(1335,103366240927891),(1336,117110606307475),(1337,9445818439365111021737),(1338,9445872513898734166197),(1339,1148522370866495638),(1340,1441221706257014832),(1341,855784545856987271),(1342,1139514621251829917),(1343,1107989974219931795),(1344,59848580340445931772117127),(1345,9445872513898734067869),(1346,77380587498732848208527522),(1347,14093884491596093440062),(1348,103366375415956),(1349,105015844151461),(1350,3416373),(1351,9445872508949925167261),(1352,1445708812874547232),(1353,2793781),(1354,14362550358),(1355,1253462),(1356,12581165904211053658180),(1357,257522057164249056065618214932),(1358,8781695141206178586793),(1359,1139511323186667668),(1360,855784546259771542),(1361,1148522920622260386),(1362,3137857),(1363,140204713124072),(1364,8892375584755768656008),(1365,127554691555464),(1366,1720444883154198590),(1367,38386863152510234679238678),(1368,140198672515126),(1369,1531270607113969684),(1370,127005405552775),(1371,9445872513899069612189),(1372,140754200363191),(1373,42374010718411283269738077724578283656),(1374,42374010718423070628583765729854226568),(1375,115465033918152339079282710),(1376,9445818464102981640328),(1378,1085473624411127944),(1379,9445872482559699689625),(1380,38386973832974677473402909),(1381,69824827531319),(1382,1148554810687889577),(1383,1531305793096949842),(1384,38385793119740276106379296),(1385,4807478276998608022239750069190676),(1386,9224412492627606724791),(1387,1044961022799683748),(1388,1387154318989631508),(1389,76775645023141753464930473),(1390,9445881522749001547998),(1391,1139543212245418148),(1392,31240779577655527425639675988981227375052806209540),(1393,1783483730447679532),(1394,76171182117838041390874820),(1395,76171182140357687318487176),(1396,1585320401457348673),(1397,1139514621721690274),(1398,11437553318590417379366),(1399,262473514794756239832709087236),(1400,100617461989524),(1401,12618144956902162448454),(1402,1589821251701588036),(1403,11806488200064608370720),(1405,63476925073653995207123740383540322310),(1406,851279847053607069),(1407,38387896215219308503482400),(1408,38387453493357689371549721),(1409,3514711),(1410,2810167),(1411,103366241001619),(1412,9408924951217087725728),(1413,9335160511064878760114),(1415,1720513054888411198),(1416,9408663730893022838934),(1417,1139511323186667653),(1418,12544222866021097578525),(1419,140754200363239),(1420,9408961004756541432034),(1421,1783483730917580844),(1422,1927574729066332182),(1423,1535780805556273184),(1424,19647332235247982129446932),(1425,1544788004811014176),(1426,1400671166997774358),(1427,1148555905367113890),(1428,28412966863738020437475350),(1429,106390158035979087915786269),(1431,12987016787982039646225),(1432,810733700538114069),(1433,1720444884831887425),(1434,1787965337157812228),(1435,11364045576467592421401),(1436,8560329674634894049415),(1437,1153027620096827559),(1438,19647258394216945212899348),(1439,103366375415972),(1441,9445818464106941358256),(1442,1040433780048076967),(1444,18740379517029239962648584),(1445,14610298737421724516418),(1446,2810165),(1447,7748766872050519959116362566647870),(1448,100616253898804),(1449,484583194484865646760964419487036030271524),(1450,3023201),(1451,279807093712985204192258031633),(1452,1157562008733728868),(1453,141303955308656),(1454,864796144030826669),(1455,1261038134381191188),(1456,8855139778500810186773),(1457,103366375415941),(1458,99517749108884),(1459,11363577184513824161817),(1460,4685855830930679398425),(1461,1139547611433148648),(1462,1139547611433074881),(1463,15237582613718174720022),(1464,4685909890619016650777),(1465,9335097462319832473764),(1466,6715317487940734992405),(1467,7822122132367738052740),(1468,864776896871931929),(1469,1720444882952634419),(1470,13208440776058035019846),(1471,2793753),(1472,1751936540138848260),(1473,26297162157928486757777430),(1474,6937193211099269804917620864696407),(1475,1396185707164516377),(1476,1878051627853299732),(1477,102767992528900091460362322),(1478,27808430166941764950343700),(1479,1026924081684324520),(1480,77380661434325182239228052),(1481,14093884496544566927454),(1482,3137895),(1483,314473646274691918429740843030),(1484,139650863194285),(1485,117657945956485),(1486,1117010917370028164),(1487,869298644079460514),(1488,9076870067985174544455),(1490,314470321470415540720478142508),(1491,56494218272293881969218881507607855110),(1492,116010624778388),(1493,13171484235866900856880),(1494,6752269527285920596103),(1495,77380144655275140729553056),(1496,13208422760010325221446),(1497,10551960984264655446030),(1498,139654889914463),(1499,846776246755106969),(1500,9445602264932722991264),(1501,138001327235220),(1502,9445881510650816422063),(1503,9335137974922383736992),(1504,1724930340168572950),(1505,1148524020133937318),(1506,103366240837765),(1507,9445872513900143747260),(1508,8855473099851636269140),(1509,9335178524911887360157),(1510,77380587377131808972079252),(1511,8560320698771720708229),(1512,124807187701924),(1513,124806717800596),(1514,9445818464106740195504),(1515,1153027618216861757),(1516,77380661434328480908484770),(1517,1031445275242807444),(1518,1144019871287713966),(1519,1108016912255041711),(1520,9445881522744773197999),(1521,1107986125795221654),(1522,2576145825245948775514051426254880),(1523,990861194435231796),(1524,13208364209916567396390),(1525,1040435979809628310),(1526,76775866208404963610247316),(1527,117659959222405),(1528,1148557008100139191),(1529,633902378470167539337880051891),(1530,9408965512753543889007),(1531,1107986125593821247),(1532,633901771793472790146952986774),(1534,4686022481711024578582),(1536,633901773084789917900367741088),(1537,9408924972108614082722),(1538,5192928284427612482259211919835284),(1539,140204444549345),(1540,103366241173637),(1541,16644120592),(1542,633902378211998707192077582498),(1543,1396163717603188774),(1544,633901773896662832675353378978),(1545,1747442840008957956),(1546,262468981064678267941168398340),(1547,27808430103891370167156756),(1548,1080994217999442085),(1549,77380587620358628872519861),(1550,15384967400829514850324),(1551,9445881522749001416894),(1552,77380587534779238151790760),(1553,869298093987987519),(1554,123314603042287727034376258),(1555,111225344864159682825683021),(1556,1585320401255964704),(1557,1396163717401862163),(1558,1396149973036507155),(1559,1531277205727518788),(1560,1720444884026662967),(1561,12987079838376621940768),(1562,9408979020803647135934),(1563,1261054627055607827),(1564,1080994217999442092),(1565,314466089898014508338383159316),(1566,9408956492909435797708),(1567,77380661434360918649176254),(1568,27808430076882417256439828),(1569,1153060607593251003),(1570,9445872513899875115196),(1571,77380661434360918649061564),(1572,77380661434360918514974908),(1573,175926222905361),(1574,1153060607526084765),(1575,8560329682331811217544),(1576,9408979023552426025150),(1577,12987016787981436035104),(1578,1396185707164639257),(1579,1603340298196131876),(1580,140754200477937),(1581,1148557009039663292),(1582,1139542110049312935),(1583,1135025315879510148),(1584,106115557138460),(1585,1139516820879220884),(1586,214020291254243630300654520572190951057104303491694596),(1587,9334921796642577686697),(1588,210015244607582),(1589,519972560299795235629690440237428496515116),(1591,9445881521098123124919),(1592,29319919527919614859681814),(1593,1540282755446358023),(1594,8892375587506359509128),(1595,7221171720673890716718013046562884),(1596,115465402853049207104331808),(1597,66498779337639292866560134),(1598,77380587620352029118341288),(1599,1720480069539807326),(1600,572017632325673008),(1601,1720444884026376251),(1602,9408979020801700700329),(1603,1148557009375428796),(1604,19647332235249081641074710),(1605,74357830281905344559374511),(1606,1148557009375109293),(1607,981902380337037398),(1608,9445602263833748308143),(1609,9408947493957323702462),(1610,3468280650073100206105),(1611,1139540462862303419),(1612,15827729787694776238094),(1613,1720506457818873950),(1614,136355616866513),(1615,9445872508951535780027),(1616,1585320401323024416),(1617,8412562074958963245224),(1618,77379406785511092500332701),(1619,7859128224801036189853),(1621,981897982156251301),(1622,2941239),(1623,122408425186410819356295234),(1624,1265545583842869270),(1625,38386973864499874327928857),(1626,9335174030109158318237),(1627,1148557009912430780),(1628,29319587351400703724855321),(1629,12617949347),(1630,8154415732221512163463),(1631,29319919473846178935898120),(1632,869294244891959444),(1633,7859209291242790887558),(1634,29319919527918515347783700),(1635,15384998935374231478297),(1636,1080995317645164735),(1637,15100969012),(1638,13208945174268498190374),(1639,5192923331759285186911614091829302),(1640,9445881522748665798861),(1641,631425893781140035533712720034),(1642,77078356160951919358419106),(1643,38386973832971928358617110),(1644,1144046262788169902),(1645,1396151622304153625),(1646,77380587633858430155210914),(1647,3456759802610970293228846808983953707041439748),(1648,1585320400517718048),(1649,1044931881915785255),(1651,12544240884268098854917),(1652,981902380739747991),(1653,104465886920727),(1654,846776247694631065),(1655,1035950524204638342),(1656,77380661434355418943291554),(1657,9445872513900143747292),(1658,1927610466885681214),(1659,5192923329041194566386265514852509),(1660,29319919527919614859411478),(1661,1540298698834763798),(1662,13135149190774271000644),(1663,9408979019154983493822),(1664,29319919505400513654079508),(1665,28412966877236173258014740),(1666,111225344855152483302244369),(1667,136905774923902),(1668,14093884491596093464641),(1669,1585320401457250329),(1670,37178048044889095121666070),(1671,1031432078955454612),(1672,4605276765716465124106420426129301742576713772),(1673,3468402264857574301716),(1674,140754200436967),(1675,136349240860804),(1676,12618527801903621529622),(1677,123314344747336099095494722),(1678,1153060607123431581),(1679,1148557007496159389),(1680,1121527164602982497),(1681,14093884491595489370191),(1682,77380661434330680401559725),(1683,272378244514564324466885181462),(1684,1148557009912316094),(1685,11363649242107861958661),(1686,1148538863406612544),(1687,1107989974488637606),(1688,708130115659372115452030590998),(1689,267426484283635822124312592404),(1690,13134590746619634556964),(1691,29319919527921814218211350),(1692,12617964804669589348377),(1693,3579051193653321211926),(1694,1950094376806252576),(1695,10330415389651731947542),(1696,10330613566177009647636),(1697,1878139039900123186),(1698,1441187618577842208),(1699,26297272838392927807053849),(1700,12544222866020157857817),(1701,103670074941846170930438166),(1702,1153058409979240617),(1703,1121523316177100897),(1704,1148557009375502556),(1705,1040432131183288470),(1706,9335178538107838931125),(1707,3579082729299630071830),(1708,3579082729299630284829),(1709,1031427680908943508),(1710,9445881521099398504670),(1711,1071984270166999255),(1712,11363577191111095369757),(1713,9445872513898734166173),(1714,9335178530960543547549),(1715,1139547611433148585),(1716,62871263855893024783581320),(1717,9335178538108174377117),(1718,38386973864503722820165657),(1719,36875853429412795251048468),(1720,11843246591219194896409),(1721,1585320401457348633),(1722,1950128461331210265),(1723,1080994217999245484),(1724,1441205211435089968),(1725,1031424932129874068),(1726,2547999),(1727,15237433991081509568534),(1728,72846340682231216505757832),(1729,9335137996365948010660),(1730,140754200477927),(1731,633902378359608698477062373582),(1732,77380144857964063808102545),(1733,12987016787982039588881),(1734,15385134050509878386741),(1735,11806208975238779346969),(1736,1441221704109490201),(1737,1441187618913443865),(1738,1950106471769759794),(1739,8560329707622390735017),(1740,9335178524913699397813),(1741,1071984270166909094),(1742,11437553318590417379350),(1743,93696436884977388666396697),(1745,84628017489329076144701465),(1747,981901280825409620),(1748,1144046262788145329),(1749,1031427681311695017),(1750,103367843513969610435764303),(1751,9224480048822248685746),(1752,1040435979809603750),(1753,3579091735399373381661),(1754,9408911461862038323398),(1755,2576128490155799620174094440783916),(1756,886453928013460644046087569414),(1757,1040457421293019305),(1758,76473265944715673285705885),(1759,9445818463007429492817),(1760,981897982155882520),(1761,15237433991081979469849),(1762,75262642858011976906588310),(1763,9187509969790390550692),(1764,1261037034668236822),(1765,115465033918153988346724374),(1766,945889557857517472536567668758),(1767,1400671166997897238),(1768,3468379745758382317621),(1769,8153884266779054882836),(1770,8560158537849188262024),(1771,9445872508950931742893),(1772,140754200477865),(1773,140754199961769),(1774,12617996332616565071891),(1775,8560113501852780404871),(1776,990909030104359060),(1777,66498779337645340180627590),(1778,1720444884026613847),(1779,1540281106178916377),(1780,30830486412040401280090116),(1781,1022438075987951764),(1782,1261043631469543432),(1783,1261055728781828104),(1784,1585320401457225760),(1785,9150292209824074612868),(1786,8560113505701406646407),(1787,76775202125622708045914244),(1788,1157562007659872340),(1789,1139547611097129129),(1790,1724914395572043808),(1791,8276094660117651752209828521984032),(1792,30830043577577798159613956),(1793,12876304794493026664514),(1794,2150165702038314504837535380291612),(1795,42041622560114869826175201392704331926),(1797,38387564200851427920691238),(1798,2435051291319650533380),(1800,1153058409374793782),(1801,32038674285319895036256262),(1802,314466089824205014045408100372),(1803,29319808824936074953621524),(1804,136905774579814),(1805,28412966877248818111520788),(1806,1008926177124515936),(1807,633901773896662857965731487906),(1808,262470492037476332790507159556),(1809,9335047910074916995096),(1810,56826191981916165036359704),(1811,77380144655278989489930264),(1812,77380587593332633129058480),(1813,633901773380077451713015414940),(1814,6235684124330732601368),(1815,69821960097858387293913112),(1816,1044931881915957381),(1817,1153060608667254963),(1818,4685855830930679373849),(1819,1071983716921057446),(1820,3468379745756368805908),(1821,3468379745758583398420),(1822,119687567288493311217205314),(1824,122105418783589787358388268),(1825,11437373172956055117849),(1826,77380587593330983257538729),(1827,1071983720276615337),(1828,1950106471568433205),(1829,2341907632783427499386886914834721232876561226103936663558),(1830,1950072384023330824),(1832,56829324605287432133439569433671221335),(1833,77380661164111952570761376),(1834,1135006072345108501),(1835,1107989974220185766),(1836,103366241058963),(1837,3468379745758583627801),(1838,12148039828),(1839,15089914069593136472110),(1840,11806353092076257017881),(1841,1540282755446382617),(1842,135802303979684),(1843,138553498263639),(1844,9408978994411810865312),(1845,6715425574331791884309),(1847,1040457421158686884),(1848,14905446628856040955950),(1849,8264952076524132671509),(1850,77078356138432821441503394),(1851,13134550211474074664996),(1852,8560077473055761301639),(1853,8855247886883912065045),(1854,810733705034899477),(1855,1040435979809603753),(1856,1148557009375428781),(1857,1040457421158785193),(1858,9076761955202617335960),(1860,9372026980360896454806),(1862,5192928284428645743140413847822498),(1863,1085469776657326242),(1864,262472306053471625982354407452),(1865,1261055727976554521),(1866,1148539962044973110),(1867,1031427681043259561),(1869,633902378359595182179548192902),(1870,633902378470275643323539177662),(1871,846777347407716521),(1872,12987016787982039916561),(1873,77078356138422375007199368),(1875,77380587633858429484122274),(1876,6678405983748827086872),(1877,8560226107788530884743),(1878,9445818464106471358633),(1880,1932095923027591238),(1881,77380587377136757714043042),(1883,77380661380311127124451497),(1884,945855709890058257017306857524),(1885,628950011267387356729242230805),(1886,1040432131384615062),(1887,1040440377856041110),(1888,7084364957205177745436),(1889,945894395036670579235120537694),(1890,8892371075658583130262),(1891,8449478080004202184840),(1892,58035376132518366397120576),(1893,15089819494548301324294),(1894,126034354081518715711144013),(1895,68915413289080658307686532),(1896,111225861386506744799559727),(1897,824251651481321574),(1898,5152341178370962201361576002699430),(1899,1116978479696093205),(1900,8264843990133075779605),(1901,609136625549358419929361334407),(1903,1044949476047913029),(1904,9187302806406554435636),(1905,136354475008087),(1906,9371648634557662142485),(1907,824257699197222964),(1910,9372053975570247237780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721076,get4 s2721076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffc2ac801d0e09 0xc046e282c7047e 0x424089810106aa 0x134c266883f11ce) (w 0x23d46fd88f10136 0x19fc44388df091e 0x23ac101808f11e6 0x3b8400d8099040a)) (q (w 0x8e2047c01b11e6 0x23cc4318ee1100a 0x3b9c247801b011e 0x2c417e401b8036) (w 0x87411082751a2e 0x7946bd85c30ef6 0xd3445b408f83fa 0x2660f28e97122e))) (q (q (w 0x376a04dc5b5162d 0xfb4200410196b2 0xac42fc840708de 0x8941098aeb049a) (w 0x1bc01a81fd040a 0x8a407f800d0ef6 0x2d6c0a380990c4e 0x79474b8ab90162)) (q (w 0x26608085c11af6 0x2bac55c8215167d 0x4060e5899116b2 0xd4c12682570db9) (w 0x3a5c1898aeb15fa 0xc0c0e5810103ca 0xafc04c89cf17c6 0x23c57540998cfe)))) (q (q (q (w 0x22cc4da898f1d2e 0x1adc6a788ea811f 0x7845b941019726 0x85603982ac8427) (w 0xa0c1468c0b0445 0x8a630985968433 0x11e424d8b7f13c5 0xc6e154883085c3)) (q (w 0x31c21a4ca291a71 0x7fc11143518a46 0xd421adc29506a7 0x6745c6448f823a) (w 0x15a642c887b1dae 0x28b43ea88ef0889 0x36c3e386550e0e 0x148405487630d76))) (q (q (w 0xd844028b2b0fd6 0x16360d084f508f2 0x17e62908d4b1381 0x13ac27a8a8310f5) (w 0x190e76687c68c27 0xc741a68ed70129 0x13ac2b446c190b2 0x26dc34c8a4711a2)) (q (w 0x21640c986c113ea 0xd7c08e8479099e 0xa2c22581588dbb 0xe4c0c381830d7a) (w 0x2c0c3c3873f102e 0x63429989c10f7a 0x29a427d832902b3 0x1374302860711de))))) (q (q (q (q (w 0x2ccc1b686bd0caa 0x2c0c51687d5102e 0x26dc29989c10f6a 0x26d423c84eb148e) (w 0x7445a9444b930a 0xbac599836d0d7a 0x2c0c06087d5102e 0x14cc4e08a0d0f6a)) (q (w 0x14d411983848e37 0x13fc28388070bee 0x1b645238a3f1836 0x125c225871b136e) (w 0x4741c589b50ac2 0x26bc4c2890f06be 0x21640ce80948897 0xd34503887b1dae))) (q (q (w 0x261436e844b063a 0x243c1af811d136a 0x9bc144860e8897 0x321c4db8c3106da) (w 0xd340cd835f0c4e 0xa263ab87f110f6 0xd3407881ab0109 0x30b4187815c89ff)) (q (w 0x20c427f88591b26 0x1ccc14489af08ca 0x60c38684411a36 0x1f1440b887b030e) (w 0x1e1c3ba873f0faa 0x13ac27a84f309da 0x1ef43da89d71606 0x148c0cd89c119f2)))) (q (q (q (w 0x11e408e835f0896 0xa264da890f092e 0xdcc2998bc10d75 0x366450c868f136e) (w 0x26142c78557023a 0x2c3a225c9291166 0x33e45818613102e 0x14841aa81891382)) (q (w 0x1bb44db83a314ae 0xd0423c8c850556 0x3c40d6808489ff 0x7ec68d40858682) (w 0x181430382f903f7 0x141e35e8b7b150e 0x141c0c3804505f1 0x21641b9819516f6))) (q (q (w 0x1dd439f8817010a 0x14844e087bd1606 0x13d450c887b136e 0x11627f89af09d6) (w 0x19402880a31061 0x4d422d846514a6 0xb9421a854b0582 0x275c06081890f8a)) (q (w 0x12ac4e08a0d19f2 0x26da028c8b308f2 0x14428b8521029a 0x13fc4d783410922) (w 0x4d60ca8cf8810b 0x148c0a6c85908f2 0x112c4948045010a 0xa2408e8045936a)))))) (q (q (q (q (q (w 0x21600d890f092e 0x28b43958b030961 0x3b1a144c76d0ee6 0x3a44df88b31a2e) (w 0x112e0f2833f05d6 0x24a41b0828905e5 0x19bc4db88591b32 0x291c06080f10566)) (q (w 0x14241a682eb05c6 0x14d62ff8bb089ff 0x183e2f485bd0ae5 0xb8a36ec543140d) (w 0x1c6e36082f30566 0x21ec0ce828906be 0x8f2398ced710b2 0x3fc2f9803304f2))) (q (q (w 0xe8c33782c30d56 0x1bbc52982eb05c6 0x1cc449483410662 0x125c24884ff0dba) (w 0x263c0f288b3121e 0xd345db4033936a 0x13fe2f9823c8663 0xcc443d84f51aad)) (q (w 0x15a2198c1e508f2 0x91236ec87b09ea 0x15143fb835517ea 0x1ca438d84430a2e) (w 0xa244f28e1b09e6 0x30470b8b8d1a82 0x21a41758e65135e 0x26dc34c86dd069a)))) (q (q (q (w 0x263c23c81a70bf2 0x21ea36ec859136a 0x148c0a684f50896 0x261419886dd1252) (w 0x79448784970066 0x8f2019c9b5131e 0x474019414d96e6 0xce00d890f010a)) (q (w 0x163a042c5b71671 0x2f440a64331836a 0x8941398aeb1b56 0x1d42e1814d8442) (w 0xd8404a444b83ca 0x345c73c458f833a 0xb0c01a83b3047a 0x2f44171857516e6))) (q (q (w 0x7944598dab05d6 0x6bc1d040358b86 0x1c6e00d89108dbb 0x1cc62da861d1631) (w 0x1c1a3bdc2930445 0x1fc64dd8405104e 0x2bf411e82c119d9 0x209e26980328fff)) (q (w 0x211e2ce85f7196d 0x35623ecc7d90ad5 0x2aac0a6485f89ea 0x7cc110414d83ca) (w 0x4fc4858d3890d3 0x4543958b03027a 0x1f661de87d89157 0xb82477ce4d0f79))))) (q (q (q (q (w 0x2eea485c0d1033a 0x1c1a48bcd6b069a 0xf5c20289d90d6a 0x2e3426c852f0e46) (w 0x67470d89e313ca 0x18ca26cc11508f2 0x133401946b58482 0x273e1b089f4929f)) (q (w 0x216a042c0670109 0x9dc10e49f5904e 0xbac45a8aeb18ba 0x47c67c4a0597a6) (w 0x13d406581a10b1a 0x38ba2c6c52108f2 0x22d411e8b4504ee 0xb9433982c10586))) (q (q (w 0x7742c68837069a 0x20ec2e580c1140a 0x22d604d86e91086 0x336420383d1138d) (w 0xf9c2a082771b52 0x271e0338207156a 0x271c3f78ea914dd 0x285e41b834d137e)) (q (w 0x1ba442188b5100a 0x124433d809b1ace 0x22d6359884f0b96 0x15ac34884930151) (w 0x2a1c40887d50cc2 0x359c0e882b310ae 0xd3452882eb05ca 0x11e4060858d106e)))) (q (q (q (w 0x16361b0855b0a42 0x286e1f084691d55 0x29441e88dc11d52 0x1b946b38cb5189a) (w 0x20dc1a689bf0b96 0xefc08c87f0945f 0x126424d89c109da 0x28b476687b70fbe)) (q (w 0x215c54388111026 0xd842c68805145e 0x148442784790922 0x30ea45ac8b510a2) (w 0x295c27583550312 0x306c35680c11c4e 0x1ba4346866314a2 0x148445a88430682))) (q (q (w 0x2a9c42e48b58b96 0x21344fa88b51483 0x209c00d84971082 0x22d64a780330b96) (w 0xbac16081dd0479 0x293e57e89f585ca 0x1c1c45587731859 0x1e74033835294bb)) (q (w 0x26fc52782c30522 0x3974630887d05ca 0x266a1a9c0c101a2 0x26c2fd81f3199a) (w 0x172c37882ab158a 0x7441104a6f9322 0xf540f984211587 0x156c2ff8d270cfa))))))) (q (q (q (q (q (q (w 0x141c4cd837106d6 0x123453789b1138e 0x2c1c3ce803900ce 0x13b4630887d137e) (w 0x24ac1a98a0d09ea 0x1f543f088171322 0x1ed43dc8b030eea 0x261c29089c10f7a)) (q (w 0x1acc4888115139e 0x172c00d84970922 0xd4e45a894f0066 0x21ac1eb81f71451) (w 0x31c23c8d1b0186 0x21ae27684f301aa 0x147c22e83d5141d 0x28a443583509453))) (q (q (w 0x69c08a84790ab6 0x1ef41418d3c94df 0xb9469c8223063a 0x1dac33983d307ea) (w 0x29bc4cd82010e62 0x19e45668a4f1362 0x39744c889b910fa 0x125c23c80c101a2)) (q (w 0x261c0d3871b0b96 0x6c019894f06a6 0x3a43ce4731916a 0x148c70d4a6f81ea) (w 0x261c0d3873115f3 0x1c6e45a871b129e 0x11e4255871f0269 0x2c362918a0c8e63)))) (q (q (q (w 0x1c6c49588b11371 0xd4e01985cb06a6 0x25f43b68ecd0809 0xe44e382f31d96) (w 0x14bc29582b31ace 0x2abc1728a510ff2 0xd841a689bf160e 0x240c4bd8ed9022a)) (q (w 0x172c24b84790922 0x19f238dc0c10d66 0x2434382890702ca 0x9746b38039138e) (w 0x2c1c5278a510f86 0x12445ba834d137e 0x397435985cb092e 0x4542fc41658182))) (q (q (w 0x205c3f18165161f 0x35438d85210272 0x271c3fc471b818e 0x2c661a689bf160e) (w 0xf6c020804b1691 0x21c40ce8d4709f2 0x25f433d8d671632 0x2cb608a85cb0922)) (q (w 0x2ce61de84231a65 0x13ec48583bf09b1 0x11e4596855b1672 0x13664bd83610d66) (w 0x1ae44e3858512f9 0x7cc32c87f9055a 0xd344df8b0700e6 0x20b417b82f31a72))))) (q (q (q (q (w 0x1dd44eb89f310e2 0x1ec43d3819d0346 0x14ac26c8499171a 0x4541b08aaf0a5e) (w 0x125c23c84911206 0x271a156c6b30b96 0x13662e5867b1ace 0x10043a483d31b71)) (q (w 0x11241dd845b1a36 0x1f843e2849b0aa6 0x1ed43dc89d7145a 0x17942ac8d10965b) (w 0x2a6c69987a703ae 0x2b843ab83bf0936 0x14842798b2d1b5a 0x156c0d384791c2e))) (q (q (w 0x19c26c8907198a 0x26fc58387c30072 0x24144028865069a 0x172c24b84790922) (w 0x386c0d385210d66 0x1c6c1568521034e 0x33e42f08e3c83af 0x28a441a8d1b16ae)) (q (w 0x3b2c59a899d0526 0x19c26c822316b6 0x1e7c0ff868d0072 0x26fc5838a4f14a2) (w 0x31c06a887f069a 0x11e424880c101a2 0x172c55388bb1326 0x4540d38af9034e)))) (q (q (q (w 0x125c0eb89131312 0x2b4a0ebc5cb154e 0x1aac6aa81d10182 0x198c7328a510ab6) (w 0x26c346834112fa 0xab64bd89f7123a 0x3b346f283d50809 0x3b2c49085ff16fa)) (q (w 0x3b243da803909b2 0x1ba449389c1123e 0x78c3468d67022a 0x1f8c1758a5102ca) (w 0x35409c81ed102e 0x124406080d1018e 0x172c553849708f2 0xd5470a41658a42))) (q (q (w 0x295c27583a30312 0x198c60d86ad0556 0x23e41a086e90d1a 0x1c6e331868c8bcb) (w 0x1e62569c6e91aaa 0x24844df8b07138e 0x7b4569829b10ce 0x2a9c24884eb09ea)) (q (w 0x1ad42104ae18b96 0x7d41ea85df14d2 0x19f45be89250d26 0x249c2ad85ff1726) (w 0x2b4c0f6829b123e 0x13d427984ed15c2 0x1fdc40b8a0d09d6 0x1ee458187d50fc2)))))) (q (q (q (q (q (w 0x179408a89c10f6a 0x172c24b852102ca 0x2b4c275873082cb 0x594489892d022a) (w 0xd4c55381d7055a 0x6c23c894f116a 0x59601985cb104e 0x2f4c0ebc3fb073d)) (q (w 0x172c34681e51a1e 0x15740eb8d96855b 0x7d42c441d78b96 0x19a415643538c06) (w 0xe7a156c1e505ce 0xbdc03383551926 0x3d42fe85850f3a 0x151443e824501d2))) (q (q (w 0x1a3428b856109ea 0x20ca122c5cb0cf2 0x1194200854580e6 0x305c2aa83bb08b6) (w 0x75c629899b048a 0x19e42cc868d1362 0xf4c4ec87f70fa2 0x1cb44dc851f0a32)) (q (w 0x386c4f287230e52 0x244408a8d410bf2 0x125c42d8987034e 0xab406084cd0b96) (w 0x2c1c033879c83af 0x318443e8ec7137e 0x91627a88b71256 0x33e476381a50a89)))) (q (q (q (w 0x11e429088b71256 0x69441a4545822a 0x3b1c02d80730686 0x24aa1a1c8bb125a) (w 0x4542a283431162 0x216c4c382451222 0x133415680c103ae 0x172c413801b08f2)) (q (w 0x21320ebc1650066 0x3047548843100a 0x1fbc71288e10682 0x2472122c1e510ba) (w 0xc741a088710b1e 0x238417180c101d2 0x26243fc81150586 0xeca156c1e51206))) (q (q (w 0xd0e72e8d0f11c2 0x15163e180e910c9 0x17e43cf80e910fd 0x1e2a2a2c545022a) (w 0x5bc24f807b00ee 0x1f1c0898737145a 0x14845958cf90fa2 0x125c23c89131046)) (q (w 0xc746ac84f5034e 0x3fc05382c305c6 0x12442a2816309ea 0x1e6203bc0c108f2) (w 0x2b4c0f68867160e 0x396203dc4eb09ea 0x23e43e1816f8682 0x207458388008b1f))))) (q (q (q (q (w 0x7b60cf81a503da 0x1484496816f0f3d 0x163c08a81ed19f2 0xab41a1807700f6) (w 0x1bc03984cd048a 0x75c0a68aa700ce 0x172c0b2856103ca 0x209c019801b08f2)) (q (w 0x1ee0e888688067 0x4d20b7ca990929 0xcc47a41358a46 0x163e0198cca83af) (w 0xcc2ccca55107d 0x180e63b84948bcb 0x3504431834711b9 0x13ac24984f50d5a))) (q (q (w 0x156c30181350d6b 0x359c04d866311d6 0x1cb447984790dca 0x1ed43ea8a2d0f7a) (w 0x180e08a85211382 0x156c5be83d510d5 0x126c24a87b90fc2 0x27043da8a2d08f2)) (q (w 0x2372398c1150a42 0x1cde46d81150bf2 0x1ad42028ecb1419 0x1cc46f283d507ae) (w 0x24d43318ecd16fa 0x1ba404d868d11d6 0x205c30188f10e6e 0x1ee4581872d0fc2)))) (q (q (q (w 0x14844e087bd0f6a 0x23a42e58aa711ee 0x23cc0eb849708f2 0x179408a858f11ce) (w 0x180e00d803311b6 0x2234275819f19f1 0x1cc6374862713f2 0x11e424a886b0935)) (q (w 0x28347658c248f33 0xf543cc86b50a96 0x379432a81f71a4e 0x23c449a81010cfa) (w 0x205c47586630e62 0x1cb451687e10f8a 0x275c581809b0d1a 0x1ba43de87b50f72))) (q (q (w 0x23dc29087371382 0x45430185c1154e 0x75c2c788e70bca 0x236c479849708f2) (w 0x3ab2019c01b0066 0x3a3c11e88070c32 0x1ac434e869b0bda 0x11c427488b30d5a)) (q (w 0x2c72080c6eb0b92 0x351c4558a5d0096 0x101427d8719033a 0x11e41de83bf0926) (w 0x12c17b41d7822a 0x124e232883085ef 0x13ee4188c0b1b01 0x2d3a2c7c2870729)))))))) (q (q (q (q (q (q (q (w 0x1ee458187e1102e 0xf542978609095a 0x185c14a8bd48bcb 0x180c5758bc68c07) (w 0xa5432846038d32 0x31343ff8c9d0c2e 0x18262e48c8d1166 0x185c11182790d9d)) (q (w 0x301419c8aeb1d1e 0x101404587068d6b 0x56c22083bd08ce 0x60c0c384950a9a) (w 0xd7c39f8a2d0f8a 0x27043de87b513ae 0x32c06d86b50a2e 0xbb424b84790182))) (q (q (w 0x1a6430988b30716 0x6844d785c900ea 0x263c34c8613161a 0x1394289408b90f6) (w 0x1ad629581d682b7 0x294238cc6791599 0xa6c1a08a57029e 0x1cc63a47319ace)) (q (w 0x144c20881b907da 0x5cc2188cbd094e 0xeac3558a51178e 0xaac56986630682) (w 0x26c2e38d670536 0x194c1fb857087db 0x1ffe08788588f33 0x3b42400c1930279)))) (q (q (q (w 0xf4c256481d850e 0x12ac5da8e3a9047 0x134442d803301ae 0x150236fc9b50dbe) (w 0x81405948278bfa 0x14bc1ea8d26906b 0x89432285788a5f 0x16f403781e70796)) (q (w 0x21a64f682d490cf 0x12c20edc74103b5 0x1d9c4eb872b0f5e 0x1c9409f44b18ec2) (w 0x1d060148023183a 0xf2c435c6650ae9 0x1b14217488d83ce 0x22ae1028d5305fa))) (q (q (w 0xed245ac52315d1 0x374402405780ae 0x249626989b49177 0x340a455c5b51155) (w 0x148c71d494f8a46 0xcc52ec0d713f3 0x1b7c4c3892510b6 0x2a661af8dd08dbf)) (q (w 0x36dc35c4acd8a46 0x2b860f3821a8d73 0x296a574c5ab189d 0x12c42d582f500f6) (w 0x35c4a4898f0512 0x1814534407b856a 0x1b7c37989b495f3 0x20242db8e30963b))))) (q (q (q (q (w 0xb1c4a54b39840a 0x2d1e36f892a9683 0x216a5a4c92510b5 0x11942aa4b4f89a6) (w 0x3b3c1124b53834a 0xaa40d780a50ac2 0x116c22e883315de 0x154c597805b004a)) (q (w 0x172c5cd81950276 0x28b43e2887d0936 0x13d427984ed0e5a 0x28343de87b513ae) (w 0x11e425581031382 0x253406b81370596 0x2d2451385211362 0xcc4da8b470de2))) (q (q (w 0x25c2597cb1d0dbe 0x1ee458187e1102e 0x13d40cf8b1e96af 0x2d5c7314b59962a) (w 0x22dc59788351336 0x2d2451385211362 0x26d45a386e10de2 0x338a597c6df163a)) (q (w 0x20cc17a85cb0552 0x386c3de81a50eea 0x244415a81151382 0x35c5138521165e) (w 0x1b7c0198b471692 0x34ba36fc9b5163a 0x152a58eca530736 0x64441847518ea2)))) (q (q (q (w 0x145c637890e8323 0x1ec40be8e48965f 0x11e424c8a0d171a 0x313a0bec10f01ae) (w 0x170455c4b4783a2 0x2dfe26689b496e7 0x2e8e0c9835f13c1 0xe045454bb1822a)) (q (w 0x2ed62e0868c8703 0x2ede0d683331ca5 0x2edc1bf82910751 0x203c1fa822286ff) (w 0x6241d54bb7840a 0x35bc391831d1b46 0xad406b84790ffa 0x2fd60e882d89777))) (q (q (w 0x25ea5fdc4d3109d 0x13344814bff899a 0x31760ca8d02980b 0x31be06b8c6d822a) (w 0x14846378ddb1221 0xcc5a48b7f130e 0xdfa637c9b50dbe 0x19e46ec437f835a)) (q (w 0x26d436f8c6f1372 0xf5c1ea8e208dbf 0x1c5c5a08d5298df 0x209e1e9882698e3) (w 0xbf263acacb136d 0x8147238adb04fe 0x273e4e7890e98ef 0x1af4220826f18d5)))))) (q (q (q (q (q (w 0x2c0c39f8817030e 0xd444e0841d0f7a 0x1fac290847919ae 0x377a137c3670336) (w 0x3944a58a7b1bee 0xf42635c4350e2e 0x3a3c200815f02f2 0x377c112894b0c8e)) (q (w 0x57e2e480751166 0x226c5d284f30fb1 0x7c45cc82fd03e6 0x156c2b086b303a2) (w 0x28d42798ba482f3 0x57c0f983d31136 0x11e424881790442 0x14842b080751292))) (q (q (w 0x57e2ad87eb0b92 0x346c20286430a9d 0x53c0af801d0e0e 0x11e476289990bca) (w 0x66c3f585211166 0x46c18f831d06ce 0x9bc0818c6b022e 0x17244a48001064a)) (q (w 0x261445d887b0dee 0x1acc2b084cf0716 0x57e4e780330596 0x37941eb82670e89) (w 0x2df4543867d0a5e 0x11e42ad85ff1d9a 0x205c3dc87e10f6a 0x2ce20bcc9c11606)))) (q (q (q (w 0x26643448205163a 0x22cc4a4810302f2 0x1b7c37689af0a42 0xefc4c0464385da) (w 0x7445168a9b0932 0xe6c543821b1022 0x45c53d820306aa 0x5e44a58c731376)) (q (w 0x304072855b16ae 0x3a2438b84351332 0x36cc43d81ad0c86 0x2524019847905da) (w 0x261429086b300ea 0x24a437689af099e 0x2b0a321c6df02be 0x19540f984210b6e))) (q (q (w 0xbe430286071332 0xdb454386bb155a 0x1f5440b83731862 0x1ef43da8b030eea) (w 0x1d44a481031382 0x191e01982b50a42 0xd4c3a981d50841 0x19843f087570d26)) (q (w 0x1ee427984ed0faa 0x2704506852f0f6a 0x156c15a852108f2 0x1a443f841d58bfe) (w 0x19843db87df1a56 0x204440987111d9a 0x148423c8a871032 0x75408c855b056a))))) (q (q (q (q (w 0x1fcc23286368a5f 0xa0c15487db1062 0xd5417783a117d2 0x26642ff81d50a5e) (w 0x1c5c072894b118a 0x1b7c01982cb068e 0x30432385611292 0x36cc43d81ad086a)) (q (w 0x26bc321890f0c8e 0x14840af89290dda 0xcc23c84cf130a 0x17e4487415f8dbe) (w 0x24a437b88671012 0x75608189850d66 0x2ba41108ec31331 0x294a31bc80903ce))) (q (q (w 0x1541da839b0172 0x1a3c71b85410446 0x1aec2fe81f31332 0xdcc61882f9150e) (w 0x18dc4878bef056a 0x7543768347135e 0x1f8440b8b1510f6 0x1ee45818775145a)) (q (w 0x40c4e087bd0f6a 0x1d445984790956 0x133c4c285210b86 0x125464e8ede80ab) (w 0x84a05cc4eb0a06 0x18de3578e070cd6 0xf4c3e38a2d0171 0x18dc275854f0ec6)))) (q (q (q (w 0x11e40cd8001063a 0x14842e180751166 0x261445d887b0bd2 0x24a437b89cf0c6f) (w 0x190e4c784cf0d66 0xe6e53d839b1be9 0x6b421a87171be5 0x1f6c4f989708c8f)) (q (w 0x191c43d8b150f4e 0x11e474489990736 0x26bc4c285210d66 0x1dd440b85068e8b) (w 0x270450687bd1606 0xe4060811d06e6 0x25240d68647086a 0x1bb44d789850a42))) (q (q (w 0x1f666d9887a8a0f 0x1bb43a2890f0a0e 0x261429080550c86 0x57c4c785c3099e) (w 0x15636f803308f2 0x1ac149807d02f5 0x116c23288310356 0x13ac4eb87c50e1a)) (q (w 0x22cc23c83511382 0x21ec035c0ef0a46 0x11e440485231b66 0x373c405407d8206) (w 0x243c15a80ef8a46 0x1b7c019810300fa 0x60c188869682bf 0x1ed43ab873f0cc2))))))) (q (q (q (q (q (q (w 0x270451484f30f7a 0x11e470b8523141a 0x18043db844c82f7 0x31bc6128405095a) (w 0x3b3424d83bf0e0e 0x20c2188c479145a 0x119427581770102 0x614386854f02aa)) (q (w 0x2524188873b0f8e 0x66c23c8e170a46 0x12b45968a3482ab 0x22454083d307e6) (w 0x156c0bd811702aa 0xd5418189990566 0xe453d8203118a 0x10d406080e51296))) (q (q (w 0x158403a89490596 0xd3c0cd868505da 0x11e42918db310f6 0x26dc58886df0066) (w 0x5564c2815f1166 0x1c343e887871af1 0x29ec5a08a7682f7 0x1194146817b06aa)) (q (w 0x26dc0aa81ab1062 0x57c2918db310f6 0x556019898508f2 0x1f443a987871895) (w 0xa341c6870d063e 0x1c144188b1b08ca 0x46c08b81ab166a 0x55400e806b0e2e)))) (q (q (q (w 0x148c6d9819b10f6 0x8fc4a4803308f2 0x26bc0af88b31622 0x26dc36c89850dae) (w 0x5ee02a86df144e 0xc460d4828d0729 0x34cc1de83bf18dd 0xd462ad8479081a)) (q (w 0x243a077c11d01dd 0xcc0bd838d959a 0x26dc36c8985144e 0x1c320bdc6df00aa) (w 0x1abc23284eb15ea 0xeec14f824d1062 0x17cc0f08579044a 0x1a6445984791622))) (q (q (w 0x263c2e1838d089b 0x1b5c4d7815f02f6 0x26dc36c898500ea 0xcc36f8055144e) (w 0xa4c11e405590b2 0x2c14579415f853e 0x2a42f2844515f6 0x5ee0198479080a)) (q (w 0xc42283c81f1381 0x1a52300c1a9144a 0xb4c3a8855b03ea 0x1c444eb87c705e2) (w 0x1ec43d38a2d0eea 0x119430042d3856a 0x1af42c28afa8c03 0x16164eb89f30df6))))) (q (q (q (q (w 0x1dd437e8aed0e86 0x1cd43d887a703b2 0x47c1b084790936 0x13ea321c5f90232) (w 0xb5c52581d10352 0x38043b0860d04be 0xad457681f30b0a 0x1bf43a183610b92)) (q (w 0x392c37d425f9292 0x2a345168b031032 0x97c3b687730eea 0x11e4202817b0bca) (w 0x1d0c38383bd06c2 0xcc32183bf0dfa 0x17e408c8949023e 0x13b4169849882f7))) (q (q (w 0x1c1c59a879502f6 0xcc23c8643077e 0x46408f83611292 0x14844c2417b8bf2) (w 0x97e4948a270dde 0x1b7c36c8533136d 0xca169c523130a 0x261437789291cb6)) (q (w 0x13ee02a82d30dbe 0x13ea2c2c2851495 0xcc02a80d713f2 0x302c0d2813a8bcb) (w 0x2c74111464380b6 0x18c4302874a8d2b 0x91c19685650eee 0x35c16a8b671352)))) (q (q (q (w 0xcb46118b7a865b 0x6942a488310552 0x205c24d8d030312 0x2c0c3888a2d0fee) (w 0x13b43de87b50f72 0x252450689c109e6 0x2d6443d834701ae 0xcc169805509f6)) (q (w 0x1bb44d78a2708f2 0x43c36f85e51252 0x69c681432d80aa 0x1174577456581ae) (w 0x179609d8553004a 0x28b43e2849b032a 0x1ef43da89d70e5a 0x26bc4e084f309da))) (q (q (w 0x159449486ed141a 0x159623c80d71292 0x4dc255854309a9 0x43c2b246978922) (w 0x15416984fb065a 0x216202ac6df0066 0xcb64c282d3899e 0x282227dc11d121d)) (q (w 0x337417e46fd8a46 0x4192826e8e6b 0xcc39dc94904df 0x1cee39d89b68e87) (w 0x27ea3a1c743136d 0x33c44cc85fd18de 0x22cc4a48ea312a6 0x2a8c26b8e9c8e8b)))))) (q (q (q (q (q (w 0x3b3405c8ea30e8a 0x1ed43dc8a2d0fc2 0x1b7c23c84ab1382 0x33434280551166) (w 0xcc06e887b01be 0x2e64a989990b92 0x1f44d789531d36 0x2eb4404806d0e8b)) (q (w 0x150c02a84ab086a 0x1d0c34286df0d32 0x1d123a8c0330182 0x1a642a180550956) (w 0xcc3a186850dbe 0x52609287510292 0x172405c83f109d1 0x55205cc0550dbe))) (q (q (w 0x1d405c89af00d6 0x21ec35985430dbe 0x524588803301ba 0x1002035c8b30e86) (w 0x3a8c74d8cf10c7e 0x1f44d785c912a6 0x1a6445984ab024a 0x1cd205cc0750d0a)) (q (w 0x3944a582310406 0x2e421a87171622 0x13ac516849b0776 0x11e44e08a0d0f6a) (w 0x34120a4c6991166 0x177c4d783f1851a 0x2e458889f11d46 0x1fdc24d83bb00ea)))) (q (q (q (w 0x1ed43dc84eb145a 0x22cc23c89c1141a 0xcc0a481ab1062 0x1ac36f874300aa) (w 0x13d40d08b1e80d7 0x11e4035887b162a 0x1ae019838d0066 0xaac4188199135d)) (q (w 0x2c5443d8ac70552 0x1ed44eb8a2d0f8a 0x24a405cc4791382 0x15436f803300d6) (w 0x1ae50486fd10b2 0x5743be87390309 0x1d4c397808d1896 0xc7c3f58705166a))) (q (q (w 0x41b3811b064a 0x25240c481ab1062 0x3344db88bb10f6 0x40c060843501be) (w 0x243a0a4c033011b 0xb2c2e48c6b02f6 0x22ec43d838b0ac2 0x7e20bdc033136e)) (q (w 0x1ac43a485df103a 0x1fdc24c84eb1a36 0x204440a8a7d145a 0x1645438e0b04fa) (w 0x2d5c1f983551376 0xbb46358a7b0406 0x22cc4a486df08f2 0x266401c838b00aa))))) (q (q (q (q (w 0x3944a58065118a 0x22ec43d8717086a 0x158401982cb136e 0x14ba02cc17b135e) (w 0x26bc02c890f06c2 0x252c462899902f6 0xb2c21a871701ca 0x22ec43d85611292)) (q (w 0xe1a02cc033136e 0x1a7410b83010462 0x13ac35686630cde 0x47418e8c3b121e) (w 0x1640c4800106ce 0x1b7c01989b70292 0xe2c08180551166 0x1961ab8e4080b3))) (q (q (w 0x1732072c0c11455 0x2a3c28188070c2a 0xd3c74085ef0542 0x52430089ae8293) (w 0x8fc58d80dd10f6 0x46c4878b351622 0x3940d58831023a 0x33406e80df10f6)) (q (w 0x22cc4a486df0066 0x39602c810300aa 0x3274519850310f5 0x172475184e908b6) (w 0x1c5c0aa414980ea 0x5244d78db310f6 0xcc23c890f1622 0x150c02a88b30dbe)))) (q (q (q (w 0x164081811d0d66 0x12643d48be88293 0x88c27585fd03e6 0x1d42e48ea31582) (w 0x17bc1508eb71332 0x22cc23c890f1622 0x40c02a86df023a 0x27c20aac0e500b2)) (q (w 0x126431c84eb0bbe 0x1f1c3e58a2d0fee 0x20c414684650aa6 0x26bc6d9887b0356) (w 0x3940aa81490312 0x1b7c019847900b2 0x2fa44cc405980aa 0x19440f982050bfa))) (q (q (w 0x26bc1558ac50b92 0x153403a845b08ca 0x1e9c51687db0f8e 0x6cc58a84f51062) (w 0x257c5fc887b0312 0x4744598479121e 0x1ac08180591252 0x1b7c01986fd1412)) (q (w 0x2a1a02cc85900aa 0xa345f2406b86ce 0x5260b58d3081cb 0x1d520aac5230659) (w 0x28f411e8c2504ba 0x1a3c34e89af0be6 0x25243568a610d62 0x23470a417b9166))))))))) (q (q (q (q (q (q (q (q (w 0xc7c0bd84eb19f2 0xd9c3f5831d064a 0x11e4359819b0002 0x263c02a86df0066) (w 0x21640aa832d00b2 0x9dc0368ae0842f 0x2c4467881fd1012 0x1b6459834f14fa)) (q (w 0x17cc2818aa31d39 0x1a640368a3f0d5a 0x26dc3ec88b30d0a 0x11e4255890f042e) (w 0x216402a86df0066 0xcb42a18059131e 0x3a3c49f406d82aa 0x230a0aac33b14fa))) (q (q (w 0x17a40aa8c9f1d1e 0x2b3403642178b7a 0x38a2036c32d0066 0x170c23289af0556) (w 0x148c3e3854d08b6 0x2c5427a8831145a 0x270c43d81890366 0x14be459847912be)) (q (w 0x14842e6c11d0171 0x18e6459837f136e 0x18fe27a85231a25 0x243c31c887b01ba) (w 0xcb403689290a5e 0xcc42c8059131e 0x38ea02cc0550dbe 0x3a4471d406d8a66)))) (q (q (q (w 0x2e343928a2d0936 0x58c0878193027a 0x16406b894908f2 0x145c74646398066) (w 0x2a344eb8d6113da 0x1c8c27586990d0a 0x37242b489b70e4a 0x18e443d810f00da)) (q (w 0x15445986df08f2 0xcc02c80d7026e 0xcc02c80d713f2 0x1e241e14639921e) (w 0xb6c5a58c1d0e82 0x4f425884f90e4a 0x4dc4a484790ad2 0x21ec0ce832701ae))) (q (q (w 0x30745d382da8787 0x18e237eca8d145a 0x18e601980591762 0x145c2998bf1136d) (w 0x17402f878a8e2f 0x2bc516813b0936 0x13e43de87b50e5a 0x35c23c8a0d1382)) (q (w 0x1c5c68140af821e 0x1b7c4e18189021e 0x16406b80551166 0x1c5e31c89290066) (w 0xb8239ac32b13a9 0x6c474884730322 0x145c4c2894902c6 0x1cd43a9419189d6))))) (q (q (q (q (w 0x24c41b4836f151a 0x372427c89e10e4a 0x5f40c8887b0316 0x5f608a80d71292) (w 0xc2c0c8c247045d 0x275452d826702d6 0x1ef43ba871105ea 0x386c4e08a0d0a0e)) (q (w 0x243c15a811502fa 0x16406b80550e2e 0x5ae31c89290066 0x17bc117c37b0745) (w 0x1a6445342e18556 0x26bc17086b088e7 0x20c4506814509d6 0x270c0c48347035e))) (q (q (w 0x21ea38bc5231166 0x148c08787171a02 0x67c5c6471781ae 0xc6c1d3473589ea) (w 0x141c0c481a506aa 0x21ec1a385231c36 0x243c15a81150e6a 0x18e4494816b0e2e)) (q (w 0x11e402a805901ae 0x213202ac6df0066 0xb2c2698e7300da 0x1b544c486f30066) (w 0x16602a86df0dce 0x9bc02c416b8a46 0x210a18dc033108a 0x1ba418d86f389a6)))) (q (q (q (w 0x215a18dc6df00aa 0xa1c640473989a6 0xc7c38287530c0e 0x1d06000811b064a) (w 0x1b7c02a86e50e72 0x37c066884500b2 0x1ba4379831b0066 0x20723a1c6df00aa)) (q (w 0x1c1c3aa83bf0bce 0x126c2a98c2508ba 0x34443d387c50fe6 0x30ec192831f09e6) (w 0xd9c08d81171c2e 0xcc23c819b0002 0x3a8208dc16b00b2 0x179e232828d0da6))) (q (q (w 0x154372811b0e71 0xc6c3a188450dbe 0x1b7c02a86e90de6 0xc6e269885c8237) (w 0x15436f86d50236 0x1b4e5c4876c8237 0x46c06b81a71c71 0x1d0e019805902d6)) (q (w 0x40c41a89711241 0x275c3ed89f31382 0x1f146854745911e 0x1b9449388f90e8a) (w 0x46c02a86e90daa 0x1d0c513816b00b2 0x2e6c0f847498dbe 0x3a246278223053e)))))) (q (q (q (q (q (w 0x5e42008921041a 0x1794412805b0ac2 0x116c2a484650276 0x4dc16584ab0e92) (w 0x1f1439185cb122a 0x13b4279849b0776 0x23e43a287a70932 0x1d0c51386e5124e)) (q (w 0x1b7c37486d502d6 0x11e408d80d700aa 0x46c08780590066 0x9401f85dc82f3) (w 0x4fc4ea8a5b0936 0x1cb43888a2d05ea 0x1ed41b583710eea 0x270455781a50f7a))) (q (q (w 0x5e415a81151c36 0x46c06b8743144e 0xcc23c805902d6 0x125c6fd894480b3) (w 0x37ec26689828237 0x5e6269884082d7 0x4f2106c4d310a1 0x376c0bc45498e46)) (q (w 0x179602c80550bbb 0x301236fc10f1001 0x29f435647439bb6 0x35c4fc87428e8b) (w 0x16402a80330bca 0x18c45aa85528bcb 0xad40778a088c63 0x17945d880330bca)))) (q (q (q (w 0x1642ee45e58066 0x72430788ae8bbb 0x47450a8c308e93 0x1dde2ff87518a42) (w 0xd1c5e3878b90ae 0x183c18e8bf48f2b 0x1ea63328663178e 0x27cc3d48a5910ad)) (q (w 0x1ec43d387110fb6 0x39f427a8b15141a 0xb2c23c8795106e 0x1ea62908663056a) (w 0xea4328827f1005 0x152c0c4845b0756 0xd422a5c2ab198a 0x1a4c2a5885706a6))) (q (q (w 0x1f6c3fe87c70d22 0x1e9c51683d50232 0x13d458a8ac9141a 0x16423c88371cfa) (w 0xcc15a88450596 0xd462ad85211076 0x2fc20080671c59 0x9fc0b881730da2)) (q (w 0xe8c1d586510262 0x1e2c098c2ab08d2 0x388c2ef816f0776 0xd1c35686ab09d6) (w 0x1ea45fd855b06a2 0x217433186670cd2 0x210c2e58aa70d1a 0x11e4255820d09a6))))) (q (q (q (q (w 0xbb402c809b0066 0x8820b7ca090bba 0x7cc02d81d10b96 0x1c4417a813f14b6) (w 0x12bc3de87750e5a 0x45415a80d708f2 0xd4e2e58aa686a3 0xd4c38f454b90fe)) (q (w 0x2d622eec4ab06a2 0x21923c5c52108f2 0x198c6ec47a99bb6 0x43c50684eb0d5a) (w 0x35c3c587a9068e 0x376c47c478b8a42 0x38423c5c5dd0f16 0x17743c587a98b96))) (q (q (w 0x1ab45d287c08f73 0x275452d831d048e 0x1ef45818711102e 0xdac27584ed09e6) (w 0x14842838a0d095e 0x1f0615a80d708f2 0x1ef43568711166d 0x11e450684af09d6)) (q (w 0x151c36947e181ae 0x1b341aa89e11c86 0x1a6433c87e10a2e 0xd422a3c0d708f2) (w 0xd46019816f0a66 0xd4426683531311 0xcc02c816f0f72 0xd4e6ed890286a3)))) (q (q (q (w 0x5bc3dc83510e85 0x234a0b7c03300b2 0x198c3ca43518eee 0x1b4e4278a310d1a) (w 0xa3bbc2751509 0x134c41e4003868e 0x12bc08189708f2b 0x1fc64eb87db13e6)) (q (w 0x5b23f9c16f0f29 0x200636687fd914a 0x361a404c3471415 0x104427286c90c76) (w 0x28fc2ce8a0b0a26 0x115c60f463b8d32 0x308240ac6990d96 0x20761a08c010aae))) (q (q (w 0x317240fc11d095d 0x1cd44314825821e 0x218e3748d849077 0x228c1a38297074d) (w 0x1a741aa8875105e 0x1cd40c481a50f82 0x386c24b87e1155e 0x148423c82ed022a)) (q (w 0x35c412429781ae 0x1f063f98521074f 0x31644668351117d 0xc0a1a8c6e908f2) (w 0x3fc10788678162 0x30840b98cbd0462 0x318c6008ca316c6 0x1ba41a08cbb057e))))))) (q (q (q (q (q (q (w 0x1a342df88bd041f 0x124443187c106a2 0x1ba43f9813702de 0x1f0647789c086a3) (w 0x232a431c31d05b5 0x5bc1a8888f899a 0x5bc14b88be86a3 0x19fc33d86e90fe6)) (q (w 0x304412489b86a2 0x226c45e834105ca 0x19a43f9816f0a42 0x62c681489b86a2) (w 0x1f82451c10f0a66 0x5bc45f81150a66 0x19fc33186e90fe6 0xd0463e48a786a2))) (q (q (w 0xdcc28348bb8dd2 0x30445148d38a66 0xd045e582e510c2 0x226c45388bd1196) (w 0x5bc1a886630cd2 0x148c41243518fe6 0x151e08a8546904b 0x188413d8ceb1a05)) (q (w 0x62436588150b66 0xdf428b868d0c82 0x151c45f8e950732 0x35c46c88830d32) (w 0xd4437487f302de 0x16cc652863a8a8f 0x1a3231dc255049e 0x17da320c6e90b7e)))) (q (q (q (w 0x167451f86410c76 0xd043468c590c77 0x151c45e88d91a5a 0xd44374816f0922) (w 0xd440b78d070a86 0x22fc1598be08a8f 0xc7440189d505aa 0x11e424c84eb148e)) (q (w 0x1c945168a8d1106 0x2184068818b027a 0x232c34c810f0006 0x1c2440e46418dd2) (w 0x190445e8a190aae 0x151c46c88831196 0x1fcc0b786e906a2 0x3040688ec086a3))) (q (q (w 0x5bc1a888c08a8f 0x2c0c40b8c6882df 0x233a1a8c5211382 0x1ba426988530f72) (w 0x18ea320c16f1246 0x2f9c1a0868d19aa 0xd444d5864111da 0x248c37488a90922)) (q (w 0x24221a8c54302de 0x16fc429820f022a 0x1a342e584d30b66 0x1ba4248864111da) (w 0x83e1a8816f1246 0x5bc10784cd12fd 0x162417786be841f 0x1ed43ee8811095e))))) (q (q (q (q (w 0x13ac5678a5086a3 0x3634476834114ea 0x11e42908351145a 0x1ba42e985d10baa) (w 0x265433c89ab0cc6 0xd4633f89090cf6 0x4542998373172d 0xd444bf84d110a6)) (q (w 0x19e433f89ab1212 0x17542e88923041e 0xf44200416f82de 0xd462f7816c841f) (w 0x17460b785a116d9 0x18ee0b785a10d19 0x126a320c5d10de5 0x1c445168a5b0ac6))) (q (q (w 0x4544e087bd0f6a 0x2092384c0d708f2 0x2fdc5bd47b981ae 0x1ee432047dd8566) (w 0x2b2c2a388248fe7 0x17443f988dd0c82 0x151c509863a8a8f 0x151c4fb868c8a8f)) (q (w 0x8322a3c16f0b42 0xd140f845d18cf6 0x7cc1d1821d1c62 0x11e42838b2906aa) (w 0x12541dd81308a0f 0xd1c35684eb1c46 0x11e42558b15106e 0x1e9c4eb881e8263)))) (q (q (q (w 0x217442b85210262 0x199c331847909a6 0x168c33d86790cd2 0x17442d0879502f2) (w 0x151c33f86e902de 0x215c1f6883e8263 0xd043988c1a8c77 0x1e54098863b14aa)) (q (w 0x12442a185d10b46 0x1ba42a3816f0956 0x1e62098ca090ac2 0x18ee37485e90556) (w 0x2174369885f106d 0x19fc33c84791082 0x151c2e884d30dd2 0x306a098ca090262))) (q (q (w 0xd0445d85d187da 0x12442a1829711d6 0x386409b86e90956 0x190633f867b120e) (w 0x1904369c4cd12f9 0x158409885470cf6 0x22ec14b88bc8c83 0x19ec33c88d9117e)) (q (w 0x244a398c6e90cfe 0x19fc33c878b0bba 0x2e1c2c086be8f17 0x16061a383a306aa) (w 0x19642c08e7d1075 0x4dc2d084790a0e 0x2c0c40b87bd0eea 0xaac08a85211382)))))) (q (q (q (q (q (w 0x168c2b086e911e2 0x1ba41a085d08a0f 0x23dc28388da8b03 0x150c398878b0b02) (w 0x19fc33c84ab0922 0x19042b081370dd2 0x141e0b785470262 0x1c2429984cd1311)) (q (w 0x295c2ab85808ba3 0x155e1a08ad31836 0x223c60285d10472 0x12ac24885610a0e) (w 0x19fc33c816f0b42 0x4c409b86e90a8e 0xb8c0f288cc8473 0x19a414b88eb0682))) (q (q (w 0x19fc4838e190dd2 0x19ec4c586d30cf6 0xe940c489e4852f 0xbd418e83550b06) (w 0xa2425882d51c86 0x12c606b8115056a 0x12c445f878b1809 0x1ba414b867f092e)) (q (w 0x5bc2a381310472 0x133441288ca852f 0x22f41a082e50182 0x155c47444b18cd2) (w 0x1d4447345078dd2 0x11e447b8935099a 0x299a2abc67b0cf2 0x18ec2ab85818682)))) (q (q (q (w 0x12ac24884b10a0e 0x19a4332816f0b42 0x160448244b1826e 0xa5c25888bf11b6) (w 0x19fc33481310472 0x8e637981318a8e 0xa6c48e85dd11b9 0x5bc2d18927099a)) (q (w 0x19fc47c867b1242 0x4c446082390a8e 0x3040f6813a852f 0xb9c02d807300ce) (w 0x1ee446e81e5029a 0x14844e087bd0e5a 0x247c266888d123a 0x8e408a88c1052e))) (q (q (w 0x19fc098892d11f2 0x16842a386690cf2 0x2eec476413182de 0x267c26683ed0556) (w 0x175425585a3119e 0x124426988530ba6 0x1684346867f1212 0x34e20f6c9230dd2)) (q (w 0x1db43da82f50b06 0x45423c82b51b1a 0x19fc48481ed0962 0x214c58b89950d1a) (w 0x174c49186e909a6 0x5bc2d081310baa 0x5be27288068263 0x200c51f8a0b0862))))) (q (q (q (q (w 0x307c67f88150c3a 0x7b645988a502da 0x194211cc11d11a5 0xa9460883a304fe) (w 0x116c23289af0b5e 0x1f14172854d0cde 0x270450689d70182 0x148c1a088b3023a)) (q (w 0x7b634081ec852f 0xa6e0d680f11799 0xfb62b883c71c55 0x20c2258c2b50471) (w 0x6b43ec45078332 0x243c0818bea8a8f 0x21ec27a8d591aae 0x23520d6c1ad073a))) (q (q (w 0x155e098839d80aa 0x4c442c85cd11a9 0x270c48745818a42 0x151c459858111aa) (w 0x11e409888590a42 0x1736258890e8b03 0x173434482050d29 0x22cc2d088d500ea)) (q (w 0x21642ab85811332 0x192a2c0ca090262 0x300c30888ad06a2 0x28b42328a2286a3) (w 0x2c5427a88310a46 0x39a443d81890366 0x235442c847906fe 0x16844598351135e)))) (q (q (q (w 0x6d44c243518262 0x23541a88e690b9b 0x155c2c08a27136e 0x4c44cc88b310b2) (w 0x16066ac890e86a3 0x318a2e8c8b3175e 0x2e3c14b890f029e 0xa6c43d84f50682)) (q (w 0x6cc41881891166 0x15742f483ec829f 0x11e40a785d08367 0x150c0d9887b09ea) (w 0x12441a088b30536 0x6ce1bd8580829f 0x1d4155848d0746 0xd0423c84f5029e))) (q (q (w 0x2824459829b10f6 0x3af42c0414f90b2 0x13d446a80510206 0x21ec1a084790a42) (w 0x2352028c8b30536 0x26bc02889850662 0x216445985a1029e 0x17dc03a848c80a3)) (q (w 0x7b451f843111aa 0x26dc3408a1919aa 0xd0445985a100a2 0x7ac2ba405190b2) (w 0x11e40d6414f8796 0xa5e4e3894a835b 0x243a14dc0f301ce 0x318c0818331808a)))))))) (q (q (q (q (w 0x2354225829b086a 0x1bbc36d8985035a 0x211424880510dda 0x266445985570b42) (w 0x4c442c835111e6 0x6b622d84e880a3 0xa6e1bd82c71b61 0xa941e388c31955)) (q (w 0xd462b985710d36 0xfb65558a530445 0x2f1c64f866b06a1 0x187467f43518bd2) (w 0x174630e85968aaf 0x174e1e581e71cdd 0x14609889a300a1 0x18821cec9a30739))) (q (q (w 0xb846df45dd84ee 0x4743e3890f0a9a 0x11e458a80b9145a 0xeac0c488b30a46) (w 0xaac563887b09ea 0x23cc24681b28c77 0x18ec27a88b308f2 0xaac56383a310f6)) (q (w 0x6ce42c80751412 0x2c32246c4b111e5 0x21ec275898501ba 0x394c1bf8a0b036a) (w 0x216408e848d136e 0x17321bfc8f31166 0xdfc48789c30a5e 0x168c4c7844b11e6)))) (q (q (w 0x168446a81b3135e 0x22cc42c8051073a 0x27cc33e41b38262 0x11e43a8437f8fb6) (w 0x141a246c6ef130a 0x2a1c1aa83a10552 0x275c58187c5102e 0x141e23c89850a8e)) (q (w 0x12bc08186470fb1 0x1234487839b0a0e 0x23544c7844b11e6 0x17fc1ce85a10b46) (w 0x289c12f89af130a 0x22cc0d986ed0dde 0x144098847910b2 0xa3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,572010483352567861),(1,9335178538108174475421),(2,9445872513898264363165),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,55314591724304939516338228),(24,108313439240333),(25,6235476935654773530676),(26,9335169519911320330409),(27,71335183677961894102401192),(33,1108016365720871127),(34,41209739403926426035159384992174759958),(40,76471679380562311593328664),(41,74357424264358147099312296),(42,9150346227178059522133),(43,74356280534697629862477956),(44,9482387620504831451221),(50,14905446628856175190060),(53,14093884491596093440065),(54,4685864854623413805076),(59,1557151674623382263278168125379827162150302073650787393561),(61,2765606853607532297826628350323533797063335958),(62,2821381858131627908018284894494697661103874101),(66,127004935749767),(69,105325098507168459343274285544319492274840797872870252970028490774),(70,23204104015089005297902441733412627233823988572181),(71,1116993325049913444),(74,19647332235236435579551764),(76,5050849893726232891878422076178532),(77,140754200354985),(84,63639366426696328461942222926344003650),(87,16617256709241450612849344101579169809),(89,628948804112464204020376158358),(92,2854839792377226544697471976562080891307204630),(97,17614157431096058850378155918396276740),(100,74357719601440899416244374),(112,215421516141055859897210675204),(113,6896281739058667973788143892611076),(114,2576145825245948775514051426123793),(119,3579060210200840953906),(128,76473708761177075257671849),(141,1139547606264709187),(145,968373436022988947),(152,1139547600761561152),(153,1121500773102297223),(154,3579082729299630039062),(156,8701468188776658409987367395074069),(162,279803768798001342641057480721),(164,86441664509200697686990870),(166,9335097462316812542088),(167,1044961022799421573),(170,42540427911505465924671239445521121437),(171,74356059200793093166407842),(172,11601929382711939546574317742394307018224306462742),(173,8265145769249046364316),(175,837766848812695697),(176,9224371956933029240979),(178,564555368042947902978929631284),(179,9076667379610442653865),(180,11806335077677747380245),(181,9335173998220904628320),(182,1148524020670759074),(183,1117015317967126732),(188,136901411913752),(189,23386847579160222414632277209796216040146334072876),(190,348490353709677844789381452454102976339993),(199,1148557009912299708),(200,32038895677780574146437148),(204,1585329197751713809),(214,77380587593332629370642513),(223,959366238378991749),(224,631425893670518123384773517474),(225,152464114477142015958780054190553332850734),(226,7748752081750438496603893685411872),(227,8781695141208258961583),(234,349851483907820527240916522038680617672789),(235,79327843660870784026965776593012029460214645495619609),(237,1819509227992162308),(246,77380661434360919723122881),(247,1026915284316102788),(248,1026919682631049348),(252,1324087980348203014),(253,17614339990118186069326309215617474566),(262,136904633532440),(263,574473094822490829554969542788),(264,1035927981531652230),(265,9335097462319832473769),(266,132502493905041),(267,633901773564567407697119690909),(268,74961960866556814138286129),(276,74357830281905344559308966),(278,968374537145360519),(279,77378373745326066140283042),(282,16913473632),(283,314473646016451012195346997273),(284,572004987136565298),(285,1720444884026638401),(286,102266259734690),(290,23204159848631568105307119103091892014353083965464),(300,131957302001805),(303,9482766000938252165184),(310,1396146124410445839),(311,2576128492271751886425419048984598),(312,128452426897000134244352014),(320,131957436235919),(324,6308091860250353609142682482032660),(331,42208019498034129656903892854360916100),(333,69822587350210587676393619),(337,14647012062339038109700),(338,1085473625552068770),(339,77380587593332631719485585),(342,2832539044022408218459380420594538017045798937),(356,837769598330101906),(360,1866130252360779871084523250941964),(361,16644841496),(368,5192923329041231288720035847413922),(379,11437301115362016935943),(382,104465886920854),(386,2892057),(392,11806425167262682431505),(397,139654687866904),(406,16643784728),(407,32038784983802034472189980),(408,41209759716065631912323158392219107350),(409,869298643609600157),(417,8449424030210194456708),(420,2109625644049759195788039638269977),(424,633901773564580930592240533666),(425,9445854485203150176310),(429,8892375574860163776647),(438,210015244501051),(445,869299743725289634),(447,124826276857169123925016614),(448,1148522920622301349),(450,633902378470275642222282490038),(454,74960115867846837424103477),(460,9408978994412750389408),(462,136346421878869),(463,636377351706831180215142916232),(467,3579091736499086336025),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(480,1459212463857246212),(481,2765504758429055343117635038824149229584457750),(488,1026937276964839556),(492,1468220762757849127),(493,262474119257666047147430658054),(495,8523328114940160647304),(498,8043748802220791185540),(502,8560158547195238596744),(504,111225344855152483302383633),(514,15053020595190753755202),(516,923326993851793540),(518,2292182188181463838263381710028846),(519,932334193106534532),(521,986377388634980484),(522,115767265224433358701256726),(523,119860593524899),(528,3969686470582679748221268326546125840978395172),(535,1071984270166614182),(538,761196308224721044),(546,8276168942867201469388755357417534),(548,886471457437845056170932953120),(549,9335083925128846000281),(550,190836766530171204610230566740136446992109466395779137),(552,633902075796053850299794063534),(556,1468229559052197894),(561,12986944723789791100945),(563,277330608654923736974124138512),(569,42540468506028583639921724036341842072),(583,3579082729299630366775),(585,1116971880009179217),(587,1491011),(590,1866192158128120523177374324523020),(595,125359158239381),(600,572004987136565301),(603,9408839397120100843670),(605,210469454010749894714980565017),(620,5152358512251558383811695337332868),(623,475426707971995715189270085780),(624,11363487112520337170452),(625,12986944727088527310875),(627,9297983256004196859958),(628,77380587593332631719485609),(637,136351656370199),(639,9335119980315284979874),(653,119688342092277903713206338),(666,108203546882508916916019270),(671,139653010940118),(672,1071984270166769830),(674,2832442395853313397648931940271761754373193753),(676,1855500640340590612),(677,9335173990523450933276),(683,9408979015304142635183),(684,14905541226988472623148),(687,15436906723),(690,2865990164974727115780071646802448175365038102),(691,107598567378292548068548676),(692,614065413200738163195948572694),(699,1130533264211607716),(704,74960115867849586337529885),(706,314470018906806646047871598609),(710,852710755097611622159512860828656193335920806485922285010434115436565),(711,11806425149670294937632),(712,16711483476),(716,12080021528),(718,1148557009912176828),(726,1139547611433148647),(744,77078097843478997297914022),(745,127008962322565),(747,103367843486942513972305945),(748,46527868487646028645990786964541063188),(749,15089828501747556081668),(750,1080995317645164721),(754,6235476935654773530689),(755,34156213156237184156049425),(763,1080994217999302828),(764,38386973832974677137874966),(765,633901471333153050184327233708),(768,4169401061503622692881),(769,5192928284428313625187540060676258),(772,5192928284428571933623577461629081),(775,9335137994716478775460),(777,633901773896694355118328094805),(783,1144046262788341966),(784,1080995317645164718),(785,1144046262788145326),(786,1144045712428351662),(790,96718235024267886302036000),(792,279807698323500492044639010848),(795,189339732056226001700800325198322965263690222667309109),(796,74959636293042663605313601),(799,3579060210200169652244),(801,84633957575131079108640788),(807,77380144857966262831538351),(816,1878068121400131634),(842,5213188404762626511162289652252808),(843,1116946039740997657),(848,9408969986663605567636),(858,778587062603532413552824651434877128467115475816516345881),(860,519972560624353408205520308518363897192492),(864,42041865872275714446252383196028338198),(871,1153061708313116862),(872,1144045712428294318),(873,136904633532512),(878,7121298999746992775313),(879,1261055728781828116),(892,9445881522749001547966),(893,12618144956902162473030),(894,69288037731723697135210547218877661190),(895,3449113),(896,19647258394216945212899336),(897,1751958533056086060),(898,1823994134176776196),(899,1842008532686258180),(900,259997937095254872873389957145),(901,2793793),(902,1585320400987488321),(903,2810177),(904,3547445),(905,106389641590200916993515552),(907,348491185592923166426346286596638281998361),(908,140204444623017),(909,140754334720232),(910,1769972931565568044),(911,139652338819167),(912,12987079838376621506589),(915,1445673074249875476),(917,3514649),(918,3547417),(921,3350811),(922,29319587441458402151284756),(923,3894673308481768392367968931446809),(924,136905304703000),(925,5152346089627123116296825762914326),(926,3514655),(927,3547423),(928,172882219891452806027369335160832369246212),(929,1153058405146689590),(930,77380587633858429014261917),(932,9335083949867857633392),(933,14352044320389790793794),(934,14499618272979467206722),(935,19647332181193240051105812),(937,1819512527466643500),(938,1842030525603495980),(939,14942340130748496445506),(942,2271773491464582780496249394085892),(943,11252991316006586122306),(945,38386973855493775927328800),(946,1866112920293351043608965686657036),(948,51177427936563469212387987540404125700),(949,9408884439712303276198),(951,3137847),(954,3547447),(955,77380587498734498214191266),(956,11363649248705133256724),(957,8560077473055895593096),(963,3547457),(964,3252549),(966,3252551),(968,3318087),(969,92368775725188),(970,16711483416),(971,954843394345042004),(973,8560320698775009263749),(974,138548264091780),(975,1143994578694602878),(976,1080944183911415920),(977,963850593599782998),(978,9408979023553701462238),(980,1153058405146935350),(981,115465033918161135642271766),(983,3514709),(985,10330415389651463372805),(987,3449175),(988,436896998315434009),(989,1873533183275270176),(991,9187564043771102806040),(992,28412966877232324765974536),(993,819735405523927094),(996,1107989974220185750),(998,3514721),(999,1035908187637710950),(1002,3416421),(1003,3481957),(1005,3383655),(1006,115461492395531351081336883),(1007,3449191),(1008,42540427933745464415106470852629307414),(1010,15238406774100727439415),(1012,14094708658021262041135),(1013,4685909893919564873760),(1014,172882053839387668386208036979474164097087),(1015,684627416702812184),(1016,8377088290750082539626954920484946),(1019,3481969),(1020,1008886589873487968),(1021,1661881595122647120),(1022,9408979014204631015586),(1023,136349643104279),(1024,5192928284428645743144262272819362),(1025,1139516821281816738),(1026,38386973832974677137661972),(1027,136354073264332),(1028,1148557007965921437),(1029,1396163717603188786),(1030,18135842874288826065534996),(1031,8560329705973257527465),(1034,9445881522749001294014),(1041,1540340480276619346),(1043,1044962118283944007),(1050,76775977064509790529798294),(1052,1148557009173881015),(1058,548888),(1059,77078356174462170833584300),(1066,130881604994736979389620253),(1073,1387212592636002324),(1075,9076622340864584360083),(1076,846844077627690166491336065044),(1077,1112516666678870180),(1088,63477573991950504935607605853692813334),(1090,1080994217999302833),(1092,9445872508950931800237),(1095,16711483488),(1096,1139543210634780829),(1097,9445872513899875238061),(1098,77380587633869427754893516),(1099,13245334269153927553118),(1103,186922681524277),(1105,4685864854620997885972),(1109,77682892871240829436764310),(1110,1148557009375518910),(1112,140204444549313),(1114,1585320401323089985),(1116,9408924972110828724393),(1122,1040456870329131143),(1128,9335178533710127866013),(1136,1031423831812767891),(1149,886458763716739078921877053478),(1150,9408663734191759048854),(1157,26297272829391227653955609),(1163,9335174021311454486676),(1170,2064537),(1180,1396163717603188789),(1181,38387453493361538668937248),(1182,1860056471401291838),(1183,77380144848956864486310063),(1184,14093884496544365289527),(1185,1139511323186667673),(1187,824258248953725061),(1189,136349240836228),(1191,29319661241947145139044372),(1192,11806353092076257116189),(1208,7748766888976957276835357435682910),(1222,76473819180408546650243222),(1227,74357498236005667501957255),(1232,9076667379610442629270),(1234,846776247694762153),(1238,9408695262138332397718),(1245,12618036870511105556559),(1246,626473226892776360596723966005),(1247,846776247090651269),(1248,1540282755446382614),(1249,77380587377132908953485472),(1250,1720444882952806462),(1251,5152326320672602230562373967601796),(1252,279807698323500494243930701892),(1253,1265563178176659478),(1254,28412966809682178847457288),(1256,1540284404713701401),(1257,11363577188362718978073),(1258,11363577188362450542617),(1259,3383639),(1260,3383607),(1261,2547993),(1262,1265545583842967574),(1263,18740379584583234373206036),(1264,25691961310803128658108438),(1265,10330568524683647590420),(1266,26297272838392927807021076),(1267,1265563178176757782),(1268,13023973324872827199510),(1269,12655038443398636167190),(1270,1540282755446104086),(1271,1396163717401862197),(1272,1153061709319864540),(1273,3383679),(1274,6936791018916199809172),(1276,3579060210200840708116),(1278,12080283700),(1279,12885590080),(1280,1253460),(1281,688152),(1282,42041886261163274119500206725678661729),(1283,1253472),(1284,786456),(1285,1148557007965921468),(1286,3468402264857574031380),(1287,29319919505397767626555414),(1288,141304358969408),(1291,2832539045850259093272799274180083002089111576),(1292,1148557007965921461),(1293,8892375592454162030727),(1294,38387896273767753061204000),(1295,314473646385412920766806753312),(1296,1585320401323089945),(1298,1445708813008764960),(1299,17248010304),(1300,34155954870289456265691158),(1302,3416405),(1303,42041886283445289276024519215609511960),(1307,1589840494832894014),(1308,2892097),(1309,1391648023146627120),(1311,1153061709319864508),(1312,9335174025157798772760),(1313,14093884496543291547703),(1314,9224480046622218576019),(1315,1148557008301686972),(1316,38386973832963681350451225),(1317,38387453479834795660148768),(1318,215421214167891416914290016281),(1319,6678505073937625620628),(1320,135802303979668),(1321,869296994543542434),(1325,11363577185613537116185),(1326,3579060210200840937497),(1327,136905774579798),(1328,9445872508951536042172),(1329,1153060608666992819),(1330,1396151622304055321),(1332,262470492037476332793191841836),(1333,9408979020804116955332),(1334,9076883578782177681577),(1335,1135006622436991110),(1336,117110606307475),(1337,9445818439365111021737),(1338,9445872513898734166197),(1340,1441221706257014832),(1342,1139514621251829917),(1343,1107989974219931795),(1345,9445872513898734067869),(1347,14093884491596093440062),(1348,103366375415956),(1349,105015844151461),(1350,3416373),(1351,9445872508949925167261),(1352,1445708812874547232),(1353,2793781),(1354,14362550358),(1355,1253462),(1356,3468379745758583644213),(1358,8781695141206178586793),(1359,1139511323186667668),(1360,855784546259771542),(1361,1148522920622260386),(1362,3137857),(1363,140204713124072),(1364,8892375584755768656008),(1366,1720444883154198590),(1368,140198672515126),(1369,1531270607113969684),(1370,127005405552775),(1371,9445872513899069612189),(1372,140754200363191),(1373,42374010718411283269738077724578283656),(1374,42374010718423070628583765729854226568),(1375,115465033918152339079282710),(1378,1085473624411127944),(1381,69824827531319),(1384,38385793119740276106379296),(1385,9335174025162362724533),(1386,9224412492627606724791),(1387,1044961022799683748),(1388,1387154318989631508),(1389,76775645023141753464930473),(1390,9445881522749001547998),(1391,1139543212245418148),(1393,1783483730447679532),(1394,76171182117838041390874820),(1395,76171182140357687318487176),(1397,1139514621721690274),(1398,11437553318590417379366),(1399,262473514794756239832709087236),(1400,100617461989524),(1401,12618144956902162448454),(1403,11806488200064608370720),(1404,21103786620225480697436294949256937516),(1406,851279847053607069),(1407,38387896215219308503482400),(1408,38387453493357689371549721),(1409,3514711),(1411,103366241001619),(1412,9408924951217087725728),(1413,9335160511064878760114),(1415,38386973832974677137874969),(1416,9408663730893022838934),(1417,1139511323186667653),(1418,12544222866021097578525),(1419,140754200363239),(1420,2832539045850259093272799717041558957778509920),(1422,636375536251859229494211821730),(1424,19647332235247982129446932),(1425,1544788004811014176),(1426,1400671166997774358),(1427,1148555905367113890),(1428,28412966863738020437475350),(1429,106390158035979087915786269),(1431,77380661420850118289776694),(1432,810733700538114069),(1433,1720444884831887425),(1434,1787965337157812228),(1437,1153027620096827559),(1438,19647258394216945212899348),(1439,103366375415972),(1441,9445818464106941358256),(1442,1040433780048076967),(1443,8560329682331810988069),(1444,2064408),(1445,14610298737421724516418),(1446,2810165),(1447,16913473560),(1448,100616253898804),(1449,12987016787981905371153),(1452,29319919496391666742566937),(1453,141303955308656),(1454,864796144030826669),(1455,1261038134381191188),(1456,8855139778500810186773),(1458,99517749108884),(1459,11363577184513824161817),(1460,4685855830930679398425),(1461,1139547611433148648),(1462,1139547611433074881),(1463,15237582613718174720022),(1464,4685909890619016650777),(1465,1153058409173934249),(1466,6715317487940734992405),(1467,7822122132367738052740),(1468,864776896871931929),(1469,1720444882952634419),(1470,13208440776058035019846),(1471,2064609),(1472,1751936540138848260),(1473,26297162157928486757777430),(1474,6937193211099269804917620864696407),(1477,102767992528900091460362322),(1478,27808430166941764950343700),(1479,1026924081684324520),(1480,77380661434325182239228052),(1481,14093884496544566927454),(1482,3137895),(1484,139650863194285),(1485,117657945956485),(1486,1117010917370028164),(1487,869298644079460514),(1488,9076870067985174544455),(1489,3136239256746529595414),(1490,314470321470415540720478142508),(1492,116010624778388),(1493,13171484235866900856880),(1496,3210116310531607797785),(1497,10551960984264655446030),(1498,1153058410315161769),(1499,8560329705972250837161),(1500,9445602264932722991264),(1502,9445881510650816422063),(1503,9335137974922383736992),(1504,1724930340168572950),(1505,1148524020133937318),(1506,103366240837765),(1507,9445872513900143747260),(1508,8855473099851636269140),(1511,8560320698771720708229),(1512,124807187701924),(1513,124806717800596),(1514,9445818464106740195504),(1515,1153027618216861757),(1516,77380661434328480908484770),(1517,1031445275242807444),(1518,1144019871287713966),(1519,1108016912255041711),(1520,9445881522744773197999),(1521,1107986125795221654),(1524,13208364209916567396390),(1525,1040435979809628310),(1526,76775866208404963610247316),(1528,1148557008100139191),(1529,633902378470167539337880051891),(1531,1107986125593821247),(1533,136904499298328),(1534,4686022481711024578582),(1535,136904499298400),(1538,136901412257846),(1539,140204444549345),(1540,103366241173637),(1541,16644120592),(1542,633902378211998707192077582498),(1543,1396163717603188774),(1545,1747442840008957956),(1546,262468981064678267941168398340),(1547,27808430103891370167156756),(1548,1080994217999442085),(1549,77380587620358628872519861),(1550,15384967400829514850324),(1551,9445881522749001416894),(1554,123314603042287727034376258),(1555,111225344864159682825683021),(1556,1585320401255964704),(1557,1396163717401862163),(1558,1396149973036507155),(1559,1531277205727518788),(1560,1720444884026662967),(1561,12987079838376621940768),(1562,9408979020803647135934),(1563,1261054627055607827),(1564,1080994217999442092),(1565,314466089898014508338383159316),(1566,9408956492909435797708),(1567,77380661434360918649176254),(1568,27808430076882417256439828),(1569,1153060607593251003),(1570,9445872513899875115196),(1571,77380661434360918649061564),(1572,77380661434360918514974908),(1573,175926222905361),(1574,1153060607526084765),(1575,8560329682331811217544),(1576,9408979023552426025150),(1577,12987016787981436035104),(1578,1396185707164639257),(1579,1603340298196131876),(1581,1148557009039663292),(1583,1135025315879510148),(1584,106115557138460),(1585,1139516820879220884),(1586,214020291254243630300654520572190951057104303491694596),(1587,9334921796642577686697),(1588,210015244607582),(1590,29319919505400515398934548),(1591,2150190460839210870385628521054212),(1592,5030609565318356078354382596522118),(1594,1144050650633117751),(1595,76775645023141753464889494),(1596,115465402853049207104331808),(1597,66498779337639292866560134),(1599,1720480069539807326),(1600,572017632325673008),(1601,1720444884026376251),(1602,9408979020801700700329),(1603,1148557009375428796),(1604,19647332235249081641074710),(1605,74357830281905344559374511),(1606,1148557009375109293),(1607,981902380337037398),(1608,9445602263833748308143),(1610,3468280650073100206105),(1611,1139540462862303419),(1612,15827729787694776238094),(1613,1720506457818873950),(1615,9445872508951535780027),(1616,1585320401323024416),(1619,7859128224801036189853),(1621,981897982156251301),(1622,2941239),(1623,122408425186410819356295234),(1624,1265545583842869270),(1625,38386973864499874327928857),(1627,1148557009912430780),(1628,29319587351400703724855321),(1629,12617949347),(1631,29319919473846178935898120),(1632,869294244891959444),(1633,7859209291242790887558),(1634,29319919527918515347783700),(1635,15384998935374231478297),(1636,1080995317645164735),(1639,5192923331759285186911614091829302),(1640,9445881522748665798861),(1641,631425893781140035533712720034),(1642,77078356160951919358419106),(1643,38386973832971928358617110),(1645,1396151622304153625),(1646,77380587633858430155210914),(1647,3456759802610970293228846808983953707041439748),(1648,1585320400517718048),(1651,12544240884268098854917),(1652,981902380739747991),(1654,846776247694631065),(1655,1035950524204638342),(1656,77380661434355418943291554),(1657,9445872513900143747292),(1658,1927610466885681214),(1659,5192923329041194566386265514852509),(1660,29319919527919614859411478),(1661,1540298698834763798),(1662,13135149190774271000644),(1664,29319919505400513654079508),(1665,28412966877236173258014740),(1668,14093884491596093464641),(1669,1585320401457250329),(1670,37178048044889095121666070),(1671,1031432078955454612),(1674,140754200436967),(1675,136349240860804),(1676,12618527801903621529622),(1677,123314344747336099095494722),(1678,1153060607123431581),(1679,1148557007496159389),(1680,1121527164602982497),(1681,14093884491595489370191),(1682,77380661434330680401559725),(1684,1148557009912316094),(1685,11363649242107861958661),(1690,13134590746619634556964),(1691,29319919527921814218211350),(1693,3579051193653321211926),(1695,10330415389651731947542),(1696,10330613566177009647636),(1697,1878139039900123186),(1698,1441187618577842208),(1699,26297272838392927807053849),(1700,12544222866020157857817),(1701,103670074941846170930438166),(1702,1153058409979240617),(1704,1148557009375502556),(1705,1040432131183288470),(1709,1031427680908943508),(1710,9445881521099398504670),(1711,1071984270166999255),(1713,9445872513898734166173),(1714,9335178530960543547549),(1715,1139547611433148585),(1716,62871263855893024783581320),(1718,38386973864503722820165657),(1720,11843246591219194896409),(1721,1585320401457348633),(1722,1950128461331210265),(1723,1080994217999245484),(1725,1031424932129874068),(1726,2547999),(1727,15237433991081509568534),(1729,9335137996365948010660),(1732,77380144857964063808102545),(1733,12987016787982039588881),(1735,11806208975238779346969),(1736,1441221704109490201),(1737,1441187618913443865),(1738,1950106471769759794),(1741,1071984270166909094),(1742,11437553318590417379350),(1743,93696436884977388666396697),(1747,981901280825409620),(1748,1144046262788145329),(1751,9224480048822248685746),(1752,1040435979809603750),(1753,3579091735399373381661),(1754,9408911461862038323398),(1755,2576128490155799620174094440783916),(1757,1040457421293019305),(1758,76473265944715673285705885),(1760,981897982155882520),(1761,15237433991081979469849),(1763,9187509969790390550692),(1764,1261037034668236822),(1765,115465033918153988346724374),(1766,945889557857517472536567668758),(1769,8153884266779054882836),(1770,8560158537849188262024),(1771,9445872508950931742893),(1772,140754200477865),(1773,140754199961769),(1774,12617996332616565071891),(1776,990909030104359060),(1777,66498779337645340180627590),(1778,1720444884026613847),(1779,1540281106178916377),(1780,30830486412040401280090116),(1781,1022438075987951764),(1782,1261043631469543432),(1783,1261055728781828104),(1784,1585320401457225760),(1788,1157562007659872340),(1789,1139547611097129129),(1790,1724914395572043808),(1791,8276094660117651752209828521984032),(1792,30830043577577798159613956),(1793,12876304794493026664514),(1794,2150165702038314504837535380291612),(1797,38387564200851427920691238),(1798,2435051291319650533380),(1800,1153058409374793782),(1801,32038674285319895036256262),(1802,314466089824205014045408100372),(1803,29319808824936074953621524),(1805,28412966877248818111520788),(1806,1008926177124515936),(1807,633901773896662857965731487906),(1808,262470492037476332790507159556),(1816,1044931881915957381),(1817,1153060608667254963),(1818,4685855830930679373849),(1819,1071983716921057446),(1820,3468379745756368805908),(1821,3468379745758583398420),(1825,11437373172956055117849),(1826,77380587593330983257538729),(1827,1071983720276615337),(1832,56829324605287432133439569433671221335),(1834,1135006072345108501),(1835,1107989974220185766),(1838,12148039828),(1839,15089914069593136472110),(1840,11806353092076257017881),(1842,135802303979684),(1843,138553498263639),(1844,9408978994411810865312),(1845,6715425574331791884309),(1848,14905446628856040955950),(1849,8264952076524132671509),(1850,77078356138432821441503394),(1851,13134550211474074664996),(1853,8855247886883912065045),(1854,810733705034899477),(1855,1040435979809603753),(1857,1040457421158785193),(1858,9076761955202617335960),(1860,9372026980360896454806),(1863,1085469776657326242),(1865,1261055727976554521),(1867,1031427681043259561),(1870,633902378470275643323539177662),(1871,846777347407716521),(1872,12987016787982039916561),(1875,77380587633858429484122274),(1880,1932095923027591238),(1881,77380587377136757714043042),(1883,77380661380311127124451497),(1884,945855709890058257017306857524),(1885,628950011267387356729242230805),(1886,1040432131384615062),(1887,1040440377856041110),(1891,8449478080004202184840),(1893,15089819494548301324294),(1897,824251651481321574),(1898,5152341178370962201361576002699430),(1899,1116978479696093205),(1900,8264843990133075779605),(1901,609136625549358419929361334407),(1905,136354475008087),(1906,9371648634557662142485),(1910,9372053975570247237780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26120d9c1310739 0x243c0da811d0172 0x14cc13c81fd0752 0x2354529807507da) (w 0x2e62d088b310b2 0x7f44c2863f121d 0x1d473483ed036a 0x168405c89b711aa)) (q (w 0x200c42c83350366 0xd1c43d80dd1166 0x4c4028834111e6 0x97c6d989848173) (w 0x21ec47980b90dde 0xd041a3813108f2 0x9dc0e3405180a2 0x6ce76a859a8173))) (q (q (w 0x6d64d1852102f9 0x1c243e0805b00f5 0x15406b8115036a 0xddc1f6407b9346) (w 0x4bc05d805b1b62 0x1cb44628e890276 0x1ac43de856105c2 0x20c46e989c1015e)) (q (w 0x6dc087853310f6 0x8144c281890362 0x1ec48787171386 0x252409b84ab0d66) (w 0x35c16581311166 0x5f2057c5b700a2 0x243c384817d8a46 0x26dc0f68473131e)))) (q (q (q (w 0x12ac46a8055015e 0x22cc4d18051026e 0x112057c1311332 0x268c0288045822a) (w 0x36c20dac1311292 0xafc1028c6706f6 0x6dc0da890e836f 0x23cc46a81311166)) (q (w 0x2be0988999015e 0x200c1a2816d0aad 0x243c14d8d16836b 0x294c03d83ed1c62) (w 0x26dc46a85b7168a 0xcd41a088f3036a 0x22cc02880af068a 0x243a03dc1311332))) (q (q (w 0x2be08181151d12 0x1a2410286430d29 0x35c2b28709121e 0x15437789851166) (w 0x1ef439685b71346 0x1b6c46a80af095e 0xcc20e3c4790dda 0x2bc0e388f3036e)) (q (w 0x25244d1805111aa 0x97c36d86ed1166 0x4c44cc807b0262 0x6de2dd835080f7) (w 0x1ab20e3c1891c71 0x13ac3da857d1a86 0xad450689c11652 0x7b606b8479022a))))) (q (q (q (q (w 0x7b448781c71385 0x4c44d180551166 0x71e299805101ae 0x243a0f6cc6706f5) (w 0xaac1d181ed008a 0xd44c785a3135e 0x252402881c711e6 0x268c46a80551166)) (q (w 0x4543f040458262 0x5f64d1817d038f 0x32144c785a3135d 0x243c0be88f3006a) (w 0x1144db869908e6 0x4dc25588d500aa 0x4c445989a300a2 0x261434b8050806b))) (q (q (w 0x4c403d80350dde 0x14459888a2806b 0x4c41a0834710f6 0x6240818d02808b) (w 0x71c48789c31542 0x5f4597407b9166 0x26dc34c816d00f6 0x22cc4018345008a)) (q (w 0x23cc02883471662 0xd446a81310682 0x2d644c240458262 0x23cc02286ef04be) (w 0xd41a3834110f6 0xd6028813108f2 0xa92022c4f51989 0x17bc75b4051993e)))) (q (q (q (w 0x5f63968e9280f7 0x1a0411e8b450ba1 0x4c401a8928838f 0x4c62f7823c806b) (w 0x19ac34e8c8b0d62 0x1a2406441ed8d5a 0x97e139864a8193 0x29f41a7861719e1)) (q (w 0x97e13d825e8537 0x1b32198caa516f5 0x33c4551861502de 0x28fc35685ef0bda) (w 0x1a1436b86991166 0xfdc125865282df 0x16e42b880370ae6 0xe6e0f9882686a3))) (q (q (w 0x232c45e87b90f29 0xfde46a839d899a 0x33c2246c509148d 0x188437c45078c3a) (w 0x151e5d58d348a5f 0xd22abc60715f1 0x1a7427f456580da 0x15f62ef863489ff)) (q (w 0x17f42ff8d2110a1 0x17360d38e1a8b73 0x29f435684ff0d61 0x14be40a852e89ff) (w 0x335a2e8c2871ce1 0x1c8a31ac19b0e82 0x20c21b463b9b86 0x17c41e3851108de)))))) (q (q (q (q (q (w 0x10de0c98a088107 0xb52198c3311641 0x18fe15a83611476 0x6fa25bc537096d) (w 0x1a1c02141bf857e 0xf7e03983de8087 0x3052320c1cf0e91 0x11fc6f346438762)) (q (w 0x192e1d78de88c8f 0x293a33ec1cd1d09 0x1b8455c46959cba 0x66629481988d2f) (w 0xa6a35fccbb13e9 0x66c66b429b8dae 0x1bce1d68aee8dc3 0x2fca1edc3af07b5))) (q (q (w 0x16dc5db4709857e 0x10362e7840c8e2f 0xb822e7c3af18dd 0x4345d142e18dda) (w 0x1d060fa88fa8e63 0x137a3a4c47f1c2d 0x1b6c23944df9cba 0x151e2d1854688e7)) (q (w 0x10821d7c3af0889 0xd34583442198ae 0xfe41ad85f6888b 0xb0411e842d07f6) (w 0x2412a81ef1976 0x19d4254856f18f6 0x143c172866f0d5e 0x7be1a680f905d6)))) (q (q (q (w 0xeba09ac10f0269 0x16d450243af98d2 0x15be33d85ac87f3 0x134c46589f91079) (w 0x2daa2d6c035099a 0xd5473047518b8a 0x2ac40a3867c8f17 0x32da0a3c2ed16a2)) (q (w 0x334c5ec8aa30be6 0x1b545f08053028e 0x14e15f867f0596 0x13ac27a8a83106d) (w 0x19f609b8794828f 0x192a3cac5b31571 0xbdc1ed443b8876 0xef4391852b13b2))) (q (q (w 0x242c4f18e1b0886 0x4541b0819d1a8e 0x25f4402887485ef 0x171c3728e108f33) (w 0x26244fc885c8f73 0x134c01a87a90daa 0x1b9c2a187428f53 0x23da3a1c5ad0f52)) (q (w 0x172c60380351762 0x133407789888f53 0x1d0c55388f7056a 0x1d0e01a85ad0b96) (w 0x1ab4358869d0261 0x1864328413194fa 0x2ae4602461988d2 0x2fda3e0c5430dce))))) (q (q (q (q (w 0x18a411e86bd058a 0x88c2a9829f0526 0x2c0c03987c5102e 0x5144e0882113ae) (w 0x1acc1028e890206 0x23b40198521110e 0x43c5e0414591e2 0x2d1a3ecc5211a12)) (q (w 0x1f7440d82d700e6 0x1c443e288171d42 0x27043de89d71606 0x1acc1028e890206) (w 0x1c323eec8570a42 0x320440b862f0f9a 0x1f7442885ff1a12 0x214c2f28dfb10ae))) (q (q (w 0x172c01a867f09a6 0x16642b281790aca 0x1d0c2d685651412 0x15942cc87430962) (w 0x271c09741798e86 0x16667448b13088a 0x152c27a871f1989 0x15842d1899d0b32)) (q (w 0xcc4d98099034e 0x26ac3dc89131312 0xe2c23c84ab0922 0x172c3e08aa70596) (w 0x166204cc137006a 0x13d443c834d1d2e 0x2434744810319f2 0x11e425584910ade)))) (q (q (q (w 0x333c6624743954e 0x1b946fd8d670cc6 0x33a23dcc52108f2 0x36f433b85f70816) (w 0x2a2c13a84eb0d3a 0x4cc1118303198a 0x157c3eec0670406 0x2cfc74b87a103ba)) (q (w 0x1244589834d088a 0x19fc45784790956 0x11443c47a1857e 0x11e43a1890d0f42) (w 0xca022c7b90a42 0x154c63486bd0c52 0x275c58187c5102e 0xbfc08183551382))) (q (q (w 0xb2c15f82051d12 0x5344e347438a42 0x11144df87c300ce 0x201443247a1869a) (w 0x124433d87430f42 0x1f0e3dc8035154e 0x12ac24887dd0f9d 0x2c4c15f867f08f2)) (q (w 0x2cfc0ee8cbb088a 0x1f641a68e970abe 0x1f3e01a81a70a42 0x168c66284f510e5) (w 0x1e6629084790f32 0x79435283fb0af1 0x21da3ecce97029a 0x1e6400d8cc509ea))))))) (q (q (q (q (q (q (w 0x11e455c87cf0fb2 0xd40d385210596 0x1bc2a283428037 0x241427a814d00ce) (w 0x241c01985a3198a 0x1143e1801b1212 0x4dc55382cb08f2 0xd40d387b90a42)) (q (w 0x52412e81588037 0x13e4058873f09be 0x2704506812f0f7a 0xbfc2998367138e) (w 0x8145cd88710206 0x168c3698b19106a 0x5ac01987d912f6 0x22846fd867f057e))) (q (q (w 0x240c49b835312fe 0x124409b80990036 0x2a9c165838b0956 0x6e01a85cb0f82) (w 0x20144288599106d 0xcc3ec884f0b46 0x1efc4298ab910ae 0xb2c25584911082)) (q (w 0x168c0194045954e 0xc6c26980448133 0x172c00d8a09154e 0x6e2d68179006a) (w 0x2e342a584eb1505 0x2d6c34686630e6a 0x11655384cd1312 0xd3422289bf0f3d)))) (q (q (q (w 0xf6c01c87350a96 0x52626689891356 0x19c037807705cd 0x5340f282b300e6) (w 0x168c2c1899305ea 0x1f440228c530292 0x1cb4221851913b2 0x35044f28e1b0e46)) (q (w 0x11e409b8115034e 0x26ac019801b05da 0x2a9c26689890596 0x16b401a85cb02f2) (w 0x16b42e58aa70636 0x1de1f08400808b 0xf443fc8a1b1c39 0xd3422289bf189a))) (q (q (w 0x2e3422186b48293 0x6744858d471c36 0x12445ff814910e2 0xd84176849708f2) (w 0x359c3318e1f12fe 0x17e426688a10b96 0x5263728115006a 0x19940a481e50c1d)) (q (w 0x2c6443841499ace 0x25ec2d1897d05ee 0xb2c4bf80330922 0x45401a85f91306) (w 0x19c03782ac82b3 0x13340a48159029a 0x17e417685cb154e 0x28ba0a4c115006a))))) (q (q (q (q (w 0x1ce424884d3100a 0x19c037824482b3 0x534320844b02d7 0x150c2e58aa702b2) (w 0x285c4284159806a 0x213c01985a3100a 0x189c165849110a6 0x5aa122caa709a6)) (q (w 0x564122814d00ea 0xd42a185cb154e 0x6c02281491412 0xeaa00dc5ad02f2) (w 0x33d2022c6ab110a 0x1bec38e8b0306ca 0xf4c3f385fd0a42 0x203c2d28597136e))) (q (q (w 0x268c2bd82051172 0x26120a4c6270b42 0x6c42c803513f2 0xd403689b682b3) (w 0x5ae00d885900db 0x5e600d856510b1 0x2a8c60685171c75 0x22cc0bc89b70d0a)) (q (w 0x18e42d0847109d2 0xd43758bb1121e 0x21641fb81591346 0x307a0bcc01b11e6) (w 0x95c71d8aa30a2e 0x2e342758a470d52 0x2ec44878437021e 0x5ac34c86810db2)))) (q (q (q (w 0x150c01a88b308f2 0x6c479885902b2 0x1b600d806c82d7 0x307c1e1838309fd) (w 0x145c296853109d6 0x43c71d8685171a 0x1b645d8890f086e 0x26642d1898f00da)) (q (w 0x18e4459847902d6 0x5642a189a3006a 0x26bc479885907ee 0x1aba036c01b02f2) (w 0x164c06441598cd6 0x1a241028ebf0292 0xefc2e740c98b42 0x28b43db849b15e6))) (q (q (w 0x2e9435e88111026 0x40c08b80c91332 0x268c31c894904de 0xc7c192874906ce) (w 0x66c66284f30002 0x3264db853308f2 0x266474481030e75 0x261406489af0b46)) (q (w 0x268c01a863911e6 0x133c1fb801b121e 0x75431b40c980da 0xc94275817b0dee) (w 0x1fac61d831d063e 0x268c4c2819b0002 0x243c1b385330716 0x3244c783f700da)))))) (q (q (q (q (q (w 0x23cc01a89b70962 0x133c03640c98036 0xa6c0b740c98192 0x6b42a641179166) (w 0x28b408187c71622 0x21ec27a8b15141a 0x23cc4598479022e 0x148c4d186390b42)) (q (w 0x243c01a89850336 0x32436b83f70036 0x31c40d58aba8293 0x81403a807d10f6) (w 0x168c4cc8db3118a 0x11e44878149135e 0x168403688f30716 0x268c01a83f70c72))) (q (q (w 0x6c4c285230192 0x2a640a4416b8ac2 0xd447989850a46 0x1f422641498036) (w 0x268c31c85a100ea 0x5244d78179806a 0x2a64487816b131e 0x23cc03689850a46)) (q (w 0x32400d803507ee 0x21ea036c06d099e 0x26dc0368943100a 0x261426a80350036) (w 0x6c48784910956 0x52600d88d48193 0x40439685d915d5 0x283425784eb0f7a)))) (q (q (q (w 0x1b400d88b308f2 0x243c0a487ff0b92 0x40600d88590192 0x4020b5c19310b1) (w 0x26dc01a816b0a66 0x40606484cf0036 0x5ee30285ff0c95 0x1af419083290aad)) (q (w 0x13c43c388170726 0x28343de8b0309f2 0x6742998479095e 0x36c41aa859910f6) (w 0x266405782050432 0x52431c85a10b46 0x25244d184910956 0x243c15f89b7006a))) (q (q (w 0x216408089af00da 0x2352057c5610036 0x2bc487806d011e 0x2be06484cf0036) (w 0x2c1c35f835b1295 0xa5a064c34d137e 0x4061a689bf160e 0x2be057801b18e9)) (q (w 0x33c20d6ccad0b15 0x1b5c459816f1cea 0x184c506416f991a 0x243c08e86d70d32) (w 0x6c03680af02de 0x8660b784fa83ab 0x26bc71d81d50659 0x242a0eac01b006a))))) (q (q (q (q (w 0x133c42c856903ae 0x2344301887b131e 0x14c41af8523130a 0x11e410c81d50a5a) (w 0x1b5c34c88b31292 0x2bc4d7816f121e 0x268c01a88d500da 0x311451f416f8036)) (q (w 0x75e0ce813c83ab 0xe0c5518aeb1d3d 0x168c4cc820505fe 0x22cc15f8685011e) (w 0xd431c84fb011f 0x6c03680af1346 0x33b415980ee848b 0x283427a887b069a))) (q (q (w 0x23c48785cd10b2 0x2bc4d180350c72 0x524122801b00da 0x291a14bc52302de) (w 0x11e42b484eb0d82 0xd7c34c8ab7048a 0x268c31c808f121e 0x10dc036816f0292)) (q (w 0xa5c05789850db2 0xa5c50380350036 0x1b619883908037 0x2a7c057c0d110c1) (w 0x13d467c41498182 0x52442e88370a42 0x5260608a9f08f2 0x5240d081a7106d)))) (q (q (q (w 0x17e20a4c1031db2 0x17e446c40e181c2 0x2194070887e82df 0x38606880d5092e) (w 0x4541a4865d1705 0x22fc08a816e848b 0x2fb20b7c83d006a 0x30433f8a9f0292)) (q (w 0x232c0b780350716 0x2354269801b073a 0x1b543ca80528293 0x2a0c275848e80a7) (w 0x20f445f80d110c2 0x6c23c84ab00a6 0x1b541fb80350d32 0xc42029c67d0292))) (q (q (w 0x5260d484651522 0x4744f6870f0729 0x3bc291819b06be 0x232c02988d482df) (w 0x245c057883c80a7 0xe74029801b0182 0x2ff2029c05309a2 0x14c46a40af821e)) (q (w 0x39846e1877c80a7 0xa5e06b87368353 0xbfc11182c502bd 0x35c14b88f6855b) (w 0x18404984e2852f 0x2e04397871502ba 0x2ecc0c1803f166a 0x1dd439f8def181e)))))))) (q (q (q (q (q (q (q (w 0xaec3de87230f8a 0xd7c07784af1b86 0x11e436a8ab91cd6 0xd40cd8e7d02c6) (w 0x31c06a8e730a46 0xcc2d088df021e 0x6c06b88ed00a6 0x18bc3148a4a80c3)) (q (w 0x39ec42e863506ce 0x16847358dfb154e 0x179406680df1532 0x14c4228853107e) (w 0x39cc29180350336 0x205c75c40938036 0x4e41b381451cf6 0xa5c47b867f1bf6))) (q (q (w 0xd40cd838b00c2 0xcc2d08e730a46 0x24c06b88ed00a6 0x2b2c3d440618036) (w 0xcc2d08ab91cd6 0x14c00d80d711da 0x2902049c0610dce 0xd442985e50b42)) (q (w 0x39ac258809300a6 0x20fc2f285a11572 0x184373809310a6 0x134c00d8053006a) (w 0x217475d891280c3 0x2dd41a68a508127 0x31e0608dfb0ea2 0x243442b8a9f16c1)))) (q (q (q (w 0x1cc41740cd8182 0x88c7508a870e86 0x9d43e288170336 0xbfc4eb8b0306aa) (w 0x40c0fe8521095e 0x2a7c5f68aeb1db2 0x11e433f8a89057e 0xe2c00d80c11cba)) (q (w 0x14c0308aa7006a 0x79404c890481df 0xd343d082eb120e 0x3340778b751212) (w 0x3042488093018e 0x172c55382cb0036 0x1af2049c05300c2 0x1d8c26b857f0152))) (q (q (w 0x8342c68dc10342 0xd844298a2f028e 0x3845fd86190a42 0x7947478ed91dca) (w 0xb9c19c834d15d6 0x198c3348a511c3e 0x124437287510ade 0x30472e82cb08f2)) (q (w 0xd42e58aa70036 0xbb424b805300c2 0x168c4ce40998126 0x1e7c0f289c71326) (w 0x111401989bf05d6 0x3b944d589b3069a 0xb2c00d80c10922 0x2a60298061154e))))) (q (q (q (q (w 0x31e42b8b0f1305 0x27cc08f817b0d79 0x13d43e28cf90ec6 0x20dc06d8b2b0342) (w 0xd8423c80a7088a 0x29e01a8b0f0a42 0x29c0f284d90fdd 0x2c3c42883f903c6)) (q (w 0x6c0608e5d0922 0x18401a85cb154e 0x356c58c40a780a6 0x29c76c897d069a) (w 0x31c00d80c10922 0x172c0308aa70152 0xd4049809900a6 0x25ec587884e814f))) (q (q (w 0xf2c03383b2819b 0x38668788e1029a 0x17544bf823710a5 0x38406685a302ca) (w 0x26405480c7014e 0x6c0608e5d0596 0x14c03080350b96 0x18626684d30126)) (q (w 0x261401a81170719 0x18400d80dd10f6 0x21644d1808c8127 0x26144db852101ae) (w 0x24c4db826f011b 0x268c02980351292 0x18400d88f3130a 0x6ac55e89988127)))) (q (q (q (w 0x1f44c784350b46 0xd41c580c102f2 0x26144d180550b42 0x216403a80dd10f6) (w 0x26bc029801b01ae 0x261401a838d00c2 0x1cea03ec06111e6 0x23cc049807d011a)) (q (w 0x268c02980350036 0x135203ec061130a 0x1824045408d8922 0x1b5c5c8890f011a) (w 0x261401a84ab0432 0x1542d080e10c4e 0x1f403088b31346 0x22e00d80c100a6))) (q (q (w 0x3b5c5878a9f121d 0x18400d80c110b2 0x3a3c0fe8222811b 0x24e544833915d6) (w 0x125438383bd075d 0x33e451689f3023e 0x13d43e387c50ec6 0x36c0658b2b0342)) (q (w 0x243c1b080c910f6 0x148404680750126 0x3844c7808b136e 0x252400d80c108f2) (w 0x1542d080351166 0x1844c289a300a6 0xa1c3aa408b80fa 0x38dc172408d8516)))))) (q (q (q (q (q (w 0xd3408082010c3a 0x24e45980e10d2a 0x5ec48783610d79 0x40c02489f31d7a) (w 0x2cac3b18cf90f8a 0x68423c89b70a42 0x2bac35f404989ea 0x12404785808133)) (q (w 0x21ec06d80cb09ea 0x263c2d189990126 0x1f404589af01c2 0x6c06084790922) (w 0x1542d080351166 0x1844c289a300a6 0x23cc06b82d2806b 0x12601a80610036))) (q (q (w 0x243c4db82b30471 0xd3454f848d05ca 0xd4030801b0182 0x150c50440498092) (w 0x12443d80d1006a 0x166a00dc01b00c2 0x19cc18040359046 0x1ec55140498cca)) (q (w 0x22e2029c6d7115a 0x1af2029c053039e 0x19cc2fe830706aa 0xf4c081859b0a82) (w 0x275c4f98af3095e 0x354a02ac5210d12 0x310c11e40618206 0x3c1dc407b95d6)))) (q (q (q (w 0x1ab203ec0150032 0xb140e3408b8cd6 0x8145518db10ce6 0x24e13f8ada811f) (w 0x29e36f810f13cd 0x2a600d859111a9 0x271435b8c790fd9 0x1f4440c8df118d2)) (q (w 0x4f2063c3b10cae 0x7643b440c99396 0x12b2065c77905b6 0x1e443ab845909b6) (w 0x136c08984ae819b 0xd42066c757019a 0x36e2ae86e50bd2 0x4f2070c37d1029))) (q (q (w 0x4062a980ef860a 0x45e0ca8523021e 0x4e637485b3162d 0x26120a2c1b51415) (w 0x224c4f84147898a 0x7142a941658d32 0x16002883682f3 0x5ee1c885d10729)) (q (w 0x1ddc1d541838ab2 0x33473841ab874a 0x37c42a982d50c0e 0x27b43d58d230a9e) (w 0x275c4f980550fa2 0x1c94391872d151a 0x3a242908103027a 0x69c553896112ce))))) (q (q (q (q (w 0x255c48c85b51bf6 0x15ec497895d12c6 0x2ae2066c2050036 0x3b4c05941b58b6a) (w 0x2ce102857b1156 0x4f439687d11441 0x13ac2878b79021e 0x1863378060838b)) (q (w 0x1c8c4eb89f31101 0x24a44db81a7027a 0x148c34c8061036a 0x814344808b0d5a) (w 0x38c412a81f080c3 0x372c4db408b843a 0x189c23f80c6838f 0x26dc37b8521095e))) (q (q (w 0xf1444240c79252 0x1cc2db8401043e 0xb5c4188dbb03a2 0x27b422d846507a6) (w 0x26bc291870d13a2 0x31c34c80530d5e 0x1c8c39689d70fa2 0x24a40d3810f027a)) (q (w 0x15ec0e280610992 0x18605480cd040a 0x31e280850b100d 0x71616a865f014d) (w 0x7120e7c2750479 0xc7426489290a46 0x18605480cd00c2 0x1324106c6df1251)))) (q (q (q (w 0x33403087670e56 0x13244c240618152 0x27f405480cd00c2 0x17f43d540618036) (w 0x1f142a089d713e6 0x1484507855307a6 0x86626488fe819b 0x186030890f0036)) (q (w 0x71211cc6e70369 0x71609e8725151a 0x14c18e8d91136d 0x14e459868903da) (w 0x291c3478b33136d 0x6c4b185050d5a 0x1b3428b81c483db 0x2544db83550d32))) (q (q (w 0x1e140f6831d1b22 0x64c391872b13e6 0x24a4344810f0dbe 0x1c8a0e2c23911e6) (w 0x14cc36f80a7127a 0x71436c89b706ce 0x23fa053c2391252 0x184053890f098e)) (q (w 0x6d2030c0a90036 0xb8432940a78dd2 0x302c6ea41c58556 0x7144d784651062) (w 0x11cc4db80cd08b6 0x29c45982050956 0x6e403983ec838b 0x270c0e28347066a))))))) (q (q (q (q (q (q (w 0x29c4c288b3040a 0x88c2328c0a838b 0x289c58e89af019a 0x1a241c581c50dda) (w 0x29c4c288b3040a 0x261408781950b6e 0x258c26280a7038b 0x26a053c01b014e)) (q (w 0x29c48781ed8dd2 0x1562030c0a900c2 0x13ac51040a78516 0x954127821e8153) (w 0x15042178b8484df 0x271435b83550bfa 0x1a2429080550cae 0x203a02ac9f313ae))) (q (q (w 0x391a14bc3b9076a 0x94411e40938126 0x32e73880ca84a3 0xb4e19083290ea5) (w 0x29e1c880a7072d 0xb86191832b0ea5 0x15aa17bc1950279 0x89c7384301804a)) (q (w 0x33ea0c1c183014e 0x36c2182cb330a66 0x17f41aa859f0ce6 0x12cc3d589c507a6) (w 0x1a244eb89f3095e 0x17f45d084ac860f 0x280a18dc6bd138a 0x3802030c01b00c2)))) (q (q (q (w 0xe6c3d5432d8902 0x2462198c5d71afe 0xcb21a4c929098e 0x370c6bf84af06e2) (w 0x454176849713ae 0xd464ec880a865b 0xc9416d8241072d 0x1c8c4ec89388483)) (q (w 0xcc21a9c0610dbe 0x148408a89d713e6 0x6c1a989fe8663 0xd960a3896286a7) (w 0x6c2a186ef0136 0x261408a82f6871b 0x34ac19642f7871a 0x175c2d5804b131e))) (q (q (w 0x2a344eb83311afe 0x148417b87250e46 0xad408a857b130a 0x276c72142f7871a) (w 0x20540cf8355027a 0x21ec28280c7130a 0x26dc3408d1f028a 0x22cc4b182f7144e)) (q (w 0x4541a9838b03da 0x293217bc0610036 0x27f2196c35f0326 0x235417bc01b05ee) (w 0xbdc00d85908663 0x106453442f78662 0x21742908a428663 0x18fa1a9c68f0d32))))) (q (q (q (q (w 0x21621c6c3250516 0x131c424439b85ee 0x2d34579439d8036 0x150470083d31a56) (w 0x30ac08f81f304d6 0x125c2bd8d9d15da 0x17f41b082b505da 0xc74193800484d7)) (q (w 0x1db454682d5000b 0x17f4690884f04d6 0xad41a989c50d7a 0x6c42483610a42) (w 0x1dd449c43538b6a 0x20f442183531032 0x20fc1cd839d109a 0x1c121a9c06105ee))) (q (q (w 0x34ac6e6811f0232 0x1db43b98a8d1606 0xe343a9884f04d6 0x1af434986070b72) (w 0xbb424b8a43138a 0xd8429082b510a6 0x365440c41198b6a 0x210c42682b50232)) (q (w 0xd4c372883d10ae 0x1841cd839d107e 0x7b441e411985ee 0xbdc1cd8119023f) (w 0x9ae28787448233 0x1416a83510ec1 0x1a6441f82b51086 0x217400d88490daa)))) (q (q (q (w 0xbdc1cd80610232 0x1617b839b023e 0x814100813110c9 0x378440740618396) (w 0x4662db866b0cda 0x19bc3478c9b1ca1 0x275c4f98c7f0cd6 0x11dc01a411f8d1e)) (q (w 0x10b42548deb0b6e 0xd628786a9112a 0x105c00a80190765 0x258a0e5c3cf079a) (w 0xd460a382f78036 0x47c02a85ab0069 0x275c2908689040a 0x11fc34880ae806b))) (q (q (w 0x154c0c1845d0eae 0x69c3be87c51be2 0x21ec49489af006a 0x148448789a31292) (w 0x47e1028054806b 0x1842f482950115 0x21942878cf70262 0x14a030c5b11116)) (q (w 0x1df443d89290a1e 0xd42d88061023e 0xd4400280cf0182 0xd600d896311aa) (w 0xd435984c50ded 0x1bac4c2405385ee 0x1aba029c03500a6 0x165c030ca7d0c7a)))))) (q (q (q (q (q (w 0x47e33686710452 0xfbc53680610a81 0x143c08f84a90232 0x1a2410288b310f6) (w 0x33c060890f0b62 0x258c35985430dee 0xd402988d50036 0x6c40d54035800a)) (q (w 0x1ab408c88d480a7 0x258c43d83470a1e 0x33c060801b121e 0x2352030c035000a) (w 0x184377890f038a 0xc1201ac8f3006a 0x1dd440c87731606 0x4546e640619b3a))) (q (q (w 0x1dd440c81c68233 0x4543598e4313d6 0x13144c283730a42 0x14a08fc01b12c6) (w 0xd2029c3470dde 0x2ae201ac8f3023e 0xd2059c5b50166 0xa0c3c5411f8992)) (q (w 0x16c4148223055a 0x1c8c3e281411d42 0x40c29081a70efa 0x2cc6fc895700aa) (w 0x226455c8239040a 0x6c08f88ff1232 0xd40f685b50cf6 0x6c08f88c680ab)))) (q (q (q (w 0x18448e405580aa 0x154465811503da 0x47e01a84c7006a 0x36746a5876f157d) (w 0x27fa0c1c52106c2 0x4540c1801b03da 0xd400d811f0b22 0x1841a4411f80aa)) (q (w 0x231c00d811503da 0x6c02a803512ae 0x7b44634061823e 0xd403081831232) (w 0x6c08f8055022a 0xd400d89fc806b 0x594283826a806b 0x6202ac6990a1e))) (q (q (w 0xa6c547406182c2 0x58601a89b6823f 0x17da0b2c0cf10f5 0x1dac53e8d6504de) (w 0x12a45ed83ef078a 0xfec2db850f0d32 0x26b20c1c50f0952 0xf9c1da86c51736)) (q (w 0x19c4243880f0b2e 0x8142db81830cea 0x235445980550d02 0x140b280c10956) (w 0x1044e8418382c2 0x1c8c58181411c1a 0x336c3008dc30ee6 0x45415a852306be))))) (q (q (q (q (w 0x24a40d38183121e 0x59468f8949135e 0x1406280d302c2 0x58600d896306a2) (w 0x370c18e877d1b25 0x145c3568929121e 0x143c68f805506aa 0x1a6436b88ad1aba)) (q (w 0xd445989b710f6 0x258c0b08005019e 0x58626480558036 0x596203840b0a79) (w 0x259c36a81b5118d 0x58400d8055006a 0xc7419689188307 0x1a6400d848d0006))) (q (q (w 0x3a7428181448007 0x390c40583551232 0xad400d88990956 0x154c020843a8357) (w 0x2c0c3e6814113a2 0x148c0d587730e56 0x23fc0018957032a 0x21b436a810f0306)) (q (w 0x15ec00d816112ce 0x31406980cf006a 0xe02a867b000a 0x6c47184c911e6) (w 0x11fc25740058006 0x280a020c52b006b 0x29a2002c0050036 0x40c182405589ee)))) (q (q (q (w 0x38634280e082c3 0x203206cc0d91a55 0xad408a819f019e 0x2a344eb88688307) (w 0x6ae09e87250e46 0x19d417f41b1819e 0x2c9440541b58cce 0x1f920e2c2b5023a)) (q (w 0x8cc1c441c793b2 0x5b40e042298462 0x2ac64a41c1868a 0x8c45ae40ab857a) (w 0x12a405a82c88463 0x143c6b140b58cee 0x8e66bf85488467 0x2e0c17a865b0359))) (q (q (w 0x8f20d6c2450cbe 0x1a741098e8f127e 0x84e2de85e90cd6 0x7240e6834105c5) (w 0x6b608a81ac8393 0x1b7a0e6c417076d 0x1ea122c35f0c76 0x13dc2aa426b9bae)) (q (w 0x27ac20a8abe84df 0x22d2156c373023a 0xda15ec1c70f8a 0x298433583450682) (w 0x278a01bc5e919e6 0x195c3f842c9833e 0xa2c03242f79726 0x9ba032c3970722))))))))) (q (q (q (q (q (q (q (q (w 0x380c27e426f88c2 0x27cc4eb8178860b 0xd2663489aa82f3 0x3092170c2e105a9) (w 0xd462a9854f09de 0x1af21a9c5ff1bc9 0xd742c7438986ea 0xe363ab806505a6)) (q (w 0x1963ab8e7100c9 0x34fa1cdc26f0719 0x314383439d822a 0xf2420043af81a6) (w 0x170c0a643b18b86 0xbde4f982f6876f 0x7663d981d90601 0x2b12180c5c315ad))) (q (q (w 0x304431425f84be 0xf0e3358deb0d5e 0xab20e4c1c9110d 0xf5c25942ad8a66) (w 0x12046ee43c58226 0x8143448e56879b 0x1b943768928879f 0x8dc6a58cfa87b7)) (q (w 0x211bc521022a 0x22ac70843e1864e 0x13044d143f78b6a 0x105656c849887f3) (w 0x25ba20bc0d70279 0x30942a843f987f2 0x9e45dc44198eaa 0x1a6c2058894885f)))) (q (q (q (w 0x197c15c86fc886b 0x17bc1a286b08573 0x238c00d88e4886f 0x110e26689628877) (w 0x13344ba444b898a 0x112e25e844b0036 0x2262226c01b1191 0x6c6d344598036)) (q (w 0x181435e4471991e 0x9424f44738a4a 0x1f4439680d50286 0x36d2246c7c7145a) (w 0x4f21f4c61b07d2 0x6b2010c1410042 0x303a0d6c1f707ae 0xec01f8bb31afa))) (q (q (w 0xfe01f8e20891f 0x4f40a1803d01c5 0x9432144ad99ce 0x50c24f8499007a) (w 0xa1c23344cf827a 0x4a405f44d5850a 0x23fa05fc48b058e 0x309a26cc9010036)) (q (w 0x15bc4b244df88c2 0x13a62d3857489c7 0x4ba271c4e312c1 0x16d462744f18162) (w 0xbe0178ae689f3 0xfde41a86b307ed 0x1afa27dc5c71551 0xcfc07f44fd973e))))) (q (q (q (q (w 0x1a6436b8bc681ff 0x14161b58c8289ff 0xf662c483d90b0d 0x4c00b800d1295) (w 0x227426484588027 0x4e00988b70982 0x68e14681a3072d 0x188a22cc4c11295)) (q (w 0x141e2cd859504f6 0x3a5a295c195082d 0x424706415782ae 0x14b6264894a8213) (w 0x116429684710f39 0x4c204840f0826 0x104e15689b68813 0x1bd222cc00f0811))) (q (q (w 0x13244b344718132 0x13a62ae84e88a5b 0x14c63e888550f8d 0x2872299ccaf0ea5) (w 0xf7400745459a1a 0x12444fe43dd87ca 0x370c3e28a2087cb 0x152e13f823c8a93)) (q (w 0x153628b8a250721 0x23d41f284c10875 0x146c3488b9287cb 0x10ee3c7878d0e9a) (w 0x152a2a8c4070bed 0xc4c329865104ae 0x15d4216802e8a97 0xe8a017c1e70ae6)))) (q (q (q (w 0xf622abc6cb0bba 0x200c028443b8876 0x3bc2aa40518532 0xa660f3830081df) (w 0x23a180c6e31ab9 0x28e40d145658496 0x14a411d456996a6 0x14637680508477)) (q (w 0x15ae34187fd1029 0x15fe36d86831001 0x342a2b5c6db0ad5 0x9ec2cd45818a52) (w 0x1a1c1f1855d0b52 0x384a2c1c61f0c46 0x1a0c3d245878096 0x11d42e48d888b13))) (q (q (w 0x185429c85888b17 0x16361f288f28b13 0xc0a282c50514d1 0x163e34582c70252) (w 0xf2424380eb0951 0x164e2948d7281d7 0x33421d0c3330741 0x9fc56e45958dae)) (q (w 0x166634c86cd19ba 0x1c4406e8ad91629 0x3763e38a2d0fa2 0x1ae0358b9516f9) (w 0x2c4015804f0f2d 0x5e629081788b3f 0x73e189824d039d 0x33c43745a58436)))))) (q (q (q (q (q (w 0x941e045ad9096 0x4140858b348783 0x1a241f389968b73 0x17461898a888b9b) (w 0x2dc2e880bd17d5 0x2a240588bea816f 0x2dc33b83150632 0x2de15f855d0d12)) (q (w 0x7a42b98257167d 0x5c2ae8209047a 0xafc4334209816e 0xba218ac6890412) (w 0x7a60f4857304ae 0xc540f48bdf0479 0x5c05b82090b2e 0x2de15f855d0d12))) (q (q (w 0x1574344820b1db5 0xa5c3c941e9857e 0x15740a780b703d2 0x1e6c1d940b78026) (w 0x7ac20441e98aea 0xfac4cb41e983d2 0x122458542098d12 0x2d9447e8bec8417)) (q (w 0x3d42044257857e 0x6c425431581d2 0x16a405b43199092 0x65e0cb882c816f) (w 0x25d20e5c1cb0ae1 0x14ea1d9c9630036 0x10221f5c4070816 0xbac0f582e50586)))) (q (q (q (w 0x102e009816c83d7 0x2692070c6db01c1 0x4c10b4489867a 0x6de37681b6842f) (w 0x14a109c0130425 0xbb41fb40538a12 0x14260e7854a87ef 0x95a01bc6ed006d)) (q (w 0x45411c42579cba 0x107620e8e048473 0x1522115c22b09a9 0x8ac0e144d58a46) (w 0x6860d0839a8387 0x17341da80bb1b61 0x36ec63b82050126 0x39fa049c0130aba))) (q (q (w 0x2a8c60640bb86f6 0x1bc4346422b8d0a 0xc2c179439b8b8e 0x37f44a0430b861a) (w 0xb52186c19d06c2 0xb5615a82f317ae 0x1cc0a081a51065 0x1bc46a643b580b6)) (q (w 0xd5415486dc8a77 0x362c54383331066 0x13d43e2881710fa 0x270450689d71606) (w 0x19fc45b8167021e 0x59e26689870a42 0x1e74101806707d9 0x19cc16382c5005e))))) (q (q (q (q (w 0x216c72a897702ce 0x134c260815712ca 0x22dc2d189910992 0x1a5c4dc89b10cfe) (w 0x294c38b402f8b42 0x3320abc673058a 0x20cc42d81a508ca 0x317c4bb807300ea)) (q (w 0xa7408183ed1c62 0x39fc05d8d5306ee 0xbc4cd820502ae 0x22dc4d886971372) (w 0xbe26689870b42 0xba066cd0110f9 0x1f440bc402f8a76 0x24420abc7230e5a))) (q (q (w 0x201443e41678962 0x261c06080f102f3 0x35c71c42c796fe 0x235c2e589b487db) (w 0x13cc3c280648963 0x2e34395851f06ba 0x4544f18e1b13c2 0x35c0d3874908f2)) (q (w 0x15265bf8e6680cb 0x2dfc4c389f91255 0x2ed22a5cb4901ae 0x16a61c586791422) (w 0x69441980731ba9 0x16a44dc85211c36 0x45414482f503e6 0x152c0178911056a)))) (q (q (q (w 0x2dfc4c3894d134e 0x35c25888d7136a 0xb522a5c9911692 0x386c3de81890e22) (w 0x26e414485211382 0x24ac48885a9022a 0x152c02c85e516e6 0x261c4a689a71322)) (q (w 0x35c46b89b516fe 0x10bc19942899692 0xaa416ac2230756 0x362c4198073035e) (w 0x13d44eb887d0f8a 0x12c445b8a0d1382 0x148446b8b4901ae 0x2d240878b7f130e))) (q (q (w 0x1640178166885f 0x235c4d889a7085e 0x15246364059936a 0x1644dc86971222) (w 0x12c44da8b7f130e 0x27b202ccb4901ae 0x126c2b18b670a46 0x1c8c5468a2d13ae)) (q (w 0xfdc08184170e4a 0x1942d189111336 0x16449585e5034e 0x25344d389b10512) (w 0x2dfc4c38479116e 0x2d2406b88d7136a 0x26e429083ec80b3 0x2dfc4c381a70e32))))))) (q (q (q (q (q (q (w 0x1645a488d7136a 0x24ac29d805880cb 0x1964da88d700ca 0x6940f982151065) (w 0x4542a48e1b1652 0x1640328911056a 0x261c23c8b4901ae 0xeaa02cc8d716fe)) (q (w 0x1960c4819f18c2 0x1b441dd84690801 0x17ec13d849b0c4a 0x4ec02d8ac51d8e) (w 0xb920b3c2ab116e 0x59c06080d118c2 0x1ed43968a2d00ca 0x11e408a89c10f7a))) (q (q (w 0x26e4290802f1222 0xaac5bf89871162 0xcc2d086f10cf6 0xe6c3348489134e) (w 0x26d402c83e511ae 0x332032c9b5169e 0x102427e80e90182 0x168c4cd8ab50402)) (q (w 0x88c112899103c6 0x20cc03982a91d8e 0x27044eb87c51b16 0x26c4269885b022a) (w 0x26e4488852100ca 0x261c45b88b1005e 0x16844da83e516fe 0x269c46b80590066)))) (q (q (q (w 0x24ac0d3894e805f 0x1965bf8987005e 0x304068869510f9 0x804488811500ca) (w 0x26d41f28223040a 0x235c02c80330b42 0x5bc4954065934e 0xa0c5bf8987005e)) (q (w 0xf3c1c08c4e819b 0x168403280cd1222 0x269c01984d310b6 0x235c1f2809b0dea) (w 0x2dfc01789b500b2 0xf3c3628a9c80cb 0x2c1c5168b8a819b 0xed418e872505ca))) (q (q (w 0x33448881150e02 0x102441982c3051a 0x1bc03383f500e6 0x168423c806500b6) (w 0x69c04d86f51362 0x269c01984d310b6 0x26d446b805907ca 0x2dfc4c3802f1256)) (q (w 0x21f427a813480cb 0x2f442698afd10b6 0x261c23c88b7073e 0x894110827316fe) (w 0x266c2d1899103ca 0x26d41f289b100ca 0x235c02c80330b42 0x8dc4dc40cd934e))))) (q (q (q (q (w 0x2ae45a786791222 0x26d45bf89870d1a 0x235c02c80330b42 0x266c017892b134e) (w 0xc742b4416780ca 0xb0c43e82e309ea 0xd0c18a885b1066 0x19c03a80730812)) (q (w 0x7940b380cd00de 0x1944cd85a31322 0x24ac4d380331362 0xf945bf8987005e) (w 0x1964da88d700b2 0x24ac587807510b5 0x19438c89b9005e 0x2dfc4c389b511ae))) (q (q (w 0x52c0a8825680eb 0x1a4c0e18392819b 0xd9c057878708be 0x1ef427684f30dc2) (w 0x40c18e89c119f2 0x11e44a68eed1512 0x1c644dc85210c4e 0x24ac42d81a700ca)) (q (w 0x3340398833130e 0x2dfc1f2802f0cfe 0x1644d380751222 0x5e203ac8d7136a) (w 0x1e7403a80c101d2 0xbc495806f00ce 0xf9403287191372 0x261c4da805911ae)))) (q (q (q (w 0x29bc43e407596fe 0xd541018e1509ea 0x2dfc4c387c90606 0x235c03287191372) (w 0x1641f282bf0cfe 0x5da057c0c1136a 0x2bf418b8031037a 0x2e641c38401042a)) (q (w 0x116c099820306b6 0x3d42a9879d00ae 0x13d44eb887d0f8a 0x2c467c89c109d6) (w 0x11e445b80af0206 0x19438c89b90a42 0xf9415f867f00ea 0x261c017892b034e))) (q (q (w 0xcc2d08b7f026e 0x235c4da8059134e 0xe4c21f81c28063 0x1b841b3823b06da) (w 0x13b42798787102e 0x270467c87bd1606 0x3bb45448103063a 0x11e44a681a70062)) (q (w 0x1484313802f1256 0x261c03287191372 0x269c1f2867f16fe 0xc646b89b500b2) (w 0xbb4776894709cd 0x19fc018885b058e 0x1c644dc802f1256 0x16446b83e500ca)))))) (q (q (q (q (q (w 0x2c3c5a74031936a 0x1c644dc80311222 0x235c017892b00ca 0xbe5bf8987136a) (w 0x304a018c3451a49 0x2c9c56a40338e96 0x842e74059847a 0x6544e8810f079a)) (q (w 0x4b425b40658a46 0x21e214808680eb 0xd040288b8f0549 0x2c242c640518556) (w 0x3365cf858c815f 0xca074c3410b19 0x27b46444027804e 0xce0d38d4b0a42))) (q (q (w 0x2e4a07ac5391879 0x1a842c6412d8a6a 0x52e00d802e8267 0x25820a8c4c112e5) (w 0x5be4b981678296 0x25dc0bbc02f12c9 0xd0402883aa82f3 0x13042648179037b)) (q (w 0x132407f42158de2 0x5c0068cbb1cba 0x52c4b9400d842a 0x13244b040178982) (w 0x3400bc01701ff 0x5ba006c4d30b1a 0x6945b4416f8992 0x13ec13c8250834b)))) (q (q (q (w 0xc4c28483fd158a 0xaac00983a90756 0x25e210ac5c50de2 0x20ac4aa8901034a) (w 0x6c0c1886c834b 0x6940bc834709b2 0x5b618e837b02da 0x11d40b6834502f1)) (q (w 0x17141d483ab0a12 0x5b626086f10992 0x346211dc3a711fd 0x8ec72187731606) (w 0xde40d2810f0e3e 0x5e20d2c35506ee 0xabc0d283a5066a 0x132410a816d054a))) (q (q (w 0x22720b6c4c10de2 0x13040b688990296 0x3600b800d0992 0x20f20b6c2a30a35) (w 0x5c269800d042a 0x3410a888e801b 0x14a461d400d802e 0x696260844c802f)) (q (w 0x13040bc42158b22 0x132410ac2150477 0x24045b4895484a3 0x7c427d42578312) (w 0x1d92139c00900ce 0x20ac57184f500f2 0xa8c4b7895512d2 0xbc417a839d06d6))))) (q (q (q (q (w 0x1d843b389d90e56 0x1e615a80cf05b6 0x1e412b801b10d9 0x13ec0e881f1003a) (w 0xd1c2c5865107fa 0x97459d827b063a 0x17bc0f982730422 0x171416581890116)) (q (w 0x13640f682ab099a 0x37ec37884c90982 0x11441fe825e803b 0x7203cc2ab0ca6) (w 0x46c0f680790bd2 0x171400686b302f2 0x1bc412884c10992 0x297c00d8966803b))) (q (q (w 0x5e4045cd67154e 0x94426484c1003a 0xc64017401d8b8a 0x130408dc8491096) (w 0x134c00e82118992 0x5de2648176803b 0x148467c865715fd 0x259c4ab835504af)) (q (w 0x6c1d184eb022a 0xd040288a7509b2 0x1a3433181770392 0x132426688b11572) (w 0x163410886f10b8a 0x3400e84ab0312 0x9fc312405189a6 0x6e4289858b0822)))) (q (q (q (w 0x17b453982e502e6 0x1e40bc834115a6 0x22c434686691192 0x171426084c9099a) (w 0x742c68d1500a2 0x3600684d30de2 0x54400684c902cd 0x1d04138401d801a)) (q (w 0xdc4136860b03ea 0xc2c133819080a3 0x26ba03cc2f505e6 0x32842564167803a) (w 0x286460c82ea82ef 0x10220c8c34118b6 0x16320fac12b0252 0x37c41824211978a))) (q (q (w 0x132426084d884bf 0x274a138c91104db 0x134c4244273863e 0xa9626481788513) (w 0x2a9c04942af8982 0xabc2d382150ba6 0x36a049c4c904e2 0x2dc15780931bf6)) (q (w 0x6c4b4409384e2 0x36a42b284f8816f 0x165c38b845507ea 0x16d4009867b101e) (w 0x2e6473f40db840a 0xf441ef42158ce6 0x2c7410a82b11736 0x188c20382050026)))))))) (q (q (q (q (q (q (w 0x19cc5ef8e7f0d8a 0x2ec23881f0842b 0x7b40bc40bb8026 0xee405880bb1732) (w 0x854718821d156a 0x13241028bdf0d8a 0x2ae426684d30cf6 0x19cc73f84c10166)) (q (w 0x2ea10ac5b501b6 0x2c41258275011e 0x2e6c14b84f90446 0x85454e83e707ea) (w 0x2cc06d86731cfe 0x2ae426984cd0982 0x23e10285b50026 0x23a058c7271cc1))) (q (q (w 0x2c8c259408f8126 0x9b404789108127 0x6c437408f811e 0xdf401840b390da) (w 0x23e04782508063 0x1b9415740bb9a2a 0x25e2047c08f0176 0x14b426080bb8296)) (q (w 0xb0c07682e881b7 0xd628c8034842b 0x92e2c680f91981 0xa22136c35f1911) (w 0x6c54b42978992 0xac614b849102f2 0xac414b84910235 0x2dc4ab411b8982)))) (q (q (q (w 0xa5e172858c816f 0x1c4a158caa702f1 0x3c0e642c793d2 0x7361b08256801f) (w 0x732172c01508b1 0xb920e6c115034e 0x4346f640198032 0x246400d891a85cb)) (q (w 0x25a405b802e85e3 0x1304266802f92ae 0x186c29c8adc85eb 0xbd626482f48627) (w 0x34da007c015001d 0x138a00ac51909de 0x130446443418992 0x5462b781508687))) (q (q (w 0x124411d83410036 0x13044b743418682 0x13242608954868b 0xa1c315850486b7) (w 0x155457b84730516 0x69c1b08c3318a6 0x1f1c3bf82ed092e 0x16d41a1436b9022)) (q (w 0x12440d2823a86db 0xdc651b854e834b 0x2772100c2010ef5 0x125c28d84cf0546) (w 0x149424c865f05da 0x30424f8c3b077a 0x339c1008aeb0d7e 0x694039814d12d6))))) (q (q (q (q (w 0xd8451681491056 0x4c36a80db06d6 0x69c0478341068a 0x16341b68b6d1236) (w 0x124411d801b0cf6 0x69608d82f50982 0x6c0d2809b0685 0x27fa0d2c4910476)) (q (w 0x6941ad82f5057a 0x13244b24201811e 0x8042d988b08477 0x4e44ff420181b6) (w 0xd6c11d8201039a 0xbd408d808f034a 0x6c58089fe834b 0x29243e28712839b))) (q (q (w 0x7344ff8b6f034e 0x73608a801b0a42 0xd0408d808f0686 0x3a0a100c13905ea) (w 0x1aba0a6c14d07f6 0x15043358da90aa2 0x2ad41f381dd0b36 0x26fc2048207010a)) (q (w 0x1304059834d088a 0x13ac1a086270cf6 0x69417a835b09ea 0x16342da84c9029a) (w 0x4e40e682010d66 0xd0417a811b011e 0x22542558164810b 0x3a9c30e8d210686)))) (q (q (q (w 0x1b5434c809b0b32 0x13ac157808501b6 0xd043138013034a 0x19ec2c682f50a86) (w 0xb2c0018342810b 0x26e08d8137010a 0x167405985030031 0xd5425d831d064e)) (q (w 0x46c33d8d290b32 0x4c0478085056a 0x139400c41398daa 0x1a6436a859d0d5a) (w 0x13d4298854e829b 0x145c0a68a7d0166 0x21430e861b0272 0x4e608d81a70026))) (q (q (w 0x12ec18e8231108d 0x4e469086f906aa 0xbb433d891b034e 0xb2c001808f056a) (w 0x1b5408d8137010a 0x26c0f684c10c4e 0xb2c001835b0992 0x36c08d8137010a)) (q (w 0x4dc165800302a2 0x25a204dc0850236 0x2141658003099a 0x130406dc11b026e) (w 0x13d40bb409b8136 0x276462a4139833e 0x74452d814d8ec2 0x19ec28383ef09d2)))))) (q (q (q (w 0x1acc001835b011e 0x15bc2d9855d0136 0x214165811b026e 0x13cc32b86b882a3) (w 0x2064617849f0936 0x31543b68775145a 0x91c0e884e90776 0x10e40a689d516ce)) (q (w 0x125c69085fd02a2 0x35c1a282b505da 0xc047809b06b6 0x46c09b84c101b6) (w 0x2b8a0a6c0850596 0x4441518e0d050a 0x2bdc18f8143020e 0x7b448d81a71a82))) (q (q (w 0x2d9c69582471192 0x2a34395877d13aa 0x125c3b6877313b2 0x35c04782b505da) (w 0x214165800312d6 0x53462a811b026e 0xd6c04d84c101b6 0xb2c001808f068a)) (q (w 0x21608d8137010a 0x23e28185110031 0x6204dc31f1641 0x51406dc5010a16) (w 0xdcc4f485808237 0xa6c10d0a52 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,572010483352567861),(1,76473081297118850762317849),(2,1139537711398584407),(3,207993875794555023565875363844),(6,136905372475504),(7,981900731069595794),(9,163),(10,3579078225696647258134),(11,38386973855492675073212436),(12,14631420108),(13,16979255381),(14,16711688304),(16,1261025489527685125),(19,262470492258846274375257702421),(23,123159665344608),(24,9445881522745444327597),(25,2576106206327918440218564071989270),(26,1540284404982276118),(27,76473450466229845700911272),(31,2150158270771006118231380328521732),(32,1540300897656692758),(33,130857387729111),(34,5192923331761425220952177470046368),(36,124807321936022),(40,8620910540316525224013882622099503),(41,1139534413736198301),(42,17614238568165740544017971682778382365),(43,74356280534697629862477956),(44,631419243840500862888850063522),(48,75566055071188231870718099),(50,6937277362911205783909408464011289),(53,38387564200851427920756801),(54,314465182133603519358027694100),(58,631415616657159605632954941574),(59,8560226112736332939399),(60,6287809439765410196378455652925462),(61,77380587498728999716487330),(62,124809201172684),(65,1139536613564719249),(66,16980582631),(67,941346890590560388),(69,76473745654669070430445694),(70,15089945617330784911409),(71,139103053660317),(73,29319919527919614054105110),(74,19647332235236435579551764),(76,9334867748498441519252),(77,19647332230744382502076436),(83,1000352270494138392211066683424),(84,1585388571379556377),(85,3468280650071422443539),(87,9408924951215812640820),(88,240180014953544966570481205268),(89,1139528367697264668),(90,41543364900656515875497789603230171316),(91,1139533865390080096),(92,8560329707621518287023),(93,139652339056725),(95,968374535534575763),(97,17614157431096058850378155918396276740),(99,1139547059999383758),(100,28412966809682178847457300),(101,67132261031769992436841700808414363654),(102,869298643609600052),(108,11363649242107862032389),(109,139103053717710),(110,13023838211936069525533),(112,1148557007093506231),(113,6896281739058667973788143892611076),(114,2576145825245948775514051426123793),(116,139101174472756),(117,1031445275242373267),(119,29319845686869884097708052),(122,1148554259388358860),(127,136905304703060),(128,29319919473846178935914516),(132,215421515034120604487434420228),(139,436896997979660308),(140,945889557857517472536567668761),(141,77078356093382532657586338),(143,633902378470253114877692625053),(145,968373436022988947),(150,945894393560867997995703713862),(152,77380587593326032367927453),(153,9408969986661927780404),(154,436899747228958745),(156,58492928527080002236423593118786592788),(162,9408979015305954599074),(163,16644743264),(164,4169401060404111065105),(165,712789),(166,572010484359159833),(167,1044961022799421573),(170,42540427911505465924671239445521121437),(171,10367642179909597126688),(172,1139540463332327612),(173,8265145769249046364316),(175,837766848812695697),(176,14094852786408309579841),(179,16107708528),(180,11806335077677747380245),(181,136349642924065),(182,21103644608692608973194863281422131204),(183,136905305538672),(188,16913187028),(189,1000352269977598010409617891360),(190,1950106470964240409),(193,29319661129369800717606937),(199,1148557009912299708),(200,77078356133923174768615572),(203,1008885487811174433),(204,1585336895406874641),(208,479170744036687511012086748975743252226077),(209,11806425149670160539665),(212,240188780588150954005828599833),(213,232759023736076107084845989908),(214,3837386685925652897799),(216,232759023736076107085114449942),(217,628947897750361596845895303334),(218,116011228913830),(219,9335137994714264338594),(222,77380587593311189430714528),(223,959367338091946117),(224,77078356160951919358484642),(225,18611342099260499994968268333807779889),(226,3468379737512246435893),(227,1860039978256965687),(228,139101174259764),(229,71335183677961896652873934),(231,105016045478050),(234,9445881522749269713084),(235,10330469431197724491796),(236,7221231096757792477544315527307269),(237,1819509227992162308),(244,574473397570477072627467960454),(245,1031427680908771462),(247,139102516584605),(248,1026919682631049348),(250,118209782145156),(252,1324087980348203014),(253,17614339990118186069326309215617474566),(260,8560329705974398378119),(261,9335160511064878801074),(262,10331293679543891730452),(263,574473094822490829554969542788),(264,103363288014900),(265,77380587638373577205080233),(266,959370086870974611),(267,77380587593330982384902301),(268,136901412159542),(276,139650796011693),(277,77380661380303427321823394),(278,968374537145360519),(279,77378373745326066140283042),(281,9445872513898264404125),(282,16913473632),(283,38387195238940657437827097),(284,28412966742131483441569812),(286,102266259734690),(288,96725429056282854917668884),(290,3468379734762796032020),(293,959372834509135924),(296,2039976),(299,38386973855493774584840214),(300,131957302001805),(303,479135186863251999084191203640692879654940),(309,77380587593326032837787810),(310,2398346975799809409046),(311,12987016787980898795549),(312,16711598134),(313,11363577191111498047513),(320,131957436235919),(324,136903425425432),(331,103366039601204),(332,1031448573777354885),(333,77078356138405333248000157),(337,14647012062339038109700),(338,16913473750),(339,77380587593332631719485585),(342,8523538487),(343,2064633),(344,1148554809748144340),(348,8458012418422712550114701357514758),(355,21103786620222760761853058180589027350),(356,84628386433217747979804692),(360,1866130252360779871084523250941964),(361,14905446628856040898589),(362,5192871321050220856495261170770056),(368,1000348642941646050462498267156),(370,1261043633482833928),(376,1139528367697559616),(379,1022593785491953435013056020567),(382,104465886920854),(384,9408965510005369061569),(386,262471399174598936929398964252),(387,1022608294668062850242652594198),(389,1396149423549374486),(390,314473646274561299195126587417),(392,11806425167262682431505),(393,77380661434359820211380431),(394,99516339626118),(396,1139528367697231896),(397,63477573991950504935607605853692813374),(406,3210026235790281318425),(407,32038784983802034472189980),(408,507587455961990950708201242668),(409,869298643609600157),(420,210023767433310),(424,8276094662233603991441753449431069),(425,14093884491596093415511),(429,16710811732),(434,16643784788),(440,38387453493361539474243616),(445,869299743725289634),(447,124826276857169123925016614),(450,633902378470275642222282490038),(452,1720444884026638383),(454,435580207154399965940830382033066233430045),(460,9408978994412750389408),(462,84628017354219986402648089),(464,58337681351883070110957725),(471,15089733919008555704326),(472,8449568166842102784136),(473,139104865665236),(475,1139536611954204808),(480,1459212463857246217),(481,6247608626919592062976466960687140),(482,12618036868861837647879),(486,1540282755445891091),(492,886463599641382996314285588558),(493,141304224686144),(494,981902929958592674),(496,572010483352510493),(500,9408884439714182652111),(501,1144037465621446861),(504,111225344855152483302383633),(508,876630),(514,15053020595190753755202),(516,9798992004),(517,140200686117036),(518,279807395833728110513388732462),(519,932334193106534532),(521,139654620438583),(522,102770058275970783923052564),(523,10330559516384881221654),(524,3925084980185476507737997389529068100477354016),(526,262471399174598938578800623644),(528,484580867950477526198262923972349360717860),(538,9445872508401713119451),(539,9445872508950931841197),(541,285879038751113741322322270426359037289875089757143106),(545,15101231188),(546,139100368904339),(548,886471457437845056170932953120),(549,2072801),(561,12986944723789791100945),(563,277330608654923736974124138512),(569,14093884491595690663998),(582,13023815693936053395461),(583,28412966787176825094217735),(585,1116971880009179217),(587,1491011),(590,1866192158128120523177374324523020),(595,125359158239381),(598,56497869158021764166160151371535556628),(615,56497869158019043824780075127055523860),(618,3579082729298288107545),(623,111225344864159682825822285),(624,11363487112520337170452),(632,963853893275656326),(639,1148557009375502524),(653,119688342092277903713206338),(661,10330613577174004998166),(662,139654687866964),(663,633902378470275652120437309614),(665,2576128492272046993798201285656620),(671,139653010940118),(672,1071984270166769830),(674,314470019017617731374681423894),(675,34156213174254881670037540),(678,67401193472189584621666336),(683,42540468498610616544949466179386720444),(684,14905541226988472623148),(687,15436906723),(691,107598567378292548068548676),(693,77078356084376432981581986),(699,1130533264211607716),(702,13577871053491706396720),(703,631425893818038048723517841570),(704,1585336894332993561),(705,9372026984762030350542),(706,314470018906806646047871598609),(707,32039153918684608174850087),(708,1148557009375387855),(710,1474612),(711,118209782268051),(713,1585336894333091865),(714,1148557009375371469),(716,77380661434359819607441570),(719,954846144130785364),(722,57733181517058012800630920),(726,7895909108658213396501),(732,1787965337627713540),(743,262474421489161483201370275844),(749,15089828501747556081668),(755,34156213156237184156049425),(763,1080994217999302828),(765,633901471333153050184327233708),(768,4169401061503622692881),(775,9335137994716478775460),(780,9445818460806728515759),(784,1080995317645164718),(790,96718235024267886302036000),(792,279807698323500492044639010848),(803,188022595969049),(807,77380144857966262831538351),(816,1878068121400131634),(871,1153061708313116862),(878,7121298999746992775313),(879,1261055728781828116),(880,4685909891720206098454),(889,32040223973969267557703684),(895,3449113),(896,19647258394216945212899336),(897,1751958533056086060),(898,1823994134176776196),(899,1842008532686258180),(900,77380661434346623454322867),(901,2793793),(902,1585320400987488321),(904,3547445),(909,140754334720232),(910,1769972931565568044),(911,139652338819167),(912,12987079838376621506589),(917,3514649),(918,3547417),(920,382841706145816601),(921,3350811),(926,3514655),(927,3547423),(935,19647332181193240051105812),(938,1842030525603495980),(939,14942340130748496445506),(942,2271773491464582780496249394085892),(943,11252991316006586122306),(948,51177427936563469212387987540404125700),(954,3547447),(956,11363649248705133256724),(963,3547457),(964,3252549),(968,3318087),(977,963850593599782998),(981,115465033918161135642271766),(983,3514709),(987,3449175),(989,1873533183275270176),(996,1107989974220185750),(998,3514721),(1002,3416421),(1003,3481957),(1005,3383655),(1007,3449191),(1012,14094708658021262041135),(1013,4685909893919564873760),(1019,3481969),(1020,1008886589873487968),(1021,1661881595122647120),(1023,136349643104279),(1027,136354073264332),(1028,1148557007965921437),(1030,18135842874288826065534996),(1052,1148557009173881015),(1073,1387212592636002324),(1077,1112516666678870180),(1092,9445872508950931800237),(1096,1139543210634780829),(1098,77380587633869427754893516),(1099,13245334269153927553118),(1103,186922681524277),(1112,140204444549313),(1114,1585320401323089985),(1150,9408663734191759048854),(1170,2064537),(1181,38387453493361538668937248),(1185,1139511323186667673),(1187,824258248953725061),(1189,136349240836228),(1192,11806353092076257116189),(1208,7748766888976957276835357435682910),(1222,76473819180408546650243222),(1232,9076667379610442629270),(1245,12618036870511105556559),(1246,626473226892776360596723966005),(1247,846776247090651269),(1252,279807698323500494243930701892),(1254,28412966809682178847457288),(1256,1540284404713701401),(1258,11363577188362450542617),(1259,3383639),(1260,3383607),(1263,18740379584583234373206036),(1264,25691961310803128658108438),(1268,13023973324872827199510),(1269,12655038443398636167190),(1271,1396163717401862197),(1272,1153061709319864540),(1273,3383679),(1279,12885590080),(1280,1253460),(1281,688152),(1285,1148557007965921468),(1287,29319919505397767626555414),(1292,1148557007965921461),(1293,8892375592454162030727),(1294,38387896273767753061204000),(1295,314473646385412920766806753312),(1299,17248010304),(1300,34155954870289456265691158),(1302,3416405),(1313,14093884496543291547703),(1314,9224480046622218576019),(1316,38386973832963681350451225),(1317,38387453479834795660148768),(1318,215421214167891416914290016281),(1320,135802303979668),(1325,11363577185613537116185),(1326,3579060210200840937497),(1327,136905774579798),(1329,1153060608666992819),(1330,1396151622304055321),(1332,262470492037476332793191841836),(1333,9408979020804116955332),(1336,117110606307475),(1338,9445872513898734166197),(1340,1441221706257014832),(1342,1139514621251829917),(1343,1107989974219931795),(1345,9445872513898734067869),(1347,14093884491596093440062),(1350,3416373),(1351,9445872508949925167261),(1353,2793781),(1354,14362550358),(1355,1253462),(1361,1148522920622260386),(1362,3137857),(1363,140204713124072),(1366,1720444883154198590),(1369,1531270607113969684),(1371,9445872513899069612189),(1372,140754200363191),(1378,1085473624411127944),(1384,38385793119740276106379296),(1387,1044961022799683748),(1390,9445881522749001547998),(1391,1139543212245418148),(1393,1783483730447679532),(1394,76171182117838041390874820),(1395,76171182140357687318487176),(1397,1139514621721690274),(1400,100617461989524),(1408,38387453493357689371549721),(1409,3514711),(1411,103366241001619),(1415,38386973832974677137874969),(1417,1139511323186667653),(1434,1787965337157812228),(1438,19647258394216945212899348),(1439,103366375415972),(1441,9445818464106941358256),(1445,14610298737421724516418),(1449,12987016787981905371153),(1455,1261038134381191188),(1459,11363577184513824161817),(1462,1139547611433074881),(1463,15237582613718174720022),(1464,4685909890619016650777),(1467,7822122132367738052740),(1468,864776896871931929),(1470,13208440776058035019846),(1478,27808430166941764950343700),(1481,14093884496544566927454),(1486,1117010917370028164),(1490,314470321470415540720478142508),(1492,116010624778388),(1497,10551960984264655446030),(1502,9445881510650816422063),(1503,9335137974922383736992),(1505,1148524020133937318),(1507,9445872513900143747260),(1508,8855473099851636269140),(1511,8560320698771720708229),(1512,124807187701924),(1513,124806717800596),(1514,9445818464106740195504),(1517,1031445275242807444),(1518,1144019871287713966),(1521,1107986125795221654),(1524,13208364209916567396390),(1528,1148557008100139191),(1540,103366241173637),(1541,16644120592),(1542,633902378211998707192077582498),(1547,27808430103891370167156756),(1549,77380587620358628872519861),(1550,15384967400829514850324),(1551,9445881522749001416894),(1554,123314603042287727034376258),(1556,1585320401255964704),(1558,1396149973036507155),(1560,1720444884026662967),(1561,12987079838376621940768),(1562,9408979020803647135934),(1563,1261054627055607827),(1564,1080994217999442092),(1565,314466089898014508338383159316),(1567,77380661434360918649176254),(1568,27808430076882417256439828),(1571,77380661434360918649061564),(1572,77380661434360918514974908),(1573,175926222905361),(1574,1153060607526084765),(1576,9408979023552426025150),(1577,12987016787981436035104),(1578,1396185707164639257),(1581,1148557009039663292),(1585,1139516820879220884),(1586,214020291254243630300654520572190951057104303491694596),(1596,115465402853049207104331808),(1600,572017632325673008),(1601,1720444884026376251),(1603,1148557009375428796),(1604,19647332235249081641074710),(1607,981902380337037398),(1608,9445602263833748308143),(1610,3468280650073100206105),(1611,1139540462862303419),(1612,15827729787694776238094),(1619,7859128224801036189853),(1621,981897982156251301),(1624,1265545583842869270),(1625,38386973864499874327928857),(1628,29319587351400703724855321),(1631,29319919473846178935898120),(1633,7859209291242790887558),(1634,29319919527918515347783700),(1635,15384998935374231478297),(1636,1080995317645164735),(1642,77078356160951919358419106),(1645,1396151622304153625),(1647,3456759802610970293228846808983953707041439748),(1648,1585320400517718048),(1651,12544240884268098854917),(1655,1035950524204638342),(1657,9445872513900143747292),(1660,29319919527919614859411478),(1662,13135149190774271000644),(1668,14093884491596093464641),(1675,136349240860804),(1677,123314344747336099095494722),(1678,1153060607123431581),(1679,1148557007496159389),(1684,1148557009912316094),(1685,11363649242107861958661),(1690,13134590746619634556964),(1693,3579051193653321211926),(1696,10330613566177009647636),(1698,1441187618577842208),(1700,12544222866020157857817),(1704,1148557009375502556),(1711,1071984270166999255),(1715,1139547611433148585),(1716,62871263855893024783581320),(1718,38386973864503722820165657),(1720,11843246591219194896409),(1722,1950128461331210265),(1723,1080994217999245484),(1725,1031424932129874068),(1729,9335137996365948010660),(1733,12987016787982039588881),(1735,11806208975238779346969),(1737,1441187618913443865),(1741,1071984270166909094),(1743,93696436884977388666396697),(1748,1144046262788145329),(1751,9224480048822248685746),(1752,1040435979809603750),(1755,2576128490155799620174094440783916),(1758,76473265944715673285705885),(1763,9187509969790390550692),(1764,1261037034668236822),(1772,140754200477865),(1773,140754199961769),(1777,66498779337645340180627590),(1778,1720444884026613847),(1781,1022438075987951764),(1784,1585320401457225760),(1789,1139547611097129129),(1791,8276094660117651752209828521984032),(1797,38387564200851427920691238),(1798,2435051291319650533380),(1817,1153060608667254963),(1818,4685855830930679373849),(1826,77380587593330983257538729),(1839,15089914069593136472110),(1842,135802303979684),(1851,13134550211474074664996),(1863,1085469776657326242),(1867,1031427681043259561),(1880,1932095923027591238),(1881,77380587377136757714043042),(1891,8449478080004202184840),(1893,15089819494548301324294),(1899,1116978479696093205),(1905,136354475008087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaba0a8cd751031 0x6245af4085810a 0x5de26f843a82cb 0x1f6c4f987f708e6) (w 0x73619f858c834b 0x5462ff81511861 0x15120f6c6571439 0x8062908115033e)) (q (w 0x2352118cc090b19 0x16bc6cd423b84a2 0x3e607c858c848f 0x94630b864f0d95) (w 0x14fa078c0f10b19 0xb0c2c642858a86 0xb0e3768436857b 0x163217ac5c311a9))) (q (q (w 0xb8c2c641dd83ba 0xb9e173858c85c7 0x163219fc7c90b19 0xba42c6433d867a) (w 0xbae175858c85d3 0x3f21a0c9bf0b19 0x39c2c640fd8596 0x3b6076858c81cf)) (q (w 0x1632079c0f30b19 0x78c2c640fb81f6 0xafe15f858c83c7 0x163216ec2dd0b19) (w 0xb042c642df85be 0xcde19b858c8583 0x163219cc3390b19 0xb2c0f841e583ca)))) (q (q (q (w 0xd0e1a6858c83e3 0x16321a2c34b0b19 0x2cfc2c6434b9506 0xdae589858c869b) (w 0x16321b6caf10b19 0x2f8c2c6437795d6 0xe065e8858c86f3 0x16321c3cbd30b19)) (q (w 0x306c2c64393928e 0xe7e631858c8737 0x16321d2ca190b19 0x2adc2c643a7994e) (w 0xed666a858c8753 0x16321dcca750b19 0x35ec2c641238246 0xf46528858c879f))) (q (q (w 0x16321efcde30b19 0x34742c643e5989a 0xfbe661858c87db 0x16320dfc1bf0b19) (w 0x26342c643f59cca 0xff64a1858c87ef 0x1632214c7090b19 0x3a5c2c6442f9d8e)) (q (w 0x10ee583858c886f 0x16320f7c1ef0b19 0x53c2c64445888a 0xe1658002829f) (w 0x163205ac2cb0169 0x2642c6407b80f6 0xede1db858c8133 0x12135c26b0b19))))) (q (q (q (q (w 0x29c42c640058596 0x7a60f4858c8597 0x163218ac3150b19 0x2ea42c641eb83d6) (w 0x6f60de858c889b 0x163210ac2150b19 0x2acc69541918322 0x197c5b34451877e)) (q (w 0x115601280230936 0x11664b1808512b5 0xf620edc75703b5 0x25521ecc55b0bfe) (w 0x277a238ca5f1c6a 0x16b408683730316 0x62e52f813710de 0x4fc0b2805b05a9))) (q (q (w 0x2554119897682cb 0x1dcc395816501ae 0x171c155810d18aa 0x25cc378818b1192) (w 0x59652f8663113a 0x14c43784c708e1 0x25b2029c977113a 0x297c0b2808502a2)) (q (w 0x594029896882cb 0x116400d896c80a7 0x131425e83b282cb 0xcdc174418b936a) (w 0xe1c2ba42338582 0x1394212880685ab 0x27cc4eb8160866f 0x11c60b3892682c3)))) (q (q (q (w 0x1a0c34f85370d91 0x6de07481b688f3 0xc2021c5830085 0x28b420a40318db6) (w 0x16ec2b84415951a 0x3222244c3c70bd6 0x2dba24cc2b5064e 0x3046a087230a52)) (q (w 0x170c0f285788937 0x12ce00089688963 0x72a02ac4ef00a9 0x1f628a807d0bd2) (w 0x24020e5cadf1369 0x2de225bc10f021a 0x1f21d5c1890756 0x3a03ec50f0a02))) (q (q (w 0x1da007c487090a 0x1f203bc40f00ce 0x1b5c6a8864908ae 0xf242f4859514d6) (w 0x10ba03ec4c50b76 0x3b44a5440f80ce 0x23520dfc3cf037e 0x12c446a445783ca)) (q (w 0x13241e489b50bd2 0x2f1c27083da890b 0x1f443888863019e 0x33c4db85210a9e) (w 0x21ec335807d033e 0x143c2b881d108d2 0xf242f48adf018e 0x26142488a030b76)))))) (q (q (q (q (q (w 0x12e42648975098a 0x13244da84eb090a 0x12ee291897480fb 0x5841c883550091) (w 0x8dc4de877f121e 0x26dc3358761151a 0x35442b883c31332 0x69c4da85e90006)) (q (w 0x16ec26583c913fe 0x13144c284911406 0x121425c84c912ea 0x3912024c1d100fa) (w 0x1244da80370dda 0x13241e485bb00fa 0xdc26481ca806f 0xec446a40378792))) (q (q (w 0x275c4f987aa8093 0x21640ca814680fb 0x3dc68b41cb8996 0xf0e232811681ef) (w 0x37aa242c50f1369 0xf2424280eb01ee 0x14342878ae481ef 0x2b5c0168d1701d6)) (q (w 0xdc1e480f707fe 0x33c1e18c0a81ef 0xdc4d780f710f6 0x1c0207bc4cb10b2) (w 0x854487831d022a 0x7940df828d1a2e 0x2354605806700de 0x132c42c8037135e)))) (q (q (q (w 0x3dc494805b0396 0x252c07682d4837f 0x170c207806f03ca 0x4c07b81bf0476) (w 0x12e44ba40f78792 0x3de0a380f7037f 0x3dc009842f11a9 0x128422b844c842b)) (q (w 0x1e143e881a085ab 0x21ec395872d0a32 0x30407c813d0192 0x45451482d517b6) (w 0x26bc0e589a31292 0x25d410a8929006e 0x216426289850972 0x115c43541a18996))) (q (q (w 0x68448782bf00ae 0x241f3899907e6 0xf4c1e480130022 0x121c1f981e880af) (w 0x15c1f783df1bd6 0x2b9a02bc3c90026 0xf2425883b7084e 0xbd420088d5006e)) (q (w 0x15e02b80f70792 0x12c41db843115cd 0xf2402b88d50b86 0x19202bc0f7006e) (w 0x195c09a40658c8e 0x68606980c8826b 0xf4c1d8845b0201 0x34c07b81cb0342))))) (q (q (q (q (w 0x132c42c8057028e 0x4062658859021e 0x23520d0c4cb0ffd 0x1d541a841018202) (w 0x51c291810083d3 0x148c0494101837e 0x3dc024421587a6 0x12e44ba84eb042a)) (q (w 0x3ba10ac1cb028e 0x21ec067821508b6 0x51c0e584eb0a1e 0x132c42c89b500ae) (w 0x205c6f2830481df 0x33e43e28b031be2 0x14842ff807d095e 0xa6403b42159452))) (q (q (w 0x23541e480130b86 0x20c422d80830032 0x51c0e58d8b0aa6 0x21644da8037135e) (w 0x37ac26b87c50996 0x1c3451480c1083a 0x43c291820d116a 0x12440b1850f01d6)) (q (w 0x72c4d189490792 0x266401b89af028e 0x12e44ba89b50006 0x15c49487c50e46) (w 0x42203bc4cb10b2 0x4f40a181a30226 0x1dc43d80cf064e 0x15c0e589491252)))) (q (q (q (w 0x25d426588590202 0x1df401b89af0972 0x176c09e40778e46 0x26dc29080eb86a2) (w 0x33c1ce890f17e2 0x15c0e589a31292 0x132c42c8101136a 0x26bc0a384b912ea)) (q (w 0x1dc3e28723006e 0x11fc08782148213 0x153c2a9845d083a 0x21ec68f89b70a42) (w 0x12443e280770212 0x51c0e589a31292 0xc4cc8037135e 0x132c42c89b500ae))) (q (q (w 0x1f203bc4b912ea 0x76a03ec5210bfe 0x2a343e882db04de 0x2cf4392872d0516) (w 0x426067832703ae 0x11845ed80c1022d 0xf3425785cf08ee 0x3bc01a852313a2)) (q (w 0x26bc0a381011346 0x26d40018999006e 0x1dc4eb84b912ea 0x43c265885900ae) (w 0x132c42c84b912ea 0x12e40d0897480ef 0x21ec2878bda81df 0x4f408484770182))))))) (q (q (q (q (q (q (w 0x1cb40778a29095e 0x158461285530fa2 0xdc4d781cb1346 0x252408083cd0e0e) (w 0x26d40018999078a 0x12e44ba80770a2e 0x216402b8929028e 0x25d44eb86470996)) (q (w 0x3be26588590972 0x21ec1a8817d0fa1 0x1c1c07782851a3e 0x25244eb83c5079a) (w 0x51c08081cb1346 0xc4cc8037135e 0x132c42c89b500ae 0x1dc28b84b912ea))) (q (q (w 0x21ec06780ea81df 0x15c4d189491a3e 0x1f143918101136a 0x25d401b89af01de) (w 0x145c26588590972 0x3ae0e5814700ee 0x20c18284d70031 0xd42041c49102c6)) (q (w 0x21ec06781d70bb6 0x23541d884530106 0x268c4a480eb1252 0x26d402b810101ee) (w 0x20c46f8854f0e46 0x154c22e845b1b16 0x132c42c80ef0f8a 0x145c0e584b912ea)))) (q (q (q (w 0x51c01b89af00ee 0x3c07e8bda81d7 0x114c00880090106 0x12427584cb19de) (w 0x116c22e80eb07d6 0x37c46c585531062 0x145c07787c50a9e 0x12e44ba800300ee)) (q (w 0x15c0a38543136a 0x21644d181cb01ee 0xdc26589af1292 0x18cc124838e8007) (w 0xd844a8400f8516 0x106c26740119ae2 0x94453e4037893e 0x12623685ed151e))) (q (q (w 0x1aba02bc0df08a1 0x1de347865519fa 0x8ea041c4c50765 0x78c17540df8522) (w 0x3be2f8801881d7 0x1ab207bc89716f9 0x277a07ec6ab1872 0x4060ca810d06e6)) (q (w 0x8ea084c5a505fd 0x78411d4113879e 0x6862de823a82fb 0x8ea0d1c4370475) (w 0x6c4bc41cb840a 0x1c411d41db92ce 0x20a400d882a80e3 0x78632f8b8c8037))))) (q (q (q (q (w 0x8ec4bc85c1154d 0x27640f082f306c2 0x3440ce81d70e46 0x52400d41e189ea) (w 0x371c747815f12e6 0x7cc177823b03ca 0x78427a8339113a 0xd0c05980e905e2)) (q (w 0x6e4aa8a950632 0x2cc32f8cc70efd 0xc741a18ad10722 0x8ea059c361034e) (w 0x186411e415f9bf6 0x17b42f78e8f191e 0x1ab4358869b0d3a 0x8ec2e386e5113a))) (q (q (w 0x37ec398890083c3 0x212c26489550476 0xef42b64205952a 0xa8c3d6851b0fae) (w 0x38e088852501c6 0xefc3d687d70ad9 0x38c24d420d99ce 0x1aac0e885df041a)) (q (w 0xfd406083611876 0x1a341e8808b0cc6 0x24cc4b7855b040a 0x24042e381a70dca) (w 0x2144b6823b1bf6 0x2a5442584c912aa 0x78427584cd12d2 0x1224647408b863a)))) (q (q (q (w 0x2f1c335869b0426 0x1b9418e808b12d6 0xf1c655408b8476 0x1a6c109860f0ae2) (w 0x17a42e386e50cd6 0x15c43328d6681c7 0x8162f485c70856 0x297c2b883bb0021)) (q (w 0x212c4b4868d0cca 0x323a106c955152a 0x83443782170a06 0x17a40718cf3040a) (w 0x24042e384cd0dca 0x22c264823b1bf6 0x55438d86aa81c7 0x8ec2e386e5113a))) (q (q (w 0x1c943d784ac82ab 0x35c4ea84150ece 0x129c50d87a2840b 0x1a341e88341088a) (w 0x10e40aa86a7040a 0x25bc2888503191e 0x24042e381a70dca 0x13244aa823b1bf6)) (q (w 0x13344b48a951096 0x13ac071896b0116 0x101c208851282ab 0xef41df816c840b) (w 0x4461d8095812a 0x5b606881a706c2 0x8360b68aa712f1 0x25bc275815510de)))))) (q (q (q (q (q (w 0x37ec48085c71266 0x25a454a884b0476 0x38c4b5808b099a 0x8320aac4c912aa) (w 0x171c499896f09ea 0x255411d8dfb1202 0x25a454a884b0992 0x38c4b5808b099a)) (q (w 0x21bc39883428117 0x25540aa81e10116 0x240454a884b0992 0x2402045c23b1bf6) (w 0x3448d405380a6 0x3312006c6270116 0x376411d408b83da 0x55636a867901c7))) (q (q (w 0x5b4059801b12d5 0x25a46ed84f51202 0x24cc4b78955099a 0x5544bc8a951096) (w 0xfd2059c31d0476 0x21ba0b6c39b03ca 0x3a41a1891b0166 0x8ec00680e302da)) (q (w 0x1e441ec40b38992 0x9a422381f90e8e 0x1f7c1818103030e 0x204c0f9804b0e7e) (w 0x34240358e0b1032 0xafc4b585a30e3e 0x25cc480867f086e 0x212c0d3808512da)))) (q (q (q (w 0x12e4bc8367152a 0x3c35e8c830a65 0x1fdc3be881909be 0x168c3b889d90eea) (w 0x794159896b05e6 0x264175829704ba 0x2274499896f0936 0x2144b689730bfe)) (q (w 0x25a4025897906ce 0x3411d81550dce 0x1ba448d8a951096 0x137c534400f8166) (w 0x151c3ea828b0fea 0x320c239840d0842 0x168c2ad85ff155a 0xbb425b800e80d7))) (q (q (w 0x3454a884b0096 0x1ba448d823b02aa 0x3e05986e712d2 0xd846c78aa500d5) (w 0x28c043809c8097 0x394097882b009e 0x2f41aa81cf04fa 0x19dc17f871f0376)) (q (w 0x240433f81fd06f2 0xb744b5855f0096 0x24cc4b781d103ca 0x25e4042896d113a) (w 0x2a54425891b034e 0x21bc12e831d12d2 0x1ae2e085728097 0x1ac4b585a302ed))))) (q (q (q (q (w 0x1f6c4f987f708e6 0x363c32a877d0f06 0xe1c4808361061a 0x17fc499896f06da) (w 0x2a54425808512da 0x12e0f1804a80d7 0x363c3be81a50f05 0x168c2ad85ff06c2)) (q (w 0x42402784f0810f 0xb7c33f81fd06f2 0x6c25285788133 0x19644b58ad10b82) (w 0x24cc4b7830d010e 0x69c042896d0bfe 0x12c0358a951096 0xd0c43786a3068a))) (q (q (w 0xc74352889d06ee 0x246c3738969001e 0x5544bc80b30dd2 0x6e00689730476) (w 0x1ac00d80991201 0xddc1a1886f0096 0xc7435286a3068a 0x1b9c48d8969001e)) (q (w 0x2a5444e80b30dd2 0x25e411d800d12e6 0x35c406400f82aa 0x1a3455c80528037) (w 0x2a5442586e90b96 0x12ca025c00f0476 0x3c025891b099a 0x3092029c15512f2)))) (q (q (q (w 0x24ec3f582871cbe 0x25bc38f83671902 0x17fc02989791266 0x13344b4835b034e) (w 0x25e4007804b1236 0x212c006897302aa 0x36042896d152a 0x8ea007c73f1031)) (q (w 0x172411d404b8b62 0x1ae0f1823a80a7 0x8ea043c3b50321 0x3ac11d4099844a) (w 0x2ce0ee823a813b 0x8ea05ec5c10475 0x10c462d40e3840e 0x8ea072c0e9074a))) (q (q (w 0x1bb40de40eb83ca 0x49c1bc41098392 0x5b610d823a825f 0x255a04ec0f30139) (w 0x52c50041778a46 0xc4c741a5952e 0x7762e5823a837b 0x8ea0f0c2210475)) (q (w 0x19ac18041e3958a 0x1dca0f2c53907d2 0x148c4f7811d1932 0x66c0c9884c823b) (w 0x13440c6887a83db 0x7e41fe892483f3 0x81e0cd87f883f3 0x232a0cbc19b032d)))))))) (q (q (q (q (q (q (q (w 0x81c079819b0726 0x3ce0fc81250242 0x54a090c22d0475 0x65c43880f100e2) (w 0x7e4079818d0336 0xafc09040718312 0x3ce03881ec81e3 0x3cc03884cd02d5)) (q (w 0x3ce101823a80e3 0x48643d819d10b1 0xd32092c0f30605 0x1a640ea41538166) (w 0x6362bb86ae8313 0x8ea0cbc21f0475 0x113c19b419d8b8e 0x7b6340831283ab))) (q (q (w 0x15fa0fcc1c90769 0x64c6a242038d32 0xce1b080328327 0x21a013c3ad004d) (w 0x69c05840878392 0x72606a84548163 0x8ea103c29d0475 0xa8411d420d853e)) (q (w 0x77e0ef823a8427 0x8ea10bc2a90475 0x16ac11d421b8556 0x8862e1823a843f) (w 0x8ea112c5b70475 0xa4c11d422d852a 0x1ce039823a8493 0x8ea034c0690475)))) (q (q (q (w 0x19c11d406380c6 0x7f60fe823a80cf 0x8ea0ffc1ff0475 0x1bc11d41e783ce) (w 0x87610e823a80df 0x4e2111c2230475 0x52c10a413981a2 0x8ee0758574842b)) (q (w 0xe82137c21b0445 0x7f4199428586f6 0x4fc01182d68523 0x163c204413f81a6) (w 0x77c1bd402d805a 0x1272149c1e11b62 0x9400f82d10cbe 0x2a4c673401f8046))) (q (q (w 0x31e2011c2b501b2 0x36dc32b89f30fa2 0xef4391872d0656 0x105c00d89e1171a) (w 0x34415a810d182e 0x14a46b640d1833e 0x205c3f1812c81b3 0x42c0828c64825b)) (q (w 0x258c02b8c33082e 0x28b43e68a790972 0x1e1c396873f0e22 0x268c40c8811102e) (w 0xc9418f83671292 0x47a02bc3e10002 0x72c5e141058dae 0x29402680a0823f))))) (q (q (q (q (w 0x7f40408284809b 0x28610b816d014a 0xc0c1aa86730635 0x72c183810305fa) (w 0xa164f989d70d12 0x4ae079812b05f9 0xa561f380e30a81 0xa4a14cc47d19bd)) (q (w 0x37c0f8823d058a 0x72c11181e1040e 0x7f411e41e1844a 0x23f455182c505fa) (w 0x84e109809883e3 0xa4e0e5804b0445 0xa7617f81cf0439 0x1aa41bb842504a1))) (q (q (w 0x62634c85ed0312 0x1a0c29b85030b31 0xa861be812a853f 0x36c29b80ef13e1) (w 0x7c206dc56b0406 0x3be5f88031096a 0x1ab421683350169 0x1a641d2889513e2)) (q (w 0x46e0f6811a816b 0x3b2a0f6c8890455 0x96a0f8c40503ee 0x2060be8081041a) (w 0x5f62f9817d0ae5 0x7de12782550131 0x10120a9c34502a5 0xd1c2ab408d811a)))) (q (q (q (w 0xdf436d869901c2 0xa7c02480188407 0x1a0c34c86d70b12 0x8ae22e8ce08093) (w 0x16e47068c4b15c5 0x93e0e48c370216 0x6429b850303d9 0x1b5c2c481050536)) (q (w 0x9cc44f824e820b 0x5b20f6c0d70482 0x5944cd424f83e6 0x2062f9808084ab) (w 0x93a109c0b30425 0xef42b341d183a2 0x9ce34c83a8849f 0x73e17d81cf02d9))) (q (q (w 0x1b72151c5370031 0xa4411142a9842e 0xa4610b80730552 0xaae10b80730131) (w 0x6e2162c10d0a55 0x17ec3288bd508ea 0x1b8c05780cd0c2e 0xcf40e680e9034a)) (q (w 0x19cc0188058815f 0x72c08f8bbd036a 0x62018c6db06fa 0x1844371847903ca) (w 0x62423c801880b3 0x1022066c5890dae 0x16208fc06700de 0x1b8c308804b1686)))))) (q (q (q (q (q (w 0xc540f540598436 0x79636c8272836b 0xcfa0dac1cd0369 0x6241514127824e) (w 0x1a0c36b8c350b12 0x33430b837683d7 0x1022139c68309fe 0x262034c06300d2)) (q (w 0xa8e037822103ce 0x46e00986db0235 0x46c06d855f0169 0x1a0c2ca850b0db6) (w 0x3ba05ac0130906 0x29fc20440ef8026 0x3bc05a41f583ea 0x294129837a816b))) (q (q (w 0x28610b80a10552 0x61c0c280ad02b9 0x2b61b98472814b 0x29a2077c1591b05) (w 0x26a0accba50712 0x7b420b409b856e 0x1e1c3968711145a 0x154c65f87d10f8e)) (q (w 0x50a0aec1a701ae 0x2a3451686ff0392 0x2c43bf87810b72 0x1d5c5a5808d02f6) (w 0x2c606b81a70136 0x2c4293845d02b9 0x13044a484ab07f2 0xae40e982d882f7)))) (q (q (q (w 0x42c2dc8a8d0196 0x397c1cb8b3d0efe 0x1d5c5a5808d14d2 0x69c06b845d184a) (w 0x23472f8b3c8197 0x574293817f1a36 0x5ec1ac83630196 0x13cc27680d7034e)) (q (w 0x13044a484ab07f2 0x23626084c310b2 0x1304085c4c310b1 0x23426089ae82f7) (w 0x5fe01486f2811b 0x6163c387110481 0x2dc40e4ca9710b1 0x15320e9c4c10956))) (q (q (w 0xe1422d819b06be 0xc7453e833b04a2 0xa7c40385ed151e 0x1a0c34c86d70b12) (w 0xe2c48781d3136e 0x74e009808d0982 0x2064131873f0149 0x89c30581591496)) (q (w 0x17a40408dbc814b 0x5fa0acc013131e 0x2a3460e82db0ef2 0x4141b389b682ff) (w 0x4c0e9808d0982 0x397c0bf87ba844f 0x13cc2768d1b14d2 0xa3c640417f8136))))) (q (q (q (q (w 0x1d6c0ae843f08be 0x149403683250e3a 0x25244d1862702fe 0x89c04d8105136e) (w 0x13040cd817b01ae 0x1b600981d3011a 0x32040e585fd048d 0x57405281c31332)) (q (w 0x58c68d87330a52 0x268c31384f309da 0x26c08289b71292 0x4c0bd80d70336) (w 0x20c402b81588137 0x183449d86bd08be 0x97453e809b0a4a 0x66c0bd822700da))) (q (q (w 0x13040e98105136e 0x15e009808d09d6 0x258a036ccb11a81 0x130402b808d8972) (w 0x26642d181bc80af 0x21ec27a808c8137 0x9b202bc4c100ae 0x15c4da40a5821a)) (q (w 0x4c02440578982 0xd8c1ac80ca8093 0x202058c45d0162 0x2f3c0cb4081869e) (w 0x6cc20480b903ce 0x1a2c10f855d0412 0x12f44c240b98396 0x4b202bc4c100ae)))) (q (q (q (w 0xdd42f1837f0b0e 0x18c43e287cd0d26 0x3242065ca1f1276 0x72c2c7410581be) (w 0x2d444a40b98172 0x2dc442c40b581b6 0x13044c284b912c6 0x6343fb857c81b7)) (q (w 0xf2c0f387cb0506 0x7d423281990546 0xd1c148812b1062 0x2e44cc85ff0d16) (w 0x4c11089af0d66 0x24ec04084928257 0x17fc095835506f6 0x2e44cc8529032a))) (q (q (w 0x24a427580db121e 0x13d443d885900ae 0x26144d784b912c6 0x20600986b30982) (w 0x25c206dcb711309 0x105c4cc81030b46 0x1cb43ed89f303c2 0x32fc3e887c500b6)) (q (w 0x26bc4b180d70aa6 0x28202dc013131e 0x11944188c0b035e 0x26bc02d80a188b6) (w 0x243c29481950026 0x13d443d834701b6 0x15c494898512c6 0x163c0378d1680b7))))))) (q (q (q (q (q (q (w 0x1be00981cb03c2 0x168c2ff80cb0aa5 0x1bc4cc80a10197 0x243c4c789af1346) (w 0x20402d40a18026 0x16e26084b910b2 0x86c5b8822f121d 0xf6c00982c3068e)) (q (w 0x21ec42c84eb00b6 0x261425c896309ea 0x16e02b84c11252 0x2a344ec807914b5) (w 0xb1400d87250e46 0x1e60ca82b5021a 0x24a427a880910f5 0x258c02d89b709d6))) (q (q (w 0x130402b89850972 0x7d202bc4c1136a 0x16e34182a106fa 0x15c25f818b00ad) (w 0x15c2558a9680af 0x206067810080af 0x40e42c80db90f6 0x40c0098145136d)) (q (w 0x11ec5c64103930a 0x33c0cf80d1021a 0x40e08189b481a3 0xc4037c0b900dd) (w 0x4c081812b921e 0x1a6405a4103936a 0x258c0a889b7144e 0x4c4cc89af0716)))) (q (q (q (w 0x337c0148a5a816b 0x11f41958a8d13b2 0x6c60b87250e46 0x37241b78369171a) (w 0x2d4014cc41021a 0x25244d18057056a 0x2d64cc80cf033e 0x15c2ff85290115)) (q (w 0x2614067819f135e 0x27a045c96310b2 0x1fc7198069084e 0x9ec13b82ff0372) (w 0x30fc297800b0502 0x16c41c837d0732 0x12e404589b7144e 0x216405a890f0d16))) (q (q (w 0x266443d838b130a 0x1fe4da80130206 0x268c02b82b50051 0x2664067819f1292) (w 0x10cc034809e8053 0xa0431082770372 0xe640ea815b0016 0x26dc5f8805b1072)) (q (w 0x814014890f0116 0x21644cc84b912c6 0x4c03f887b130a 0x204037890e8017) (w 0x263a014c11b136e 0x15c35980d10086 0x1062021c9491346 0x11ec19587d10a2e))))) (q (q (q (q (w 0x2e3400d872d18a2 0xb141aa836f06d2 0x10c4db8c41021a 0x25244d18057056a) (w 0x1a1c067819f135e 0xa44b182050256 0x216443d89850016 0x2e4da801300fe)) (q (w 0x58c1c589a300f1 0x261400584b912c6 0x2e4c4cc402990b2 0x1f1405c865713e6) (w 0x14a42c980a1198a 0x35c4d780570d66 0x80a021c90f032a 0x1a2c02189b70062))) (q (q (w 0x12e44b18029121e 0x2c4c28859068e 0xb82005c9b50026 0x2a344ec87db00a2) (w 0xad439287230e52 0x276414c8b8c8053 0x8c1b783690656 0x258c4ef801b0e46)) (q (w 0x31240868dc9131e 0x1a640e08589178e 0xf6c06d89b70d06 0xe2c4a489a300ae) (w 0xad443d80cf033e 0x3aca00dc9b50026 0x9bc15381fd06f6 0x86c029847500e6)))) (q (q (q (w 0xc60dc80238026 0x4c1c583db177e 0x266400d890f136a 0x6e0058859130a) (w 0x8740dc80630059 0x86c0e58293177e 0x243a016c0130096 0x33c4c2802d0202)) (q (w 0x1644db885910f6 0x6e4da800b0036 0x277c4db8355187d 0xb608681950202) (w 0xb2021c0d70119 0x10c448838b07b6 0x21644c2800b0036 0x2e740928408805b))) (q (q (w 0x298c12d80bf03be 0x17bc0b9817502e2 0x2efc1d1837b0586 0xf6c016890f0d16) (w 0x2c10d838b068e 0x2e4da80130036 0x2c200bc367002d 0x69c62985551852)) (q (w 0x105c0f681428037 0x1e1c3968711145a 0x35c00d87d10f8e 0x15c4d784b912c6) (w 0x24a40d389491346 0x6e4c288590016 0x7c38881850ed1 0x50c3d88261007a)))))) (q (q (q (q (q (w 0xdc4a88397082e 0x15543bf8725087a 0x258c06e84150a9e 0x25244d180570972) (w 0x33c4948327034e 0x12400b89b6803f 0x12e44b180d7136a 0x21ec49481a700ae)) (q (w 0x261442c801b003e 0x8f2005c18b0016 0x4c55140178026 0x7e00983768037) (w 0xe9a016c0131819 0x4c5df403d8026 0x12600983dc8087 0xdea025c01307ed))) (q (q (w 0x4c09840518026 0x166009829a80af 0x9aa02dc01300f5 0x4c0db40638026) (w 0x1be009818880d3 0x73a03cc013015d 0x4c14e407b8026 0x20600980cc80ff)) (q (w 0x9ca045c01303d5 0x130c00540138026 0x144da400b8982 0x62c4c240a19332) (w 0x33c014839c815f 0x4f40ec85da8053 0x243c17b87230fa6 0x13bc3ab84050052)))) (q (q (q (w 0x25240cf80cf09ee 0x2c4ba85211346 0x107c4e440298ab6 0x2c6182841d0846) (w 0x204c39687b700c9 0x100c1a980659032 0x2c4ba89b71346 0x252401480b0816b)) (q (w 0x2c4ba814b1346 0x17fc4da844b130a 0x2c0c4dd40298ab6 0xf5407b812d0cae) (w 0x2d401440b18a42 0x26d422589850162 0x263c0058975136e 0x2c4da83b30006))) (q (q (w 0x141d989990136 0x2c4ba8859136a 0x195c7584029935e 0x2e4a05ac0f7025a) (w 0x112c4c28521026a 0x26144d18065136a 0x2c4ba89b50896 0x11843fd84de80cb)) (q (w 0x1484001898f00ca 0xa442c844b130a 0x26642ff83b30136 0x2c4ba89b5000a) (w 0x12ea014c9b7135e 0x2844ba40658016 0x52c4b140a18016 0x1f440548a0a8173))))) (q (q (q (q (w 0xb24406872d063a 0x21ec4c280cf033e 0x26d41d98d1f0896 0x25d408a82b51252) (w 0x216401480a98016 0xc21a853c817f 0xecc2258bf101c2 0x24a435989b5144e)) (q (w 0x33407080c6819b 0x243c0058929136a 0x25d405c8029017e 0x52c4ba40298016) (w 0x69c19381b0817f 0x154c3168d34818f 0x1f1409e82cf059a 0x1e1c39687d50cc2))) (q (q (w 0xd43de87b513ae 0x156c18284dd09b6 0x33606381a71452 0x173c3968711027d) (w 0x197c23f84810fa2 0x3340498cf90a9e 0xfc47064093834e 0x1fdc0a08021079a)) (q (w 0x1f2c1eb872d13ae 0x37c450787d10f8a 0x19404985e108c2 0x25d40d389a31292) (w 0x26bc04d84910016 0x43c001898f0af6 0x258a032c00b12ea 0x25d4050806514ba)))) (q (q (q (w 0x51c01488590016 0xa600589750172 0xd1c287810500ad 0x2a4209405787b6) (w 0x19642c800b12ea 0xf6c02b80310085 0x243c49489b50766 0x2c2a1802900ca)) (q (w 0x20c7714031815e 0x10e4da800b12ea 0x21ec021810f018d 0x216400589750062) (w 0x2614005808280af 0x10202bc9b500ae 0x1c8c0ab841d13ae 0x45c1b386df04ae))) (q (q (w 0x1960d3814b021e 0x2b8c2ac860b0b09 0x17e02f8b350e0a 0x25244d1816300c9) (w 0xc4005897500ae 0x454487406590b2 0x321c18e80590356 0xa40d38065136e)) (q (w 0x25d402188590062 0x2c4da83b30a1e 0x20c4c2406580ae 0x19600589b500ca) (w 0x1f441d780351bfd 0x1cb40ab83d713ae 0x20e0a089cd0e46 0x61a02ec05d00bd))))))))) (q (q (q (q (q (q (q (q (w 0xf1401d87bd0e7e 0xc9418f805d1c1a 0x43c1b380010106 0x268c4a480051332) (w 0x19406280d30086 0x69c0058975136e 0xd944da803110b2 0x642c806501ae)) (q (w 0xc7402c832d121d 0x2c4ba850f190e 0x258c02b80310052 0x442c806501ae) (w 0x26d41d984cb136a 0x81c00b40018016 0xa636b8c1e800b 0x2c006c00d12ed))) (q (q (w 0x52c29640318002 0xd240f440438a42 0x1cb413389f30fa2 0xcac11c89df0e46) (w 0x60c08a839d0646 0x1f43914057819e 0x15c1384059827a 0x280a02bc001092e)) (q (w 0x10c02b805d8296 0x52c07f80310002 0x280a021c0010062 0x52c0218057833e) (w 0x269c02a40438062 0x154c275845d031e 0x1cb413387d10a9e 0xc8c195823913be)))) (q (q (q (w 0x60c08a839d063a 0x125c2918271019e 0x40a580ff0002 0x10c02b814b1406) (w 0x2592021c0310296 0x774264891916da 0x40a580558cfe 0x13241f0896680af)) (q (w 0x15e02b80010296 0x132402fcaa712c9 0x402b806583ba 0x10e01880430296) (w 0x4264814b10d9 0x10e021800b10de 0x52c02bc4c912ad 0x4005804312d2))) (q (q (w 0x20e54a884a8087 0x10c049c4cd0001 0x26e26480008087 0x2a9c47f82ad03b5) (w 0x26c4b281dd00aa 0x2c000800d0296 0x286235801880ab 0x1f1423f825f0a9d)) (q (w 0x76c290807d042a 0x10c0b18a2900ca 0x2140b2892f12ba 0x4006814b12ca) (w 0x15408781a70016 0x340a5809b12ae 0xc62021c00b0002 0x340a5896509a6))))) (q (q (q (q (w 0x26c02180010016 0x10c005816e8087 0x277a021c0930002 0x46402b4065822a) (w 0x1dcc3ba8b031032 0xc402a80011b3e 0xc742878c8680af 0xd7c24c8a4d10ea)) (q (w 0x266c0b2899d034e 0x4042800b12fa 0x2a601881150086 0x269c34f83310031) (w 0x34a43668615047e 0x146428f86cf005a 0xd541ab835d0a2e 0x10c0d380650192))) (q (q (w 0xc408a8001092e 0x145c6f88a68805b 0x1f4401480350482 0xd7454689d70f0a) (w 0x1cb41ea835506ae 0x19439287230e56 0x125c0218d41005a 0x19e40d38031022a)) (q (w 0x2440a040298002 0x71402382630eba 0x6a43918325063e 0xd7c0e380a5023a) (w 0xa406980c502ee 0x25744ab8967034e 0x189c054809b12ca 0x45415a80550086)))) (q (q (q (w 0x2014c03100ae 0x2ae404980290432 0xa60008043033a 0xa6014814b0061) (w 0xa4372800b0549 0x2da000c0010086 0xa611a84c9099a 0x20c0a580011405)) (q (w 0xbfa000c00b0002 0x37c002400b83fa 0xb62218956800b 0x259a018c46f0141) (w 0x37c00b40358176 0x11e16980a68087 0x2db2001c4c90005 0x15600080e907ea))) (q (q (w 0x92a02bc3810ae5 0x325c00b40658002 0x72400180b88123 0x9340fb80568127) (w 0x15e00080eb0132 0x102204dc14b1231 0x40e6843b0422 0x26402b80428143)) (q (w 0x6d417180670582 0x411080eb039a 0x17a41a180ee8087 0x68407584eb136a) (w 0x19c05040578002 0x684075821b0132 0x3644db40a18002 0x52c4da89750026)))))) (q (q (q (q (q (w 0x258c02b80a11252 0x24c00089af0006 0x13d406c4057921e 0x25d2050c00312c6) (w 0x258c0a589b50026 0x2844db80010006 0x40344013935e 0x4c49489af136a)) (q (w 0x24c487805710f6 0x3524385838c8027 0x3834246802518a6 0x75c0a181070222) (w 0xe32012c4f5034e 0x1cb43c287d118a6 0x960d380250e56 0x8ec1c080e91369))) (q (q (w 0x1f1c5168d490776 0xaac27a883116a6 0xc4b1804310f6 0x10e000822101d6) (w 0xa340f98c0b032d 0xd7c3a7806d0506 0x30a02bc1a7021a 0x10243e680390456)) (q (w 0xaf466d814f0ee6 0x35417482b30ce6 0x26d41a180570182 0xc4b184ed09e6) (w 0x69c11080eb1346 0x1a600080431252 0x24a411080eb00ad 0x65a036c0010086)))) (q (q (q (w 0x102400b824903fe 0x53c0be811f1062 0xd7c33982bd0292 0x8844da834305d2) (w 0x30400080eb0466 0x10c494806900da 0x125c049890f0026 0x1a476b805680d3)) (q (w 0x3ac11080431252 0xc4b18093026e 0x4e0008013121e 0x10e0a584c10019) (w 0x15e00980030511 0x15c0a584c10105 0x17c4b340578026 0x16fc0018955046e))) (q (q (w 0x17e00980570982 0xd2034cb0f0019 0x17c03482b10006 0x15c26085bf0006) (w 0x52c00640358026 0x130401a825480af 0xd600980850006 0xc01a804311fd)) (q (w 0x1544b240358026 0x400180eb017a 0xd402180031232 0x417340138026) (w 0x1560008296806b 0x3e202fc00105d5 0x407340698002 0x20e00080ec80db))))) (q (q (q (q (w 0xafa049c00101f5 0x416040a18002 0x29e00080e8814b 0xd2a054c0010685) (w 0x41a640b78002 0x30e000836a8177 0xde200fc001003d 0x41cd40c58002)) (q (w 0x3260008132818f 0xcba066c001073d 0x41d240cf8002 0x1e000800681a3) (w 0x7e201ec0010079 0x411840d38002 0x35e00083b881ab 0xf9206dc0010245))) (q (q (w 0x41f640dd8002 0x12e000804a81bf 0x1112070c0010851 0x402d40e78002) (w 0x18e000806280b7 0xb2a074c00103dd 0x408440ed8002 0x3de000819081df)) (q (w 0xc5207cc0010399 0x407540fb8002 0x21e000808681d7 0x1aa072c00101c9) (w 0x4038406b8002 0x2ce00080b280e3 0x1ba07fc001025d 0x40d1406f8002)))) (q (q (q (w 0x40e00081128203 0x1e204ec0010139 0x40a940798002 0x41e0008212820b) (w 0x22a078c00101e1 0x4040408b8002 0x42600081e48103 0x152000c001024d)) (q (w 0x13044c2411381f2 0x4c01741178026 0x12f4009c003022e 0x45e0018442805f) (w 0x4660bc80570765 0xbc0098003022e 0x2e74015807a8027 0x7c0fe80c505fe))) (q (q (w 0x40407580a1136a 0xae009868b0206 0x1fc0fe801f055d 0x40434580a101d6) (w 0xae009802b017a 0x31417f859f00f5 0x3ac050800303fa 0xbe00981030202)) (q (w 0x7c017867f12c5 0x259400180130202 0xc08c40138006 0x1552001c0130056) (w 0x1c8c3d387c5006e 0xae04689748027 0xbe04180930811 0xd6049806b0069))))))) (q (q (q (q (q (q (w 0x92407e869d002d 0x2eca01bc003041a 0x25c0a0400f801e 0x1df43918553072a) (w 0x69c1b08b6f13d2 0x110400786bc80ff 0x53403f8467087e 0x14a44d18361021a)) (q (w 0x69c3f5849709e6 0x261406c890f06c2 0x2245d9400f921e 0xdc018873f013e) (w 0x290c4188c0b1032 0x2a431383610c02 0x964347852901ba 0x26d405486b1016e))) (q (q (w 0x364001862709d6 0x261400786270dee 0x118a007c90f0d66 0xb4c5348705091a) (w 0xc627a81a70642 0x32cc0d380950021 0xef469d401186c2 0xc840188a690222)) (q (w 0x1f3409c40318652 0x1e043c28a2d0dfe 0x9414740378efe 0x1fa438180310eb2) (w 0xc841948037072a 0x27644f98c2d0022 0x13d465985250026 0x1fac007887b1dae)))) (q (q (q (w 0xd840858137034e 0x243c4d1898f130a 0x24a400184970056 0xc5c0598016801f) (w 0x102403680db00be 0x30c2044011813a 0x2f74008401381ce 0x216407f800101e2)) (q (w 0x26d2000c6b30d16 0x32ca008c0f10026 0x4443d83670a52 0x3c49489850002) (w 0x17da000c9750056 0x29c06b86af0dda 0x2cc0b6400f8006 0x1bb41d14011840e))) (q (q (w 0x17a012c0a70436 0xc6204802b80d6 0xde03381ff03c5 0xae20480930055) (w 0x3544d0801316ed 0x1a2c07880cd020a 0x4e05381a50142 0xc202fc0fb0061)) (q (w 0x1a4089403181da 0xae076802a80db 0x640358469041d 0x224406e80990092) (w 0x47c10d86ed00a6 0x5a024c00301ce 0xc405980a5006e 0x1a403280f900da))))) (q (q (q (q (w 0xde07480488063 0x20c410b81af0099 0x21642c0819908b6 0x9a40fd4049834a) (w 0xbe40c38473150e 0x1f143ba873f13e6 0x4341b980490fa2 0x69442c89a31292)) (q (w 0x13ac35782590072 0x3a4009890f12c6 0x29c073805f135e 0x126001868f0cb2) (w 0x12541de80ad0809 0x1f147658a2d13e6 0x1242a78cc50f8e 0x69442c89a31292))) (q (q (w 0x4c487898f12c6 0x17c01c89af01d2 0x1a4432b80a701ce 0x65442c40398006) (w 0x14a401c4049834a 0x25d401b89850092 0x35a201cc001136a 0x22422d8831042e)) (q (w 0x1f340c385810332 0x1aec40c88170e7e 0x69442c810d06e6 0x4c4878d170092) (w 0x17c00489af01d2 0xdc4c280a701ce 0x25d44c280390a52 0xdc2004c9b50002)))) (q (q (q (w 0x9e42fe805b09d6 0x11d411482230ca2 0x1acc011805300e6 0x941aa86ed0436) (w 0x243c1b98cb28047 0x14a425c89630026 0x21ec0d28859130a 0x2400089b512ea)) (q (w 0x2607d80548003 0x400684c10001 0x4e001898e8003 0x258c012c4cb10b1) (w 0x1d7a01bc0010296 0xa3c6f88041087e 0x9944f489eb0aa6 0x69c019807f0486))) (q (q (w 0x24a45248b0106c2 0xbb424b85211346 0xce0008037022a 0x1abc03386450445) (w 0x14c00f80630056 0x19c352802a8073 0x9fc111864d0ca2 0xbf40298039045a)) (q (w 0x41402584ab0766 0x3cc00f802a8083 0x13ac020404983fa 0x43c370825708b6) (w 0x24a40d382fd06aa 0x425583b30092 0x5c34e80388083 0x121c1fd84a88073)))))) (q (q (q (q (q (w 0x88c033811f005e 0x13ac0298039045a 0x1040b087c50a9e 0x41449481a70a42) (w 0x425583b30092 0xcc4d789b5121e 0xde2648033806e 0x116448c82371405)) (q (w 0x12ac0198057006e 0x57c47f40398002 0xe401b817912c2 0xcc00084ab00ae) (w 0x3bc01181b88067 0xeac0d280010a42 0x86c4da80a70dda 0x59c0d288590062))) (q (q (w 0x2e400040238066 0x76019801d0046 0x2c02011c05d0001 0x69c08a8a49058e) (w 0xd8400e80010a42 0xce49480230063 0x13ac02d825d008d 0x1f14390854f0eae)) (q (w 0xbdc05884610efa 0x1c429080cb0b46 0x302c0514037820a 0x116c02d827504fa) (w 0x154c0dd883109d6 0x36c43e28d8b0a9e 0x21ec01b8999050a 0x12408289491346)))) (q (q (q (w 0x8c09b89b501be 0x7431386f70a42 0x1c400980a10d66 0x4019890f1252) (w 0x8e000814b12c6 0x168c05a40338992 0x24640188a02806f 0x4255802300ae)) (q (w 0x7c04840318066 0x7f412482228073 0x10042758d770072 0x20a43e280730a9e) (w 0x179c17b845b07a6 0x41403880cb006e 0x14840ee803111fe 0x2f244ae891902f2))) (q (q (w 0x25642d18627010a 0x74011805708b2 0xc01980010956 0x2fa40e88e768047) (w 0x1dc5c988130fbe 0x1f4c2d185ff0a42 0xf0409d403180fa 0x1e2410b8031004e)) (q (w 0x13dc6c58b4b1062 0x1c8c3e2806709d6 0x168c058807d0402 0xac24885210bfe) (w 0x544d18949014e 0x3a443d819f022a 0x1a74275800e802b 0x36a40028201080e))))) (q (q (q (q (w 0xa5411180110bfa 0x38c359822500ce 0xac31380151332 0x16074887b014e) (w 0x36c408780591331 0x41406680510182 0x1448780a10092 0x26d4074887b033e)) (q (w 0x7400088590026 0x162648023034a 0x1ba406381dd16d9 0x52c0bc80a712c6) (w 0x7431380010956 0x1600180050046 0x44c284ab0051 0x72c6d74001800a))) (q (q (w 0x122c094858f0096 0x3c408280d50812 0x1600180a10d16 0x2162007c4bd0001) (w 0x344ba4011834a 0x131c016400d801e 0x42a1814b0316 0x3841054001801a)) (q (w 0x162403786c70032 0x1a0c040808b0dae 0x101401d8eca801b 0x93c1728d410302) (w 0x1cac39e85270a3a 0x1db43b98c950faa 0x43415d830b061e 0xa2c067400f86be)))) (q (q (q (w 0x364c0c9800f050e 0x7c2007c35f1972 0x11241278d411852 0x1f5437f87cd14ca) (w 0x1e043c289d90fb6 0x2614007877d0efe 0x4344d784bd0b46 0x157c1c5816b001a)) (q (w 0x4dc2ad84970af6 0x243c4da89b71346 0xc000896312ea 0x360df80110026) (w 0x71c122877d02d1 0x3e1af852309aa 0x1b5c06f887b028e 0x425583b3136e))) (q (q (w 0x2ac0108006802b 0x3c0e382450e46 0x1e0d381150a46 0x544d785a3035a) (w 0x340a589b50026 0x2bc24b8011121e 0x10240648a44801b 0x2841c1800a801f)) (q (w 0xbc007400b8d0a 0x1ec05d400f8d0a 0xbfc027801b0166 0xf400780f30606) (w 0x2c34280a1006a 0x26d400f8004801f 0x344db800b12ea 0x3c4b1814b0002)))))))) (q (q (q (q (q (w 0x15ec2af800d136e 0x1600180010716 0x1a0430880811369 0x25d44db80051332) (w 0x19cc004400b8002 0x261128d5f052a 0x18400c80e300e9 0x5c05985f5032e)) (q (w 0xa1c60580cf0612 0x64c18882430506 0x58c09b89a30722 0xf8c4d781c9034e) (w 0x1b0c357861d044a 0x2c30d808f016e 0x2a400489b70d32 0x144cc8975136a))) (q (q (w 0x26000890f06be 0x30a41158c53007d 0x29941728c370042 0x1e144ec86ff0f9a) (w 0x434004877d0f02 0x116448789a3092e 0x2c4d781a7000a 0x26d2004c1c9037e)) (q (w 0x26dc00489850212 0xd7c65c40098002 0x12e425e8459130a 0x21ec4ba8005121e) (w 0x72409b80090242 0x9408c84588013 0x2e00484ab000a 0x71c391848f05c9)))) (q (q (q (w 0x2c2488523000e 0x1e24b890f0012 0x14003814b08b1 0x26d2003c0af0012) (w 0x72c6d8801b020a 0x1c05089b71332 0x1324002c001000a 0x260008967000f)) (q (w 0x14003815512c9 0x1600280430012 0x102a003c001136d 0xac1d18067020e) (w 0x1b8c10d805300f2 0x1c00284711252 0x128c068400992c6 0x24a400389b501ee))) (q (q (w 0x243138003000a 0x894664400992c6 0x2b740dc82050556 0x11407a81730166) (w 0x344623808701fa 0x29c34c80d301ca 0x4409b8a27136a 0x1400484911252)) (q (w 0x400180070d06 0xe0c58009017e 0x130448d84c90135 0x14b2002c0050006) (w 0xc00281dd1162 0xc26080570002 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h60 h62 h64 h79 h92 h100 h108 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721076 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,Z969,(R u100 Z1867 100),Z2812⟩,⟨⟨Z287,(R Z3981 u20 20),Z287,Z287⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u121 Z3036 121)⟩,⟨⟨Z509,Z4055,Z509,Z509⟩,(R Z1390 u92 92),Z2361,Z3322⟩,⟨⟨(R u15 Z745 15),Z4136,(R u15 Z745 15),(R u15 Z745 15)⟩,Z1592,Z2601,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3901,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1039 u92 92),(R u37 Z1911 37),Z2855⟩,⟨⟨Z403,Z4000,Z403,Z403⟩,Z1221,(R u108 Z2147 108),(R u121 Z3144 121)⟩,⟨⟨Z541,Z4072,Z541,Z541⟩,Z1503,Z2388,Z3417⟩,⟨⟨Z793,Z4155,Z793,Z793⟩,(R Z1653 u92 92),Z2647,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3924,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u37 Z1962 37),Z2889⟩,⟨⟨Z459,(R Z4019 u20 20),Z459,Z459⟩,(R u121 Z1268 121),(R u108 (R u100 Z2257 100) 108),Z3241⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4092,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1539,(R Z2433 u79 79),Z3495⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1734 u36 36),Z2688,Z3746⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3943 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u21 Z1131 21),Z2025,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z480,Z4037,Z480,Z480⟩,Z1331,(R u37 Z2287 37),Z3297⟩,⟨⟨Z651,Z4120,Z651,Z651⟩,Z1560,Z2541,Z3563⟩,⟨Z922,(R u100 Z1798 100),Z2765,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3871,(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,(R u101 Z1890 101),Z2823⟩,⟨⟨Z300,Z3985,Z300,Z300⟩,Z1196,(R u121 Z2102 121),(R u121 Z3040 121)⟩,⟨⟨Z516,Z4059,Z516,Z516⟩,Z1447,Z2371,Z3328⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,(R Z1605 u79 79),(R Z2616 u59 59),Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3907,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1049 21),(R u101 Z1935 101),Z2865⟩,⟨⟨(R u1 Z408 1),Z4007,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1225,(R Z2168 u122 122),(R Z3205 u122 122)⟩,⟨⟨Z554,(R Z4076 u60 60),Z554,Z554⟩,Z1514,(R u15 Z2392 15),Z3436⟩,⟨⟨Z797,(R Z4159 u62 62),Z797,Z797⟩,(R Z1657 u92 92),(R u100 Z2676 100),Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2906⟩,⟨⟨Z465,(R Z4024 u20 20),Z465,Z465⟩,Z1282,(R u108 (R u100 Z2263 100) 108),Z3258⟩,⟨⟨Z596,(R Z4097 u60 60),Z596,Z596⟩,Z1543,Z2450,Z3506⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1752 100),(R u100 Z2692 100),Z3760⟩⟩,⟨⟨⟨Z179,Z3947,Z179,Z179⟩,(R u21 Z1141 21),(R u100 Z2043 100),(R u121 Z2938 121)⟩,⟨⟨Z491,Z4042,Z491,Z491⟩,(R Z1339 u122 122),Z2325,Z3303⟩,⟨⟨Z684,Z4124,Z684,Z684⟩,(R u15 Z1565 15),(R Z2563 u58 58),Z3570⟩,⟨Z927,Z1808,Z2790,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,(R u101 Z1895 101),Z2837⟩,⟨⟨Z359,Z3989,Z359,Z359⟩,Z1213,Z2117,(R u57 Z3117 57)⟩,⟨⟨Z520,(R Z4063 u62 62),Z520,Z520⟩,(R u21 Z1467 21),Z2375,Z3339⟩,⟨⟨(R u15 Z782 15),(R Z4146 u62 62),(R u15 Z782 15),(R u15 Z782 15)⟩,(R (R Z1629 u28 28) u64 64),Z2630,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3915 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u101 Z1939 101),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4011 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1232,(R (R Z2194 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R Z561 u79 79),Z4082,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1527,(R u15 Z2400 15),Z3446⟩,⟨⟨Z819,(R Z4163 u62 62),Z819,Z819⟩,(R u37 (R u1 Z1677 1) 37),Z2680,Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3933,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z2910⟩,⟨⟨Z472,(R Z4029 u20 20),Z472,Z472⟩,(R Z1309 u28 28),(R u108 Z2268 108),Z3262⟩,⟨⟨(R u108 Z606 108),Z4101,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1548,(R Z2459 u64 64),Z3522⟩,⟨Z883,Z1763,(R u37 (R u21 Z2716 21) 37),Z3764⟩⟩,⟨⟨⟨Z184,Z3952,Z184,Z184⟩,Z1154,(R u100 Z2054 100),(R u121 Z2942 121)⟩,⟨⟨Z497,Z4046,Z497,Z497⟩,(R (R Z1363 u28 28) u59 59),Z2336,Z3308⟩,⟨⟨Z701,Z4128,Z701,Z701⟩,Z1571,(R Z2588 u122 122),Z3577⟩,⟨Z934,(R u108 (R u100 Z1849 100) 108),Z2796,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,Z1905,Z2842⟩,⟨⟨Z395,Z3996,Z395,Z395⟩,Z1217,(R (R Z2140 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨⟨Z528,Z4068,Z528,Z528⟩,(R u85 Z1488 85),Z2383,Z3359⟩,⟨⟨(R u15 Z786 15),(R Z4151 u60 60),(R u15 Z786 15),(R u15 Z786 15)⟩,Z1634,Z2643,Z3663⟩⟩,⟨⟨⟨Z88,Z3920,Z88,Z88⟩,(R u85 Z1069 85),Z1958,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4015,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),(R u108 (R u100 Z2251 100) 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z566,Z4086,Z566,Z566⟩,Z1533,Z2425,Z3460⟩,⟨⟨(R Z825 u79 79),(R Z4167 u62 62),(R Z825 u79 79),(R Z825 u79 79)⟩,(R u101 (R u65 Z1704 65) 101),Z2684,Z3721⟩⟩,⟨⟨⟨Z139,(R Z3937 u60 60),Z139,Z139⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨Z476,(R Z4033 u20 20),Z476,Z476⟩,(R Z1313 u58 58),(R u37 Z2278 37),Z3293⟩,⟨⟨(R u15 Z621 15),Z4116,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u15 Z1556 15),Z2485,Z3545⟩,⟨Z903,(R Z1787 u36 36),(R u101 (R u85 Z2742 85) 101),Z3782⟩⟩,⟨⟨⟨Z261,Z3957,Z261,Z261⟩,(R u85 Z1166 85),(R u57 Z2067 57),(R u121 Z3026 121)⟩,⟨⟨Z504,Z4050,Z504,Z504⟩,(R Z1367 u59 59),Z2347,Z3317⟩,⟨⟨Z722,Z4132,Z722,Z722⟩,Z1583,(R Z2593 u122 122),Z3602⟩,⟨(R Z957 u20 20),(R u108 (R u100 Z1858 100) 108),Z2803,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,Z970,(R u37 Z1875 37),Z2813⟩,⟨⟨Z288,(R Z3982 u20 20),Z288,Z288⟩,Z1182,(R u121 Z2093 121),(R u121 Z3037 121)⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,(R Z1391 u92 92),Z2365,Z3323⟩,⟨⟨(R u15 Z747 15),Z4137,(R u15 Z747 15),(R u15 Z747 15)⟩,Z1597,Z2604,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3902,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1040 u92 92),(R u37 Z1913 37),Z2856⟩,⟨⟨Z404,Z4004,Z404,Z404⟩,Z1222,(R u108 Z2156 108),Z3188⟩,⟨⟨Z542,Z4073,Z542,Z542⟩,Z1506,(R u15 Z2389 15),Z3432⟩,⟨⟨Z794,(R Z4156 u60 60),Z794,Z794⟩,(R Z1654 u92 92),Z2648,Z3683⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3925,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1078 21),(R u37 Z1969 37),Z2894⟩,⟨⟨Z460,(R Z4020 u20 20),Z460,Z460⟩,(R u121 Z1271 121),(R u108 (R u100 Z2258 100) 108),Z3245⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4094,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1540,Z2435,Z3500⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1735 u36 36),(R u100 Z2689 100),Z3756⟩⟩,⟨⟨⟨Z173,Z3944,Z173,Z173⟩,(R u21 Z1132 21),Z2026,(R u121 Z2935 121)⟩,⟨⟨Z484,Z4039,Z484,Z484⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2291 37),Z3299⟩,⟨⟨Z671,(R Z4121 u60 60),Z671,Z671⟩,(R u15 Z1561 15),Z2557,Z3564⟩,⟨Z923,(R u100 Z1799 100),Z2766,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u101 Z1891 101),Z2824⟩,⟨⟨(R u15 Z305 15),Z3986,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1197,(R u121 Z2106 121),(R u121 Z3041 121)⟩,⟨⟨(R u15 Z517 15),Z4060,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u21 Z1449 21),Z2372,Z3331⟩,⟨⟨(R u15 Z778 15),Z4141,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1606,(R Z2618 u59 59),Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3908,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1052 21),(R u101 Z1936 101),Z2869⟩,⟨⟨(R u1 Z411 1),Z4008,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1226,Z2170,(R Z3206 u122 122)⟩,⟨⟨Z558,(R Z4077 u62 62),Z558,Z558⟩,Z1517,Z2394,Z3437⟩,⟨⟨Z814,Z4160,Z814,Z814⟩,(R Z1658 u92 92),Z2677,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u37 Z1974 37),Z2907⟩,⟨⟨Z466,(R Z4025 u20 20),Z466,Z466⟩,Z1288,(R u108 (R u100 Z2264 100) 108),Z3259⟩,⟨⟨(R u108 Z600 108),(R Z4098 u60 60),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1544,(R (R Z2456 u44 44) u64 64),Z3517⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1754 100),(R u100 Z2693 100),Z3761⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3948,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1142 21),(R u100 Z2044 100),(R u121 Z2939 121)⟩,⟨⟨Z492,Z4043,Z492,Z492⟩,(R (R Z1340 u92 92) u122 122),Z2329,Z3304⟩,⟨⟨Z687,Z4125,Z687,Z687⟩,Z1566,(R Z2565 u58 58),Z3572⟩,⟨Z929,Z1811,Z2791,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1016,(R u101 Z1898 101),Z2839⟩,⟨⟨Z360,Z3990,Z360,Z360⟩,Z1214,Z2135,(R u57 Z3118 57)⟩,⟨⟨Z521,Z4064,Z521,Z521⟩,(R u85 Z1475 85),Z2377,Z3341⟩,⟨⟨(R u15 Z783 15),Z4147,(R u15 Z783 15),(R u15 Z783 15)⟩,(R Z1630 u64 64),Z2632,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3916 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u101 Z1940 101),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4012 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨⟨(R Z563 u79 79),Z4083,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1529,(R u15 Z2401 15),Z3449⟩,⟨⟨Z820,Z4164,Z820,Z820⟩,(R u101 (R u65 Z1692 65) 101),(R u100 Z2681 100),Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3934,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R u101 Z1995 101),Z2911⟩,⟨⟨Z473,(R Z4030 u20 20),Z473,Z473⟩,(R (R Z1310 u28 28) u58 58),(R u108 (R u100 Z2269 100) 108),Z3263⟩,⟨⟨(R Z612 u92 92),Z4102,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1550,(R (R Z2460 u44 44) u64 64),Z3524⟩,⟨Z900,Z1765,(R u37 (R u21 Z2719 21) 37),Z3775⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3953,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1156 85),(R u100 Z2055 100),(R u121 Z2943 121)⟩,⟨⟨Z499,(R Z4047 u60 60),Z499,Z499⟩,(R (R Z1364 u28 28) u59 59),Z2340,Z3309⟩,⟨⟨Z710,Z4129,Z710,Z710⟩,(R u15 Z1572 15),(R Z2589 u122 122),Z3578⟩,⟨Z936,(R u108 (R u100 Z1852 100) 108),Z2797,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3895,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1036 u92 92),(R u37 Z1906 37),Z2849⟩,⟨⟨Z399,Z3997,Z399,Z399⟩,Z1218,(R (R Z2141 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R u15 Z530 15),Z4069,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1496,Z2385,Z3390⟩,⟨⟨(R u15 Z787 15),(R Z4152 u62 62),(R u15 Z787 15),(R u15 Z787 15)⟩,Z1641,Z2644,Z3665⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3921,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1073 85),(R u37 Z1959 37),Z2886⟩,⟨⟨(R u65 Z446 65),Z4016,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1248 57),(R u108 Z2252 108),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z587 u44 44),Z4089,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1536,Z2429,Z3462⟩,⟨(R Z826 u79 79),Z1712,(R u100 Z2685 100),Z3722⟩⟩,⟨⟨⟨Z141,(R Z3938 u62 62),Z141,Z141⟩,Z1128,Z2011,(R u57 Z2926 57)⟩,⟨⟨Z477,Z4034,Z477,Z477⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2281 37),Z3294⟩,⟨⟨(R u15 Z622 15),Z4117,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1557,(R u57 Z2490 57),Z3546⟩,⟨(R Z906 u20 20),(R Z1788 u36 36),(R u101 (R u85 Z2745 85) 101),Z3784⟩⟩,⟨⟨⟨Z262,(R Z3958 u60 60),Z262,Z262⟩,(R u85 Z1168 85),(R u57 Z2070 57),(R u121 Z3027 121)⟩,⟨⟨Z505,Z4051,Z505,Z505⟩,Z1384,(R Z2353 u62 62),Z3318⟩,⟨⟨Z723,Z4133,Z723,Z723⟩,Z1584,Z2594,Z3613⟩,⟨(R Z959 u20 20),(R u108 (R u100 Z1859 100) 108),Z2804,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,Z971,(R u37 (R Z1888 u5 5) 37),Z2814⟩,⟨⟨(R Z296 u69 69),Z3983,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1190,(R u121 Z2096 121),(R u121 Z3038 121)⟩,⟨⟨(R u15 Z513 15),Z4057,(R u15 Z513 15),(R u15 Z513 15)⟩,(R Z1392 u92 92),Z2367,Z3325⟩,⟨⟨(R u15 Z748 15),(R Z4138 u60 60),(R u15 Z748 15),(R u15 Z748 15)⟩,(R Z1600 u79 79),Z2613,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3903,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1041 u92 92),(R u101 Z1933 101),Z2858⟩,⟨⟨Z405,Z4005,Z405,Z405⟩,Z1223,(R u108 Z2158 108),Z3199⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,Z1511,Z2390,Z3433⟩,⟨⟨Z795,(R Z4157 u60 60),Z795,Z795⟩,(R Z1655 u92 92),(R (R (R Z2672 u20 20) u36 36) u60 60),Z3689⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3926,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1080 21),(R u37 Z1970 37),Z2900⟩,⟨⟨Z462,(R Z4021 u20 20),Z462,Z462⟩,(R u121 Z1274 121),(R u108 (R u100 Z2260 100) 108),Z3246⟩,⟨⟨Z593,Z4095,Z593,Z593⟩,Z1541,Z2437,Z3501⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1749 100),(R u100 Z2690 100),Z3758⟩⟩,⟨⟨⟨Z175,Z3945,Z175,Z175⟩,(R u21 Z1133 21),Z2031,(R u121 Z2936 121)⟩,⟨⟨Z486,Z4040,Z486,Z486⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2304 101),Z3301⟩,⟨⟨Z678,(R Z4122 u62 62),Z678,Z678⟩,Z1562,Z2560,Z3566⟩,⟨Z924,(R u100 Z1800 100),(R Z2777 u62 62),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R u101 Z1892 101),Z2826⟩,⟨⟨(R u15 Z308 15),Z3987,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1202,(R u121 Z2109 121),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u15 Z518 15),Z4061,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u21 Z1452 21),Z2373,Z3333⟩,⟨⟨(R u15 Z780 15),Z4143,(R u15 Z780 15),(R u15 Z780 15)⟩,(R Z1627 u28 28),(R Z2619 u59 59),Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3909,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1053 21),(R u101 Z1937 101),Z2875⟩,⟨⟨(R u1 Z417 1),Z4009,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,(R (R Z2191 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨⟨(R Z559 u79 79),Z4078,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1524 u62 62),(R u15 Z2395 15),Z3439⟩,⟨⟨Z815,Z4161,Z815,Z815⟩,(R u37 (R u1 Z1666 1) 37),Z2678,Z3712⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3931,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),Z1983,Z2908⟩,⟨⟨Z469,(R Z4027 u20 20),Z469,Z469⟩,Z1294,(R u108 (R u100 Z2266 100) 108),Z3260⟩,⟨⟨Z602,(R Z4099 u62 62),Z602,Z602⟩,Z1545,(R Z2457 u44 44),Z3519⟩,⟨(R u85 (R u65 Z873 65) 85),Z1755,Z2700,Z3762⟩⟩,⟨⟨⟨Z181,Z3950,Z181,Z181⟩,(R u21 Z1143 21),(R u100 Z2049 100),(R u121 Z2940 121)⟩,⟨⟨Z495,Z4044,Z495,Z495⟩,Z1341,Z2330,Z3305⟩,⟨⟨Z690,Z4126,Z690,Z690⟩,(R u15 Z1569 15),(R Z2566 u58 58),Z3574⟩,⟨Z930,Z1817,Z2793,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,(R u101 Z1901 101),Z2840⟩,⟨⟨Z363,Z3992,Z363,Z363⟩,Z1215,(R (R Z2138 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨Z522,Z4065,Z522,Z522⟩,(R u85 Z1482 85),Z2379,Z3351⟩,⟨⟨(R u15 Z784 15),Z4148,(R u15 Z784 15),(R u15 Z784 15)⟩,(R (R Z1631 u28 28) u64 64),Z2641,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3917,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1065 85),(R u101 Z1941 101),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4013 u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1239 57),(R u108 Z2203 108),Z3227⟩,⟨⟨(R Z564 u79 79),Z4084,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1530,Z2416,Z3454⟩,⟨⟨Z822,(R (R Z4165 u60 60) u62 62),Z822,Z822⟩,(R u101 (R u65 Z1698 65) 101),Z2682,Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3935,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z474,(R (R Z4031 u20 20) u60 60),Z474,Z474⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2272 108),Z3291⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,Z1553,(R (R Z2461 u44 44) u64 64),Z3525⟩,⟨Z901,Z1782,(R u37 (R u21 Z2720 21) 37),Z3776⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3954,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1157 85),(R u100 Z2056 100),(R u121 Z2944 121)⟩,⟨⟨Z502,(R Z4048 u62 62),Z502,Z502⟩,(R (R Z1365 u28 28) u59 59),Z2342,Z3314⟩,⟨⟨Z712,(R Z4130 u60 60),Z712,Z712⟩,(R u15 Z1573 15),(R Z2591 u122 122),Z3579⟩,⟨Z954,(R u108 (R u100 Z1853 100) 108),Z2799,Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3896,Z35,Z35⟩,(R Z1037 u92 92),(R u37 Z1907 37),Z2850⟩,⟨⟨Z400,Z3998,Z400,Z400⟩,Z1219,(R Z2142 u58 58),(R u121 Z3138 121)⟩,⟨⟨(R u15 Z531 15),Z4070,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1500,(R u15 Z2386 15),Z3410⟩,⟨⟨Z789,Z4153,Z789,Z789⟩,Z1642,Z2645,Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3922 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),Z2887⟩,⟨⟨(R u65 Z447 65),(R Z4017 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1251 57),(R u108 (R u100 Z2254 100) 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4090,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1537,(R Z2430 u79 79),Z3465⟩,⟨(R Z828 u79 79),Z1729,Z2686,Z3724⟩⟩,⟨⟨⟨Z146,Z3939,Z146,Z146⟩,Z1129,Z2019,(R u57 Z2927 57)⟩,⟨⟨Z478,Z4035,Z478,Z478⟩,Z1319,(R u37 Z2284 37),Z3295⟩,⟨⟨(R Z643 u5 5),Z4118,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1558,(R u121 Z2516 121),Z3547⟩,⟨Z920,(R u100 Z1796 100),(R u101 (R u85 Z2746 85) 101),Z3786⟩⟩,⟨⟨⟨Z284,(R Z3959 u62 62),Z284,Z284⟩,(R u85 Z1169 85),(R u57 Z2074 57),(R u121 Z3028 121)⟩,⟨⟨Z506,Z4052,Z506,Z506⟩,(R Z1388 u92 92),(R Z2354 u62 62),Z3319⟩,⟨⟨(R u15 Z734 15),Z4134,(R u15 Z734 15),(R u15 Z734 15)⟩,Z1586,Z2598,Z3614⟩,⟨Z967,(R u108 (R u100 Z1862 100) 108),Z2806,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u101 Z1889 101),Z2815⟩,⟨⟨(R Z298 u69 69),Z3984,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1191,(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨⟨Z515,Z4058,Z515,Z515⟩,Z1393,Z2369,Z3327⟩,⟨⟨(R u15 Z749 15),(R Z4139 u62 62),(R u15 Z749 15),(R u15 Z749 15)⟩,(R Z1603 u79 79),(R Z2615 u59 59),Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3905,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R u101 Z1934 101),Z2859⟩,⟨⟨Z406,Z4006,Z406,Z406⟩,Z1224,Z2161,Z3204⟩,⟨⟨Z548,Z4075,Z548,Z548⟩,Z1512,(R u15 Z2391 15),Z3434⟩,⟨⟨Z796,(R Z4158 u62 62),Z796,Z796⟩,Z1656,Z2675,Z3707⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3927,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1081 21),(R u37 Z1971 37),Z2905⟩,⟨⟨Z463,(R Z4023 u20 20),Z463,Z463⟩,(R u121 Z1277 121),(R u108 Z2261 108),Z3257⟩,⟨⟨(R u108 Z595 108),Z4096,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1542,Z2439,Z3505⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1750 100),Z2691,Z3759⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3946,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1140 21),(R Z2034 u36 36),(R u121 Z2937 121)⟩,⟨⟨Z488,Z4041,Z488,Z488⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2313 101),Z3302⟩,⟨⟨Z681,Z4123,Z681,Z681⟩,(R u15 Z1563 15),(R Z2562 u58 58),Z3569⟩,⟨Z925,(R u100 Z1801 100),(R Z2778 u62 62),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u101 Z1894 101),Z2829⟩,⟨⟨(R Z323 u5 5),Z3988,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1205 u20 20),Z2112,Z3105⟩,⟨⟨(R u15 Z519 15),(R Z4062 u60 60),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u21 Z1455 21),Z2374,Z3337⟩,⟨⟨(R u15 Z781 15),(R Z4145 u60 60),(R u15 Z781 15),(R u15 Z781 15)⟩,(R (R Z1628 u28 28) u64 64),Z2627,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3911,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z2878⟩,⟨⟨Z429,Z4010,Z429,Z429⟩,Z1228,(R (R Z2193 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨(R Z560 u79 79),Z4081,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1525 u62 62),Z2399,Z3445⟩,⟨⟨Z817,(R Z4162 u60 60),Z817,Z817⟩,(R u37 (R u1 Z1672 1) 37),(R u100 Z2679 100),Z3713⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3932,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u101 Z1986 101),Z2909⟩,⟨⟨Z471,(R Z4028 u20 20),Z471,Z471⟩,Z1296,(R u108 (R u100 Z2267 100) 108),Z3261⟩,⟨⟨(R u108 Z604 108),(R Z4100 u62 62),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1546,(R (R Z2458 u44 44) u64 64),Z3521⟩,⟨(R u85 (R u65 Z875 65) 85),Z1758,(R u37 (R u21 Z2710 21) 37),Z3763⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3951,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1145 21),(R u100 Z2050 100),(R u121 Z2941 121)⟩,⟨⟨Z496,Z4045,Z496,Z496⟩,Z1358,Z2333,Z3306⟩,⟨⟨Z697,Z4127,Z697,Z697⟩,(R u15 Z1570 15),Z2586,Z3575⟩,⟨Z932,(R u108 (R u100 Z1846 100) 108),Z2794,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u101 (R Z1904 u69 69) 101),Z2841⟩,⟨⟨Z372,Z3995,Z372,Z372⟩,Z1216,(R Z2139 u44 44),(R Z3129 u62 62)⟩,⟨⟨(R u15 Z525 15),Z4066,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u85 Z1487 85),Z2382,Z3353⟩,⟨⟨(R u15 Z785 15),Z4149,(R u15 Z785 15),(R u15 Z785 15)⟩,(R (R Z1632 u28 28) u64 64),Z2642,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3918,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),Z1957,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4014 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),Z2222,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z565,Z4085,Z565,Z565⟩,Z1532,Z2420,Z3458⟩,⟨⟨Z823,(R Z4166 u60 60),Z823,Z823⟩,(R u101 (R u65 Z1703 65) 101),(R u100 Z2683 100),Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3936,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨⟨Z475,(R (R Z4032 u20 20) u62 62),Z475,Z475⟩,(R (R Z1312 u28 28) u58 58),Z2276,Z3292⟩,⟨⟨(R u15 Z619 15),Z4115,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1554,(R u108 Z2474 108),Z3540⟩,⟨Z902,Z1785,(R u101 (R u85 Z2736 85) 101),Z3780⟩⟩,⟨⟨⟨Z258,Z3955,Z258,Z258⟩,(R u85 Z1159 85),Z2064,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z503,Z4049,Z503,Z503⟩,(R (R Z1366 u28 28) u59 59),Z2344,Z3315⟩,⟨⟨Z721,(R Z4131 u62 62),Z721,Z721⟩,Z1580,(R Z2592 u122 122),Z3598⟩,⟨Z956,(R u108 (R u100 Z1855 100) 108),Z2802,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3899,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1038,(R u37 Z1910 37),Z2853⟩,⟨⟨Z402,Z3999,Z402,Z402⟩,Z1220,(R (R Z2143 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z532,Z4071,Z532,Z532⟩,Z1501,Z2387,Z3412⟩,⟨⟨Z790,Z4154,Z790,Z790⟩,Z1647,Z2646,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3923,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u37 Z1961 37),Z2888⟩,⟨⟨Z455,(R Z4018 u20 20),Z455,Z455⟩,(R u121 Z1265 121),(R u108 Z2255 108),(R Z3237 u59 59)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4091,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1538,(R Z2431 u79 79),Z3467⟩,⟨Z830,Z1732,(R u100 Z2687 100),Z3742⟩⟩,⟨⟨⟨Z152,Z3942,Z152,Z152⟩,(R u21 Z1130 21),Z2020,(R u57 Z2928 57)⟩,⟨⟨Z479,Z4036,Z479,Z479⟩,Z1320,(R u37 Z2285 37),Z3296⟩,⟨⟨Z650,Z4119,Z650,Z650⟩,(R u15 Z1559 15),Z2537,Z3551⟩,⟨Z921,(R u100 Z1797 100),Z2753,Z3787⟩⟩,⟨⟨⟨Z286,Z3960,Z286,Z286⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u121 Z3029 121)⟩,⟨⟨Z507,Z4054,Z507,Z507⟩,(R Z1389 u92 92),Z2358,Z3321⟩,⟨⟨(R u15 Z743 15),Z4135,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1588,Z2600,Z3615⟩,⟨Z968,(R u108 (R u100 Z1864 100) 108),Z2811,Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
