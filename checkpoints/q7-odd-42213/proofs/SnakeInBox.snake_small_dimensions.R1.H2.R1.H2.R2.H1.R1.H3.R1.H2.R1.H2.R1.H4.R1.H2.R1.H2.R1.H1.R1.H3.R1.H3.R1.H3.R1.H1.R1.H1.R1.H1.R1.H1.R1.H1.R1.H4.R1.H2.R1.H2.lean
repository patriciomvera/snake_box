import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2721400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (lf 3288703013) (lf 7315496973) (lf 1957999)) (node (node (lf 95667176464518) (lf 12080930868) (lf 95667176464518) (lf 95667176464518)) (lf 3959873587) (lf 9003002017000365523092) (lf 2056403)) (node (node (lf 1220745) (lf 117659958689846) (lf 1220745) (lf 1220745)) (lf 4362575901) (lf 53332690034775) (lf 141304358969585)) (node (node (lf 1351843) (lf 131955757547606) (lf 1351843) (lf 1351843)) (lf 581699) (lf 13208337187768711561254) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 14027448519) (lf 140203773452495)) (node (node (lf 14161191059) (lf 15302156388) (lf 14161191059) (lf 14161191059)) (lf 1387141674136010772) (lf 1761493) (lf 17114783975)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (lf 35738356244535) (lf 140202833862871) (lf 3195139)) (node (node (lf 125906229502117) (lf 15772467302) (lf 125906229502117) (lf 125906229502117)) (lf 125907840311429) (lf 66528037642343) (lf 3244363))) (node (node (node (lf 10134610055) (lf 100065222246416) (lf 10134610055) (lf 10134610055)) (lf 12819226767) (lf 12396716465226540220432) (lf 13577312604388730732592)) (node (node (lf 14295408787) (lf 1597608) (lf 14295408787) (lf 14295408787)) (lf 1396149973036613654) (lf 1117015867253227720) (lf 1007707)) (node (node (lf 6375858209) (lf 1925187) (lf 6375858209) (lf 6375858209)) (lf 106115691405495) (lf 17248821469) (lf 3391763)) (node (lf 127004935774343) (lf 127008023044231) (lf 136904835899561) (lf 3473751))) (node (node (node (lf 11342585993) (lf 105563585773596) (lf 11342585993) (lf 11342585993)) (lf 106114751766697) (lf 14698586323) (lf 1007699)) (node (node (lf 5838659591) (lf 13423247412) (lf 5838659591) (lf 5838659591)) (lf 12685107355) (lf 53332555767885) (lf 208914457788476)) (node (node (lf 53330676293649) (lf 16644636792) (lf 53330676293649) (lf 53330676293649)) (lf 1441187618913386528) (lf 13134568226422339960868) (lf 3326251)) (node (lf 1044928033423917192) (lf 1695949) (lf 1925347) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (lf 3020201997) (lf 15906480325) (lf 69826572574799)) (node (node (lf 6493974569610265067656) (lf 12886237248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550840499) (lf 1540282755446358038) (lf 1728691)) (node (node (lf 1946378259) (lf 12214689846) (lf 1946378259) (lf 1946378259)) (lf 95507501207548606221221916) (lf 69825498701911) (lf 141304358904001)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 1630403) (lf 131407143526599) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (lf 3288719375) (lf 14966972615) (lf 8855513644349823500462)) (node (node (lf 1220629) (lf 1335403) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 16711868617) (lf 16577781943)) (node (node (lf 85837127663781805736230924) (lf 136352327729216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4362592311) (lf 1008928926708973774) (lf 3326211)) (node (node (lf 8412490009117514285188) (lf 16107044971) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670172895966150788) (lf 136904835916005) (lf 3211601))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 132506252353741) (lf 141303419363505)) (node (node (lf 12147990677) (lf 15033761888) (lf 12147990677) (lf 12147990677)) (lf 855784546461073558) (lf 104576584825608357357961242) (lf 17114816731)) (node (node (lf 10551960982613844508686) (lf 16107724912) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 140200686117039) (lf 6913040483) (lf 3522845)) (node (lf 8486285992611741450374) (lf 8486466154191170060422) (lf 136904835670185) (lf 3440987))) (node (node (node (lf 7379454313395251101828) (lf 117658213859356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607917) (lf 14698569875) (lf 679987)) (node (node (lf 14429642899) (lf 125356405981236) (lf 14429642899) (lf 14429642899)) (lf 9224227824150620029082) (lf 6510321693) (lf 1720444884831944766)) (node (node (lf 106113677893777) (lf 125358553464916) (lf 106113677893777) (lf 106113677893777)) (lf 106115691323553) (lf 9003056068993060733092) (lf 3375413)) (node (lf 10994736881380318609442) (lf 1695939) (lf 62129722662957) (lf 3506533)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252850312) (lf 1638563) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824083) (lf 14967038151) (lf 16712114357)) (node (node (lf 10404369013426366930962) (lf 139650191573046) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557138605) (lf 8523620447) (lf 141303956119745)) (node (node (lf 10773348923200854310916) (lf 136354475212896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 55531042086981) (lf 9076870068535266394278) (lf 3293509))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449600047) (lf 16040714383) (lf 62129856946257)) (node (node (lf 29139004465157) (lf 16643981347) (lf 29139004465157) (lf 29139004465157)) (lf 9002857884217955877012) (lf 1843413) (lf 25233924200)) (node (node (lf 8117414157133615939732) (lf 14227767363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523358271) (lf 53332690051153) (lf 3482023)) (node (node (lf 56628540137479) (lf 17046683755) (lf 56628540137479) (lf 56628540137479)) (lf 56630687883271) (lf 132506789404873) (lf 3391829))) (node (node (node (lf 11342520455) (lf 131951059927056) (lf 11342520455) (lf 11342520455)) (lf 62126769446957) (lf 8855446076609906966728) (lf 141303419117745)) (node (node (lf 14295670933) (lf 1925288) (lf 14295670933) (lf 14295670933)) (lf 1107989974220062870) (lf 16846119067) (lf 8255283293)) (node (node (lf 4362346525) (lf 14228717652) (lf 4362346525) (lf 4362346525)) (lf 1144019871287689390) (lf 1876069) (lf 3309861)) (node (lf 97318121824393) (lf 15638012103) (lf 9150666052578913616040) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 10469859356) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607889) (lf 1531274456545771588) (lf 2007267)) (node (node (lf 118209782145171) (lf 131953475846196) (lf 118209782145171) (lf 118209782145171)) (lf 4362575931) (lf 123709890977949) (lf 141304358756543)) (node (node (lf 15100813457) (lf 131955623329876) (lf 15100813457) (lf 15100813457)) (lf 141300197728433) (lf 61029942616135) (lf 3522869)) (node (lf 1925293) (lf 1925339) (lf 7315693613) (lf 3457383)))) (node (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 7449747535) (lf 132507192058031)) (node (node (lf 3422724115) (lf 14362632278) (lf 3422724115) (lf 3422724115)) (lf 1387141674136125476) (lf 122609976533143) (lf 1117027413064843444)) (node (node (lf 102265051635858) (lf 116561118134336) (lf 102265051635858) (lf 102265051635858)) (lf 864795044787683500) (lf 6376054863) (lf 1157564758318907584)) (node (node (lf 99517145063557) (lf 131956697071716) (lf 99517145063557) (lf 99517145063557)) (lf 125907840344261) (lf 9076870067985174806694) (lf 3293511))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 53331750412305) (lf 62129454063665)) (node (node (lf 10182836931262867980292) (lf 12080971828) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 30239992635415) (lf 16711950537) (lf 17249018089)) (node (node (lf 4228128795) (lf 15033172035) (lf 4228128795) (lf 4228128795)) (lf 4228309039) (lf 12986944728738600452128) (lf 3227913)) (node (node (lf 96218610196615) (lf 139654620758136) (lf 96218610196615) (lf 96218610196615)) (lf 127008023060679) (lf 136905372803301) (lf 3539285))) (node (node (node (lf 110510650499205) (lf 10940022812) (lf 110510650499205) (lf 110510650499205)) (lf 97318524493969) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 4094124083) (lf 6510321755) (lf 208915397443676)) (node (node (lf 6510092321) (lf 15436677222) (lf 6510092321) (lf 6510092321)) (lf 1441187619047702576) (lf 59930162274341) (lf 3162411)) (node (lf 128104447385737) (lf 8560226109437932765320) (lf 876643) (lf 3539297))) (node (node (node (lf 1140973575) (lf 139648446742556) (lf 1140973575) (lf 1140973575)) (lf 1466419) (lf 1531274456545656852) (lf 2023651)) (node (node (lf 1237141) (lf 12214362166) (lf 1237141) (lf 1237141)) (lf 35738221977629) (lf 1008927827197329612) (lf 9445881521099733975230)) (node (node (lf 303139) (lf 125358687682646) (lf 303139) (lf 303139)) (lf 1153027620231151776) (lf 56631493189671) (lf 3506487)) (node (lf 1532067) (lf 7315529805) (lf 132507057627309) (lf 3342703))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 14027432133) (lf 69826572574823)) (node (node (lf 113261375774854) (lf 12214255651) (lf 113261375774854) (lf 113261375774854)) (lf 3691405331) (lf 1761367) (lf 2056371)) (node (node (lf 1319049) (lf 123157516910646) (lf 1319049) (lf 1319049)) (lf 4094074925) (lf 69825498701915) (lf 141304358969569)) (node (node (lf 1368227) (lf 136353804124246) (lf 1368227) (lf 1368227)) (lf 680003) (lf 131407277777095) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 14966989007) (lf 140203773452463)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 103915996995749) (lf 15101255881) (lf 17114783959)) (node (node (lf 33537319477275) (lf 12885778496) (lf 33537319477275) (lf 33537319477275)) (lf 4362592315) (lf 140202833862863) (lf 3227907)) (node (node (lf 125905692565637) (lf 131956831289446) (lf 125905692565637) (lf 125905692565637)) (lf 125908377182341) (lf 66528037642341) (lf 3293515))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 132505178595529) (lf 141303419363565)) (node (node (lf 99516339626131) (lf 1638568) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579116744491030) (lf 1794139) (lf 1007675)) (node (node (lf 4228079639) (lf 1597547) (lf 4228079639) (lf 4228079639)) (lf 140200686117051) (lf 17248821457) (lf 3178773)) (node (lf 127005875364007) (lf 8486466157489772093634) (lf 128108474212521) (lf 3490135))) (node (node (node (lf 13490069641) (lf 13087506460) (lf 13490069641) (lf 13490069641)) (lf 97318390276241) (lf 14295916691) (lf 1007667)) (node (node (lf 5838921751) (lf 116560312827956) (lf 5838921751) (lf 5838921751)) (lf 16845873339) (lf 6510321749) (lf 2089087)) (node (node (lf 10805813393) (lf 17047289982) (lf 10805813393) (lf 10805813393)) (lf 106115691421873) (lf 9003074085041039229124) (lf 3178801)) (node (lf 1044931881915957384) (lf 1679555) (lf 2056427) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 13758931085) (lf 69826572574767)) (node (node (lf 7674566190327676371080) (lf 1597475) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170899) (lf 1540278906820018198) (lf 9224480056518695862450)) (node (node (lf 3959660571) (lf 15772074038) (lf 3959660571) (lf 3959660571)) (lf 106115557187765) (lf 6510338135) (lf 141304358772929)) (node (node (lf 55528894341157) (lf 15033262176) (lf 55528894341157) (lf 55528894341157)) (lf 1728707) (lf 127008828350631) (lf 3178821))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 16040714439) (lf 9372026984762365821102)) (node (node (lf 29139004465171) (lf 1925283) (lf 29139004465171) (lf 29139004465171)) (lf 1098981675319574692) (lf 1761481) (lf 16577650871)) (node (node (lf 121508719730843) (lf 139650862661696) (lf 121508719730843) (lf 121508719730843)) (lf 69823350956087) (lf 1144037465621479638) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 16108052592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1630279) (lf 128108608659657) (lf 3293521))) (node (node (node (lf 7305658333200028598407) (lf 123154966773776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 132506252353737) (lf 141303419347153)) (node (node (lf 14295474325) (lf 15302197348) (lf 14295474325) (lf 14295474325)) (lf 1107989974220161190) (lf 14967087323) (lf 17114816699)) (node (node (lf 10551960982613844475918) (lf 16643981379) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 140200551866551) (lf 106993846205060452603936802) (lf 3522847)) (node (lf 8486322024707295297670) (lf 114912455614661) (lf 9150666052579048063176) (lf 3318163))) (node (node (node (lf 9887797121270329483268) (lf 123155772080156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751733905) (lf 8043744303020015894674) (lf 1666398938913718322)) (node (node (lf 12282159239) (lf 126455917625396) (lf 12282159239) (lf 12282159239)) (lf 1548349) (lf 6241820749) (lf 1720444884026638398)) (node (node (lf 123705863938193) (lf 126458065109076) (lf 123705863938193) (lf 123705863938193)) (lf 141300197744817) (lf 9003074083391570215076) (lf 3391797)) (node (lf 1433773) (lf 1794255) (lf 7584194637) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 1695823) (lf 110621361578709332567638062)) (node (node (lf 7674638256168252833928) (lf 14227767331) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 14967038103) (lf 16443547861)) (node (node (lf 102814874558611) (lf 12885450816) (lf 102814874558611) (lf 102814874558611)) (lf 106115557138589) (lf 69825364451415) (lf 141303419248833)) (node (node (lf 99517413531813) (lf 139653010145376) (lf 99517413531813) (lf 99517413531813)) (lf 55531042021381) (lf 8781695141208057757862) (lf 3342661))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 8781650092566125265038) (lf 62129856946225)) (node (node (lf 46731190509573) (lf 16644333688) (lf 46731190509573) (lf 46731190509573)) (lf 1098981675319459988) (lf 16711852233) (lf 3080313)) (node (node (lf 8117414157133615939724) (lf 14228676692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4228341815) (lf 1585320401457348688) (lf 3514795)) (node (node (lf 10846928735012479320070) (lf 17047576702) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12027664488512300269574) (lf 132506789404841) (lf 3424597))) (node (node (node (lf 13490004103) (lf 136349106503696) (lf 13490004103) (lf 13490004103)) (lf 62126769446929) (lf 8265082710607389065360) (lf 9445818464107210014928)) (node (node (lf 99516339626117) (lf 16107503728) (lf 99516339626117) (lf 99516339626117)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 8255283261)) (node (node (lf 6509830173) (lf 14362935382) (lf 6509830173) (lf 6509830173)) (lf 1144019321196298414) (lf 59930162520133) (lf 3211559)) (node (lf 128104984289447) (lf 13490512009) (lf 1925227) (lf 3473761))) (node (node (node (lf 112710479126669) (lf 15771861020) (lf 112710479126669) (lf 112710479126669)) (lf 8855301943827497320616) (lf 1531274456545771540) (lf 2007251)) (node (node (lf 118209782145159) (lf 136351522422836) (lf 118209782145159) (lf 118209782145159)) (lf 4094124085) (lf 121510733455517) (lf 140204578824383)) (node (node (lf 15101075617) (lf 136353669906516) (lf 15101075617) (lf 15101075617)) (lf 141300197728417) (lf 61029942616103) (lf 3359031)) (node (lf 1433763) (lf 1053962173398220994) (lf 110016382146554406048989228) (lf 3342697)))) (node (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 6375989319) (lf 140203907735759)) (node (node (lf 82814444134824463330082835) (lf 15033172003) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136125460) (lf 9076798001593970114710) (lf 17114800375)) (node (node (lf 119857237680274) (lf 117660629778496) (lf 119857237680274) (lf 119857237680274)) (lf 864795044787617948) (lf 8523604055) (lf 1157561459784024256)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 125908377215173) (lf 1908841) (lf 3342663))) (node (node (node (lf 10134560903) (lf 9663963152) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 62128917192781) (lf 13577312605488510992464)) (node (node (lf 10182981046450943836164) (lf 12215189558) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1396149973036711974) (lf 1843401) (lf 1153058410315284712)) (node (node (lf 6375612443) (lf 15033983072) (lf 6375612443) (lf 6375612443)) (lf 69823216672815) (lf 1585320401457250336) (lf 3244301)) (node (lf 127005338443943) (lf 127007083520135) (lf 132506789388489) (lf 3359063))) (node (node (node (lf 11342520453) (lf 11275567132) (lf 11342520453) (lf 11342520453)) (lf 132503030849705) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 3691175955) (lf 105565196386356) (lf 3691175955) (lf 3691175955)) (lf 4228341811) (lf 53332555816989) (lf 208915397443644)) (node (node (lf 35736342732817) (lf 1638507) (lf 35736342732817) (lf 35736342732817)) (lf 1441187619047702560) (lf 13134568226422340206660) (lf 3195179)) (node (lf 792726454291169416) (lf 647245) (lf 1007723) (lf 3162467))) (node (node (node (lf 3154255887) (lf 1376291) (lf 3154255887) (lf 3154255887)) (lf 3691421747) (lf 14295916693) (lf 2023635)) (node (node (lf 1319063) (lf 13087719478) (lf 1319063) (lf 1319063)) (lf 4362575925) (lf 1008927827197264028) (lf 9445881521099197104318)) (node (node (lf 319523) (lf 126458199326806) (lf 319523) (lf 319523)) (lf 1153027620231053472) (lf 61029808136231) (lf 3522871)) (node (lf 1925307) (lf 6241755205) (lf 130307497500845) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 15906513101) (lf 62129856897103)) (node (node (lf 1187857) (lf 12215148598) (lf 1187857) (lf 1187857)) (lf 92484965266054652776169490) (lf 52232641372183) (lf 1859795)) (node (node (lf 87970997764232) (lf 125356540198966) (lf 87970997764232) (lf 87970997764232)) (lf 4094074909) (lf 6510338139) (lf 141304358969537)) (node (node (lf 1466531) (lf 139652339056726) (lf 1466531) (lf 1466531)) (lf 811075) (lf 131407277777063) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 16040730831) (lf 131407143362735)) (node (node (lf 14161207443) (lf 15436374118) (lf 14161207443) (lf 14161207443)) (lf 99517816152213) (lf 16711950551) (lf 17114783927)) (node (node (lf 33537319477269) (lf 15772155968) (lf 33537319477269) (lf 33537319477269)) (lf 69823350956091) (lf 140202699612375) (lf 3252619)) (node (node (lf 125906229436549) (lf 136354877866086) (lf 125906229436549) (lf 125906229436549)) (lf 7822338331541218279556) (lf 1621357445551800420) (lf 3342667))) (node (node (node (lf 11208417415) (lf 13422952464) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 132506252353743) (lf 132507192107217)) (node (node (lf 117110136283283) (lf 14228455508) (lf 117110136283283) (lf 117110136283283)) (lf 100617327796375) (lf 6376104027) (lf 8523833435)) (node (node (lf 6375563279) (lf 1925315) (lf 6375563279) (lf 6375563279)) (lf 106115691372719) (lf 9445746397716005126304) (lf 3326229)) (node (lf 127005875298439) (lf 7896134315035445444742) (lf 136905372803241) (lf 3539287))) (node (node (node (lf 110512261177481) (lf 13423050780) (lf 110512261177481) (lf 110512261177481)) (lf 132503030833321) (lf 14698602707) (lf 811091)) (node (node (lf 47832446984199) (lf 117659824472116) (lf 47832446984199) (lf 47832446984199)) (lf 12819325083) (lf 53332555767837) (lf 1720444884832075870)) (node (node (lf 12953329821) (lf 117661971955796) (lf 12953329821) (lf 12953329821)) (lf 106115691421857) (lf 9003074085041039229092) (lf 3227955)) (node (lf 1044931881915941000) (lf 1794253) (lf 1941613) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 15906611405) (lf 69826438291535)) (node (node (lf 7674638247921714299016) (lf 1597603) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550856883) (lf 1540282755446259734) (lf 16712114405)) (node (node (lf 6107144219) (lf 131953610063926) (lf 6107144219) (lf 6107144219)) (lf 106115557187741) (lf 69825498701903) (lf 141303956250849)) (node (node (lf 55528894275589) (lf 15772418144) (lf 55528894275589) (lf 55528894275589)) (lf 1859779) (lf 131407143297191) (lf 3195205))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 13893165199) (lf 9372022478413690945710)) (node (node (lf 46731190509587) (lf 16107044899) (lf 46731190509587) (lf 46731190509587)) (lf 1098981675319574676) (lf 2040023) (lf 2039929)) (node (node (lf 6936696433977169445004) (lf 1638467) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592303) (lf 1144037465621446862) (lf 3416479)) (node (node (lf 1368103) (lf 16643981419) (lf 1368103) (lf 1368103)) (lf 56630687948871) (lf 128108608659625) (lf 3342673))) (node (node (node (lf 145136138895364) (lf 125353990062096) (lf 145136138895364) (lf 145136138895364)) (lf 62126769446959) (lf 132505178546321) (lf 141303419347121)) (node (node (lf 12147925125) (lf 15436415078) (lf 12147925125) (lf 12147925125)) (lf 1107989974220161174) (lf 14832853147) (lf 16846119099)) (node (node (lf 1318945) (lf 16644595832) (lf 1318945) (lf 1318945)) (lf 140200551833775) (lf 15504023779) (lf 3178789)) (node (lf 97318121824421) (lf 13490512069) (lf 8855486620552901755048) (lf 3375457))) (node (node (node (lf 9887797121271134789636) (lf 125354795368476) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132504104607913) (lf 1744981) (lf 2023669)) (node (node (lf 14429642887) (lf 12080472116) (lf 14429642887) (lf 14429642887)) (lf 35738222026805) (lf 6241820701) (lf 141304358985919)) (node (node (lf 123708011454621) (lf 14227955796) (lf 123708011454621) (lf 123708011454621)) (lf 141300197744801) (lf 9003074085041038983332) (lf 3424565)) (node (lf 1417379) (lf 1925327) (lf 7584194605) (lf 3408231)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 5436465223) (lf 140203907735783)) (node (node (lf 1204243) (lf 14228414548) (lf 1204243) (lf 1204243)) (lf 33538661834773) (lf 16577650887) (lf 16443547829)) (node (node (lf 120407060603027) (lf 13087801408) (lf 120407060603027) (lf 120407060603027)) (lf 106115557073053) (lf 6376087639) (lf 1157564758855909600)) (node (node (lf 95119098552453) (lf 126459138850916) (lf 95119098552453) (lf 95119098552453)) (lf 11953868503918561476612) (lf 9076843046387410583718) (lf 3211591))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 1712209) (lf 62129722695761)) (node (node (lf 46732801187861) (lf 17046683683) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 1745097) (lf 25233924200)) (node (node (lf 8117414155484147122316) (lf 14362001475) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823216705591) (lf 12986944728738600452128) (lf 3547567)) (node (node (lf 10847144907794593103878) (lf 136355548954736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12027736546106338197510) (lf 136904835915945) (lf 3473749))) (node (node (node (lf 110512261111943) (lf 139647641436176) (lf 110512261111943) (lf 110512261111943)) (lf 11216124826914795126800) (lf 1728595) (lf 9445818464107210014896)) (node (node (lf 117110136348821) (lf 16644374648) (lf 117110136348821) (lf 117110136348821)) (lf 1531963) (lf 1810525) (lf 8255152189)) (node (node (lf 4362346513) (lf 15034024032) (lf 4362346513) (lf 4362346513)) (lf 1581121) (lf 55531981545509) (lf 3227943)) (node (lf 97318121808009) (lf 15638012101) (lf 893035) (lf 3490145))) (node (node (node (lf 918828891648401540) (lf 131951865233436) (lf 918828891648401540) (lf 918828891648401540)) (lf 8855234388183685070992) (lf 1531270608053633044) (lf 2007219)) (node (node (lf 963870385950048390) (lf 139650057355316) (lf 963870385950048390) (lf 963870385950048390)) (lf 4094124061) (lf 123709890863261) (lf 9445881521099734106334)) (node (node (lf 1008911880453062800) (lf 139652204838996) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 869299194305052832) (lf 57731273252903) (lf 3408183)) (node (lf 1532079) (lf 5436448837) (lf 132507057823949) (lf 3309933)))) (node (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 7449731143) (lf 140203907735727)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (lf 1387137825643986964) (lf 14430150857) (lf 16712130791)) (node (node (lf 119859250954395) (lf 123158187999296) (lf 119859250954395) (lf 119859250954395)) (lf 851282596235411612) (lf 8523604047) (lf 3162371)) (node (node (lf 125905424130181) (lf 139653278580836) (lf 125905424130181) (lf 125905424130181)) (lf 125907571875973) (lf 62129454243941) (lf 3162443))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 62128917192721) (lf 13577312605488510992432)) (node (node (lf 10537312403) (lf 12886278208) (lf 10537312403) (lf 10537312403)) (lf 1396149973036711958) (lf 2040033) (lf 2056315)) (node (node (lf 4228128791) (lf 15302418532) (lf 4228128791) (lf 4228128791)) (lf 8523341879) (lf 1585320401323032608) (lf 3326221)) (node (lf 100616656707719) (lf 127008023109831) (lf 132506789388457) (lf 3408215))) (node (node (node (lf 13490004101) (lf 98966515908636) (lf 13490004101) (lf 13490004101)) (lf 106114751783057) (lf 6107619411) (lf 9445818463007429755056)) (node (node (lf 5838659603) (lf 12080144436) (lf 5838659603) (lf 5838659603)) (lf 12819341499) (lf 6241869909) (lf 208915397312572)) (node (node (lf 53328528777233) (lf 1925320) (lf 53328528777233) (lf 53328528777233)) (lf 11806208975238779502624) (lf 13134568226422340206628) (lf 3244331)) (node (lf 1044931881915957412) (lf 745549) (lf 1941739) (lf 3309923))) (node (node (node (lf 5301739535) (lf 1376419) (lf 5301739535) (lf 5301739535)) (lf 3959857203) (lf 117112149942421) (lf 2023603)) (node (node (lf 1237129) (lf 13423263798) (lf 1237129) (lf 1237129)) (lf 35738221912093) (lf 995415378645057692) (lf 9445881518900173848766)) (node (node (lf 417827) (lf 14362173526) (lf 417827) (lf 417827)) (lf 1153027620096835744) (lf 13208364209916567371846) (lf 3178813)) (node (lf 1053944579064430754) (lf 7315497029) (lf 1080994218401956012) (lf 3408241))))) (node (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 14832738501) (lf 62129856897071)) (node (node (lf 82208726765350394861289480) (lf 12885426211) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12282405043) (lf 1540282755446358086) (lf 1859763)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (lf 4094009373) (lf 53332690001999) (lf 141304358904033)) (node (node (lf 1859747) (lf 125359358771296) (lf 1859747) (lf 1859747)) (lf 1614019) (lf 128108608413863) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 14027448463) (lf 140203773255855)) (node (node (lf 7748434236364146507923) (lf 1925155) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996881045) (lf 1843415) (lf 16577781975)) (node (node (lf 85837127663781805736280084) (lf 131954281152576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356211759) (lf 140202699579599) (lf 3293443)) (node (node (lf 6641602578041397330052) (lf 139653412798566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412634141899923931268) (lf 132506789404901) (lf 3178833))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 10537312389) (lf 14362673238) (lf 10537312389) (lf 10537312389)) (lf 105015642742935) (lf 8255168603) (lf 8523833403)) (node (node (lf 10551960982613844508694) (lf 16107044931) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 140200686117047) (lf 1859683) (lf 3244315)) (node (lf 6715398561535624495238) (lf 8486430125394151096454) (lf 132506789159081) (lf 3391835))) (node (node (node (lf 13490266249) (lf 116558702215196) (lf 13490266249) (lf 13490266249)) (lf 106114751766673) (lf 14430134419) (lf 811059)) (node (node (lf 12282159251) (lf 123157382692916) (lf 12282159251) (lf 12282159251)) (lf 16845889723) (lf 6510321741) (lf 1720444884832075838)) (node (node (lf 15100813469) (lf 123159530176596) (lf 15100813469) (lf 15100813469)) (lf 141300197744829) (lf 8707908163813707907236) (lf 3309875)) (node (lf 876591) (lf 1925325) (lf 7584194661) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 14832738445) (lf 69826438291503)) (node (node (lf 7674638256168252850316) (lf 1638435) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282388627) (lf 14430134471) (lf 16712114389)) (node (node (lf 3959644179) (lf 136351656640566) (lf 3959644179) (lf 3959644179)) (lf 103916399665309) (lf 6510338127) (lf 141303956250817)) (node (node (lf 10773132750418740527108) (lf 131956428636256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1613893) (lf 9076870068535266394310) (lf 3227973))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 16040845519) (lf 1974385)) (node (node (lf 46732801122323) (lf 16107462768) (lf 46732801122323) (lf 46732801122323)) (lf 1098977826827436180) (lf 15101239497) (lf 25233924200)) (node (node (lf 8117288054694580748428) (lf 1638595) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823350956079) (lf 1843297) (lf 3449251)) (node (node (lf 56628540203047) (lf 16644923512) (lf 56628540203047) (lf 56628540203047)) (lf 47834057990151) (lf 136905372803303) (lf 3375445))) (node (node (node (lf 9731907719) (lf 15771762704) (lf 9731907719) (lf 9731907719)) (lf 35737416605713) (lf 132506252353681) (lf 141303419314353)) (node (node (lf 14295408773) (lf 1376363) (lf 14295408773) (lf 14295408773)) (lf 1107986125593821334) (lf 14967070875) (lf 1144052309766652090)) (node (node (lf 2214830097) (lf 17047249022) (lf 2214830097) (lf 2214830097)) (lf 864796144299327662) (lf 8634112179769926238370) (lf 3227941)) (node (lf 128104447402149) (lf 14027399367) (lf 9150634525732254580904) (lf 3408225))) (node (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 132503030800529) (lf 51132995510293) (lf 2056437)) (node (node (lf 14429905047) (lf 15772057652) (lf 14429905047) (lf 14429905047)) (lf 35738222026781) (lf 6241755165) (lf 141304358887615)) (node (node (lf 12953329809) (lf 15772319828) (lf 12953329809) (lf 12953329809)) (lf 106115557105825) (lf 1892455) (lf 3506485)) (node (lf 1532077) (lf 1794243) (lf 7315693645) (lf 3424615)))) (node (node (node (node (lf 873787397950718084) (lf 3506553) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 6376005711) (lf 132507192058063)) (node (node (lf 1543675923) (lf 14362001443) (lf 1543675923) (lf 1543675923)) (lf 33538661720085) (lf 14430036119) (lf 16443416757)) (node (node (lf 120409073885339) (lf 13423345728) (lf 120409073885339) (lf 120409073885339)) (lf 103915996946589) (lf 69825364418639) (lf 1157564758855778496)) (node (node (lf 125905692598437) (lf 15772450916) (lf 125905692598437) (lf 125905692598437)) (lf 11953940561512599404548) (lf 9076870068535266164902) (lf 3227975))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (lf 11879702671) (lf 62128917192783) (lf 62129722695729)) (node (node (lf 46732801122309) (lf 17046986878) (lf 46732801122309) (lf 46732801122309)) (lf 34638307680279) (lf 2040021) (lf 25233924200)) (node (node (lf 8117414157133615890572) (lf 14362894422) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8523341883) (lf 1585320401457348640) (lf 3383707)) (node (node (lf 100617059377319) (lf 139654083887216) (lf 100617059377319) (lf 100617059377319)) (lf 127007486189767) (lf 128108608430249) (lf 3490133))) (node (node (node (lf 9731907717) (lf 10469269532) (lf 9731907717) (lf 9731907717)) (lf 106114751783081) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 117110136283269) (lf 17047027838) (lf 117110136283269) (lf 117110136283269)) (lf 4228358203) (lf 53332555817045) (lf 7315628093)) (node (node (lf 6509830161) (lf 15302459492) (lf 6509830161) (lf 6509830161)) (lf 35738356260897) (lf 59930430971973) (lf 3309863)) (node (lf 128104984289445) (lf 15638077641) (lf 909419) (lf 3514795))) (node (node (node (lf 918828892453707908) (lf 136349911810076) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855301943827497320592) (lf 12544200348022960848916) (lf 2056439)) (node (node (lf 10805764245) (lf 105565330604086) (lf 10805764245) (lf 10805764245)) (lf 35738221977645) (lf 121510330736797) (lf 9445881521099734106302)) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (lf 1153027620231151792) (lf 61029808365639) (lf 3424567)) (node (lf 1925295) (lf 6241787981) (lf 132507057823917) (lf 3211631)))) (node (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 7449862223) (lf 132507191861423)) (node (node (lf 10403094675) (lf 15301640227) (lf 10403094675) (lf 10403094675)) (lf 11363464594523139899412) (lf 16711868629) (lf 16712130743)) (node (node (lf 119859250946194) (lf 125357211287616) (lf 119859250946194) (lf 119859250946194)) (lf 1564735) (lf 140202833862875) (lf 3187075)) (node (node (lf 99517413499013) (lf 15435915366) (lf 99517413499013) (lf 99517413499013)) (lf 125908377247941) (lf 66527500755045) (lf 3195211))) (node (node (node (lf 13355786375) (lf 11275468816) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 12396644407632502292496) (lf 13577312605488242360368)) (node (node (lf 12147925139) (lf 1376323) (lf 12147925139) (lf 12147925139)) (lf 1396146124410372118) (lf 2040009) (lf 1040507)) (node (node (lf 6375612439) (lf 15436636262) (lf 6375612439) (lf 6375612439)) (lf 8523341871) (lf 15101305041) (lf 3522833)) (node (lf 127005875314855) (lf 118211393151111) (lf 136904835899593) (lf 3424599))) (node (node (node (lf 110512261111941) (lf 100066027552796) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607919) (lf 5839151123) (lf 1007715)) (node (node (lf 47832446984211) (lf 13087703092) (lf 47832446984211) (lf 47832446984211)) (lf 12685107379) (lf 6241869853) (lf 1711434935858593852)) (node (node (lf 53330676293661) (lf 16107765872) (lf 53330676293661) (lf 53330676293661)) (lf 1441187619047604256) (lf 13134550210374361710628) (lf 3309867)) (node (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 1958123) (lf 3342691))) (node (node (node (lf 113811198697607) (lf 12080021539) (lf 113811198697607) (lf 113811198697607)) (lf 3557187603) (lf 14832804037) (lf 2056419)) (node (node (lf 1319061) (lf 116560447045686) (lf 1319061) (lf 1319061)) (lf 4362575917) (lf 1826911) (lf 9408965512754617893054)) (node (node (lf 811043) (lf 15772336214) (lf 811043) (lf 811043)) (lf 565315) (lf 13208364209916567371814) (lf 3350935)) (node (lf 1417261) (lf 7315628109) (lf 1067481769849749676) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26ee0a8832906b5 0x26f61d68507090d 0x26fe48385a11219 0xb26164867d05a1) (w 0xaa615486750565 0xb46069819f062e 0xaa24e0c2870599 0x1ba24e1c0d30332)) (q (w 0x271e19e89c58d7e 0x4b24e4c4570911 0x11c24e5c215042e 0x7f24e6c6d90cc2) (w 0x1ba24e7c3430692 0x16dc1ec49d18cc2 0x275641187e293a7 0xea24ebc40b00e9))) (q (q (w 0xab21d4c6950d2e 0x20bc3dd49d98626 0x2776417877293b7 0x20824efc511138d) (w 0x278e3e789e19046 0x279e29b89e58db2 0x15b24f4c5ef09ce 0x6422b3c5670ce2)) (q (w 0xc38e871f0e9a 0x19f434385908adb 0x27b630186e693d7 0x27be33d86810de9) (w 0x4bc09b82e1023d 0x1ba433182bc825f 0x1cbc39988330ef2 0x12224f8c7bf0f86)))) (q (q (q (w 0x9ec15e49f38cd2 0x11ca4fbc0e313eb 0x33400b49f988ae 0x20bc41649fb817e) (w 0x1ba44ffc81f13fb 0x280635f851b0dba 0x115c501c0e30915 0x146c4f88488940b)) (q (w 0xab2503c45701c6 0x27843fe4a098cda 0x15f2505c63b0db2 0x12fc4a84a0d8a92) (w 0x25ca508c4b7141f 0x284e5088961096a 0x285625f84bd12a9 0x264450bc4bb12c1))) (q (q (w 0x238a50dca151433 0x203250ec8e1096a 0x1acc50fc82d105e 0x1eec41787ae9443) (w 0x1cdc401866a9447 0x1e0e41187829007 0x1f32512c81d0f3d 0x28a64168a27905e)) (q (w 0x12d44b34a2b8a76 0x12c44a84a2d92aa 0x28c65168a2f8976 0x25da519c5a10c7d) (w 0x254a51ac9550956 0x28e62538a378976 0x19942434a35946a 0x28f641187b09477))))) (q (q (q (q (w 0x12d448c4a3f8f9e 0x20443594a41922e 0x29163e88a438e5e 0x121c513ca270f75) (w 0x1f563eb87d4948f 0x1eca524c6bf0dc9 0x19843724a4b9026 0x293e40786b2949b)) (q (w 0x294e3d88a518e5a 0x247252ac45708ea 0x264a52bc9170976 0x7f252cc9630976) (w 0x6040c9819b132e 0x23f425a88fe94b7 0x297e19586e894bb 0x20bc3c04a618d7e))) (q (q (w 0x2996521878494c7 0x167c4c34a6786be 0x29ae4ee878094d3 0x219a536c19303f9) (w 0x7f2537c85d01a2 0x12fc4794a7184c2 0x29443b54a7391c2 0x29d613d829d14a3)) (q (w 0x21aa53bc26d06f9 0xa7253cc8650976 0x3444704a7b84f6 0x20bc3fd4a7d92a2) (w 0x25ca53fc7eb0ff7 0x25d2540c8f301a2 0x25c2541c8f501a2 0x1e8a542c8f101a2)))) (q (q (q (w 0x7a41ef875f0f96 0x2a260de82ce950f 0x314545c28b0559 0x2a3e1368376951b) (w 0x1d82548c1930551 0x217a3b0c1e90e56 0x208c4074a9381c6 0x1a941664a958ed6)) (q (w 0x121a54cc347152f 0x6f41644a9b93a2 0x32406588e2953b 0x180c3754a6f94de) (w 0x2a8633a82ce953f 0x7f2551c2870559 0x208c3b54aa5841e 0x22cc4a68016954f))) (q (q (w 0x1edc3eb876e929b 0x12ac25f89829553 0x258425689529557 0x20043da4aad9556) (w 0x142429d4aaf8fce 0x2ace14780169563 0x2ad60df86a90b2d 0x7f255bc1b70591)) (q (w 0x298c4164ab98696 0x2aee3eb87b694c7 0x2af6473817311b5 0x2afe4bb81731235) (w 0x2472560c26d03c9 0x782561c16702ca 0x2042562c1810306 0x1e163c28ac79026)))))) (q (q (q (q (q (w 0x2b2e1af8ac98d62 0x1faa566ca3d101d 0x1b1437447eb905e 0x19ec34482ce959f) (w 0x2b4e35282ce95a3 0x20b23afc75f03d1 0x2b5637387fb8ff6 0x2b5e2db81c103c5)) (q (w 0x1ffc35887311029 0xeec55982ce8e63 0x134a559c1bf0d52 0x1aba08ac469022a) (w 0x9940f24ad9959a 0x9840c981e495b7 0x2b7e136837a95bb 0x1dd2570c9d10911))) (q (q (w 0x9ec3b582bd0e5a 0x39c00b476b94f6 0x9b40f14ae381d6 0x2b8c4884ae58b8e) (w 0xedc4a94ae3929e 0x29ac1ad4ae7877a 0x2ba6409882494d7 0x2122575c4e90db9)) (q (w 0x1c044c24aed8122 0x1b8435f85e71302 0x57429c4aef8dba 0x2bc64ff86da8a73) (w 0xdd2579c5ff0cad 0x5a57ac23b0466 0xaea57bc0c7017a 0x208257cc32b14d6)))) (q (q (q (w 0x6fc46247838f06 0x2bf620485fc95f7 0x1a2a57fc39b0ad1 0x142c24346cd8d9a) (w 0xf7c51287f69603 0x1f0c54d47f78c22 0x1de439787331066 0xcac28482bb0eee)) (q (w 0x2c0e40987be944b 0x2c1e2438b059066 0x2894331866914be 0xcc41af4a258a12) (w 0x204c3bb4b0982b2 0x1dde37482bb1066 0xc3ae880b0e45 0x20b641689de9617))) (q (q (w 0x158c2b482190bf9 0x84c10c81e4961b 0x1cdc4164b0f8bfa 0x27964f28532905b) (w 0x2c4639688210db9 0x14f4589c9e30db9 0x29b653682ae962b 0xa6258bc3a31619)) (q (w 0x202c3d04b1984f6 0x2c7632f855c9637 0x121a58fc287055d 0x58429e4b218a12) (w 0x2c9613d82ba9647 0x1ba2593c23d0105 0x1cac3944b299452 0x1cae14580a68e53))))) (q (q (q (q (w 0x15a4109864d15f9 0x19360cd856503ca 0x156a57ec6c90d15 0x1ec43f184710cca) (w 0xa3434547e38e5a 0x20d43ea85329657 0x2cbe4ef8511165b 0x2c0639b87bb1601)) (q (w 0x14cc36c86310dc9 0x1cbc3e6881f1066 0x121c3dd87bf0e6e 0x2cce3eb87c29663) (w 0x30c5454b358ef2 0x2cde14681fc9517 0x14dc36e83571389 0x1cbc3e6881f1066))) (q (q (w 0x121c3dd87bf0e6e 0xd5e27186bf08ae 0x2c9239bc6bf0db1 0x2d42394b398656) (w 0x1a4435d4b3b89ca 0x2cfe34e86ba967b 0x1dda5a0c6bf0db9 0x2d0e35f8511067a)) (q (w 0xde24f1c9e30a79 0x291c29b4b458682 0x2d1e51f8536948f 0x2d2648285e71219) (w 0xfca5a5c457090d 0x196c32a84210bf2 0x2c4c29b4b4d8712 0x196c1098652969f)))) (q (q (q (w 0x2d4651385368427 0x23fa5a9c4910df9 0x84c2ff4afb95f6 0x1b2c0fe4b558ca6) (w 0x2d663c186da96af 0x1b6a59acb35057d 0x18cc36d4b5b8bda 0x2d0e13d8b4296bb)) (q (w 0x1aea5afc43d0a75 0x292c4124b618d1a 0x1b74330847296c7 0x1cbc39988250f6e) (w 0xa3b6c76d0ede 0x11ca391c7250e46 0x2094334872f0f66 0x1c963b686dd0536))) (q (q (w 0x2c82397c68d0ac5 0x2d9622b84731446 0x2d9e11d823306ed 0x17fa5b4c435165d) (w 0x2dae32a865b080a 0x257a5b6c2eb0db9 0x1b325b7c9570bce 0x1d843fc446588ca)) (q (w 0x2dce1fe86d896e3 0x60c0e18b370599 0x2dde054847896eb 0x1dea5bcc2870555) (w 0xa2c00b477b8e6a 0x2df60dd81fc96f7 0x1dc25bfc31f0dcd 0xe4c4ab47358e6a))))))) (q (q (q (q (q (q (w 0x2e0613583748ee3 0x2de2585cb0b03d1 0x1db414d4b838342 0xdd25c3c663170b) (w 0x1c1448b4b89829a 0x1d763ae81e89717 0x1b645c6cb6308e5 0x11cc33086d8971f)) (q (w 0x2e4e3d7881f1723 0xf7a5cac65f0ab5 0xc2c0fe47a18f42 0xc5c18781fc972f) (w 0xab40cc8b7a9733 0x2e6443042b38566 0xb8c5364b7b924a 0x1b72536c5e30d06))) (q (q (w 0x2e762388b9b8cc2 0x1cb639687b11042 0x1f4c3ffc8010ffd 0x2e7e01582ac8fa7) (w 0x297a5d0c2150559 0x10f44224ba38cc6 0x2e9e33186e8974b 0x1c7638f871d0005)) (q (w 0x1a2a38fcaf5038d 0xbac1ba4ba9814a 0x2eb627285369757 0x1bda59acb350915) (w 0x14241ab4baf868e 0x2d5e2f18b5686af 0x2ec622b84e3148d 0x1cbc5d9c38f08e1)))) (q (q (q (w 0x1b744bc85e50cc2 0x20843d88aef0dc2 0x2ed60df88d695df 0x2c825dbc3290581) (w 0x2c825a8c50916a2 0x9ec15f4bb988ae 0x2ef628589849777 0x15a25dfc7cd0a6d)) (q (w 0x19a42454bc18746 0x1c640d28af29787 0x1a0c14586ff002e 0x1a4435d82ad0552) (w 0x1cce399882895e7 0x2c9257ec46915f9 0x142c29d4a6b94d6 0xa6c33186dc978b))) (q (q (w 0x29ae17d8a6a978f 0x2f26231828f0d15 0x2f1a5e5c3010dc1 0x22a3b7c8290ede) (w 0x364082405780ae 0x2604512890c979b 0x6b451288fc979f 0x1840484a258756)) (q (w 0x924129884917a3 0x21225e9c15906be 0xbe4129886902c6 0x2f4c0a68af906be) (w 0x2ce43b9882f0f02 0x2894480827b0656 0xe241e2842d0842 0x6b41d58bcf0092))))) (q (q (q (q (w 0x1dce19e8a0685f3 0x2812503c3291649 0x281c3bc87d70f86 0x1de64c289110756) (w 0xeac0d680e31669 0x24ac38789b6944b 0xc1405a8b8495f3 0x2ce60548472966b)) (q (w 0x2e161828153169d 0x231a5e7c5e70db1 0x5fc5b84bd3895a 0x1064118866b0c22) (w 0x83431882f3052a 0x14cc37289c50baa 0x20cc40486d90dba 0x204c3eb881f0f9a))) (q (q (w 0x1eec3df87c3105e 0x1afc22b8bb916ca 0x12fc1e247bf89c6 0x202628487be8f87) (w 0x2d0c48087bf11fd 0xeac2b781ad096e 0xc0c36d4b438a22 0x1efc4624b718bda)) (q (w 0x6fc28883ab0ade 0x6fc4638b43096e 0x28923dfc4ad1686 0x9ec4ba898508ae) (w 0x5645234a259222 0x2ed45124b438a16 0x1efe3df84b7095a 0x2d0c512c4bf122d)))) (q (q (q (w 0x1efc38283ab08ae 0x2d0e3568aad09c6 0x5a11ec23d0111 0x1f5c3b74bb580b6) (w 0xc14430476f8f6e 0x20bc3dd8b4a8faf 0x1c1425b891897ab 0x121a3dfcb430f7e)) (q (w 0x5645354bd78cc2 0x1efe3df81ad0652 0x2d0c3df84b715f5 0x29ae0ac85368f7f) (w 0x2ec257dc829179d 0x238c1d581590a16 0x1efc25688e5096e 0x1afc2848b309687))) (q (q (w 0x1c1438788f511e2 0x138c22b8b4311b6 0x1efc1d588e511c6 0x1cda3dfc4b7095a) (w 0xe3c586896316de 0x138c40f87af08e2 0x142c22b8bd50c5e 0xf841f686910756)) (q (w 0x1241c484bf078a 0xa1c38f89169663 0x1b7417582b3055a 0x1eec0a6882f103e) (w 0x2be435f8b2116a2 0x27ec1d584571662 0x1a441c480490306 0x2e5a38fc4e3097e)))))) (q (q (q (q (q (w 0x1c7c57347bb8622 0x1efc25f83c50b16 0x12425683890b0e 0x20be10a831a8e3f) (w 0xabc0f2828b1769 0x12fc5c5871e95cf 0x1c7e25f84b712a2 0x67c119823b15e5)) (q (w 0xa2c1438017038e 0x60c15982a9055a 0x115c46342b38d22 0x1ece40987b308e2) (w 0x1b842b48825071e 0x1c6432b85e50bfe 0xd5434182a30dfe 0x142c5a542a385d6))) (q (q (w 0x208441187bd155a 0x11ac34586bd0dba 0x1a4427184b70d5a 0xd5c502891095e7) (w 0x26144ef890095f3 0x208c3de883115f2 0x1c042f286e11042 0xe940d48b0d0e5e)) (q (w 0xa8c1578af3000e 0x8cc11d81bb0386 0x12dc2c583ab03d6 0x138c17583eb0d22) (w 0x1c7c1aa82b31422 0xfb41f084290842 0x27ec25684bf078a 0x163429787bf0306)))) (q (q (q (w 0x1a741c480490b0e 0x2bce1378bd08547 0x1f3c57cc5110a6d 0x2bbc434882302be) (w 0x2bbe38084e3130a 0x2dd4590c0a508d5 0x7f417182dd0d16 0x60c1438b1f042a)) (q (w 0x1a442c583890d3a 0x57c2858a469663 0x2bbc22b835710f2 0x2b9a577c4e30e02) (w 0xb740fe82150422 0x29b457787190dfe 0xa8c5cc8b31038e 0xd5415982eb1422))) (q (q (w 0xfac21484210e3e 0x12fc1e283ed07c2 0x12dc3df89fb0d22 0xeac34e8183095a) (w 0x162c2c380490712 0x2392151c52f0b1a 0x71c1d5835705f2 0x23d2159c0490306)) (q (w 0xace0d682b30ef2 0x236c49588091235 0x25d2159c3ab0566 0xacc471891905f2) (w 0xace0248183038e 0x1afc17cc4e91709 0x25d443385090b17 0x2ab238fc8e312ca))))) (q (q (q (q (w 0x208441187bd1772 0x138c1d586bf0dba 0xc3438f877992c6 0x5745a7471f85d6) (w 0x211c28486bf09d2 0x1de44b2897510ce 0x85410881e500c2 0xbac38f81fd062a)) (q (w 0xb941a9471f87da 0x2bdc0b2813106f2 0x2d940928b508f7f 0xc1447288f508ae) (w 0x2024434482189c6 0x1de4410885d10f2 0xacc38f87bf12a2 0x108427c86f516aa))) (q (q (w 0xfb41f083eb0852 0x1a3425684bf078a 0x2cf425b86bb0cde 0x1ab42b78183038e) (w 0x1241c483ab0d3a 0xa8c297858d0b0e 0x231c40488b88567 0x235c25683ab0ade)) (q (w 0x10a437a88c50e3f 0x1a4425684bf078a 0x6fc25b86bb0cde 0x161c02483890d3a) (w 0x1f0a3bcc2a30b1a 0xe245a986fd0852 0x1f0e25b88c48f7f 0x1a7435d86910e3d)))) (q (q (q (w 0x12411d87bf0f86 0xa8c3bc82b30376 0xa8e34e85870b1a 0x10242b242b3942a) (w 0x2d8c23845878ad2 0x2cd23bcc6e10e3f 0xcc437447bf89da 0x101432a47c38a36)) (q (w 0x2b5431e44058cb6 0x2514590868a9013 0x20862f183f10bc2 0x1eea4fdc6650af9) (w 0x2b561bd837904ba 0x273a573c4ed13f1 0x2bbe1bc837d04ce 0x11ca57bc6030dc9))) (q (q (w 0x4345434b2189da 0x1fec31f410d8216 0x204c41947fb8dca 0x7ac0f783509663) (w 0x16a42a68594966b 0x188c0fe4b438d3a 0x2d9657487e496a7 0x2e161438b9f16f1)) (q (w 0xaa25c5c0f11299 0x1be25cbc37d041e 0x2e7e35583470a42 0x288e4e48a2308e5) (w 0x2ec6186831503f9 0x1b723c6c81d0f19 0x2ed62768b8d971a 0xb3a5e8c16d06f9)))))))) (q (q (q (q (q (q (q (w 0xaa25eac0470092 0x10ac3154bd98312 0x18343078a8697b7 0x2f7e332858097bb) (w 0x271a5f0c54d0b21 0x97c1bd49c78a36 0xdf41a28bb097c7 0x2ec45a24be586f6)) (q (w 0x2f94134825f03fa 0x11dc5b186de968b 0x1f9640987e497cf 0x1fba557caaf0ab5) (w 0x1afc3fd4b319662 0x1fc640087f08ff7 0x60c11980eb0391 0x2c2a5f4c2cb059a))) (q (q (w 0x42c084807900f6 0x1e60a781470296 0x1662084c5e70db5 0x51e300810b8756) (w 0xb2a0a5c31f1389 0x16161a386f70b0a 0x20ba3f3c8010fcd 0x200615782ad05ba)) (q (w 0xdea417c0470b31 0x9a40fe4b0b8466 0xde41be8341068a 0x2fb60e182ca97d7) (w 0x208c41287b11739 0x1ec6408880f1026 0x1b74408cae91021 0x1afc5cec6af15d3)))) (q (q (q (w 0x2f7e5ef848a97df 0x12345f8c9db1019 0x13b45f74bf38d5e 0x287e50f86ae97eb) (w 0x2fde3578bf10911 0xd040fe4bf988ae 0x1a941a382ca97f7 0x2ffe50f89c497fb)) (q (w 0x300601080230551 0x11ca5cfc70b173d 0x25aa601c6af159a 0x2ffa602c9710c06) (w 0x8d45524c078a36 0x302601f8594954b 0x1bda605c51b17f1 0x303635085990cfe))) (q (q (w 0x303e33886870555 0x30463388687055d 0xdec609c2390ded 0x104403b4c15939e) (w 0x306619e8a00982f 0x1eea394c7290005 0x2c2c1654c1b84be 0x19b45d74c1d868a)) (q (w 0x302c4bf4baf8cde 0xb3a60fc0d901de 0xd143dd4c21838a 0x2432611c37d06f6) (w 0xb741a84c2581c6 0x28061988a00984f 0x1b7255cc34d1571 0x7d418d4c2989da))))) (q (q (q (q (w 0x1a540d282ae9857 0x30be11f82ca985b 0xa1c4e0823b059d 0xd7453186ea9863) (w 0x15242bf4a638c06 0x2fb63548bec9867 0x309a61ac6a91381 0x2c8261bc9c11862)) (q (w 0x30ee22b8c3995b2 0x1aba5d0cba1055d 0x1407a4c3d901e 0xcc45314c3f800e) (w 0xc7c1644a638a36 0x180c31e4c41835a 0x2f661758bd89887 0x2802622c6010dfd))) (q (q (w 0x1e1a500c30109da 0x8cc16447878f12 0x312655c89c0988f 0x1222625c5490b01) (w 0x1afc28d87c3160a 0xa1c61b82ac960b 0x31263528c48986f 0x31361a386a51381)) (q (w 0x1a2a627cb570ded 0x1141654c518142 0x1fbe40987ee98a7 0xc7262ac0b51641) (w 0x1bda18ec1eb03ea 0x15342c74c578d06 0xd14623837a98b3 0x288e22b8a22988f)))) (q (q (q (w 0x1cce3db87330dc1 0x27123a5c7890e95 0x1afc3e147b795e2 0x1be430e8b5695e3) (w 0xc044374c5b8dfa 0x317e180886498bb 0xe5c1ef8b1b0f1d 0x2c6e2f385eb0f1f)) (q (w 0x2fae6118c1b17d5 0x306e188826906f9 0x1bee37d86770df9 0x1bf6143828b01e9) (w 0x6a2611c51b1389 0x275a630c027042e 0x10c59349d78052 0x31860c08c60964f))) (q (q (w 0x18b2367c5e30d9d 0x177c314462d8bbe 0xf0e1c483c28c53 0x153a1e3c389078d) (w 0xe241e2454f871a 0x11ae1c5846a878b 0xe921d4c3870751 0xe1c1d343a5870e)) (q (w 0x71e0c181c6874f 0x7220e5c1830395 0xe241e441c98306 0x18ae2ef862a8793) (w 0x17fa2fec5dd0bf9 0x6040d445ff8bba 0x69e0c081a68353 0x2de20d5c1810355)))))) (q (q (q (q (q (w 0x1a7c4e04c638d22 0x2c7e3488b1e98cb 0x2a92633c69f1679 0x177c5ed4aa58302) (w 0x276606489d897b7 0x28222f9c5d50be5 0x5ec0d94a098cfa 0x6d60bd81b48367)) (q (w 0xe5a142c17d0509 0xe041d9439786fe 0xed61c083b48767 0x184a0c7c179031d) (w 0xdfc1ca46138bae 0x18462eb8610872b 0x6422a5c5d90a95 0x15456b419182f2))) (q (q (w 0x2b5e45b8ae28bb3 0x2bfa571c88916f5 0x1a4c5e04aff8d26 0x2ede0718bb696f7) (w 0x2d325bac6a916e9 0x19bc5364b4d83e2 0x2c3e2ee8b0e94db 0x2c5a559c3891565)) (q (w 0x1a942c24b178d26 0x2c6e2ea8b1a8b0b 0x19325e0c5d717b9 0x5e42b6464d8d22) (w 0x1c9e39380028adb 0x26a001c7210005 0x1d640f4409b8e82 0x7a63ad81e88e43)))) (q (q (q (w 0xa123a0c7650509 0x1e741ef42858ece 0x1d6e3cf83de8eb3 0xf7a3b2c7a307bd) (w 0x1f1c26443df8f4a 0x13263e484c88ecf 0x152a3cec7df0a95 0x1f6c2a5479f8fba)) (q (w 0x1e8e402866a8a97 0x26a335c8070cd5 0x208c3b3409b9046 0x1e8e41187a28ecf) (w 0x1d22335c8130cd5 0x1e2439f47498f12 0x1c8640d87208e7f 0x152a3acc81b0eb1))) (q (q (w 0x2074001454b9036 0x7a640e81e88007 0x1ce23adc81d0eb5 0x202c3a747399016) (w 0x1d5640587548e9f 0x1d023c4c80b0f2d 0x1f2c3c847419016 0x1e5e3e587988f23)) (q (w 0x1c9a3ccc7cb0f55 0x1f2c3b247278f96 0x1d163bf87448ecb 0x5a39ec77f0e79) (w 0xfa400b477f928a 0xe2e1c5801687d3 0x5a1c3c387002d 0x250c00b47a59116))))) (q (q (q (q (w 0xe261c480168f57 0x5a1c6c38d002d 0xfbc00b43e387c6 0x1f1e460801687df) (w 0x5a3e4c93d002d 0x24cc00b47cb925e 0x1f7648a80168fb7 0x5a3efc94f002d)) (q (w 0x24dc00b48059292 0x202e47d8016900f 0x5a409c93f002d 0x237c00b481b9276) (w 0x208e4218016903b 0xfca00bc863002d 0x22341f94015802a 0x2e00583f29087))) (q (q (w 0x210a008c01107e5 0x22ac3bf43f39156 0x153e0c3854e8eff 0x1eaa3d2c1770f49) (w 0x61c1c647ab9152 0x210e3488b84871b 0x1e7a3cec17f0f39 0x5fc2a5479f82fe)) (q (w 0x1f1e43e87c68a97 0x1f2a3e4c8a10f91 0x22543ed47cb9122 0x1f7644487dc8fb7) (w 0x20123efc8b70fbd 0x22644034805915e 0x202e442880a900f 0x206a409c8a51025)))) (q (q (q (w 0x220440e481b913a 0x208e41e8822903b 0xb2200bc859002d 0xdfc58d483d96ea) (w 0x19362e0864c90c7 0x222e07580e70fb9 0x223637085e50ad5 0x3152454cac906c1)) (q (w 0x1dbe05a84ed0ede 0xabc5d080230351 0x4400a894c915f 0xe1a460c9af0016) (w 0x253246fc0eb01ce 0xaf247dc0eb01ce 0x165248ac32901c6 0x24ce0df892f8d52))) (q (q (w 0x24de41b877b0579 0x38c13d833d138e 0x24f640082ca9277 0x159414485f70635) (w 0x1a5460882a9055e 0x194a49fc5bd0336 0x9da4a1c5f50892 0x83c0d54945846a)) (q (w 0xcf44fb494983c2 0x2e8418d82ac929f 0xa6a4e3c6830d96 0x2a5613d86b1152a) (w 0x2c6e0cd828b055d 0xd6a5bacab9152d 0xcc43c2c6b10f0a 0x16cc30a8654970b))))))) (q (q (q (q (q (q (w 0x146428a876497bb 0x31ae13d891498d3 0xaba565c2531595 0x31be1438c6d8332) (w 0x31c648285a31219 0x271a639c5a312ad 0x168c4b849c78cde 0x168c4d14c7592d2)) (q (w 0x6f41c54c778b3e 0xca447e4c7995a2 0xb2c1a58aa498f7 0x16cc4f581e303c2) (w 0x31f60df86a50c2a 0x26ee1808a651375 0x31fe07580e71039 0x2fea640c1bf0b21))) (q (q (w 0xdf41bc825d04ce 0x320e21a809297f7 0xe52015c02b0555 0x318409b4c858f16) (w 0x197c36c4c878552 0x32264ea89e10aba 0x199415481890abd 0x322e23c84710152)) (q (w 0x1c92646ca3d13aa 0x9740fe4725970e 0xc7c1ba426784ce 0x2b3e2818ace970f) (w 0x323e21b843b07bd 0x214a648c5050a6d 0x324e45989af04ce 0x14da64ac3fd08f1)))) (q (q (q (w 0xa0c15e4c979452 0x135e26b8c909933 0x28f44fe89d108e5 0x324629b87cf0f9a) (w 0x1da64dc5531005 0x1bc0494c9d8816 0x1bc02c8092993f 0x328621d853c80b3)) (q (w 0x227a651c3370dd1 0x32960bc817f0aba 0x1b6a653c0f30fbd 0x422654c5d50bb6) (w 0x1df41844cab8d7e 0x179c2718c888613 0x32b61a386fe8efb 0x1b72657c5db0db1))) (q (q (w 0x32ce17a8cb18d86 0x1b9a5c5c0f31715 0x11c265ac2270456 0x1baa65bc38306fe) (w 0x1e9a65cc2270456 0x32f62208cbb8eb2 0x741ca87290f25 0x1d043ae4cbf86fe)) (q (w 0x894160474185b6 0x17546574cc1844e 0x330e10186e0995f 0x1f8e2f783910fc5) (w 0x1602658c2f11961 0x8946194cc5806e 0x1f9c40a4cc78456 0x106c20f857c9993))))) (q (q (q (q (w 0x331601a8cc49997 0x196a1cac3f50729 0x15242ad4ccd8c2a 0x4460888148999f) (w 0x33461fd83ff0ac1 0x334e2ed85d70dc9 0x335619286c70dd1 0x1bea66bc3ff0ab5)) (q (w 0xee42c74cd98c2a 0x337622683d899b7 0xe1a66fcb950db5 0x15244014ce1805e) (w 0xbc4191835a99c7 0x446114811099cb 0x2c00a80110f91 0x330e1028cc28453))) (q (q (w 0x1be437f86150e35 0x33a62888bfe99cf 0x26da670c18119c1 0x22a2675c85504e2) (w 0xcb41af4ced8602 0x33c636386e699df 0x27325bfc60116fd 0x17ca679c3f507f2)) (q (w 0x184267ac7650fea 0x18542c846118ff2 0x70c2c84cf78b62 0x444034cf98c32) (w 0x33ee4bf80150016 0x11c267ec407026d 0x2e8c15e4cff88b2 0x316a5d1c9dd13fa)))) (q (q (q (w 0x313a680c709139e 0x1c24134825f139e 0xc4c06a8aa2989f 0x111c4604d038d2e) (w 0x155c36c4d058886 0x325c4e24d0788e2 0x342635f8b4e992f 0x2d641ad4d0b8a22)) (q (w 0x143428187a096b3 0x343621586fe8a07 0x14da687c4e30a6d 0x97c0fe4d1189d2) (w 0x1bd44d9425f84d2 0x6041554d138bc6 0x177c6894d15830a 0x345e34182ae9a27))) (q (q (w 0xaf268cc16906f9 0x1b6268dc78113ba 0xcac5d14d1d8d82 0x153e2f0854e9747) (w 0x347e29b8a3f08e5 0x18a2015c02b0559 0xbac5a74d218486 0x14dc51486e49a47)) (q (w 0x2d5630d8b549453 0xab2692c073026d 0x18aa06ac0d51732 0x92c6774d27884a) (w 0x34a6522853699df 0xd7a695ca450a79 0x10241d34d2d998e 0x332e665853a9a5f)))))) (q (q (q (q (q (w 0x1fd21d9c0390765 0x34c62f983970f22 0x34ce239820d003a 0x28f42f783911399) (w 0x72c0ef49cd93c2 0xc9c0d782ba9a6b 0x34e60d882be9a6f 0x34ee20c84150af9)) (q (w 0x143c29d4ccb9996 0x34fe0db82ca9a7b 0x7926a0c5e50dc1 0x16c42c74d438332) (w 0x18042bf4d458c2a 0x1b7435e865f0dfe 0x203c40689e10fd6 0x19845ce4d478d5e))) (q (q (w 0x1f4456386ae973b 0x16426a5c5371a93 0x353634d858f0566 0xf126a7c2fb0db5) (w 0x126602384290932 0x2eb26a8c59f0d61 0x3641644d5382be 0x355e06482ac9aab)) (q (w 0x20262f386bf1011 0x1f1a601c4571805 0xc445cb405380a6 0x30825cbc70b139e) (w 0x179c66f4c218d52 0x197c3328be69ab3 0x1fa455d847697cf 0x2f9c36f855b0cc2)))) (q (q (q (w 0x1b7e4ea8c3c88ef 0x2f9e3508615189d 0x1972604c03d1811 0x276c2444c3d8bea) (w 0xbec6ac4c4f8f9a 0x313e62785369ab7 0x352a6aecd490a75 0x142c5fb4d5f89d2)) (q (w 0x232c2d188d29ac3 0x162e288858a9197 0x271435f8b111061 0x359627483051ac7) (w 0xc146b3c661169d 0x14dc3e78a3d18aa 0x16340e44d6989c6 0x27226b5c049047e))) (q (q (w 0x10f43204d6d93b6 0xc5460a8bb09adf 0xcc42888a9e982b 0x1cee3a7873a9ae3) (w 0x35ce60d89cf06f1 0x27226bac50b1391 0x352429e4d7781c6 0x35ee5b286e09af3)) (q (w 0x35f65a78661189d 0xe5a6bfc43507b1 0x1b826c0c71d0f16 0x168446949e393c6) (w 0x1a5c15648cd919a 0x17dc0d085649b07 0x361e0718a229b0b 0x20fa6c4c0b51445))))) (q (q (q (q (w 0x16bc35d483f82ae 0xa8c2c84d8b8d3a 0x5645e242a38b1e 0x363640686ae978b) (w 0x1aea6c7c54d0ac9 0x1cba6c8c7010b72 0x30ba6c9c5a90a9a 0x12a44614c2f8486)) (q (w 0x365e0e28b429b2b 0xa1c34f8c5318c9 0x3666217862898a7 0x366e2f284350cb1) (w 0x70c3118c5717f9 0x367602281c898af 0x14da6a4c5a31a91 0x16a435d4d9f9652))) (q (q (w 0x30bc5ab4da18d3a 0x368e55c86fb0df2 0x1b626d2c1891911 0x8cc0e448119022) (w 0x2ccc41a89c49b4f 0x36ae225865c9b53 0x2e0a598cb310dcd 0x16742ae4dad862e)) (q (w 0x11746274daf8a92 0xd826d8c4d90a02 0x1b9a661c2ff1986 0x1aca6d9c6bf1442) (w 0x294c2384bf197e2 0xde41728aa49b6b 0x27744064db786fa 0x36ee15e86b31b73)))) (q (q (q (w 0x9ec14d4dbd84f6 0x3706254892c9b7f 0x33826e1c4e3196d 0x371615482ad0516) (w 0x27c26e3c32906bd 0x280a6e4c5090656 0x370c3d78dcb93b6 0x1b9a6e6c3830702)) (q (w 0x373449c4b5d96ba 0x12dc4988935097a 0x2d026e0c8f91b82 0x1c7e27683010e3e) (w 0xa6a6e6c5091aa5 0x187437d4dcf9552 0x374e0ab8b5e9ba3 0x20326e1ca531b85))) (q (q (w 0x128435989351b96 0xe0c1c08dc31262 0x37560a98c4e9b97 0x37660718dd78a16) (w 0x28126edc80d0d65 0x2816359880d13b6 0x12c449a89310702 0x252c6e58939094e)) (q (w 0x156a47cc8f91b82 0x280a664c6b11992 0x1512501c3830702 0x2fc42454dc1889e) (w 0xede1db858e9b97 0xaa26eec6a10c42 0x185437a4ddf8336 0x336a6f1c6a11bc3))))))))) (q (q (q (q (q (q (q (q (w 0x7342c84de58d4e 0x186c29186fa9bcf 0x2c6e34a8b1a9bd3 0x6426dbcdb70551) (w 0x1840824deb8e9e 0xbec68d835a9bdb 0x37be34882ac9a37 0xdea6c8c68d1b21)) (q (w 0x133c08f4df1863e 0x37d60ac835e9be7 0xe942b44df78652 0x37ee2fd81a69bf3) (w 0x1be26fec4bf1259 0x2982690c6f51a42 0x1afc57b4dff8a12 0x380e02881e29c03))) (q (q (w 0x3816359882d1019 0xa6a6ddc6631b75 0x36ca703c27b060a 0xc4c6ef4e098c06) (w 0x20643bd89149c17 0x288452f4e0d8d66 0x119c0534e0f8d7e 0x384607480bf0516)) (q (w 0x56c532ca6506c1 0x385610f85fc9c27 0xd6270bc54d0ad1 0x1b242694e198656) (w 0x109437d4e1b8a3e 0xee42cb44238846 0xbfc5ad44258d4e 0x387610e85fc96b7)))) (q (q (q (w 0x196a70fc2fb0531 0x6242b34e218886 0x2bce0418af29c47 0x4c60b280c90261) (w 0xb3a712c15906b5 0x2c044064e27851e 0x24d41c183810d66 0x2c060df81e08707)) (q (w 0x184a714c31f06b1 0xe0c49c4613845e 0xe0e49684bb0956 0xe0e1c18dfd1295) (w 0x2bc26fec3470591 0x6fc1674e2b93fa 0x34434b82ae9c5b 0xc7c12483589c5f))) (q (q (w 0x38ce34a82ae9c63 0x2fc1574e35850e 0x38d271bc6950336 0x44c1744e398336) (w 0x16dc02f81e09c77 0xf842228b549c7b 0x27cc15f4b558e0e 0x2c00a87da9c7f)) (q (w 0x1f6a720c96f0022 0x1f6a721c0bf019a 0x18aa722c0bd018e 0xa241554e478472) (w 0x95c5384e498336 0x6ec12d81e294e3 0x393635482ca9c97 0x2d1a6e5c4571b95))))) (q (q (q (q (w 0x2d1e2728b3b02a6 0x2caa727c6a10b1d 0x1afc4f34b2b8d52 0xbc0d34e5189c6) (w 0x39562a689329ca7 0x28a2664c5e71991 0x39662718e578d7e 0x396e05780b70e51)) (q (w 0x1caa72ec4e30e59 0x7f272fc463018a 0xc145754e6185ba 0xc0c36e4aeb8d7e) (w 0x41403184c09cc7 0x39562d68e549ccb 0x18a2733c20b0dc1 0xa62734c2450862))) (q (q (w 0x278455383031cce 0x30543418c1c9ccf 0xd1c38583791762 0xe42454c158d4a) (w 0x20343bd89db057e 0xed2735c0e51032 0x5f470f4e6d882a 0x12fc4474e1f82f2)) (q (w 0x39c6033888e9cdf 0x56422b84e3189d 0x38e444f4e738a16 0x2d3a73ac59f10f6) (w 0x30b273bc4e90602 0x39c3d28e79819a 0x314273dc28701d6 0xd1469f4c5185ce)))) (q (q (q (w 0x1a5c06b8c6c9cfb 0x2a260798a889cff 0x22b42f386df1949 0x21ec2e185c7113e) (w 0x1b7e73788b10b36 0xb3c06681bd0f49 0xa1c73d8e391c6e 0x1b7e36f888e994b)) (q (w 0x1e9273dc50b17f1 0x301a740c0eb01ce 0xc7c0cd889f0b3e 0x6f402882c903c2) (w 0x22c405f80cd0f4a 0x1a9445a86df1cde 0x1aa445186ab112e 0x10d4558889a980f))) (q (q (w 0x4141ec84bb029a 0xe3c44783ab00ce 0x1fac3ea855f0b02 0x203c406881713aa) (w 0x1b7c0bf817902f6 0x1aac44b86a5116a 0x227c35488a31cea 0x39bc4588c071c72)) (q (w 0x22c46038e750d5e 0x2ac635488a31cde 0x2ac474080cd18d9 0x351a558c2870cda) (w 0x22d42768bf909fe 0x167c5cc8c0b10ae 0xbac45182c7036e 0x224c1548b0103c2)))))) (q (q (q (q (q (w 0x39fc066819900b6 0x3640778e81112e 0xa1c453817702f6 0x2ac4652889f0dbe) (w 0x398244fce6f1162 0x16c15481e50422 0x301e45381770332 0xc6c1088e7103c9)) (q (w 0xaa43dd8b9905ba 0x30c436f88a702ee 0x31b6558889f1382 0xb9461b8673014d) (w 0x64c62481fd0682 0x5dc60387a518da 0x270461886df114e 0xa1c44f82cf037a))) (q (q (w 0x3343d246df9562 0xb3c0de86df017e 0x1b7e1438ab1113e 0x12223d2c345156d) (w 0x13fc5fb489f89fe 0x70c5f04ab18dfe 0x1b7e36f887a97c3 0x301e22781710121)) (q (w 0xaba526ca4d0911 0x1acc4584c6d8d12 0x1a2c2c4849a994b 0x336e2a68cda8b13) (w 0x1aea6a3c19303b9 0xe92730c5c50e02 0x1c0c35d4e718812 0x115c3d14e758d36)))) (q (q (q (w 0x1b920bfc17f02fa 0x2cf2740c6bf0a12 0x138c4fc4e838e0a 0x3a16255888e93f3) (w 0x1dec743c0e3057d 0x5ec744c6b31032 0x22c436f888302fa 0x1b7e74288971cde)) (q (w 0x3a2e34a830b1c91 0x306c3dd89cf17c5 0x12d44494be39ae6 0xd1c56f488f911e) (w 0x164421583c49127 0x3ac02881049837 0x1b7c70f887e9ae7 0x3a3660d89329c3f))) (q (q (w 0x1652710c61b1c41 0x792747c1c10776 0x308c45a4e91832a 0x3532749c31f068e) (w 0x5ec7434e958c2a 0x39bc458417b82fa 0x20347378ca49163 0xb2a0bdc17b13ba)) (q (w 0x29c40df8ca5851a 0x5dc2d0887b1146 0x9ac41d48a3914e 0x228c320887b087a) (w 0x1c24124889b115a 0xde41ba86a5182a 0x1afc3698e93116a 0x20540bf89fd0ffe))))) (q (q (q (q (w 0x594359880f101a 0x221c05a82eb10ae 0x5f470f829d0532 0x21fc0bc88a702ee) (w 0x223c0bd88830dbe 0x9ac0f1417794a2 0x5de0bb88b082f3 0x13020bdc0d91ae9)) (q (w 0x32820bec10500ce 0x142c299417f89c2 0x1b4e528829889c3 0x2f8236fc33106b5) (w 0x51c526483b8d52 0xb2c06c8687091a 0x51e28486a90592 0x185435d86711a99))) (q (q (w 0x11ca42bc7010b5e 0x16bc74a487b9552 0x5dc742889690ff 0x1e7e1c2879e82ef) (w 0x152a3cec3850f39 0x104470a4385870a 0x220e0688e428a97 0x215a443c69b1d05)) (q (w 0x167c62548578d42 0x225e2cf8c32911f 0x36b2151c69d0545 0x1aac544489b8d2a) (w 0x229e2d98e4a9147 0x3922098c3130261 0x13ac4e648ad8d2a 0x22d60aa8cee9163)))) (q (q (q (w 0x3524e6c3ed16a9 0x1c245f140d58d2e 0x2aa63548c569513 0x33225aac1651829) (w 0xc143b74be18b46 0x2f8e3528da28edf 0x339a2c4c6a70b11 0xfac2964c158d42)) (q (w 0x19e42cb452b8a56 0x1a6c6c8452d8b26 0x165e1458e368b27 0x2aa23f1c4eb0fc5) (w 0x13ac6794aa9869a 0xa760c6829c9897 0x370262bc1771b01 0x1a7c35d4ca18e0e))) (q (q (w 0x27744ed8e3e9993 0x33be2e28cc899cf 0x2c82679c0cd1115 0x198c33486dd16c6) (w 0xb5c16c82ba9b03 0x22bc028838a9b23 0x22be0c086890046 0x782114c9970451)) (q (w 0x25d26d1c051037a 0x296425a850b1aee 0x261440689db12c6 0x4142cd80ed0d5e) (w 0x7f402881b903c6 0x6640c982a50fbe 0xa2414588b71366 0x2612152c2871222))))))) (q (q (q (q (q (q (w 0x26126d6c4a71876 0x139460189630956 0x7942cd8dad1326 0x2a0c43c87df00a2) (w 0xaa405480c9019a 0xa96149828b054a 0xa0e06f8283057d 0x28f42758b7308e1)) (q (w 0x1d0c05c4a8393c2 0x25526d6c1770e3a 0x13a46854dc1896a 0x1bdc70ac86512c6) (w 0x1eea71bc23f1c3f 0xdcc0ed8e3712ba 0x240a6836506de 0xbac341867d00b6))) (q (q (w 0x3440cc82a90626 0x76a71bce7f096a 0x1eec5388e3f847e 0xa1c61f4e438bbe) (w 0x370471b81051cfe 0x38de068805b0942 0xe1c27dc4fb0901 0x172a724c3e307de)) (q (w 0x16640ed81e104da 0x390c7248045008e 0x19f40c286890516 0xc2c34b82af1822) (w 0xe9c2404e4b8626 0x2ef62888bbc9cdf 0x29c2741cbff12c5 0x13a44f14e8592ba)))) (q (q (q (w 0x352c28589529d27 0x122274ac15309d2 0x27544ed855d0cca 0x179c357880f101a) (w 0x21b443488750a16 0x31cc4af4e959d2a 0x3a565098e951d2f 0x219454481531c29)) (q (w 0x60418982eb12ba 0xc4c250846d1d2a 0x392c0c480fb01b2 0x38dc25a84b701fa) (w 0x3a140ed4e4b81a2 0x6143448e49008a 0x392c2cb819b055e 0x38dc068869701fa))) (q (q (w 0x392e189830b096a 0x1eec4398d5f135d 0x7945de81b90b36 0xdbc1b986f703b6) (w 0x414721814d06ca 0x6143448e4900a2 0x66c157867d0d06 0x38dc06886970b2e)) (q (w 0xc4c18584b70942 0x114c32c4e959c96 0x1eec1f383ed0bba 0x7940e081b90b96) (w 0x5bc1b7837303b6 0x392402881051c86 0xabc0c286890516 0x12d471b80d10d2e))))) (q (q (q (q (w 0x114e189830b096e 0x387a721c4b512b9 0xf0a70fc31305d6 0x91402585830856) (w 0xe2c0dc8e031c3e 0x12a2c1c67b0d02 0x187e122861f0786 0x14a41f284cb1cdd)) (q (w 0x132c37d8e148997 0x172c30f824700fe 0x6e418982eb0d2e 0x303421484ca80ff) (w 0x1fc70a86230df6 0x160c72481b91c06 0x12dc25084b50d2e 0x29c43dd831305d6))) (q (q (w 0x6041858e371c86 0xd940a68e9508a6 0x344725810506e6 0xf942668e6e80ff) (w 0x91e2318e5f023a 0x38dc068869700fe 0x392c189830b096a 0x1a5c123407f9d2a)) (q (w 0x1a5c4578e48848f 0x13ea2c1c18101a2 0x91c2c144fb874e 0x3a54229807f00a2) (w 0x34418583131c96 0x1f2a03fc4b51c6e 0xab414584b51c06 0x91e12b80d10d2e)))) (q (q (q (w 0xa2c25a81b90f95 0x114e34b80d1055a 0x2ef42c1c6230dfd 0x352c509461f89fe) (w 0x2ef44e7861e915f 0x20ba30fc1f7115e 0x4141ba80f50486 0x132c2c18714905f)) (q (w 0x135424083a707c2 0x20bc0a6836d0c3e 0x91c2cd81d90b96 0x38dc236825708a6) (w 0x377c25b84a1096a 0x1a0c33e8aa31a2a 0xab414586890d0e 0x1fc15481930d2e))) (q (q (w 0x25740fe436d81a2 0xa2468a84b506da 0x1fc1548193055a 0xdf21b6c69701a2) (w 0xfc427d44539d0a 0x13a443b44cb87ce 0x2ef42cd88af1d06 0x2d9c18f89cf048e)) (q (w 0x132c53881fd06ee 0x11b4229814d02ca 0x34546ef84b51c6e 0x64c15682890d12) (w 0x1a5c068807f0552 0x91e1b684a1096e 0xdd418f8bff0549 0x23f45b4865686db)))))) (q (q (q (q (q (w 0x284c1528bff0b36 0xe9c2ff848109aa 0x1a246ef84b508da 0x2a8c1548193055a) (w 0x1c245de869701a2 0x9b41ba831f0942 0x166c1b68a12854b 0x90c15283e31c06)) (q (w 0x3454236837515ea 0x1a5c06882ad0516 0x12843848bbd04da 0x352c2748864854b) (w 0x6e4701859b1426 0xa940a681651c92 0x38dc2368709177a 0x12841458689096a))) (q (q (w 0x390c156828903fa 0xaa40c9824704da 0x1fc34b8d1501a2 0xf841f584fa854b) (w 0x229c724804b0786 0x59407d81030482 0xa9453b837716ce 0x91c1368e4303fa)) (q (w 0x1a2414582890326 0x377c1568d150552 0x38dc068869700fe 0x2b8203fc4a1096a) (w 0x91e071851b067a 0x2ffa03fc07f1b81 0x206a152c51b067a 0x2c74084436d81ce)))) (q (q (q (w 0x114e6bd8dae8787 0x20e2265cd5f10d1 0x2d4a27dc15302ae 0x1a842cc85838bbe) (w 0x20be21e895e8c3f 0x4400580151045 0x289c4e448af909e 0x36b2513c4e30a66)) (q (w 0x18fa58ec0df01ca 0x2ff25a9c225045e 0x28ac57b4b69837e 0x2ba657486b29457) (w 0x2a1a606c2ff0db9 0x157c2ae83fd0bd2 0x144c3724d7b82ee 0x1e6c1da4e158d8a))) (q (q (w 0x144c28b8a869c3f 0x1a142404e3782ee 0xfdc29b4e498ce2 0x5dc03c4e4b8a76) (w 0x4360bb810c80f3 0x1c725e0c1771781 0x5dc001471d82ee 0x1ca60bb87288007)) (q (w 0x1c9a391c1770e45 0x5dc3af472782ee 0x1d860bb87608ebf 0x1c823aec1770eb9) (w 0x5dc0f4472182ee 0x2a1e0bb8a8683d3 0x32fa3a0c1770e81 0x5dc72d4cbf82ee))))) (q (q (q (q (w 0x396e17d8b4082ef 0x39be02881bd03c5 0x3a0e05e80c71299 0x3a1639387570369) (w 0x3a56482859f120d 0x271266dc5ab19b5 0x1d7a74cc3310a22 0x1d340c84e9b8e4e)) (q (w 0x3a761278a868e9b 0x14ec7258e9f997a 0x3a8e07084889d43 0x1642752c9eb059d) (w 0x3a9e2a681bf0b5a 0xf7a754c1ad03b5 0x18b432b4eab82ee 0x20dc3c3835a9d5b))) (q (q (w 0x3abe0ac83311d32 0x3ac610c820f0cad 0x1c8c3af87470221 0x1a6c48841118e4e) (w 0x6ca3a3ccc90d76 0x32420d9c75d0eaa 0x4440d47558a12 0x32464c680150016)) (q (w 0xdc3d182951b59 0x740928553012e 0x1b7436c84871392 0x2784581847308e2) (w 0x3a044188833147a 0x115c1c186bf1cb2 0x1ca41ef4eb38a12 0x34460af8d109d6b)))) (q (q (q (w 0x352a5e8cbb117a1 0x8c0ee4eb782a6 0x60c5be4eb983c6 0xa6c00d856c96fb) (w 0x105c31d456d8532 0x20344fe86090dca 0x165275dc8150ffe 0x3af635381c10782)) (q (w 0x1e8275fc0971b59 0x2cda760c5070a02 0x2cde1648b75036e 0x2a9c27680b5178d) (w 0x2ae437f4bc793c2 0x38b63548e2c9d87 0x2342762c4e314d5 0x12e44ae4ec78b6a))) (q (q (w 0x177c76382a29d93 0x3b244c64ecb8bc2 0x6fc2cc4ec99d96 0x3b360e385989d97) (w 0x3b3e4d5826d11a1 0x1aa47534ed18b46 0x26cc5de89c49da7 0x3b56241831f068e)) (q (w 0x27f476a89f71215 0x1abc40c880d0ef6 0xfc1e24ed5863e 0x3b663bd89f69daf) (w 0xf342b34edb9032 0x177c2c8858f039a 0x14b276ec5e10bba 0x15942b181cd079a)))))))) (q (q (q (q (q (q (q (w 0x17742ef8edd0cda 0x265c4ae88d10bc2 0x263276ec59b1da2 0x25fc76a8edf8976) (w 0x177c46885b71bca 0x3b244d78edd0bc2 0x32063548c809dbb 0x257276ecedd12b9)) (q (w 0x1fc4684ee1895e 0x3b744778ee19dc2 0x177c0eb8de69dc7 0x1242c74de78bc2) (w 0x3b962f085df0b22 0x21ca773c1d311a1 0x3bae0648ee99876 0x11c4bf81050152))) (q (q (w 0x3b9c2cc83c1007e 0x17842ef8ee50b36 0xfe4b788ef135e 0x2342776c3d112b9) (w 0x1dfa777c95d0b6e 0xac156868b0142 0x1662778c5e10bc6 0x17842ef85911dda)) (q (w 0x3bce06488729ddb 0x2a46f28eeb12fd 0x7340e982a912ba 0x177c15a8eed038e) (w 0x3b444b785e103ee 0xfc77886950452 0x23bc1b183691dc6 0xfb41f383f11dba)))) (q (q (q (w 0x234201fcec9135e 0x242c7768ed1837e 0x1e241da403f807e 0x1a841a94eeb8f42) (w 0x7ec0fb803f0d52 0x7dc3718352807f 0x7044684eed83f6 0x17842ef83c10b32)) (q (w 0x3bd60718bf89de3 0x344c27f8ef112fe 0x25bc76489af1dda 0x23bc143890b1dc6) (w 0x3b942cd836b1dba 0x3b32764c03f0cfa 0xaa40828de7092e 0x17840fb85df019a))) (q (q (w 0xd8c143867d1802 0xfc1458ec90efe 0x3b361b48edd11de 0x16442cc83d10789) (w 0x3341548de7038e 0xa1c764877f1d9a 0x23bc01f867d0516 0xfb40fb85df1dba)) (q (w 0x257201fc3630bc2 0x142468943d1897e 0x12ec6488bf909fe 0xfc41f683e712ba) (w 0x2342764c3d1135e 0x3b3606682a90332 0x257276ec0ef059d 0x296c4684ee38956))))) (q (q (q (q (w 0x12fc60189ae9ddb 0x3bc64b7897f12ba 0x7ec0fb859f1dd9 0x3be61e889ae9def) (w 0x25bc2768ef11dee 0xaac43980a901a2 0x3bc633e89d9055a 0x167c77b8565132d)) (q (w 0x17742cd86bb135e 0x3ba44b74ef78bc2 0x3ba605480d10192 0x3bb277dc4ff1aed) (w 0x7dc35f88030a92 0x3bec6894eed83f6 0x1abc40689db1dda 0xab413c82a908ae))) (q (q (w 0x3bdc7748aa31216 0x25fc01f89a11de2 0x3bb61b1836b1dc6 0x26bc7768ee112dd) (w 0xfb42948d129dc3 0xf447704d1387e2 0x3b240ea8bcc9dc3 0x167c77482a90352)) (q (w 0x1a444b78229135e 0x3b8433686970d2a 0xf9c0f88ee312fe 0x268476683f107da) (w 0xdac1b18369007e 0xda6033895c86c7 0x2344764c5c912b9 0x39c075877e9d9b)))) (q (q (q (w 0xfb476a8c909dc3 0x2572774c3f107ce 0x3ba67748eed8976 0xf9c7748ee319f5) (w 0xd8c47783f107da 0x3b3e2d08ece86c7 0x26841e889af06c6 0x1afc4f6403f807e)) (q (w 0xe6c349856286c7 0x20221cdc5e10bba 0x3b344d748098c06 0x3ba62728d789d9b) (w 0x10fa778c2cb1215 0x142428b83f91976 0x310c526863f1c2a 0x32ee4a085d30c06))) (q (q (w 0x5344f08b6d06f1 0x14247408e591062 0x2db64bf84e30d7e 0x1bda70ac5ed150d) (w 0x35fa77bc7050d36 0x36741664d7f8756 0x3bb44c64d9d8596 0x1ffc320843d1df7)) (q (w 0x9242f386b1102a 0xfc41f6826b115e 0x234413689ab07ce 0xfc77b89af1d9e) (w 0xe6a77ec5e30bbe 0x2fe44b7895d0b86 0x25fc48580e30737 0x1bec35186a509fe)))))) (q (q (q (q (q (w 0x3bdc4d789970dee 0x23ba77fc5e30bbe 0x2a1c03f82810ada 0x138c26c86d712de) (w 0xe6c29980df01ca 0x1cd44cb89410ba6 0x1abc40b87d51032 0xfc41f383ed1922)) (q (w 0x17b430386050a16 0x1ffc3208a330bd6 0x3bdc4d786af102a 0x324421e85e30bbe) (w 0xfb44578eff0e16 0x1bfa1cdc3e707e2 0x242c35286d78a52 0x177c771897f0736))) (q (q (w 0xfb477f870b0bc6 0x26ac135824907e2 0x26bc76788d104da 0x178c2ef803f1dee) (w 0x2db44b7439b9dfa 0x12e425984a91922 0xfc41f683e712ba 0x10f476f4b6d8c06)) (q (w 0x1abc40a87ff1466 0x3b3c5b689af0c06 0xe6c4d98b6d135e 0x9ac457826d1356) (w 0x23441f383f107da 0x28ce4ae8249007e 0x324421e85110ff5 0xfc41f688af0e22)))) (q (q (q (w 0x1fee4d5860307ce 0x26cc3fd8eed0e29 0x1fec2d08ef88ff7 0x9b44d5826b0492) (w 0xe6e519839b11a2 0x387a3fdc6a10ded 0xa8c64848af8e52 0x1acc4d78ec7097a)) (q (w 0xfc41f683e70bbe 0x28ce1cd89a10bc2 0x2db62b28e530ac5 0x1a8448582471365) (w 0x37944bf85910d52 0x3a1a70fc5df0bc2 0x6fc4858e5384f6 0x37944bf8e1f035a))) (q (q (w 0x276c40c877b12ba 0x2684519880d13fa 0x23442ef85e10736 0x3b1e06381049c3f) (w 0x387a767c0df0911 0x387e1cd89a11dde 0x23bc1438ed11c99 0xe6c4d0803f1c3e)) (q (w 0x1bfc38585289da3 0x91c4d986a10dee 0xfc41f685df0bc6 0x242c4ed89fd0906) (w 0x25fc5198ed1101a 0xfe1cd89a1007e 0x268401f83b912b9 0x3b9c2c7403f8736))))) (q (q (q (q (w 0x17842ef8ed18b32 0x3b7e01f839b1342 0x1b7427484b11319 0x26cc17588730d7e) (w 0x19f435082ad13b2 0x1a5c06889e11dbe 0x387c51988ef101e 0x30a276fc39b1342)) (q (w 0x2b9a773c2eb0d7e 0x21cc77382ad0152 0x1a9c4ec89b312fe 0x3b44336867d0d42) (w 0x23bc4078a3d13c2 0x17842ef8e1f1466 0x25bc01f839b1342 0x16dc139403f9dbe))) (q (q (w 0xfc0fb81f10b62 0x1a2c34b896e8737 0x17842f1845508ae 0x11c400e8b1c88ab) (w 0x387e0ac89249467 0x26ba768ca67135d 0x3b7e2cd85b50d6e 0x1592773c39b12b9)) (q (w 0x7ec0fb899714b6 0x320252dc5e10bba 0x299a640c5e10bbe 0x3204485832b02b2) (w 0x3b9c15189af1366 0x263412485e10bbe 0x3bb6468803f124a 0x1dec4fe8ba70575)))) (q (q (q (w 0x1acc777c819101a 0x23bc77982a89def 0x2c94175815f1de7 0x1e1c3bd835906be) (w 0xc7c0d686b31032 0x1a8437f8de70b22 0x26bc640890b1dda 0x178c4c68ee70546)) (q (w 0x249412485e10bbe 0x1dfa776c8d1007e 0xaa443980d30186 0xc7c1ac82eb0602) (w 0x177c2f186a10dfe 0x70401f89250492 0xb0277ec8d1039a 0xcac777835f027e))) (q (q (w 0x9240d68efd1366 0x1dec3c3803f124a 0x91c4bf4efd9032 0x164435086a71366) (w 0x276c2f085df1dfa 0xd6277ec80d13fa 0x24941248eff85f6 0x1bfa780c787007e)) (q (w 0xc7c19589b30d42 0x23ba781c5df0bc6 0x1acc77e88191e02 0x3bf601f89251e06) (w 0xaa4064815110e5 0x299c6f382fb11de 0x20643c3835905d6 0x9244688efd1dbe))))))) (q (q (q (q (q (q (w 0x379e01f89251e06 0xaac780c2fb11dd 0x379c0eb866d0cfa 0x20643c3835905d6) (w 0x23441248efd1dbe 0x379e01f89251e06 0x163c25284b90789 0x26bc34e85b51dca)) (q (w 0x17841f685df1bce 0x32026f3ceed11a2 0x23446f3890b1dce 0x276c4fe8a9a9bcf) (w 0x26bc19586b3101a 0x2a6e350869d1366 0x35ec3a9820703d1 0x182c32f86c5036a))) (q (q (w 0x1bac52f80350c12 0x3bbc5d18e1919aa 0x9244a085d30656 0x166c6f384ff0ade) (w 0x20643c385ad132e 0x20344fe880f13aa 0x24942d989ab1dbe 0x3bda52fc8d1007e)) (q (w 0x1aa47654ba38656 0x26ca6bdc5e10bbe 0x7c4296861f14be 0x17840fd88ab0bbe) (w 0x22ae4688d7b1216 0x1a744d98ba3135d 0x6b40e9858f1c9e 0x177c6bd890b1156)))) (q (q (q (w 0x234401f89250bc2 0x25ba455cde709fe 0x276c5a58a5f896a 0xeac27f86b3101a) (w 0xee415989af12fe 0xace455895d1bce 0x242c1598a9b0b21 0xe6c1dc8c8112fe)) (q (w 0x13fc45583ab12ba 0x17842ef88d11bce 0x2a1a159c03f124a 0xfe41068d3b1a6e) (w 0x33c4331865f0d8a 0x180c4f68c430c7e 0x9244a085d30b42 0x1fac4ee82b31342))) (q (q (w 0xfc492832b13fa 0x21cc6ab8f008737 0x9bc42788ab82b6 0xd7c175839b1356) (w 0x2494124832b1c32 0x1e1c33e866d007e 0x2a6e40a87ff1032 0xbac33e866d1155)) (q (w 0x15f42428cba9157 0x180c4f686eb0cbe 0x213c13789ab0b42 0x276c15989a10492) (w 0xd7a4f6c9fd0fd6 0xfc49282491156 0x249412489ed06b2 0x1ffc40c8787007e))))) (q (q (q (q (w 0x242c355897f102a 0x92465d48ab9536 0x26842d089fd13b6 0xcc44554a9b8566) (w 0x21ca455c03f124a 0x2e8e1758d570602 0x242a621c03f124a 0x35ee3528cbb8652)) (q (w 0x1acc40688ab1366 0xd626f3c03f124a 0x19f41248de71746 0x19b435988190f0e) (w 0x24925d1c03f124a 0x20643bd803f18d6 0x25fc4858ba311de 0x22ac4d986a30d4a))) (q (q (w 0x3bc2455c6b3101a 0x62414c827904f6 0x1bc25d83a49747 0x21cc4c6813713ae) (w 0x2f1c72e80a909aa 0x25bc18c8a550e5a 0x15942b38693071e 0xd8418f814d1746)) (q (w 0x7ec0f882fb06b2 0x9242f085dd07ce 0x1cd43c382931156 0x2494359880f1032) (w 0x129c4c643e7807e 0x1a4c1c7896f1cba 0xc7c5d185650ace 0x9242f085dd06b2)))) (q (q (q (w 0x25fc17d803f124a 0x1cd43c388ab07ce 0x2494359880f1032 0x19044d543e7807e) (w 0x194612484350ca2 0x275e01f82fb1249 0x194c42784351645 0x24942ee85df04de)) (q (w 0x148437f4a55807e 0x26ca591c5df0bc6 0x5644c68b230662 0x275c1ac8361063e) (w 0x20643c388ab0492 0x275e01f89250d66 0x24922f4c5e90365 0x12225d1c03f0662))) (q (q (w 0x4241b08661027a 0x1bfc4d584ff05f6 0x2e8c4d986f70e0e 0x9242ef85e3063e) (w 0x203c4f088190f0e 0x2494359880d13b6 0x1e1c1248eff007e 0xfc49286b31032)) (q (w 0x1e1c1248df498d7 0xfc49286b31032 0x26ca6f3cc6b131a 0x379c18f8ba30dae) (w 0x265c4eb897f18d6 0xfb42ef85e307ce 0x1dfa1f3c8ab07e2 0x37439446d78332)))))) (q (q (q (q (q (w 0x10645588ea307be 0x1984360801f07f6 0x36bc37086410c7a 0x26ac2f38be10212) (w 0x1bfc27f85290e0e 0xfb42ef85e30dee 0x9244a085d307e2 0x27542a4897f1156)) (q (w 0x20344ed880f13c2 0x167c35788150ffe 0x92471482b31342 0x20643c3803f124a) (w 0xacc4d0859f0d5e 0xfc718892493af 0x31ae14382ca9747 0x26cc5d18e191216))) (q (q (w 0x1abc40c878713ae 0xfc49282490b3e 0x23bc45582b31342 0x1a5452d49d787ce) (w 0x2bc44924a5b932e 0x38c5584af1807e 0x177c2f1890b069e 0x167c01f81fb03ee)) (q (w 0x2ac64d982b31342 0x2ac416789c31dc1 0x1154180887315e2 0x23bc01f89250cea) (w 0x167c357880d13fa 0x115617582b31342 0xb3c345847b1041 0x17842f182871546)))) (q (q (q (w 0x310c13c891488f7 0xbac22a847b1216 0xfc492897f13ae 0x1abc40c877b1156) (w 0xf9c4778a5b0b3e 0x157222ac2b31342 0x2632103c207041a 0x26cc1a781591646)) (q (w 0x299c15a81fb03ee 0xfc49282490652 0x9bc0aa884e869f 0x299c1a7839b1356) (w 0xfc49282490652 0x1abc40a87ff101a 0xd3e15989a10b3e 0xa1c45186d703c1))) (q (q (w 0xca41a7835888f7 0x1e1c01f89250492 0x26842cf86af1032 0x3c423d434f8566) (w 0xd3c4858287059e 0xf9c4778a5b1156 0xa1c76e434f88aa 0x56c030884e88f7)) (q (w 0xbac15480c910e6 0x242c194835914ce 0x11541a781d508f6 0x167c35788190f0e) (w 0x22ac1f388ef14b6 0x268401f89250492 0x3bc164434f8566 0xbb417b876087cf))))) (q (q (q (q (w 0xd3e1a78ef888ab 0x202223dc3510595 0x6640f046d78b3a 0xc7c6fa480980b6) (w 0x208601f89250492 0x22ae1d880e517bd 0x20821a7c34f11a1 0x166c35888190f0e)) (q (w 0x1a8c2944821869e 0x178c41086f70df6 0x14bc1f883ed0bbe 0x275e05e877e9043) (w 0x23444108ec9135d 0x17247684821869e 0x193c13989250492 0xfc0f8834f1042))) (q (q (w 0x22a2558c95d03ee 0x25742e489af05f6 0x1a94165828711de 0xc7c2cd89250492) (w 0x7dc1398e1f1562 0xd3c410864f03e2 0x2ac44928cbb007e 0x1d72410c03f1c3e)) (q (w 0x1b62558c18f0e9e 0xe54578c6c109ba 0x10fc3d4878d0eb6 0x190400f83f51a76) (w 0x1fac3ff855d0ab6 0x203440a89d513c2 0x9244a085d3101e 0x179c15989a10a92)))) (q (q (q (w 0x166c2e189970d5e 0x9dc139895d010a 0x1c0c32789af1356 0xd3c01f81f703e2) (w 0x1bda1cac821131a 0x177c2f1831f1af6 0xbec1808ef28ab7 0x156c124835905d6)) (q (w 0x1e1c0eb803f124a 0x166c46886b51032 0xd3c7668395069e 0x265c12486d6872b) (w 0x23442e289ab0b82 0x26841ca89b3069e 0xfc49283310566 0xaaa2adc3951366))) (q (q (w 0x2342327c66d0cfa 0x5544d5884f04de 0x1ffc70c835f0736 0x206440688150f0e) (w 0xe544d9832b0492 0xfc492855b135e 0x26bc1a7859b0d6e 0xa1c780439b8ab6)) (q (w 0xd6423d803f124a 0x7dc40c87870662 0xfc492824903f6 0x242c35583951366) (w 0xd3c2cd86b10736 0x20320fdc55b135e 0x7ec4bf86b713da 0x7dc13b808504e6)))))))))) (q (q (q (w 0xd3c2cd873103e2 0x26cc2ad89af007e 0x171c4ae439b872a 0x242a23dc34f11a2) (w 0xc7c1958a9b1aaa 0x26ac13b839b010a 0x203440a87ff08f6 0x166c0fb81f10d6e)) (q (w 0xfc492855b135e 0x7ec4bf83951366 0x7440e44085869e 0x7342b341d1807a) (w 0xbec53241fb83a6 0x74c2dd8272869f 0x21401f81f703e2 0xe3c17d8e5c83e3))) (q (w 0x234452d81fb11de 0x25740f886b3101e 0x25bc04285dd0aa2 0xfc4928efb1c86) (w 0x3e3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(21,1098981675319574661),(31,15772164273),(41,905315893877219460),(43,7674566190327676371077),(44,62871559003799854209179781),(60,47522051017481406482645613344060481540),(63,1008923427472842921),(66,15772033190),(77,126033542186047456325828627),(106,70730019575680607756501149),(132,1711434936194211900),(133,9076870067985174544455),(134,262466865186185465618499870747),(136,214020291254243630300654520572190951057104303491694596),(138,9224371956933029240979),(151,66498963579883003948712076),(152,990898033041580186),(163,7748727289404285971798725258649687),(165,210019539738718),(187,15089819494550180372486),(188,8560158537849188262024),(189,1540314092198879317),(190,614085967227608355171910992020),(191,12987016787981436035104),(199,1315079681447600132),(200,1315106069726666756),(211,810742502202318980),(212,1026915284316102788),(213,1026919682631049348),(217,32038674285319895036256262),(218,1324114368627269638),(227,819750800968704134),(228,1035923583082487942),(229,1035927981531652230),(232,1035925232752582793),(244,1769972931565568044),(248,129207985643641),(259,13134550210374361653293),(265,9445818464106941382829),(276,1026940575633997924),(286,53199193175658590463164552),(291,1720563082667417655),(303,8892384591956164354210),(307,8633945523490613641361),(321,1396163716931960851),(322,14905230450026009223186),(334,11363649242107861958661),(337,9187550532977523703905),(338,572023680109568055),(340,103366241058964),(345,15772475569),(356,104465886920854),(360,99517413433477),(380,549492487161815069),(388,117268165960611931365933084),(398,103915929854108),(423,544971292596895776),(427,4685909891720541683777),(433,1720444884228038718),(436,15771967625),(438,8264965586775809491040),(449,67),(450,213861857525859),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(459,1459221259950268420),(466,954875284611965060),(467,1026932878649892996),(468,1103494072113733764),(473,1468220762757849127),(474,1468229558850871302),(475,74357719601440902302261449),(481,940942028424285317519381069860),(482,963883583378350214),(483,1035941177416278150),(484,1035945575462789254),(488,2040043),(495,15053020595190753755202),(497,923326993851793540),(499,118210252169382),(500,932334193106534532),(503,986377388634980484),(505,119860593524899),(514,9445818464106941358256),(529,1153061706366836926),(530,8781695141207319584934),(553,34156139364759488579469348),(554,15089914069593136472110),(562,74357940935341591244529842),(565,981902380739747986),(571,7707583075871918369900481097465876),(588,122608969900183),(612,126941712488478997090025498),(613,529885489385688221726219616288),(619,1585320401255964704),(624,1585320401323090000),(637,85771571437601),(641,119688342092277903713206338),(661,139653010940118),(662,1071984270166769830),(668,106389051217826614903808017),(677,16108069005),(679,15436906723),(691,1062977070777794724),(694,6247229765882061438279230744051718),(705,9408915964908889538722),(706,633902378359536635932738773170),(707,9003056068993060806820),(708,5071206587893929989214439466221718),(709,69825498357789),(713,140204444623077),(715,125906229469331),(748,1040442026653720711),(756,2292182188181463694134998152306694),(761,13429734148748914294828),(766,131957301805228),(767,130307430383788),(776,15053047628335000698926),(777,13503584177088541343783),(783,631419243840446821342454792354),(788,1080995317645164718),(789,1144046262788145326),(790,1144045712428351662),(806,636376444459064147031975338120),(807,135802303979684),(808,111230658089460594058821736),(821,1896082519909613618),(870,74357940935341590908985522),(871,139654822838458),(873,544968543817842724),(879,1441221704109490208),(893,1153061708313116862),(894,963869838073323654),(910,1751936540138848260),(911,4685855845775093276701),(912,1751958533056086060),(913,1787965337157812228),(914,414377898989232148),(915,1823994134176776196),(916,1842008532686258180),(917,7748447747163028619411),(918,1878051627853185084),(919,9187541525778134745284),(921,187473981046844),(922,3547445),(923,208915732987996),(924,3252489),(925,2400525),(926,3350797),(927,3547409),(928,262462330902642123870004674578),(930,3350805),(931,9445854496202494558262),(932,3547421),(933,3547423),(934,1747451633954234372),(935,3252517),(938,314466089824205014045408100372),(940,14352044320389790793794),(941,14499618272979467206722),(942,1783483730447679532),(943,1819512527466643500),(944,1842030525603495980),(946,14942340130748496445506),(947,126035018123768025208995866),(949,2287643992258964013076),(950,1391662868097105940),(951,46734747541533),(952,1026930671908069381),(953,69824827531319),(955,38387896201690914952200230),(956,3984911097821728899132),(957,3547447),(958,126034686127415642915774500),(959,129202415255684),(961,3121473),(962,4464580475937247166496),(963,3547457),(964,3252551),(967,262473514794756239832709087236),(968,3318085),(971,3318087),(972,3318097),(974,224307217989731),(975,222108194734179),(976,14610298737421724516418),(977,1878068121400131634),(978,869295345141883030),(981,80273342496875),(984,1697907642758365244),(985,15533122372748851191876),(987,4686022493256701952060),(989,8633945525140149616802),(991,46732801359901),(993,1720444884831887425),(995,92368775725188),(996,1026900988382969956),(997,109960961769604),(1001,3023201),(1002,3514721),(1003,864776894657568821),(1005,954843394345042004),(1006,864771401797632064),(1007,1143994578694602878),(1009,1878058225996832845),(1010,3449189),(1011,3481957),(1013,3383655),(1015,3449191),(1016,3481959),(1019,2271904730338006202848682145497134),(1021,9445881521099197178046),(1023,3481969),(1024,73751559406503730701631636),(1025,1860053722890649650),(1026,1080944183911415920),(1027,963850593599782998),(1028,1044934630695026821),(1029,819735405523927094),(1032,207266130002012),(1033,1035908187637710950),(1037,1008886589873487968),(1038,810728206269186100),(1041,657604719426961424),(1046,227057674756151),(1047,1080973868241920017),(1053,8781695141208258961583),(1054,8634116662475879710870),(1055,92368641204257),(1057,1121499673590669445),(1067,140204444623079),(1073,4169455102501000355844),(1085,1391662868097286164),(1087,1148554810352263394),(1089,99515802632276),(1091,1148554809747972277),(1093,864791743903596608),(1094,940908182781512208340897988668),(1095,13208413748962578186278),(1097,77380661380287484403196064),(1099,13208413752811003355174),(1101,1031424932129906845),(1103,1540353673946349590),(1105,968374537145360519),(1107,1085494515534733448),(1108,4464580475937112850464),(1109,886468435123296013547863326727),(1110,1031427681311695017),(1111,30830486412040401280090116),(1112,229254953082957),(1114,175926222905361),(1120,1117012568181407864),(1125,1080989266169765993),(1126,1080990365681393769),(1135,887309742778802308),(1148,1491011),(1149,1116993323036344440),(1162,1396163717603188786),(1175,8560329705973257527462),(1177,8560329705973257527465),(1179,1724912745834758166),(1181,69824827285557),(1182,4990076935272673854947752901050516),(1183,72846230105357812350812308),(1185,77380144857964065217847501),(1186,8855301951524280041616),(1188,574473093641759578005508784260),(1190,1116972980930379896),(1191,1396185709312139317),(1245,66524816007197),(1246,12618036870511105556559),(1247,8855473083358559150134),(1248,1107989974220185750),(1249,846776247090651269),(1250,210015244501054),(1251,9408969986663605567636),(1252,1540282755446382614),(1253,6383316631413488566420),(1254,9408924972660719100111),(1255,9408893426020367302818),(1256,1720444882952806462),(1257,69823140833611887920095368),(1258,3416421),(1259,1058432234095165572),(1260,1098984424098644125),(1261,3383639),(1262,3383607),(1263,210015244525623),(1264,3416445),(1265,3984933619668022165536),(1266,4501491996077509541968),(1267,4501491996077509541920),(1268,4501460470880117825568),(1269,1071984270166614182),(1271,1153061708313116883),(1272,12655038443398636167190),(1273,1540282755446104086),(1274,1396149973036736534),(1275,1396163717401862197),(1276,1531277205459083284),(1277,13208364209916567248966),(1278,3383679),(1279,3137917),(1280,572004987136647197),(1281,188022327369783),(1282,544983389372465207),(1283,1396151622304178214),(1284,135802303979668),(1285,36876406957862187805933648),(1286,13208364209916567396422),(1287,16711843924),(1288,2039892),(1289,983124),(1290,2039904),(1291,16644841592),(1292,16643981408),(1293,983136),(1294,12080283700),(1295,25703686248),(1296,3137657),(1297,3468402264857574031380),(1298,16711680064),(1299,3579091736499086557206),(1300,38387896273767753061204000),(1301,314473646385412920766806753312),(1302,15033172052),(1303,1843284),(1304,786516),(1305,462799306899207946952516221462738133770261),(1306,786518),(1307,15101247574),(1308,1843286),(1309,1540285504695230534),(1310,3416405),(1311,2892117),(1312,12885590080),(1313,3448953),(1314,2891897),(1315,29319919527919614859722784),(1316,210015244632158),(1317,3449173),(1318,115465033918161135642271766),(1319,3407993),(1320,2531449),(1321,2793593),(1322,7140042078631953750358663740792924),(1323,12885688384),(1324,17046683744),(1325,1058473467928977508),(1326,12214501430),(1327,15772229716),(1328,1720444882952658999),(1329,314470925933311831188466696224),(1330,544971293066657824),(1331,544971293200875552),(1332,8412724170455587283040),(1333,1585320401457348673),(1334,75867068865325044331724948),(1335,81919253839900),(1336,8633945523490613698722),(1337,12080578612),(1338,544965795038658580),(1339,9445818439364976648352),(1340,10469769244),(1341,1387138925356941332),(1342,109961162686516),(1343,3023207),(1344,1116974629257904180),(1345,1878068120527716429),(1346,1080945831702069300),(1347,262470492037476332793191841836),(1348,77077913385024565716205728),(1349,1098981675319402643),(1350,1098995419684708499),(1351,9445818439365111021737),(1352,846776247359185044),(1353,819740899927097367),(1354,4464580473187998277652),(1355,1148522370866495638),(1356,1148524020133937302),(1358,855784545856962695),(1359,14093884491596093440062),(1360,1108020210789826710),(1361,1098981675453816980),(1362,1053947328648847525),(1363,3416373),(1364,9445881510650816422063),(1365,13489864790),(1366,983126),(1367,12581165904211053658180),(1368,32038674276312695781498884),(1369,571989054014909715107240132740),(1370,8781695141206178586793),(1371,855784546259771542),(1372,9408893424920318804130),(1373,3514709),(1374,810736450055700532),(1375,963858837386477632),(1376,8892375584755768656008),(1377,88521222914112),(1378,127554691555464),(1379,3449209),(1380,21542936680),(1381,36574175475913290428973073),(1382,3088725),(1383,1720444883154198590),(1384,116010759012502),(1385,1148518522240155798),(1386,633896029395861152452834492561),(1387,1143997327339405366),(1388,22885113960),(1389,8892375573760652378248),(1390,8560158544446727987336),(1391,9445818439365110866080),(1392,115465033918152339079282710),(1393,7084401004151520624668),(1394,8892235973167320187016),(1395,1531271707766267924),(1396,67078330220604),(1397,1711437683899146269),(1398,529901207450737286334504419344),(1399,633902377769060657947357741201),(1400,208914457780309),(1401,596749970679015530841431482502),(1402,869298093920936096),(1403,14093884496544566927454),(1404,1585336894333091872),(1405,1927607718307995740),(1406,77078097897519443577553043),(1407,8560320698775009566884),(1408,8560329682331811217544),(1409,3449175),(1410,572004986935320598),(1411,1724930340168548422),(1412,1441221706257014832),(1413,9445602264932722991264),(1414,604187283354563639420124758212),(1415,8855504636049311998088),(1416,229256362426428),(1417,194071990337596),(1418,4501442453731889610784),(1419,594281949577750686533309530245),(1420,1387141674270367780),(1421,1031423831812767891),(1422,215421516141055859897210675204),(1423,1121496924677243028),(1424,1531270608053313556),(1426,1396149973036736550),(1427,13825794191),(1428,1589840495638200382),(1429,75566866777478066511241399),(1430,1724931989905834064),(1431,572010485164671031),(1432,1616862093402554430),(1433,3514711),(1434,139650863194285),(1435,631420149206578397316054794390),(1436,1531305793096949842),(1437,12544222866021097578525),(1438,1153058410315186357),(1439,1153058410180968679),(1440,208915732856892),(1441,1121523316177813670),(1442,633898146528692003996467200157),(1443,3579091735399373381661),(1444,1080989267109191734),(1445,1540282755446382662),(1446,633898146676441616215547707565),(1447,4501442454832206544928),(1448,38386973855493775927328800),(1449,13577312602188096593959),(1450,77077655090075137270366365),(1451,1148555905367113890),(1452,4501491978483175751712),(1453,1711434936193916973),(1454,945901042652916415797861515313),(1455,12987016787982039646225),(1456,1153058410315186405),(1457,3121493),(1458,3121509),(1459,1153027620096827559),(1460,9408879915220948369577),(1461,633898146676450631113330000044),(1462,604186074354943536044875022504),(1463,131956697792621),(1464,1711434936193818669),(1465,1711434934784729157),(1466,77077654900915705845399702),(1467,1531305793096949828),(1468,1098981675453816996),(1469,8560320698775009263749),(1470,8634116660276118233255),(1471,1720506462113882234),(1472,7121298999746523037841),(1473,9003042535651304448173),(1474,4686017987456105152544),(1475,869298093987987519),(1476,869299194305052705),(1477,9150553435095270719608),(1478,4501419931885596278804),(1479,4501491993328126410772),(1480,14021056779272367808532),(1481,1855542426279256084),(1482,13134635782615975370820),(1483,5172593872878760172897590335242388),(1484,8633927506343123763357),(1485,208913383972924),(1486,544992735691169852),(1487,9408965501208202059959),(1488,1098977826827509908),(1490,900799097895395409),(1491,1720444882952634419),(1492,75566940623001154357485715),(1493,869299193499615293),(1494,12986944728738130296861),(1495,9445881518350417797303),(1496,8633945525139679756445),(1497,1531332181376016466),(1498,4501388405037460594708),(1499,1396163717603188774),(1500,12618144956902162473030),(1501,1396146124611698710),(1502,139652338819167),(1503,1855536379099578400),(1504,314470321470415540720478142508),(1505,1540278906014556182),(1506,1585320400987488321),(1507,1878047777884643357),(1508,75566940623001156706558099),(1509,1711427238203236381),(1510,87970863448087),(1511,1711434936194211932),(1512,633896030576466281221154160797),(1513,16711483478),(1514,1107994922022486151),(1515,1540298698834763846),(1516,99515734925349),(1517,1144046262788087982),(1518,77380661380311127124476073),(1520,544997684097597508),(1521,633902377769191259588846256290),(1522,633896029395829624506663829661),(1523,77077913385045457242562722),(1524,74357424264358147099336872),(1525,633898146528692003997742284960),(1526,1040435979809603759),(1527,572023680109609020),(1528,2809977),(1529,4464580491881843572758),(1530,4686017987457447329821),(1531,4464580491881843671062),(1532,4464580491881843695638),(1533,633896029395852146353091379345),(1534,1148524020133937318),(1535,572023680109625406),(1536,103366240837765),(1537,4464580490782332067860),(1538,8855473099851636269140),(1539,8892344050210917433480),(1540,9076843046387410083975),(1541,4686017987457581752342),(1542,1711434934784630829),(1543,124807187701924),(1544,124806717800596),(1545,77380661420849018577494191),(1546,631424987049895369756034728126),(1547,1067447680156934276),(1548,572007736049893431),(1549,4990047236500344315685013342699654),(1550,77380329122715877623849120),(1551,71031144090803812552212565),(1552,1040432131183132807),(1553,210015244443710),(1554,1080963973643952151),(1555,1144019871287713966),(1556,1711434934314827805),(1557,864795044049420444),(1558,1031423832416747653),(1559,1108016912255041711),(1560,1107986125795221654),(1561,13208364209916567396390),(1562,1040435979809628310),(1563,628947897897755379059177734292),(1564,4464580486933705367572),(1565,4464580488033418321940),(1566,77380144830940816776732848),(1567,117659959222405),(1568,100615380787239),(1570,9408965512753543889007),(1571,9445602261084432236694),(1572,77077654900917355112841366),(1573,1711554781082427469),(1574,1148524020133961878),(1575,29319919527919614859411478),(1576,609140252142192199291855085715),(1577,1121500773102297223),(1578,1531270608053510173),(1579,30225949706249592599789572),(1580,9076870068535266418886),(1581,633902378211998707192077582498),(1582,1035913683047817277),(1583,109961632292925),(1584,125355601207437),(1585,1121499673590669476),(1586,1121500773102297238),(1587,1153058409375260853),(1588,14942340133497879494722),(1589,1107989974220185766),(1590,1098994319703179412),(1591,9002835366219214913669),(1592,8855464076159304409142),(1593,1026930674324349033),(1594,8855464092651978825812),(1595,1080990362527146085),(1596,63777589254200074196631684),(1597,109963377123391),(1598,77077913385045456571408520),(1599,824257697989820468),(1600,1058473471284535465),(1601,6493974569610130817105),(1602,1747442840008957956),(1603,564567155771003225575670390932),(1604,15385071003414905454628),(1605,7221379674952900441184299689615428),(1606,1032498818955718821412696924228),(1607,123314603042287727034376258),(1608,1008926177124515936),(1609,9150454357554480742416),(1610,12544276913065118244884),(1611,4685909895569302077472),(1612,1396149973036482579),(1613,124826092371712337643085874),(1614,887303695062114436),(1615,62870636594536924620849285),(1616,77077913344508114605703313),(1617,1720444884831944763),(1618,1107989974488637606),(1619,76774722469722402436710526),(1620,25502244924),(1621,1711437684973281340),(1622,77078245480485829779923127),(1623,25502244956),(1624,208913383825467),(1625,208913383776285),(1626,1720444884831576111),(1627,186923151433795),(1628,1720444882952527919),(1630,277330608654923736974124138512),(1631,3099395315889445421062),(1632,1396146124343336982),(1633,14020966698481915109408),(1634,13208337187768711176199),(1635,13208337187768912715823),(1636,1153058410180968631),(1637,886471457437845056170932953120),(1638,77380661380308928101482672),(1639,13134568226422474448964),(1640,13134550210374026240036),(1641,210015244607582),(1642,1720444882952659003),(1643,107598235323386772811522116),(1644,9445881516150925017278),(1645,9076870067985376272585),(1646,72846340826363998915141768),(1647,114861087431616193937047612),(1648,108312969494662),(1649,15237560100670256332850),(1650,175926223003680),(1651,15237433991081509568534),(1652,572023680109649982),(1653,9371815281487770419216),(1654,4464580475936307413021),(1655,9445854496203099005097),(1656,1720444884026376251),(1657,7084373982552213594176),(1658,2271899778577775274351287710793772),(1659,77078097884011393944461478),(1660,74357830281905344559374511),(1661,981902380337037398),(1662,61964717119179488180207756),(1663,1531274456948449348),(1664,631423777865834847792350462114),(1665,959372835784401053),(1666,9150670547930928717944),(1667,940937193053034739880700846162),(1668,4685909895569302061088),(1669,572010485164507168),(1670,77078245480477032680317118),(1671,1585320401457291296),(1672,1585320401457127453),(1673,9445840980455273971838),(1674,134153036538019),(1675,1130537659036631188),(1676,9445602263833278390417),(1677,19647332212729983992594454),(1678,208914457788507),(1679,29319919527918515347783700),(1680,633902378359595187678180262094),(1681,6973418752349372645408),(1682,66498484090639526938181777),(1683,1144046262788169902),(1684,544988887534764064),(1685,544988887400448032),(1686,7261894951168312449307894763348000),(1687,1067478469435760772),(1688,33853944789819434383802372),(1689,56494461720635688689786308427396980797),(1690,4706088535477877643381044008779910),(1691,11437445232199360462895),(1692,11437445226701466550279),(1693,13208337187768711651407),(1694,1585320400517718048),(1695,9076653868811560542377),(1696,208923114831932),(1697,8560104498502151766149),(1698,77078097884011393944461510),(1699,8560104498502420471974),(1700,194071923400805),(1701,4464580493531580956704),(1702,9408961004756541432034),(1703,1711434935858372661),(1704,206716307038309),(1705,12986944728738130567197),(1707,1098981675319574685),(1708,114861087454134192073900092),(1709,940942028424267301469389594677),(1710,4464580493531580858400),(1711,4464580493531580465181),(1712,4464580493531111112726),(1713,572008835897081916),(1714,4685909895567288737821),(1715,3579091739247731245088),(1716,3579091735397427052573),(1717,131404995559591),(1718,1860038328989687830),(1719,111225344855152483302244369),(1720,14093884491596093464641),(1721,824251651279978631),(1722,1540284404713824278),(1723,1540282755446382647),(1724,4464580493531446640672),(1726,29319919527919613383016470),(1727,8560194581487600410695),(1728,3394583748519655612436),(1729,959370086871089300),(1730,73753367372096930460377261),(1731,3468402264857574301716),(1732,28413151353713248545513494),(1733,1153058410181042407),(1734,27649843304),(1735,9003074085041173471396),(1736,1396149423549374502),(1737,1121526065091354820),(1738,16711868584),(1739,9187519006128649724039),(1740,1080995317645303982),(1741,9445818464103182475345),(1742,74357424264358147099312296),(1743,38387896215219308503482400),(1744,1153058410180960485),(1745,1044935730206638215),(1746,15385327710792890228828),(1747,1035925232349929606),(1748,188574767759422),(1749,77380144848956865694474416),(1750,19949194611137382822494212),(1751,13134590746619634556964),(1752,436899197472735254),(1753,69827109437502),(1754,544986138151632964),(1755,633896029395852145253445492884),(1756,3088695),(1757,554009278781251606),(1758,544969643463712790),(1759,1387141674270367764),(1760,15034130528),(1761,66526963736643),(1762,9002898420463094104198),(1763,1441187618577842208),(1764,103670074941846170930438166),(1765,544983389372465174),(1766,106390158035979087915786269),(1767,1535760461839351828),(1768,9445881516150320775343),(1769,1585329197751713809),(1770,29319919527919614859386902),(1771,3579082729299630071830),(1772,3579082729299630284829),(1773,3375225),(1774,9408884439714182586569),(1775,1031427680908943508),(1776,77380661420849022000488670),(1777,9445881521099398504670),(1778,8781695141208057897161),(1780,9445881516150522241214),(1781,1787984030600568836),(1782,761196308023378065),(1783,1121499673456427156),(1784,1153027619291398207),(1785,122608030015634),(1787,1441205211435032624),(1788,4949482416688578056024804088381572),(1789,71637304344289428509073540),(1790,1148524020133838998),(1791,14093884482798926438455),(1792,1720444884228038750),(1793,1044931881915957383),(1794,69827109330999),(1795,1387138925356883988),(1796,572023680713678910),(1797,8449478080004202143892),(1798,544983388030165042),(1799,572023679438299191),(1800,118209647952019),(1801,4464404832802060869649),(1802,2292182188181057955849465059819566),(1803,9003056070092773687460),(1804,11806488200064943972400),(1805,9408852908469007302810),(1806,131957301805245),(1808,77380661380308926490812592),(1809,1062977070777794597),(1810,1441205211435089980),(1811,1107986124788383891),(1813,227057674674241),(1814,1040432131183288470),(1815,117110136520868),(1817,1031423832416878740),(1818,1031424932129833108),(1819,2576128491667288936085707345477676),(1820,1031424932129874068),(1821,75564874335441879278264467),(1822,8523301078498788278405),(1823,8818336396986193051784),(1824,981901280825409620),(1825,1925333),(1826,954849442665644116),(1827,1144046262788145329),(1828,1022438075987951764),(1829,1585320401457225760),(1830,1040435979809603750),(1831,9408911461862038323398),(1832,4685959436814605000736),(1833,1396163716932083750),(1834,1040457421293019305),(1835,4685968444013859799072),(1836,4685968444013859741728),(1837,1711437683563700277),(1838,1878054376632254524),(1839,959366236768223379),(1840,9408961009155393331369),(1841,1711434934784532525),(1842,614085967227608350223437562001),(1843,1878051625705553965),(1844,131957436235919),(1845,13909236889828251287559),(1846,1468229559052197894),(1847,1044935730676441223),(1848,1067469673342738564),(1849,436896998315532310),(1850,1148554810553598177),(1851,4501442454830394376221),(1852,125906229543045),(1853,4464580493531111137302),(1854,9076667379610442653865),(1855,959366238378991749),(1856,1720444884026662999),(1857,1116979029250982008),(1858,30830043577577798159613956),(1859,1396163716932059174),(1860,544983387359035430),(1861,1031430430090764457),(1862,40878466961410820634091620507504132230),(1863,74357498236005667703169159),(1864,8560081978854747472005),(1865,3984933613069609992221),(1866,8486529194685113376822),(1867,1080989268317249641),(1868,210015244525633),(1869,262463237744553761983627837444),(1870,17614096554156082120668583234478915601),(1871,152464114477142015958780054190553332850734),(1872,32154285007306824286073148460228420721737407512608),(1873,1540282755446358023),(1874,74357719601440899416244374),(1875,9076870067985376010409),(1876,792726454156722215),(1877,2150158272886700134584118252052486),(1878,5152328797761643523430703074508974),(1879,69825498456124),(1880,8892402627796626940069),(1881,38387453511377587251372117),(1882,262470492037476332790507159556),(1883,4464580493531580956701),(1884,1044931881915957381),(1885,113945944521174806136946767),(1886,8560329705974398263431),(1887,19949194611138482535448580),(1888,119687567288493311217205314),(1889,5172633493308538258687149508755618),(1890,1585320401457291329),(1891,720662262109503621),(1895,12617996332616565317651),(1897,1071983720276615337),(1898,581890156182126363953343422517),(1899,963883583378350217),(1900,1950106471568433205),(1901,1697904892435685429),(1902,1108003718115508390),(1904,129204898422916),(1905,1925335),(1908,36573843403005762589687837),(1909,262474119257666047147430658054),(1914,4464580491881843695671),(1916,1925240),(1917,1925216),(1919,1441187619047645232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721400,get4 s2721400 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721400 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19444d584e314a9 0x390c4b782490c82 0x20543ff88170faa 0x7c44cb859f0d5e) (w 0x10d477d82b31342 0x9ce3038a8683f7 0x3bec124815914c9 0x249417d803f124a)) (q (w 0x56477d4395807e 0x35e21cdc03f124a 0xf6421a839b09c6 0x7442af838f12ba) (w 0x1524721896f03ee 0x223c1d5880f13aa 0x167c357880d0fd6 0x26840f889971df6))) (q (q (w 0x2140e981ad0566 0x15640fd83d888f7 0xeac0fb81d1071e 0x1abc40687eb111e) (w 0x26840f889970b3e 0x2140e981ad0566 0x2142718c8a810b 0x275451e8e4312de)) (q (w 0x3bec2cf86af101e 0xacc4d081f1132e 0x25741ca88ef08f6 0xbac1cd8a64810b) (w 0xfc4928249010a 0x1b6a01fcef911a2 0x3b8c4bf40858d7e 0x74e17d8eae83a3)))) (q (q (q (w 0x21ca0f8c4d91781 0x13a443941fb82ca 0xe5619886ea8567 0x2bda1cdc9f3126d) (w 0xc7c674447b960e 0xc4c1598bee8ab7 0x19461e889af05d6 0x1b9213ec27d0531)) (q (w 0x33c2286c50d0c1a 0x8bc3b046d7864a 0x1b0426286d8845f 0x1b0c17986da8e07) (w 0x1e3612883588e63 0x1a9468947a985fe 0x93454348219366 0x26360f48752926f))) (q (q (w 0x17ac36c83f70c75 0x20543ff880f13c2 0x26364c681b487ef 0x1d7a4cbc3f7150d) (w 0x32b24f6c32f064a 0x178e2ef85e30d4a 0x308a52ac4571505 0x38ac4064a83863e)) (q (w 0x8b415f4a9b8d62 0x39fc4b74b07857a 0xf444d78c1f1dc2 0xc7c4fb4b23850e) (w 0x2f7e6f2895c9747 0x113429d8161109d 0x2e1a60fcefb086a 0x26bc01f8bff0ca2))))) (q (q (q (q (w 0x35c2328cefb07a2 0x3bec35b880d13fa 0x195a621c3d1135e 0x332c7504c1f983e) (w 0x564567865f1972 0x174c19887c31612 0x1fac40c87871282 0x27f466a88170faa)) (q (w 0xf444d786b7101a 0x26846218efb0a12 0x26cc1438b231c5a 0x91c48545d391a2) (w 0x20344fe89db0ba6 0xf444d789b30d6e 0x19440a68d0e848f 0x5f22e9cefb0a12))) (q (q (w 0x174c4b746518192 0x2344123892500fe 0x1adc40b87d50a5e 0xf444d78efb1366) (w 0x174e32f857e848f 0x307a4a0c60315ee 0xfc2ee85df0b8e 0x2c8e20c8a869613)) (q (w 0x1adc40689fd1d31 0xf444d78efb1366 0x2fbc2718a5e983f 0x3bec01f837505d6) (w 0x14da621c3d1135e 0x310c0a681650566 0x26cc35b88170faa 0x25741e889af1df6)))) (q (q (q (w 0x24944d98efb0a12 0x307c4928ed5183e 0xf444d7824711de 0x2c244ae42479df6) (w 0x1c6c35788170faa 0x208428583d1135e 0x14bc12386e30906 0xace46889251df6)) (q (w 0x178a410c05b1d8d 0xfc41f682b30a52 0x91c77d84830a5e 0xace0318090848f) (w 0x142c07189f31229 0xfc62808a8687db 0x1dec2f1c9db07d9 0x1adc584c819101a))) (q (q (w 0x26bc77d8925183f 0x310e123890b07a2 0x1fc4b780e31cf5 0x14bc4778c4311a2) (w 0x242c1e889af1df6 0x394391496f848e 0x91c60f890a9887 0x322e1e889af1df6)) (q (w 0x76a656c0e319cd 0xfc65681ad06d2 0xa640c488d1101a 0x9ec35a88190e6a) (w 0x26bc4b782471216 0x7ec1ba436987a2 0x2e8c1b482eb060a 0x1dec01f8c8b124a)))))) (q (q (q (q (q (w 0x91c48586b51032 0x7ee1e889af12de 0x15fa123c1b11155 0x7ea1b4c22d0462) (w 0x7460e88efb0a16 0x2fba0fdc0c713ad 0x12ac4bf48ab89c6 0x1f540b0853b0a16)) (q (w 0x10d42268817109e 0x26ac4ae86570d66 0x177c64089a10b42 0x7442cd803f0bba) (w 0x234477d83d1135e 0x1dec1f6897e909f 0x1acc40689db1032 0xf444d7884f1216))) (q (q (w 0x2dc391484f9df6 0x2574255884e92df 0x14bc1e88650909f 0x62453a46519df6) (w 0x14473781e51216 0x26bc01f80a903f6 0x5f40e8859b07a2 0x14bc0b2865111de)) (q (w 0x234477d83d108da 0x26ca0fdc84f124a 0x3204384890b0ee6 0x167c4d589a10caa) (w 0x17742ef8a5b0b46 0x166c1e889af007e 0x24944bf88d103a2 0x142c5a345dd909e)))) (q (q (q (w 0x3bec22b887311de 0x3b8c4bf81fb0bba 0x276c285848883f7 0x7ec06c86b3101a) (w 0x3bec1e889af08ae 0x3ae45ef81ca87a3 0x3b407488d10efe 0x7ec1e8897f01de)) (q (w 0xfc2f081f70bbe 0x257452f81d10b36 0x107c20b863e807f 0x7de01b8ebe83a3) (w 0x30a20fdceeb0915 0x335c23843d18602 0x107452445dd8722 0x2ba228bc517090e))) (q (q (w 0x1b6a2efc4dd0d82 0xb6c14245e18be2 0x1dfe28588c88ca3 0x1f1a427c6c30db5) (w 0x1a944d34873834a 0xa12468c2cf0d52 0xbfc2f042858e4e 0x242e18b8c8691df)) (q (w 0x24960648313190d 0x24924aec2f1109d 0xd1c166492582ca 0x25046208a9e92ff) (w 0x26ae0e285949343 0xd041a2818303f9 0x26be01f82cd059e 0x2a8a4d9c28715a5))))) (q (q (q (q (w 0x1b1c65149d78d2a 0x107436283de94b7 0x2eb252fc6eb0dd2 0x10743b24bad82a6) (w 0x198c5d386e50ca2 0xb5c374465199a6 0xfd452f46c78d8e 0xeb41c24ba7827a)) (q (w 0x200c1cb878f0f16 0x2ae21c2c3fb0daa 0x2f7e01f83471112 0x30a627584dd0f41) (w 0x1d7213ec2f304f9 0x245a620c323065a 0xfec62b4c818976 0x7da645c47308ea))) (q (q (w 0x276c2388487003a 0x2fe4407880d147a 0x7de1c184570d5e 0x205c651c7d51759) (w 0x190265dc1f70d5e 0x7443c783f507fa 0xb2a0e8c515016e 0x1be21fac1850306)) (q (w 0x1e3a66ac6a5068e 0x14641ef4cd7816e 0x206a673c38302ee 0x43c74cf181d6) (w 0x344e2d385628003 0xde264cc0df1931 0x355601f8173172e 0x273a689c54d1a25)))) (q (q (q (w 0xfc0fe49cf807e 0x2c5e01f8b1683fb 0x193241ec03f1079 0xfc5b5464d807e) (w 0x2e6601f8b9896d7 0x1eea586c03f1619 0xfc5d847bb807e 0x2f9601f8be49763)) (q (w 0x2a925f5c03f17d5 0xfc55c4aa5807e 0x312601f8c489573 0x2dd256ac03f15a9) (w 0xfc63e4b75807e 0x2e01f800a98fb 0x2bba5fdc03f17f5 0xfc1334aef807e))) (q (q (w 0x4601f801084cf 0x340200ac03f0029 0xfc06a4d01807e 0x2e5e01f8b9681ab) (w 0x2a2212fc03f04bd 0xfc5f34a89807e 0x2d1601f8b4497cf 0x36da5f1c03f17c5)) (q (w 0xfc5aa4d71807e 0x29c601f8a7096ab 0x3b0a5e8c03f17a1 0xfc5be4d7b807e) (w 0xfe01f8b3696fb 0xaa259bc0e719e1 0x8e43dd4cf18f76 0x1c2c0b98d5506f6))))))) (q (q (q (q (q (q (w 0x37961c1878e9b6f 0x30746ce4de7803a 0x37d614386a5068e 0x387e0b2817310d5) (w 0x2e5c6dbcdb70df5 0x38ae3898bea9c53 0x2072718c4e31805 0x1a544ec4e438016)) (q (w 0xe0c0708ebe9cf7 0x261c4eb89029d33 0x3a86193875e93af 0x32245eccbd90dc1) (w 0x1b463688c9a9d5f 0x35ea184c7210611 0x19bc18b8b99185e 0xa1c06482af0552))) (q (q (w 0x264c481886b0d4a 0x2a1a64dc89d11ce 0x6646784ebf8666 0x3b2630e87ba9d87) (w 0x3b2e3858709131d 0x2cc05683b10e45 0x276c23987a10916 0x203c4068a3d0fc6)) (q (w 0x27847574ecd88ae 0x3b4614b86e09d5f 0x36da755ceab08e5 0x21f44648b970e16) (w 0x2274544898e972f 0x1abc757880e9b6f 0x9ec7354eaf8bce 0x258a76fc1771dab)))) (q (q (q (w 0x28f459c4ee18976 0x1ad40b9880f172e 0xdda59cc4571192 0x273c5b58b979d92) (w 0x9b403385c715ba 0x5cc44e898f12aa 0x3abc7658b390aa2 0x3c3e54b398152)) (q (w 0x38a4764c0130012 0x3b2c59c8db70976 0x273a59cc0a91d5e 0xdec1be8db78622) (w 0x1eec4e783789dc7 0x3b8e771825704c2 0x22ea59ccb391805 0x216c0bb8b551daa))) (q (q (w 0x1f8c2398c5507be 0x22e435a880f147a 0xe0c22b887d1192 0x3b9605a8c3a8fc7) (w 0x3b9e2858abd1c3e 0xdec1be8315139d 0x3b2c4c7826d1ddb 0x3b446444eef913a)) (q (w 0x179c357880f13c2 0x300c05a886b1dde 0x2d44324ed191ce 0x2f44779c8e11de3) (w 0x3b241a4826d0e16 0x1c2c4af826d06f6 0xa5c4704bd19da2 0x203c4f08c890dc2))))) (q (q (q (q (w 0x12ec5e885e70d5e 0x17945ee4bd19da2 0x3b9c5e88c029d93 0x13fc59c87e30a16) (w 0x296428585190a2a 0x1f8e2858a570a16 0x2ce64c38e0b10d5 0x390a5e8c1b70f75)) (q (w 0x273a721c0150022 0x3b461bc837d04c2 0x16f40cb85f70ac9 0x3bde25d88c29dcf) (w 0x228277cc50b1192 0x38ce0c281811c66 0x38a638581731c51 0x11c44f0838f1119))) (q (q (w 0xbac3578ad9101e 0x66c34a8ddf1822 0x38a422b850b130e 0x38a627f80a91c66) (w 0x142c4c784bb12bd 0x3bee05a8e1e9c67 0x1440e54efd957a 0x3c060f281dd17ba)) (q (w 0x16f44e781970bee 0x9b438488e91102 0x3c02781c349068e 0x21b40cb85f70b7a) (w 0x9b43848bb1139e 0x772780c349068e 0x6040c188a10b7a 0xdec78180b51e02)))) (q (q (q (w 0x9b42858efd06fa 0x3be47148e330e12 0x12ec47048a18fc6 0x240a780c8e71c67) (w 0x1c2c18f834713ee 0x1b841758ed106ea 0x11c40e888630492 0x1dec51e89e10ffe)) (q (w 0x1abc40c880f102a 0x145428c80b708ae 0x142c77e8f010706 0x3be43f18e291142) (w 0x227425d87ca83a3 0x7440098009001e 0x17dc2b341d18a16 0x22323f1c5bd032e))) (q (q (w 0x1a546ef8c1105d6 0x142c52c488d8336 0x1bd20e8cc0303a2 0x2e6433e86830c3a) (w 0x1a546ef893f055e 0x2f7c62d48a18336 0x16c0f2493f8d4a 0x142c52b4bdf874a)) (q (w 0x29c41bd41d183a2 0xd045384e29939e 0x3b7a77ec37d06f2 0x330c3af4edf88ae) (w 0x11340494f039962 0x3c1e2ac81909e0b 0x3c0c454822706b5 0x3c2617d86e09e07)))))) (q (q (q (q (q (w 0x22344824f0b91b2 0x3c363318298911b 0x240c787c4bb11f9 0x1d1464c80b89e23) (w 0x26ee1ef83291376 0xb02789c0611089 0x1d0c01c8721064e 0x1e72160c0b91b5a)) (q (w 0xc9c2a985790ec2 0x26464c82830f46 0xc0458e848b0582 0x131c38185df181a) (w 0x3c4404cc5191376 0x23e428581d11962 0x278440c877b0526 0x11c400e880d13b6))) (q (q (w 0x115c357880f147a 0x198c48a42c19806 0x2a444684c794aa 0x11c41c8838f13c2) (w 0x22ea2a9c457147a 0x7441608553098e 0x1abc40788190ef6 0x16b470b42c19806)) (q (w 0x15f42d689068aa7 0x241420d841f0ace 0xa640c4855919ae 0x1b742ef86630cbe) (w 0x236478582fb0bca 0x206439a88f91176 0x11cc40687eb13c2 0x203c51e8471071e)))) (q (q (q (w 0x115c0e882c10d5e 0xa642ac856c8af3 0x9ec78482fb1cce 0x206439a80af1daa) (w 0x28f4238847313c2 0x15e404c8457101e 0x276c40c877b11f2 0x11cc238801d101a)) (q (w 0x27846588457147a 0x2660e886af101e 0x2641fe84c71e15 0x11c44f088190ef6) (w 0xb04357880f147a 0xd6204cc45703a2 0xb0614c856d0402 0x131e17682f70ebd))) (q (q (w 0x64c1f780eb16e9 0x1c8c64d80950332 0x262464883b11d9a 0xf6463e84470886) (w 0x25544c780670b8e 0xe3c65b82b5113a 0x115c143829308e2 0x110e1d5880f147a)) (q (w 0x1f2c00482d117c5 0x219404a81671ae6 0xa1c14980a90172 0x271c6f08958812b) (w 0x1c1c04a81211d9a 0x1d1422184bb12be 0x106c24283df0f42 0x32dc285835509fe))))) (q (q (q (q (w 0x115c77c8471003a 0x3abc357880f147a 0x1a940e88c030152 0x12ec4ac40958132) (w 0x2b4c0d6888f1312 0x25424580d91c5a 0x20343f589db0a16 0x1abc22b8ef9050e)) (q (w 0x2562858a590132 0x11c404a85191bcd 0x115c357880f147a 0x12ec4ab40959806) (w 0xbac4eb82ad0d2a 0x2541c883fd0dc2 0x300c05482b50a16 0x203c51e847113c2))) (q (q (w 0x26414384570d5e 0x3c3436e40958a2a 0x3c2417d85590133 0x16ac46140b99e02) (w 0x142c04a8f0085a3 0x1d443c883968887 0x198c73382990322 0x3c2417d83fd0dba)) (q (w 0x7404a80b90886 0x1cd451e89e108e2 0x1abc6018819101e 0x25628581d108ae) (w 0x2e60c28181055d 0x16520c8c5490abd 0x1c2c6b841d18d0e 0x110e06481310626)))) (q (q (q (w 0x1f1a242c17d1191 0xbfc3af451580ba 0x13ac6348785116a 0x15e635a88190f0e) (w 0x20643bd89150502 0x58c194884b0d6a 0x7ea381c14d1586 0x20344ea89db1b5e)) (q (w 0x6243578033101e 0x28c15485e71036 0x4c41898b391dde 0x15e20fdc86b0192) (w 0x171c0f1457982aa 0x2d4c543474584de 0x1d144c7843f16b6 0x15e442580610982))) (q (q (w 0x2edc48a81ad0502 0x20543bd89e10ffe 0x1ad46dd8819101e 0x1e9c0fd891d0652) (w 0x121461f84eb0eb2 0x11b443580c90e06 0x135435684570906 0x232428c88f9098a)) (q (w 0x254276890301c6 0xbc43c241fb8a16 0x218441c83290af2 0x5340b9816702e2) (w 0x179c2b042f189da 0x1a540cd8552887f 0x13542218c80890b 0x6bc3d48a868887)))))))) (q (q (q (q (q (q (q (w 0x328401c8eeb12be 0x24541408579108a 0x20643c3877b176e 0x110c19486b51b96) (w 0xbc407184c50976 0x135428c84eb1e1e 0x25447c81fb09fe 0xa063858ee283f7)) (q (w 0x25427681fb14f1 0x2cdc62441fb8a16 0xbc644e81930332 0x232417884ed1935) (w 0xad4285809509fe 0x226c48542f183f6 0x2b8c55c8d3e8887 0x22243528287062e))) (q (q (w 0x2ae45cc8a908ac3 0x270c3e54579869a 0xb2c07381b71732 0x1a9414385791382) (w 0x243e547038192 0x12ec6b987030026 0x2b4a381c0c902ce 0x12ec4324745837a)) (q (w 0x2542768ef70e06 0x38a20fdc2f103f6 0xbc6768830d062a 0x142c47347518e16) (w 0x7ec2858f008f23 0x93c1918a8683f7 0xbec45487850496 0x58c56185191096)))) (q (q (q (w 0x3afa3cec939029a 0x27dc54a83390606 0x1abc40c877b1dbe 0x16dc0e847a787be) (w 0x25544c48b69037e 0x38424583ab0762 0x331c04341d18d4a 0x514087806d150e)) (q (w 0x36bc04d818b0276 0x134431878f04fe 0x206c77580190e46 0x41406c80e70916) (w 0x1cf439c89d51ae6 0x2324033893907be 0x1b60758a9c809b 0x136241804d0981))) (q (q (w 0x21e05e80c71035 0x6dc02c83d71d71 0x39c5d884c11036 0x212c1358e6506ea) (w 0x11d40368087009a 0x240c1a381d102ee 0x11b461483df0f4e 0x24e435684570906)) (q (w 0x28f440c873f113a 0x20343f589db101e 0x13ac3ce8eef0d5e 0x21ac46484c503f6) (w 0x146404a84e309da 0x261c6ac898e809b 0x26240338e5518fa 0x122c1d583b112aa))))) (q (q (q (q (w 0x115c237817701c2 0x26e27188c91272 0x1b6c39185590001 0xa84331827f003e) (w 0x240c04d84750536 0x115c61483df0f4e 0xbec49c84eb098a 0x275451e88190e6a)) (q (w 0x20344ed880f13c2 0x138c026891d0d5e 0x7f2000c1fb012a 0x2026c25b04ca) (w 0xfd43a840018a32 0x23da04dc3470d4a 0x221445d885f0ea2 0x216c5aa88bc821f))) (q (q (w 0x2b0c087413b90fa 0x2182087c52f10be 0x32020a2c17302ce 0x514087813b0136) (w 0xc741308b5683a3 0xd1c77e8cd506f6 0x74442c88610e16 0x4ec27f81fb0526)) (q (w 0x7460008145021e 0x339445a8e9d1151 0x146418ec4eb05f6 0x5340b381711072) (w 0x20643c38383098a 0x3c3c00047398d6a 0xc760aa831c8e7b 0x25646ad8e5512ad)))) (q (q (q (w 0x32841d583b112be 0x12ec07088450916 0x275422b846f19ce 0x276c2758ef713c2) (w 0x146418e880f101a 0xe0c35a88190f0e 0xc7627f84d5098a 0x7c36d85590f1d)) (q (w 0x11d414d82a10cc6 0x13ac17d8519063a 0x1cd41c184c508ae 0x203c4f08a3d1032) (w 0x40e887390d6a 0x13b439e809503f6 0x14643d34001812a 0x13ac15a88f9098a))) (q (q (w 0x60fd8001012a 0x74634a819b16f1 0xaa45048193135d 0x2542718a5883f7) (w 0x36451140018002 0x138c65d8e30812b 0x205c3ea8ec4863b 0x36462645198d6e)) (q (w 0x22e445d88bd17f2 0xf428a84c08e73 0x2a442d8165020a 0xa3c51e84731676) (w 0xd1c4bf880f0592 0x22ec45e86b50d4a 0x1ab422b848308da 0x5340be45158a5e)))))) (q (q (q (q (q (w 0x2a43ea85370e7b 0x11b43578c03102e 0x1cfe29786ad0906 0x145201fcab9007d) (w 0x138c5fc80d90e7e 0x14560008ef5063a 0x1cfe5fc80d90e7d 0x21023a8c5791381)) (q (w 0x146428a479d887a 0x5845af45158002 0x23640b982808a33 0x1e9e481888511ee) (w 0x313448e8c4d1901 0x1ce43d38bf901b2 0x216606c8bf88f53 0xd1c1bd8261007e))) (q (q (w 0x236c44088e70e16 0x1ea439c87a7157a 0x1ce600085151dea 0x22123a8c6a50ea1) (w 0x1e9e0c2818315a6 0x3c0a3b3c6c10ecd 0xe0c059872702a2 0x115c2398301012e)) (q (w 0x1e1c40789e1147a 0x11cc0fb86af1032 0x121c01b880f147a 0x115c357880d13b6) (w 0x1d4448141f797f2 0x227443580c91aee 0x1c0c43247519192 0x110a381c4bb11fa)))) (q (q (q (w 0x216c62480c902ce 0x110e38187a71176 0x110a381c2870e89 0x38c27684d501b2) (w 0x20344ed80d90ea2 0x7dc2768bf90d5e 0x38c48141f79e02 0x112c2e3865a8887)) (q (w 0x14540fb87388ea3 0x21c0be41f78002 0x3b9439cce1f10d6 0x120c236834700da) (w 0x2164464891d0d5a 0x200c2aa83848f53 0x121c00f86d509ba 0x29ec14d847308ea))) (q (q (w 0x2fe43d48442870b 0x53462087848887 0x25c05b817d0e46 0x364356846d0152) (w 0x1564645455585f6 0x198c13f801f0db6 0x115c14d82a108ea 0xfc0ff855484ff)) (q (w 0x36444e89391206 0x120c17d827f01c6 0x206439a88c91272 0x1ad440789e1147a) (w 0x20344ed8487006e 0x110c5fc84570d6a 0x110e28a81f70002 0x155617b818b0531))))) (q (q (q (q (w 0x12ec432809b122d 0x2d40a2810f0276 0x477a844303ee 0x1b561478e2c8137) (w 0x1c2c1a3826106f5 0x21643d3803f14ae 0x30ec0a2810f0276 0x26c22185150002)) (q (w 0x28f44ed8384821f 0x2064407880d0e6a 0x115c087827b0d6a 0x26c1c181f70002) (w 0xd6c1278c408137 0x20e2087c1551152 0x211209dc16702e2 0x3bdc09d84bb1bda))) (q (q (w 0x1c8c05480d9021e 0xbec13f80af016e 0x1e1c1c184570ede 0x278451e88190e6a) (w 0x121c01b86b5101e 0x1ad45fc880d13b6 0x115c0fb84430136 0xd040fe409b8002)) (q (w 0x4ee271873e821f 0x26c46b80011326 0x51607189108003 0x604d8ee10001) (w 0x299a04dc2871c59 0x24ca0b8c327049a 0x16dc0fbce2d0d0e 0x9ec17d829a849f)))) (q (q (q (w 0xc76284831c84ff 0xc7618e84bb1191 0x21c2c22d0369 0xc7446144438a36) (w 0x16dc499431d8002 0x15dc3cf45159026 0x213c16d86d11006 0x1afc4fe86e50d8e)) (q (w 0x200c2bb8eea85b7 0xdc06e86510da3 0x27f4372841d06fe 0x194622b89db090e) (w 0x107432882b70da1 0x121c372837f006e 0x28f44ed89fd08ea 0x203c40684eb09ba))) (q (q (w 0x2ffc3578c0317f2 0xade00084570d7e 0x792275c04d03c5 0x66c74585c314e2) (w 0x36450489c08ca3 0x302c18f8f1105d6 0x387c5ff8bf5054a 0xd1408746d18276)) (q (w 0xade05482b6821f 0x110c18e80010da2 0xaa40ea83748da3 0xc4c5fa8a788dcb) (w 0x36408286e505d6 0x45ff8bf9063e 0xc7422186d10276 0x6e402881da8da3))))))) (q (q (q (q (q (q (w 0x110c15b86d08dcb 0x1cfe272873e8da3 0x1b44640813b1239 0x217209dc443063a) (w 0x236c55e81650e7e 0x11b442c817c8da3 0x1b4471986ad0906 0xadc09d831d0886)) (q (w 0x1aa4618413b8886 0x454d813a856f 0xe3428a87ca8277 0x14565cc82b0863b) (w 0x1772368c05b0f95 0x17764ea8a3d0a92 0x1aa472a8bdb1d4d 0xf4c14684ea8e7f))) (q (q (w 0x171c0df824f1c5a 0x82c00f8f0689d7 0xa8617d86db0542 0x30a2305c60b0c79) (w 0x11c405780b70e46 0x44c053447588ea 0x12ec3e58865017a 0x1ce40c181fd0cf6)) (q (w 0x1b41648ab7059a 0x9e400c8a571e22 0x7fc06e87a30e52 0xed4150875f0aee) (w 0xf7c3a7878905b6 0x137461484e30eca 0x1ab4241846d08de 0x29544f080d9063e)))) (q (q (q (w 0x11d41188c550d7e 0xdc4fe8a49083a 0xe0c51e89db090e 0x2dc74d42a188ae) (w 0x11cc73186c7015e 0xdc11882a117de 0x276c4fe84871492 0x203439a8a3d13c2)) (q (w 0xe0c5fc8819101e 0x115c35f8bff0d5e 0xa86221813b0002 0xb6e0c28e2d1149) (w 0x93a0fbc5b303ed 0xa8477b424f9566 0x11d427188c888eb 0x5dc5d345778542))) (q (q (w 0x11c423985370a66 0x423a88c90aee 0x203c51e88bf0276 0xdc40b87d513fa) (w 0x1ad440689db090e 0x110c1508bf908ae 0x20643bd894e8543 0xa8409d80010d6a)) (q (w 0x138c25d898a8003 0x256c4f085d50db2 0x4357880f0bb6 0x2f9412b8bb08003) (w 0xa860b2813b9dfa 0x22ca221c2871279 0x11d60c08881163e 0x15de2da8c1b0b29))))) (q (q (q (q (w 0xba239ccbdb0b21 0x64c4a681fd0146 0x2a8c15489c30cde 0xb2c0db81bd1732) (w 0x26e435285791382 0xd344b1474f850e 0x12e45cc81b70596 0x1d3c34f8691055a)) (q (w 0x16523b7c001050e 0x12e4470479f97aa 0x4427c8f30f53 0x11d43b7884e90b3) (w 0x2ef44c9476f8002 0x2e640db82cb069a 0x1d3c34f8691055a 0xfac314484f850e))) (q (q (w 0x221634586ff08d6 0x152e2b3854b0061 0x1e423e9c7d30c7d 0x11d4241876f109e) (w 0x84455c476f8002 0x213e35282cb03b6 0x1f7a446c001142d 0x153c73a868b014a)) (q (w 0x314c0df81cf05c6 0x2004221831b18ca 0x2e84156869f1c72 0x2c7c0cc82870d22) (w 0x73e1aa80a9111a 0x30da44dc50b1321 0x229605482b515ae 0x6fc2a78ba91109)))) (q (q (q (w 0x35ec2218701185e 0x271c6248ab917c6 0x2c7c5d08199114a 0x73c44d869f0d22) (w 0x120c23682871c72 0x13fc1aa80a90002 0x221442c8790910b 0x2a423a851b0ede)) (q (w 0x6444d2476f8002 0x26c1c9801b13aa 0x1f0c06c8e991062 0x38e44cd8457160a) (w 0x405486bf0242 0x1f0e06c8b048323 0x27f4394833114bd 0x1f3452380370bba))) (q (q (w 0x37342728c4f0f9e 0x22340be8991029a 0x2b43e1809b134a 0x266c0c888770166) (w 0x115c241846d1296 0x2a471c876f0002 0x177622b8b048323 0x1b8c3488c3701b2)) (q (w 0x64405483550d3e 0x216625f88e08323 0x646000819114e5 0x30c4165834d15ad) (w 0xab40cc8b99036e 0x1d3c34f8691163e 0x221614382b50002 0x312244dc52f1435)))))) (q (q (q (q (q (w 0x26f41ef48a991f6 0x3a8c63e8729134a 0x1b742f386c1136a 0x27844a583010dc2) (w 0x14dc3e689db0f9e 0xe444b0806702be 0x14dc3e78a3d08e2 0x2cc05684e502be)) (q (w 0x26e44cd88771322 0x22d60548e3908ae 0x153c34580a50715 0x314c16581bf0717) (w 0x22944e38c491572 0x1a4458f8ba10332 0x22140e788b50d3e 0x2a400082871c72))) (q (q (w 0x56462741cf86aa 0x22960008a72910b 0x11d43b78191039e 0x26ba0c8c0010152) (w 0x28244e1819311f6 0x73e14383130552 0x33c23b7c0d91ba9 0xa1c4d78c310326)) (q (w 0x5346918a08916b 0x26443b7817d116a 0x73c43b84ed142e 0x120c23689290d7e) (w 0x1dbe28d80a908ae 0xc7c59988350dd1 0x1afc06c82cb1392 0xc4c5cc8c37036e)))) (q (q (q (w 0x22d614382ad0dc6 0xa1c5d089af186d 0x21845e882ca9217 0x1b744e284ed063e) (w 0x20d417582870d7e 0x27243de8b3313c2 0xab445a890b01b2 0x146c3b7869f0d22)) (q (w 0x1b8c0548475050e 0xc2610683088edf 0x1dbc539493d8462 0x23ec0db8ec28edf) (w 0x26e44948c4d17fa 0x24aa4a7c2870152 0x158609083130ac2 0x26ee495888b1891))) (q (q (w 0x26ec4ebce7d0f75 0x2c7c1568ba10332 0xa1c4a7869f0d22 0x6443b78a730152) (w 0x64600080a908ea 0x138c0a683310ea9 0x1f0c446899102fa 0x422b848308da)) (q (w 0x21da3aac0c90322 0x2ed23b7c0011402 0x1dba3e1c6bf0602 0x3243a747558eaa) (w 0x1d3e00087551166 0x30cc3b7c4ff1889 0x1ebc4d287eb1446 0x2c840d681bf058e))))) (q (q (q (q (w 0x16c0cc884f09da 0xa1c22b80d911f6 0x253e35280011166 0x8ac20083ad0219) (w 0x4a461985810dc2 0x1fac414835d024e 0x1ebc55d87870e92 0x15242768b210f72)) (q (w 0x7fc4d281ad063e 0xfc04d8ad3152e 0xa1c22b82eb129e 0x266c0a888b31296) (w 0x22a2086c0011c72 0x49e45981930332 0xd544e3810d0551 0x436000812710ee))) (q (q (w 0x2fc47d87451299 0xa1c000810d019a 0x43aa89b90e9e 0x2c143ef410d8322) (w 0x36407380eb069a 0x6640db8c310596 0x355c23a8b1f1732 0x1a4434f82870192)) (q (w 0x49e086800108ae 0x1a4414383551001 0xe2a200c10d024e 0xe2e0db81bf14da) (w 0x6642008c530596 0xa1c71c8b1f055a 0x100608686910d3e 0x3343a2c7c3002d)))) (q (q (q (w 0x100404e845701d6 0xfd2200c1270322 0x10040f981f906a2 0x1b8c086869f06aa) (w 0x33405f874483e7 0xb3c0de890b08ae 0xa1c0c886e303e6 0x49c08686910d3e)) (q (w 0x1a7c348844283e7 0xab471c869f0716 0x2c7c0cc82870d22 0x78c2e4896283f3) (w 0xec16e8ab9154a 0x2e840fc8c53037a 0x423a8b1f055a 0x1f2a0fcc691050e))) (q (q (w 0x2740668351897e 0x49c0f9835503f2 0x25621c5c0eb021a 0x1af467144018b92) (w 0x1a2c1148d810f5e 0x204c2768b210ad6 0xfbc1f183e9070e 0x115c63c8017071a)) (q (w 0x33416781bd0306 0xb740fe821d017e 0x200404d82eb054e 0x1a7c61882cf0306) (w 0xa1c1aa869118ca 0x7f462887de8887 0x7440c9854f007e 0x2004221884318c6))))))))) (q (q (q (q (q (q (q (q (w 0x30c41678183037a 0x7cc1c5809b18ca 0x43434f8691024e 0x436143819106aa) (w 0xa1c3368a830595 0x36bc19f85e8824f 0x39344d28a9f1282 0xaac0c48193021e)) (q (w 0x258457289b5024e 0x27543f8883514b6 0x27243de87c11666 0xec5fe89b90a36) (w 0x30c4a68033037a 0xa1c15a80d9039e 0x7444cd89c31166 0x7ea093c0010626))) (q (q (w 0x64c08741cf850e 0x6f416782c90c9e 0x49c0e780c3129a 0x22cc49483131386) (w 0x22d2093c2870002 0x11d415685610a36 0x7ce348869f050e 0x7ee28d8da91391)) (q (w 0x409380c903e5 0x2ff44dc4127821a 0x1eec36e81b70d7e 0x7ce459828705d6) (w 0x253417480a3039d 0xb2c0db81bd03fa 0x19bc0c98199021e 0x7cc55182a91412)))) (q (q (q (w 0x13b45908abb1052 0x25320e7c8b3050e 0x73c04e80eb019a 0x115c000892910ee) (w 0x1eec0878ab683e7 0x27f4611438b8622 0x2704590831f0f5e 0x31344dc84570cda)) (q (w 0xba404f894c8887 0x2adc16481fd037a 0x64c4d7810f0cee 0xe2c221802b16f2) (w 0x24a443b81cf03e6 0xa1c00084571166 0x247425c89168057 0x7e428d8a2309ca))) (q (q (w 0xac679886101b2 0x1eec0878d3e813f 0x1a7c1438def1742 0xa1c4eb41cf8d22) (w 0x7cc421835083e7 0x27c0e7809d01d6 0x2e204fc02b0d3e 0xac348809f01f2)) (q (w 0x73e512802a813f 0x7cc4d7819318c5 0x27c1678183039e 0x434093802b0d3e) (w 0x78a015c191050e 0x994275809f9dae 0x90c5ed842b03fa 0xb242da89eb1266))))) (q (q (q (q (w 0x1a7c167828d0d0e 0xae01588a4821b 0x49e1bb8b7f0ca9 0x16420c8c5b5167d) (w 0x1dcc48741cf8c32 0xe2e015800103f3 0x2212221c0e31ae9 0x39cc4c844eb8a16)) (q (w 0x1ef22b0c0d90002 0x27240c489b50efa 0x59428582a91512 0x158449483130192) (w 0x44c888b301b2 0x17a607184ea8ac3 0x288c62780a90e79 0x158407186198a16))) (q (q (w 0x11b4446899109c6 0xac241890f08ae 0xe2e000838b1372 0x1bea2b0c0011435) (w 0x193e384826d172e 0x13b44468dd91321 0x243c22b838b10ee 0x27221c5c02b0002)) (q (w 0x26e233bc5091b92 0x38c739473d8ee6 0xac48785610e8b 0xa0439e474f8002) (w 0x382a39ec8b302e6 0x375c43b47558192 0x1cf44c884e30eaa 0x266c015890f08ae)))) (q (q (q (w 0x43a789290716 0x4015890f01c6 0x1cf60b483748717 0x2f3a3a7c4bd0715) (w 0xac47e4755972a 0x35323e1c7730f83 0x13aa3f8c5b50c46 0x11cc2ae801b163a)) (q (w 0x15244128a4b0fca 0x138c5b789590dc2 0x255448b8e610fe2 0xc4c5cc867d12c6) (w 0xaa460882af05d6 0x154401588f908ae 0x1a4406480b90242 0x2c746ba48438716))) (q (q (w 0x292c442c4710726 0x115c5e78b8f104a 0x1df43de84e30242 0x2aec4428472911b) (w 0x223432f855d0fd2 0x257c5b7877d0f7a 0x255434d8e6109c6 0x1f0c421818912c6)) (q (w 0xac47c84570242 0x1d3c2a8838b0d22 0x3c4c0f247c38f82 0x7f45058211087a) (w 0x16d415187f10c02 0x207c401854912b2 0x1ca2421c2eb0dc2 0x1ca64de83df048e)))))) (q (q (q (q (q (w 0x18f40ff8437126d 0x18040fe89170c76 0x16d415187f1110e 0x1b04361872912b2) (w 0x2cc05683911086 0x292c3ff8b2108e2 0x209441389db0fd6 0x9e414486e1103e)) (q (w 0xaa460882af05d6 0x257c27284570172 0x1a4434d8e6116de 0x3fc77148438aa2) (w 0x1b8462f89170e0a 0x1f2c55d800f1052 0x2a405f80cd1642 0x9341f8488590ca))) (q (q (w 0xb54688843704a2 0x7f448b8a0b0c7a 0xa8c3f888870c02 0xe444ac85470b6a) (w 0x1f942388daf0aba 0x115c5e788251496 0x1df43fe87cf09ca 0x25642da888685ab)) (q (w 0xe4462f8729122e 0x11c437080b3015a 0x1f9c55d88271642 0x197c360855d0fd2) (w 0x1df43de87ed05aa 0x2e442181890326 0x13944af8b6f110a 0x21944aa869b1cc2)))) (q (q (q (w 0x115c3e1877312c6 0xe2c348802b11f2 0xb563e0874f0aa2 0x138c1c785e50ef1) (w 0xbac48185690aca 0x66c6ef84bd1822 0x1a4422b89050b82 0x10242fe43f18192)) (q (w 0x13aa31ec5690aca 0xc5c31e474f81b2 0x66c6ef85931822 0x1dcc4ab89630b82) (w 0x1a4401580c907e2 0x17f218bc2d50716 0x102435d831b0e1e 0x159433e8289043a))) (q (q (w 0x377c60882af0ad2 0x255c0cd85c10d22 0x3274201808a87e3 0x9dc2f28567074a) (w 0x10c17582110dc2 0x784607838d0372 0x40407f864d03ca 0x1a6c2c988870d76)) (q (w 0x170406680bf0d22 0x11cc55d882912c6 0x255c3b9895509c6 0x11b41f880a9097a) (w 0xb5418b88fd08ae 0x255a015c02b0716 0xae16a802b0336 0x9de0648b990551))))) (q (q (q (q (w 0xae1c584bf0055 0x115c16ac4e51bb1 0xe2e3b988fc862f 0x22ba1f8ccb50c15) (w 0xb4738460b8072 0xabc31ec5690aca 0x7f2326c6790cfa 0x64c0fe47798446)) (q (w 0x1f0615682a90512 0x1fac39447c39732 0x6bc2bf47e993b6 0x17ac70a46078c0e) (w 0x15dc00281aa8ffb 0x19b40f081e3041e 0x2abc23848438ce2 0x22364a481e2910b))) (q (q (w 0x221455d865f15f5 0x2292454c5e708e2 0x20a436c402b8056 0x11c44428abb0cbe) (w 0xd7a442c5ef0722 0xe9458648a5849a 0x4ee0b6813a916b 0x5b62fa83990acd)) (q (w 0x18f249bc4ff1bc5 0x39824a0cddf181e 0x18745b549498d36 0x73a4a7cbb1062a) (w 0x27a4ddc1fd16fa 0xa344f5842b009a 0x27e0df8e2d03ee 0x14b24ebc4bf12c5)))) (q (q (q (w 0x6fc0864a018c02 0x295e31083c49497 0x158252cc1bf0aed 0x19e42b44a5f8a5e) (w 0x15647844a6d8cda 0x2a9c4f08e5d0532 0x29ce13d84e305f6 0x29e627184570e9d)) (q (w 0x3412541c50b1d89 0x1bbc3458eb108d2 0x253414782cd0dda 0x39bc0f2854f032a) (w 0x258403385c718fa 0x22cc352803f04ca 0x11060b084408ddb 0x5dc29b85330f5a))) (q (q (w 0x1ca412389bd0a02 0x91e05b80af08ae 0x272415f841b0c15 0x14ca20dc4570916) (w 0x182e7608b4b1cda 0x3940bb87230f36 0x2bc05b82470836 0x1dd43de87cf0fda)) (q (w 0x243c13d8a730e4a 0x266c4428a790dda 0xa4c22b846d0d32 0x18bc17d87171296) (w 0xac27183550e36 0x1bb60008a5f1322 0x65c0f2806712c1 0x4459803f04ca))))))) (q (q (q (q (q (q (w 0x17a448747298b7a 0x1bb453c87290f5b 0x1c6c4c8871709c6 0x297c1aa800108ae) (w 0x10062da84008ddb 0x275a38bc27b0835 0xac2b08a9183a6 0x1bbc4f54a9b8dda)) (q (w 0x2a760df8e2d0592 0x29aa54fc4bf12bd 0x20a43ea8aaf8a16 0xac54f85e71e12) (w 0x2ace2b084e30e02 0x2acc55ec4bf12ad 0x1f3c4f08f089567 0x39cc0718aaf1692))) (q (q (w 0x2a6a561c4e30056 0x30ca54dc6ed1566 0x2f541c44ab39662 0x2b5e2da8a9c95a7) (w 0xe1c204805b161d 0x1a1c14785690aca 0x740884ae39b46 0x28f472e835d08e6)) (q (w 0x1b0436187870e96 0x1f643e780dd01c2 0x3b142758d69169e 0xb3418f850b02b2) (w 0xfc0ff819715c6 0x12fc4b185930f4e 0xbec34685c108ae 0x29e41c184e30d3e)))) (q (q (q (w 0xad40e986ed1536 0x2552088c02b0ac2 0x1bb452f87d9897e 0x2b8e11981ca9537) (w 0x23f257dc1d31221 0x115c2f48b05897e 0x1bb40888a9b09c6 0x1bb61758b868223)) (q (w 0x20d454dc6dd138a 0x5343de8b3313c2 0x1c5462789c904da 0x115c37186bf0a12) (w 0x2c3e27189290a5e 0x214c4b0826b00b1 0x21dc0a68157086a 0x142c6eb8c4f144e))) (q (q (w 0x364271845711f6 0x18045054b318002 0x16dc4e98e4f086a 0x151c2a483ab134a) (w 0x207c4ed88030916 0x106a245c5e7179e 0x20ac40f877b13b6 0x106a2a3c0af04f6)) (q (w 0xa5c3be87750f7a 0x9ec27185470dc2 0x15722a3c0af0bce 0x207c3f086e1052e) (w 0x179c05785470fd2 0x151e22b84e3110a 0x15740c58b07150d 0x1ed428389dd0fce))))) (q (q (q (q (w 0x151c2398a231726 0x122c32f86c10d86 0x179c4548885071e 0x9ec271894b08ae) (w 0x122e00089610056 0x130c1ec842d1181 0xe3c3c785c300e6 0x244238899b0126)) (q (w 0x214c51e848b04d6 0x10ec21b87bd016e 0x21dc0a68157086a 0x313c51389c91446) (w 0x2584033850b1bb2 0x26d4271894b08ae 0x26e43848b31121e 0x44449480d9161e))) (q (q (w 0x1ce000802b0ac2 0x115c241846d0c31 0x1cc2b084e30a5e 0x27f44148a9a8917) (w 0x2a423987af1576 0x115c241846d02fa 0x35a443b44c38d7e 0x9b4261814d02ca)) (q (w 0x14bc4dc87150a12 0xa3c4a644c389c6 0x25fc03681651042 0x243c43b86a5068e) (w 0x130c28580e3168e 0x158401584570916 0x1cc00081111252 0x4460888a2500e7)))) (q (q (q (w 0x2a7a245c26b193d 0x16c24544c38e1e 0x12fc43287cb108a 0x1b62245c0eb01ce) (w 0x151e35f8e810c62 0x53421a843d0915 0x288c6278a27016a 0x115c24180d9177a)) (q (w 0x12fc789448b89c6 0x53421e8619820a 0x288c6278a270152 0x138c22b850b0f1f) (w 0x28ac30488ae8f6b 0x55c0708b511cb2 0x115c25f8619105e 0x2192304c6bf09c6))) (q (q (w 0x258a30cc165097e 0x2dc30c84bf0c12 0x1c1405480af016a 0x18c45c746198e1e) (w 0x138c22b86bf1d02 0x1f3c29989d70fc3 0x11cc3d78a3d13fa 0x1c1401584570c32)) (q (w 0x158427180730222 0x130c24587b50a16 0x1cc08887050056 0x26da245c5610706) (w 0x258a261c90d0ee6 0x12fc4f088350a8e 0x272451387bd1666 0x151e06c84e30a16)))))) (q (q (q (q (q (w 0x1c14387848b0986 0x18662b080730222 0x1e3e27184570f1d 0x27f43e787e10a65) (w 0x115c23987af147a 0x59454947b589c6 0x2bc05a80b70c12 0x18263c787b50152)) (q (w 0xac285878f028a 0x1cc088870f0e0a 0x122c26186190ac2 0x1cc088870f0e0a) (w 0x14243da40738706 0x5166f58c408223 0x37fa245c1d31371 0x341230ccb4113fe))) (q (q (w 0x253432e828f15fa 0x79473781950432 0x31f413286990a9e 0x11b4352803f0e52) (w 0x171c03380011166 0x1c8c3ca860a8e53 0x91c38b80e50006 0x1dd43de87cf0fda)) (q (w 0x2bc22b8a73110a 0xbec2718725016e 0x115c39487ac8007 0x138c01580730526) (w 0x91e53c800112c2 0x17ac2f38793072d 0x11cc78480b702ee 0x38451e89e11cba)))) (q (q (q (w 0x142c76284eb0f9e 0x1c5e27182fb08ae 0x15842458247136a 0xac00089291296) (w 0xa861508876848f 0x122e0fc88b30b16 0x21dc01f80b50129 0x224c1bb8165042a)) (q (w 0x25613688b3068e 0x21dc16181651be1 0x288c3e280b50ef6 0x243c13d80e31392) (w 0x122c4dc850b012a 0x7940d68a1b09c6 0x258403385c715ca 0x14ca04ac00104da))) (q (q (w 0x26e2394c473147e 0x2d1c150448b8916 0xa8645984570a16 0x2445d8824106f5) (w 0x5344298ed104d6 0x313c43b8435087a 0x142c0718dd9144e 0x138c24582a1121e)) (q (w 0x26d44b080671436 0x1cc0158457012a 0x25612380011166 0x1b6429986011b35) (w 0x91e35f85091d02 0x2962150c4470cb9 0x12e447e448b8d3e 0x17043468cc88f1f))))) (q (q (q (q (w 0x39c07587ca8f5b 0x122c60488428f6b 0x644338869f037e 0x2aba3f0c7ad0b6a) (w 0x1fa672e87e78f9e 0xeb43608a3d1d55 0x3845238b4f0f9e 0x142c0ac84eb155e)) (q (w 0x115c24187e112b2 0x138c17d83830526 0x286c2718885097e 0x254015800108ae) (w 0x2543d68abd00e6 0x1f8604a8a2500e6 0x23f4001862f1585 0x154447c802b12aa))) (q (q (w 0x2d82001c095097e 0x241434d87ed8b82 0x1f6427185e915f6 0xac04a807308ae) (w 0xe3f08a5f0006 0xe0018a250129 0x27223f0cbb11da1 0x3ec449482181b2)) (q (w 0x2ec41be484392fe 0x5943f0488582ca 0x22a62718eb28fc3 0x2cec399c3050e65) (w 0x22443f048af89c6 0x1fc45b788af10ca 0x1804454896310ae 0x25640c886710546)))) (q (q (q (w 0x10042a88457097e 0x5940f68b448803 0x162c300886516d6 0x258a0f6c5511152) (w 0x332433a81ed1086 0x171413684bf0d3e 0x1f34418824683db 0x1afc40187a3103e)) (q (w 0x5944a7837c848f 0x38c51180b510ca 0x9ec12389630a16 0x171413681ed11fa) (w 0x1524271855108ae 0x7b625f88910802 0x258a123c6031151 0x21940b2824705e2))) (q (q (w 0x7b44af8b6f115e 0x154422b84bf1122 0x6dc6cc41ed8802 0x19bc5fe8cd5175e) (w 0x7b42b042478cea 0x25400180730056 0x6040c181dc83db 0x15de34e85768803)) (q (w 0x6fc49983d303c5 0x19d45b4824687a7 0x1eb455e42479992 0x1f8425f838a8fc3) (w 0x2af42c989d68fc3 0x7b404a80730fc2 0x1b8c2a386088fc3 0x2af43d684c30a12)))))))) (q (q (q (q (q (q (w 0xc039802b0dc6 0x1f841c181ed012a 0x1a6c4eb40038ac2 0x2af42e0868d0d76) (w 0x7b404a80730006 0x1ce3c789028007 0x3ad204ac16505e1 0x3a6a0f6c3b1075a)) (q (w 0xeac50042f18362 0x1cfc12182c88987 0x39ba2a3c1bf1da6 0x27aa036c06d06d6) (w 0x1586726828d0b06 0x35ba2c1c0e3121d 0xc84750460984a6 0x1f862858d868f1f))) (q (q (w 0x10f412987d30a31 0x1fc605a88788fa7 0x27f424480d91341 0x230a401c9db0fd6) (w 0x2741674843897e 0xb2c5b38d9c9153 0x253e02e8ec6915f 0x15a24bfc06715b9)) (q (w 0x39324d0c39d034a 0x29c40f149d3851a 0x168c4c34a01958a 0x19c5624a27931e) (w 0x188c2c84a2b9122 0xe740ce8552947f 0x29665f889c88aa7 0x297e2418bbd1aed)))) (q (q (q (w 0x2df45004a7397e2 0x28ac43e4a7980ce 0x2a6e11c883a9527 0x1f2a39cc7390b29) (w 0x2af600a800b0022 0x2b0e4cc85a11329 0x28fa4a0c19b1281 0x28fe35081fd16fa)) (q (w 0x3a92562c19715b5 0x45c2694adb8d52 0xeda269c6730cde 0x169c6c743b78c2e) (w 0x131e12684c695f7 0x3912139c60504e5 0xa1c73f4afd8196 0x2c3e3538cda960f))) (q (q (w 0x5b2598c2871cf1 0x1a544d0416d8b76 0x2cde3548cf89343 0x36b21dbc5b1076d) (w 0xdfc62b4b398706 0x2d4e3528d7a9693 0x1f0a449c7091125 0x1c1412347c38172)) (q (w 0x29e62db8a78848f 0x36023e0cd150f81 0xe047754b5589da 0x2d9e3858d5496bf) (w 0xf4a326c66d0c99 0x17543fe43d38b6e 0x7b61c081ec8ffb 0x9ca1c0c6951281))))) (q (q (q (q (w 0x16cc04f42738bae 0x106e501841a813f 0x3aba4a0c305178d 0x166c0014a038b46) (w 0x2dfe1248ea896d3 0x15342d486211a99 0x2e3e05a885e970f 0x2e4e128824d0ec1)) (q (w 0xe925cacbf11aed 0x2eda1e5c3cb0806 0x1a1c1664b97835a 0x2d3451f4ba78cf2) (w 0x167c4d34ba9809a 0x167c4754baf933a 0x29a44c448e991d2 0x31fc562803e94d3))) (q (q (w 0x2ed62b88486958b 0x21b2584cb090d65 0x167c4ac4bc78b3e 0x2b0a5f8c95717c7) (w 0x168c43a4ac398ee 0xa3451f4bf590da 0x6fc55c8e4d0d0e 0x300e13d8e0c97f3)) (q (w 0x23aa39fc2430e7d 0x257a605c8f10b42 0x16844ac4c0d80ce 0x60c1674c1b92be) (w 0x131c1af4c29830a 0x804320435f86b6 0xb6c086420b8416 0x4360df856f15ae)))) (q (q (q (w 0x16d424580471265 0x3ae410c81aa85b7 0x8d40fe448b83ba 0x6fc3548e8c846b) (w 0xe341c48932898f 0x1cfe39f8ed28c83 0xbbe17782fd0ebd 0x144c22e86c50991)) (q (w 0x132620183a685fb 0xc7c2cc86871c99 0x29344e883ab0c02 0x276c4fe8489091a) (w 0x42c24345138d52 0x42e37589d10c02 0x39415f80390919 0x4400a83868dd7))) (q (q (w 0xfce1d1839f07e6 0x33224e8c0470591 0x52086c5b5021a 0xf942944115822a) (w 0x1174244452987c2 0x1c743a180ba88bb 0x117c76740bb8706 0x1b5607386d48e87)) (q (w 0x293606080cf1035 0x18424a2cb351289 0x43c41e46118ec2 0xa76058829c966b) (w 0x2b92619c3391319 0x38c5f94c3b80ce 0x178e4ee85e297e7 0x1be261fc51f1bc5)))))) (q (q (q (q (q (w 0x9bc0f1489f913e 0x27c41cd8ae09883 0x2aba1cdc33d01c6 0x2ca24f8c5e30f9a) (w 0x2abe1bb8537063e 0x21e2570c7430175 0x19844014b2982a6 0x344240480395ee)) (q (w 0xd6c128878e8903 0xeb4506478f86c2 0x334c4d84c458c0a 0x122401b8b5e98a3) (w 0x136c29b4b5f890e 0xc9c45244db8a02 0xbbe3b2878f05de 0x1d5a3c7c0df1885))) (q (q (w 0x27f440147578f2e 0x170c57f47979b1a 0x24842cf891e9007 0x21bc2d08874914b) (w 0x28041a089d295ff 0x249c2d1891e93a7 0xe6e28d839a9887 0x315e0df86a918d5)) (q (w 0x20e205dc0970175 0xa620b0c15f02c2 0x1d4c0c681e905da 0x3942aa81b51d0a) (w 0x1cd45928c99057a 0x76a0c6c27b0ef6 0x66413b8259047a 0x1840b1800900de)))) (q (q (q (w 0x163c5a681fc836b 0x19fc36486cb166e 0x1c2430a8be70ff6 0x27846a741e9868e) (w 0x2a843a3423d901e 0x15560df85b515ae 0x19d416486ef167d 0x12a44ad474793d6)) (q (w 0x353c491475392fa 0x20e6251895a8ff7 0x138c4b6849d12b5 0x1acc40789e1195e) (w 0x20e64be88391316 0x26b2550c4e315d1 0x20923a9c8390ea6 0x1fec47648399486))) (q (q (w 0x290e30b8c588ff7 0x3942510ca211491 0xc145a74ad78bce 0x27843704b4d89d2) (w 0x105c51d4c598bce 0x2f541e24a3b9a76 0x16541678617092e 0x6bc5594c658b22)) (q (w 0x1240e3433b8676 0x31520e3c5910b1e 0x2c2a559c0b51b9e 0x19e45864b0b8476) (w 0x147c66a4c558cda 0x31e66dc8b2498d7 0x393a63ec5c30acd 0x15b2310c621077a))))) (q (q (q (w 0x1ed2640c5ed0bce 0x26e04d81bf1012 0x66c5988da30f95 0x166c04d8bf10b2e) (w 0x292426184868137 0x15a401281de8987 0x1abc5094809833a 0x326e0ae8d5e9917)) (q (w 0x4ae09582e10635 0x3276125824d1979 0x119c14780f1014d 0x32d6000891a993f) (w 0xbac1808a6f0559 0x3fc4854cb78526 0x16a42b44cbb81f6 0x2d5c16f8584998f))) (q (w 0xdec1bc821103fa 0x2b6a16fc3471552 0x7ac0e1883d0486 0x5943878b448b0b) (w 0x334e146825e9553 0x1ff636186c10ff9 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,761166618121920597),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(21,6235476935654773530676),(31,9408663730893022838934),(38,1085469776657326242),(41,905315893877219460),(43,7674566190327676371077),(44,62871559003799854209179781),(54,9482671395115413872775),(57,136901412257846),(60,47522051017481406482645613344060481540),(63,1008923427472842921),(66,208915732987964),(67,1008892638194090080),(74,9445881489758484709533),(76,14020912655286051184676),(77,7379521887732774150249),(79,596756922297743321426036015254),(92,134152566628500),(93,3099179117818564100100),(106,7859128224801036189853),(132,1711434936194211900),(133,63477573991950504935607605853692813374),(134,75264635322567810335711382),(135,869299743725289634),(136,4685981954812272091156),(138,75566055071188231870718099),(147,63475829692346701877854421542620881018),(149,995401083450130587),(151,66498963579883003948712076),(152,990898033041580186),(157,77379554359464781218594973),(162,32040223861371028388487172),(163,7748727289404285971798725258649687),(165,210019539738718),(176,702640713217089569),(182,1085493418036633764),(184,4464621008333423632416),(187,15089819494550180372486),(188,8560158537849188262024),(189,1540314092198879317),(190,614085967227608355171910992020),(191,12987016787981436035104),(198,589386673847065438610858665177499052711982),(199,1315079681447600132),(200,1153058410180960425),(211,810742502202318980),(212,1026915284316102788),(213,1026919682631049348),(217,32038674285319895036256262),(218,815244451823886469),(227,609138438975003871658447847592),(228,1035923583082487942),(229,1035927981531652230),(231,74357830281905344559308966),(232,1031427681043259561),(233,69825498456117),(244,631423777865825845540898136226),(246,262474421489161483201370275844),(248,2576140873485902440565880637571116),(249,74356059200793093166407842),(251,8892371083905859920022),(252,9150404785519161172053),(253,572004987136622614),(254,102266259734690),(259,13134550210374361653293),(261,13577312602188096577573),(265,9445818464106941382829),(276,1026940575633997924),(279,15089936610131060293671),(282,860289795288826018),(286,1697924136976261173),(291,77078208559972784115474601),(295,69822882498114117493244036),(303,1085473625552068770),(307,869296994543485073),(313,279808000370424893023302664236),(315,815247201072857245),(318,169328750534692),(319,1387144423049437204),(320,77077322904560024413290656),(321,1396163716931960851),(322,163425616602537183589726994436),(334,11363649242107862032389),(336,77380144848956864352297136),(337,9187550532977523703905),(338,572023680109568055),(340,103366241058964),(345,7674750854956036792462),(347,1040432131384664214),(352,435612606965043340591911241923478046261254),(356,104465886920854),(360,128108608659624),(362,3579060210201981804573),(365,616563963369094323335022846103),(367,633902377732338309335967088800),(375,435580207154399965940830382033066233430045),(376,17614360195764928077432756408097587204),(380,549492487161815069),(382,15495837029652341907482),(388,269902967459890680502558244892),(395,436896998315450397),(398,59848580340443732211957862),(413,314473646274736963223181254703),(423,544971292596895776),(424,136898996650116),(427,4685909891720541683777),(431,1000352269977598010409617891360),(433,1720444884228038718),(436,13208337187768711503919),(438,8264965586775809491040),(448,70126147101307335890870441),(449,67),(450,1324114369768120326),(451,887298196832829572),(452,896305396087570564),(453,900819989555765333),(454,124804368744580),(458,1720444884026638401),(459,1459221259950268420),(461,8523538487),(466,954875284611965060),(467,1026932878649892996),(468,1103494072113733764),(473,1468220762757849127),(474,1468229558850871302),(475,9076883578784056991945),(481,940942028424285317519381069860),(482,963883583378350214),(483,1035941177416278150),(484,1035945575462789254),(485,954878033323925636),(488,1711434934314868765),(489,8523413686082799534249),(495,15053020595190753755202),(497,923326993851793540),(499,118210252169382),(500,932334193106534532),(502,12618969115633971109943),(503,986377388634980484),(504,945897415875457571913424764975),(505,1031444175731146949),(506,135252682399907),(507,13909394532861330915405),(512,127555161366691),(514,9445818464106941358256),(525,56830784619348350871457587738250985476),(529,1153061706366836926),(530,8781695141207319584934),(543,13134590744420476813348),(544,831929559901757939104627564577),(545,1540284404713824311),(553,34156139364759488579469348),(554,15089914069593136472110),(558,1540282755714834454),(562,74357940935341591244529842),(565,981902380739747986),(570,824248351939559476),(571,7707583075871918369900481097465876),(573,314473646385412919117069566022),(576,9003002017000365523125),(578,1040457421158785193),(581,71637415128336662732808358),(588,122608969900183),(609,7748727289708029983133790378844242),(611,574474002033391393988452622470),(612,1026935627428962436),(613,529885489385688221726219616288),(617,9039904516195933970589),(619,1585320401255964704),(621,12986944727088997072925),(624,1585320401323090000),(629,3579082729299630366742),(637,85771571437601),(641,119688342092277903713206338),(646,14093884496543895789647),(649,1022608294668062850242652594198),(650,604169449632427742867517317268),(651,14094852773211485651023),(652,12987016787982039916561),(660,123160269340877),(661,139653010940118),(662,1071984270166769830),(668,106389051217826614903808017),(675,76775645023141753464889494),(677,594281345004011761899538546821),(679,15436906723),(681,9003051565391755419781),(682,5172631017428201203796847507783734),(685,860257355937153121),(688,631419546256333135290557579426),(691,1062977070777794724),(694,6247229765882061438279230744051718),(699,616563963369094323334083297414),(700,631407152995754114171500994708),(705,1116992771199787031),(706,1044962119425319062),(707,9003056068993060806820),(708,5071206587893929989214439466221718),(709,69825498357789),(713,140204444623077),(715,125906229469331),(745,13208422760010325221414),(748,1040442026653720711),(750,572004987136647190),(751,66526561083452),(752,1711434935388569645),(753,1860039978256965687),(756,3579082729299630366775),(761,13429734148748914294828),(766,131957301805228),(767,130307430383788),(771,108203030288100962167349295),(772,111225344855152483302383633),(773,36176090920655234754074150310798284891184748314630),(776,277332120402588641210264829996),(777,13503584177088541343783),(780,38386973855493774786396215),(783,631419243840446821342454792354),(784,9408884439714182652111),(788,1080995317645164718),(789,1144046262788145326),(790,1144045712428351662),(798,604184865318429938479321612437),(800,574474000446768720772995268740),(806,74659729681894429093699748),(807,631422266007399389527205552290),(808,69218419633349396719222920),(821,1896082519909613618),(827,38386973832974677137874966),(867,1720444882952626235),(870,74357940935341590908985522),(871,139654822838458),(872,900812844005662854),(873,544968543817842724),(874,127005875314835),(875,1720444884026400827),(879,1441221704109490208),(882,792729753027379335),(885,103374594981762691779411975),(886,869291495843684413),(893,1153061708313116862),(894,963869838073323654),(897,9408663735840825065607),(907,34155733464323475093594165),(910,1751936540138848260),(911,4685855845775093276701),(912,1751958533056086060),(913,1787965337157812228),(914,414377898989232148),(915,1823994134176776196),(916,29319919527918515348176916),(917,7748447747163028619411),(918,1878051627853185084),(919,9187541525778134745284),(920,208914457518133),(921,1535786852735688733),(922,3547445),(923,208915732987996),(924,628947897750361596845895303334),(925,2400525),(926,7121298999746992775313),(927,76775645023141754001875113),(928,262462330902642123870004674578),(929,1540282755446136851),(930,436896998315532343),(931,631424684228144633197161136278),(932,3547421),(933,3547423),(934,1747451633954234372),(935,5571353610007513546817),(936,77380144857960215047700649),(937,876630),(938,940942028424285317519381332036),(939,2679079),(940,14352044320389790793794),(941,14499618272979467206722),(942,1783483730447679532),(943,1819512527466643500),(944,1842030525603495980),(946,14942340130748496445506),(947,15385007946422381330458),(949,2287643992258964013076),(950,1391662868097105940),(951,9408965512751395758175),(952,1026930671908069381),(953,69824827531319),(955,38387896201690914952200230),(956,102266125434927),(957,3547447),(958,126034686127415642915774500),(959,123156577378391),(961,3121473),(962,4464580475937247166496),(963,3547457),(964,3252551),(966,11806425149670295044141),(967,14647106643980540108804),(968,1008905278953545780),(971,453124442237842974866498371671),(972,3318097),(974,6715263423305535332406),(975,609136625549358419929361334407),(976,14610298737421724516418),(977,1878068121400131634),(978,869295345141883030),(979,140198672515126),(980,136904298627124),(981,80273342496875),(982,1153058409173934249),(984,1697907642758365244),(985,15533122372748851191876),(986,109963444936836),(987,4686022493256701952060),(989,869298644079460514),(991,46732801359901),(992,9002857884217687482516),(993,9002826355171669549204),(995,92368775725188),(996,1026900988382969956),(997,109960961769604),(1001,34156213156237184156049425),(1002,3514721),(1003,864776894657568821),(1004,16711942240),(1005,954843394345042004),(1006,864771401797632064),(1007,1143994578694602878),(1008,3579082729299831611412),(1009,1085493417432424617),(1010,3449189),(1011,1873550777474801729),(1012,29319845718424221433471036),(1013,3383655),(1014,1153058410315161769),(1015,3449191),(1016,9371648620261259255829),(1019,2271904730338006202848682145497134),(1021,14020390286111949029483),(1022,4538408008819061309486),(1023,3481969),(1024,73751559406503730701631636),(1025,8449626716386238996644),(1026,1080944183911415920),(1027,963850593599782998),(1028,604184865318429918686031954053),(1029,819735405523927094),(1032,207266130002012),(1033,1035908187637710950),(1037,1008886589873487968),(1038,810728206269186100),(1040,1540314091997552725),(1041,657604719426961424),(1046,227057674756151),(1047,1080973868241920017),(1052,3121273),(1053,8781695141208258961583),(1054,1040435979809554582),(1055,92368641204257),(1057,2039976),(1063,5172482445580949881309593787973768),(1067,140204444623079),(1068,16711581748),(1073,4169455102501000355844),(1081,8449424029661579591814),(1085,1391662868097286164),(1087,1148554810352263394),(1089,99515802632276),(1090,9445602257236074447005),(1091,1148554809747972277),(1093,864791743903596608),(1094,70126110063686956488917124),(1095,13208413748962578186278),(1097,9408924951217222000800),(1099,13208413752811003355174),(1101,1843320),(1103,6937217986827230880150140731670550),(1104,42540468476322557238825321872319856788),(1105,968374537145360519),(1106,8486529200182671515712),(1107,1085494515534733448),(1108,9076622340864584360083),(1109,4686017987458252841020),(1110,1031427681311695017),(1111,5192905994554511962466671706652840),(1112,229254953082957),(1114,4949502224636011730339409711136900),(1120,1117012568181407864),(1125,1080989266169765993),(1126,1080990365681393769),(1128,6752310062980900307046),(1135,887309742778802308),(1140,8486529193585601749044),(1143,1711434935388610605),(1148,1491011),(1149,1116993323036344440),(1157,76775866442592144233513108),(1162,1396163717603188786),(1170,8412706195644597207197),(1175,8560329705973257527462),(1177,8560329705973257527465),(1179,9445881521099398504543),(1181,69824827285557),(1182,2251617368972795316747496375877660),(1183,633902378027445676620377243712),(1184,229253879078941),(1185,77380144857964065217847501),(1186,9372026958920956649616),(1188,1148554810553671849),(1190,1116972980930379896),(1191,905311496569012357),(1198,208914457567291),(1207,119989023840511190087385094),(1215,8560194579841353621673),(1222,32040297616812779986280454),(1227,4203856546495656648142715130291400734453121068),(1232,8560320698774204096645),(1237,74357498236005667501957255),(1239,9076667379610442629270),(1241,1148518522441482390),(1245,4990069519723467428909853051265186),(1246,12618036870511105556559),(1247,8855473083358559150134),(1248,1107989974220185750),(1249,846776247090651269),(1250,210015244501054),(1251,9408969986663605567636),(1252,1540282755446382614),(1253,6383316631413488566420),(1254,9408924972660719100111),(1255,1148524020670759074),(1256,896320791733649543),(1257,70126220802705890685010056),(1258,3416421),(1259,17047691390),(1260,1098984424098644125),(1261,3383639),(1262,3383607),(1263,210015244525623),(1264,3416445),(1265,3984933619668022165536),(1266,4501491996077509541968),(1267,4501491996077509541920),(1268,4501460470880117825568),(1269,1071984270166614182),(1270,14905541226988472623148),(1271,1153061708313116883),(1272,436899747228819511),(1273,1540282755446104086),(1274,1396149973036736534),(1275,1396163717401862197),(1276,1531277205459083284),(1277,13208364209916567248966),(1278,3383679),(1279,3137917),(1280,8560158547195238596744),(1281,6678387953955746127964),(1282,544983389372465207),(1283,1396151622304178214),(1284,135802303979668),(1285,36876406957862187805933648),(1286,13208364209916567396422),(1287,16711843924),(1288,2039892),(1289,983124),(1290,2039904),(1291,16644841592),(1292,16643981408),(1293,983136),(1294,12080283700),(1295,25703686248),(1296,69827109437534),(1297,3468402264857574031380),(1298,16711680064),(1299,8855464099249048592480),(1300,38387896273767753061204000),(1301,15570641059),(1302,15033172052),(1303,1843284),(1304,786516),(1305,462799306899207946952516221462738133770261),(1306,786518),(1307,15101247574),(1308,1843286),(1309,886468435123296013549608493126),(1310,3416405),(1311,631419546256495266526410383522),(1312,12885590080),(1313,74357830281905344760897734),(1314,2891897),(1315,29319919527919614859722784),(1316,210015244632158),(1317,628948804112603823305607364758),(1318,1008923424519667808),(1319,3407993),(1320,2531449),(1321,2793593),(1322,1878068120661958733),(1323,77077839584549018143350918),(1324,544987237797502998),(1325,210015244501051),(1326,12214501430),(1327,12618716914054838526007),(1328,1720444882952658999),(1329,314470925933311831188466696224),(1330,544971293066657824),(1331,544971293200875552),(1332,8486529217774857560160),(1333,1585320401457348673),(1334,1112516666678870180),(1335,81919253839900),(1336,869296994543542434),(1337,9371490978331517165623),(1338,544965795038658580),(1339,9445818439364976648352),(1340,8523301091694270054569),(1341,1387138925356941332),(1342,109961162686516),(1343,3023207),(1344,1116974629257904180),(1345,1585320400987529281),(1346,1080945831702069300),(1347,262470492037476332793191841836),(1348,9408924951217087725728),(1349,1098981675319402643),(1350,1098995419684708499),(1351,9445818439365111021737),(1352,1144051201059856437),(1353,1900707),(1354,4464580473187998277652),(1355,1148522370866495638),(1356,1148524020133937302),(1357,8560329707621518287023),(1358,77682892794679635771465878),(1359,16712073328),(1360,549505681502937148),(1361,1098981675453816980),(1362,105015844151461),(1363,3416373),(1364,9187564022332707324061),(1365,13489864790),(1366,983126),(1367,42539210835689464898702162003615252512),(1368,32038674276312695781498884),(1369,3136315820688974168093),(1370,8781695141206178586793),(1371,855784546259771542),(1372,1148522920622260386),(1373,3514709),(1374,119860593524936),(1375,963858837386477632),(1376,8892375584755768656008),(1377,1080990369707925609),(1378,347128061958816313223491405722987395055668),(1379,3449209),(1380,21542936680),(1381,36574175475913290428973073),(1382,3088725),(1383,1720444883154198590),(1384,116010759012502),(1385,74356280534697629862477956),(1386,77378373754332164943773841),(1387,38387564191842029642883104),(1388,22885113960),(1389,8781695141205171814550),(1390,8560158544446727987336),(1391,9445818439365110866080),(1392,6936816843473492813817582807203844),(1393,1035927981732978822),(1394,8892235973167320187016),(1395,1531271707766267924),(1396,67078330220604),(1397,1711437683899146269),(1398,529901207450737286334504419344),(1399,77380661164111952100982929),(1400,208914457780309),(1401,596749970679015530841431482502),(1402,869298093920936096),(1403,14093884496544566927454),(1404,1585336894333091872),(1405,9003096605238333579428),(1406,86321663098964),(1407,8855473069064907989020),(1408,8560329682331811217544),(1409,3449175),(1410,16711598134),(1411,959367338091946117),(1412,544988887064780855),(1413,1153027619224346784),(1414,73753330478608783041462468),(1415,1071983720276877513),(1416,229256362426428),(1417,194071990337596),(1418,4501442453731889610784),(1419,72544109497576525491961989),(1420,1387141674270367780),(1421,1031423831812767891),(1422,215421516141055859897210675204),(1423,1121496924677243028),(1424,1531270608053313556),(1425,2251609936497483573855380341899308),(1426,1396149973036736550),(1427,13825794191),(1428,1144000075715584033),(1429,75566866777478066511241399),(1430,1724931989905834064),(1431,572010485164671031),(1432,125906363785349),(1433,3514711),(1434,8523265057398753345686),(1435,8892375605650314944687),(1436,1918587496001439842308),(1437,12544222866021097578525),(1438,1153058410315186357),(1439,1153058410180968679),(1440,208915732856892),(1441,1121523316177813670),(1442,77380144655275139454468253),(1443,3579091735399373381661),(1444,3689691126247949647876),(1445,1540282755446382662),(1446,4501442454829589069853),(1447,4501442454832206544928),(1448,38386973855493775927328800),(1449,77078245444448234050519202),(1450,382838957098115092),(1451,1148555905367113890),(1452,4501491978483175751712),(1453,1711434936193916973),(1454,945901042652916415797861515313),(1455,6936846558568276579038940627583052),(1456,1153058410315186405),(1457,3121493),(1458,3121509),(1459,77077322904563873509294228),(1460,1049431629024125013),(1461,77380144857964065150337196),(1462,604186074354943536044875022504),(1463,131956697792621),(1464,1711434936193818669),(1465,1711434934784729157),(1466,9408663734191759048854),(1467,1531305793096949828),(1468,1098981675453816996),(1469,8560320698775009263749),(1470,1040433780048076967),(1471,761198506106298407),(1472,7121298999746523037841),(1473,9003042535651304448173),(1474,4686017987456105152544),(1475,1148554809681158351),(1476,869299194305052705),(1477,9150553435095270719608),(1478,4501419931885596278804),(1479,6715317451105015078933),(1480,14021056779272367808532),(1481,15089945617330784911409),(1482,544987237797503031),(1483,1396207699544776759),(1484,851279847053607069),(1485,208913383972924),(1486,544992735691169852),(1487,9408965501208202059959),(1488,1098977826827509908),(1489,1396220893684228149),(1490,900799097895395409),(1491,124807321936022),(1492,2854842513474000280329566383196065650500247714),(1493,869299193499615293),(1494,1585320401457291293),(1495,9371981942711529709673),(1496,869298643609600157),(1497,1531332181376016466),(1498,103367253227169749989515346),(1499,1396163717603188774),(1500,12618144956902162473030),(1501,1396146124611698710),(1502,139652338819167),(1503,1855536379099578400),(1504,314470321470415540720478142508),(1505,1540278906014556182),(1506,1585320400987488321),(1507,8412417925680926089244),(1508,75566940623001156706558099),(1509,1711427238203236381),(1510,87970863448087),(1511,1711434936194211932),(1512,58337644489923968843964578),(1513,16711483478),(1514,1107994922022486151),(1515,1540298698834763846),(1516,14020340728922922254373),(1517,1144046262788087982),(1518,77380661380311127124476073),(1519,574468258824028433212132106404),(1520,544997684097597508),(1521,1035937873579024485),(1522,77378373722804218773110941),(1523,9408924972108614082722),(1524,74357424264358147099336872),(1525,77380144655275140729553056),(1526,1040435979809603759),(1527,572023680109609020),(1528,1035953272043544681),(1529,4464580491881843572791),(1530,8855464061865653248028),(1531,4464580491881843671062),(1532,77077581330114941900103842),(1533,77378373745326065200660625),(1534,1148524020133937318),(1535,572023680109625406),(1536,103366240837765),(1537,544983388030165045),(1538,8855473099851636269140),(1539,8892344050210917433480),(1540,9076843046387410083975),(1541,8855473082259047522356),(1542,131952737853552),(1543,124807187701924),(1544,124806717800596),(1545,77380661420849018577494191),(1546,631424987049895369756034728126),(1547,1067447680156934276),(1548,572007736049893431),(1549,1080990367828877417),(1550,77380329122715877623849120),(1551,4464580493531110973495),(1552,1040432131183132807),(1553,210015244443710),(1554,1080963973643952151),(1555,1144019871287713966),(1556,135252212474006),(1557,864795044049420444),(1558,1031423832416747653),(1559,1108016912255041711),(1560,1107986125795221654),(1561,262474118261451783627883208710),(1562,1040435979809628310),(1563,628947897897755379059177734292),(1564,4464580486933705367572),(1565,1085478024068276390),(1566,77380144830940816776732848),(1567,77380661420846272550281435),(1568,8892375571561427640456),(1569,8855464081656862548032),(1570,108203030288100962368938063),(1571,9445602261084432236694),(1572,9408663735841026490518),(1573,1711554781082427469),(1574,1148524020133961878),(1575,29319919527919614859411478),(1576,210023767433310),(1577,1121500773102297223),(1578,9113772563881805840580),(1579,1040435979809628329),(1580,1878063173799215164),(1581,633902378211998707192077582498),(1582,1035913683047817277),(1583,109961632292925),(1584,125355601207437),(1585,1121499673590669476),(1586,4990069519723467428917550370930854),(1587,1153058409375260853),(1588,14942340133497879494722),(1589,77380661420837475651690679),(1590,1098994319703179412),(1591,9002835366219214913669),(1592,8855464076159304409142),(1593,1026930674324349033),(1594,8855464092651978825812),(1595,1080990362527146085),(1596,1697891148070559782),(1597,109963377123391),(1598,8707894637619649519780),(1599,824257697989820468),(1600,6247261965319256811479373325680646),(1601,6493974569610130817105),(1602,1747442840008957956),(1603,564567155771003225575670390932),(1604,15385071003414905454628),(1605,25233784916),(1606,1032498818955718821412696924228),(1607,123314603042287727034376258),(1608,1008926177124515936),(1609,9150454357554480742416),(1610,12544276913065118244884),(1611,4685909895569302077472),(1612,1396163717401862163),(1613,4464580493531580440593),(1614,2150158271677774314969489882882095),(1615,968374535534575763),(1616,77077913344508114605703313),(1617,1932097572764819485),(1618,1107989974488637606),(1619,76774722469722402436710526),(1620,25502244924),(1621,1711437684973281340),(1622,1860038328989442086),(1623,25502244956),(1624,208913383825467),(1625,208913383776285),(1626,7896071221203576725568),(1627,9002826357364987797565),(1628,1720444882952527919),(1629,9372054009105486356641),(1630,277330608654923736974124138512),(1631,3099395315889445421062),(1632,1396146124343336982),(1633,14020966698481915109408),(1634,13208337187768711176199),(1635,75264635322576059558822052),(1636,1153058410180968631),(1637,886471457437845056170932953120),(1638,77380661380308928101482672),(1639,13134568226422474448964),(1640,13134550210374026240036),(1641,8892199938873414262946),(1642,9445881521098123124919),(1644,9445881516150925017278),(1646,72846340826363998915141768),(1647,114861087431616193937047612),(1648,108312969494662),(1650,175926223003680),(1652,572023680109649982),(1653,9371815281487770419216),(1654,4464580475936307413021),(1655,9445854496203099005097),(1657,7084373982552213594176),(1658,2271899778577775274351287710793772),(1659,77078097884011393944461478),(1661,981902380337037398),(1662,61964717119179488180207756),(1663,1531274456948449348),(1664,77078097884006443927306402),(1665,959372835784401053),(1667,940937193053034739880700846162),(1668,4685909895569302061088),(1669,572010485164507168),(1670,77078245480477032680317118),(1671,1585320401457291296),(1672,1585320401457127453),(1673,9003096605238333579460),(1675,1130537659036631188),(1676,9445602263833278390417),(1677,19647332212729983992594454),(1678,208914457788507),(1679,29319919527918515347783700),(1680,633902378359595187678180262094),(1682,66498484090639526938181777),(1683,1144046262788169902),(1684,544988887534764064),(1685,544988887400448032),(1686,7261894951168312449307894763348000),(1687,1067478469435760772),(1688,33853944789819434383802372),(1689,56494461720635688689786308427396980797),(1690,4706088535477877643381044008779910),(1691,11437445232199360462895),(1692,11437445226701466550279),(1694,1585320400517718048),(1696,208923114831932),(1697,8560104498502151766149),(1698,77078097884011393944461510),(1699,8560104498502420471974),(1700,194071923400805),(1701,4464580493531580956704),(1703,1711434935858372661),(1704,206716307038309),(1705,12986944728738130567197),(1710,4464580493531580858400),(1711,4464580493531580465181),(1712,4464580493531111112726),(1713,572008835897081916),(1714,4685909895567288737821),(1715,3579091739247731245088),(1716,3579091735397427052573),(1717,131404995559591),(1718,1860038328989687830),(1720,77378373745324965554774164),(1721,824251651279978631),(1723,1540282755446382647),(1724,4464580493531446640672),(1726,29319919527919613383016470),(1727,8560194581487600410695),(1729,959370086871089300),(1730,73753367372096930460377261),(1732,28413151353713248545513494),(1733,1153058410181042407),(1734,27649843304),(1736,1396149423549374502),(1737,1121526065091354820),(1738,16711868584),(1739,9187519006128649724039),(1740,1080995317645303982),(1743,38387896215219308503482400),(1744,1153058410180960485),(1745,1044935730206638215),(1746,15385327710792890228828),(1747,1035925232349929606),(1749,77380144848956865694474416),(1751,13134590746619634556964),(1752,436899197472735254),(1753,69827109437502),(1754,544986138151632964),(1755,9408708777335999340706),(1758,544969643463712790),(1759,1387141674270367764),(1760,15034130528),(1761,66526963736643),(1762,9002898420463094104198),(1763,1441187618577842208),(1765,544983389372465174),(1768,9445881516150320775343),(1769,1585329197751713809),(1771,3579082729299630071830),(1772,3579082729299630284829),(1773,3375225),(1774,9408884439714182586569),(1775,1031427680908943508),(1777,9445881521099398504670),(1778,32040223973969267557703684),(1779,32040223973969267557703701),(1780,9445881516150522241214),(1783,1121499673456427156),(1785,122608030015634),(1786,633902377621486702610177392800),(1787,1441205211435032624),(1788,4949482416688578056024804088381572),(1789,71637304344289428509073540),(1790,1148524020133838998),(1791,14093884482798926438455),(1792,1720444884228038750),(1793,1044931881915957383),(1794,69827109330999),(1795,1387138925356883988),(1796,572023680713678910),(1798,544983388030165042),(1799,572023679438299191),(1800,118209647952019),(1801,4464404832802060869649),(1804,11806488200064943972400),(1805,9408852908469007302810),(1806,131957301805245),(1807,106113677393948),(1808,77380661380308926490812592),(1809,1062977070777794597),(1810,1441205211435089980),(1811,1107986124788383891),(1813,72846082535909922618753184),(1814,1040432131183288470),(1815,117110136520868),(1817,15100969012),(1818,1031424932129833108),(1819,2576128491667288936085707345477676),(1820,1031424932129874068),(1821,75564874335441879278264467),(1822,8523301078498788278405),(1823,8818336396986193051784),(1824,981901280825409620),(1825,981897982156111924),(1827,1144046262788145329),(1828,1022438075987951764),(1829,1585320401457225760),(1830,1040435979809603750),(1831,9408911461862038323398),(1832,4685959436814605000736),(1833,1396163716932083750),(1834,1040457421293019305),(1835,4685968444013859799072),(1836,4685968444013859741728),(1837,1711437683563700277),(1838,1878054376632254524),(1839,959366236768223379),(1842,614085967227608350223437562001),(1843,1878051625705553965),(1844,131957436235919),(1845,13909236889828251287559),(1851,4501442454830394376221),(1853,1031430429688086685),(1854,9076667379610442653865),(1856,1720444884026662999),(1857,1116979029250982008),(1859,1396163716932059174),(1860,544983387359035430),(1861,1031430430090764457),(1863,74357498236005667703169159),(1864,8560081978854747472005),(1865,3984933613069609992221),(1866,8486529194685113376822),(1867,1080989268317249641),(1869,262463237744553761983627837444),(1871,152464114477142015958780054190553332850734),(1878,5152328797761643523430703074508974),(1883,4464580493531580956701),(1885,113945944521174806136946767),(1886,8560329705974398263431),(1890,1585320401457291329),(1891,720662262109503621),(1892,77380661380308374654361709),(1893,1157565304919687264),(1896,77380661164111952570761376),(1897,1071983720276615337),(1898,13909236889828251312135),(1899,963883583378350217),(1900,1950106471568433205),(1901,1697904892435685429),(1902,1108003718115508390),(1903,1012748896604056054748563283989),(1905,77380661164108104280064160),(1907,9003096601389706879145),(1908,36573843403005762589687837),(1910,77380661164105355031216285),(1912,900805693085753365),(1913,900818891990278165),(1917,7121168344774156394517),(1918,77378373745326065670439072),(1919,1441187619047645232),(1922,72845197015620544095158408),(1924,1711427238203236405),(1926,1387176309222187044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721400 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0266bc4b912a1 0x100c7564b018b6a 0x16c3204cdb87c2 0x1b540df81e11b46) (w 0x339e1138a8699c7 0x1aa452586e30aa9 0x1b4e17d86d29497 0x33c60c181870b29)) (q (w 0x28aa2dcc5b916c1 0x22cc448887d0b92 0x28ae09e848c90fb 0x38ba5b0c1590f09) (w 0x1f6a0c2c181030a 0x166c0008cf9896a 0x2a4c00780090026 0x3c00480130f96))) (q (q (w 0x614440487d90fa 0x2a4e0aa8822830b 0x4c682c4ab0f95 0x4c403800f0012) (w 0x3e43e800f0012 0x35e243ec0af12dd 0x201a0a0c5330282 0xf1c24d496f8956)) (q (w 0x1be437d86810c36 0x2e7423946818d46 0x348e50f8a489a2b 0x61e0c381810b0d) (w 0xece2bf83b30af9 0x2e422c3c4d91a39 0x1acc4078a3d13c2 0x13b45ce8c389723)))) (q (q (q (w 0x30e623786e0973b 0x1afc1958b5d1c31 0x347626e86dc96bb 0x204a68dc27b1a35) (w 0xe342cd85a10b2a 0x18aa69dc00f0712 0x8fe2ca858f047e 0x34fe1bc8aa506f9)) (q (w 0x166c2d18b0d0451 0x1a541144d4d8c5e 0x343a6aac5a31a9a 0x2c326abc8170faa) (w 0x3c322dfc5bf0d1a 0x2dc65b883030316 0xfa41f784b51579 0x3a226acc00f07c6))) (q (q (w 0xc740d6880b04f6 0x253400185a11a76 0x18bc11485bf18aa 0xe241c387ab071a) (w 0x33ec3ed87c7157a 0xf8c1f78d051ab2 0x3532114c00f07d2 0xe344a680030d32)) (q (w 0x1f6c67d83870f56 0xfa41f183ef1a0a 0x8a42a884bf001e 0x35643e38293157a) (w 0x3c1f483e307de 0x341467d87ab16d2 0x3c1f183e907de 0x8a66ac87db0f8e))))) (q (q (q (q (w 0x35543d5802b19f1 0xe341c38229103a 0xd444a68d0519f6 0xf8c1f483ef157a) (w 0x2a1a114c7c7001e 0x137c17a830707e2 0x6fc2e8431d89de 0x12021f8c5990b1e)) (q (w 0x2ea472744818d2e 0x16cc33f86c90d96 0x137e3838de30c2a 0xa1c626804517f9) (w 0x3aec18e810889df 0x27842f386bf0e6e 0x1ffc40689fd101e 0x334403431d902a))) (q (q (w 0x3ac38145bf817e 0x39c07588068ba3 0x1c0e0688d828d33 0x1eae028805b100d) (w 0xda62a483691a59 0xa7c33186691719 0x278404c429f8eda 0xc145594099954e)) (q (w 0x25d425989628cd3 0x290e1de8a428edb 0x109e04984270111 0x1c3c2dc4ab382d2) (w 0x17d42b145b98d3e 0x97612e8bb096d3 0x4225c6c7351631 0xa340fe41098cc6)))) (q (q (q (w 0x3c46534ba9935e 0x13cc559800a98ab 0x81453244f389ee 0x153449744f7841a) (w 0x274051812c9567 0x34b6266811e994f 0x34ee18385ed0dc1 0x258a6a6c27b0da5)) (q (w 0x356e4ba8d55896a 0x331a528ca511631 0x772663c68d0a9a 0x1c1c6664d6f84da) (w 0x138c6258d2a9aeb 0xa862fc82a09af7 0x36062fa85bd0cb9 0x1ada684c5091a11))) (q (q (w 0x9140414d838b46 0x363e12181fc9b0f 0x1d6c28186c515ed 0x2b6a281c7950f12) (w 0x1b1624b858517b6 0x1d6e22284491c85 0x1e2607980f11039 0x197432d821d1b1d)) (q (w 0x1e5c46c479585ba 0x23ac4788c0b054a 0x1804510481d8a36 0x238440e826d0ea2) (w 0x1ea447988b90a36 0x1d44389881c8ea3 0x2d3a3a8c7a911e6 0x167466747a989fe)))))) (q (q (q (q (q (w 0x115c68f481d8bce 0x2c4c2994a2189c6 0x334c1bb4d1f89c6 0x366e0b28eec9b1f) (w 0x27f41d9c5030765 0x1a346d045038fd6 0x2f9412e8bfa9b3b 0x2fee2238c3c84bb)) (q (w 0x344a521c6a71485 0x12744704c3d8bea 0x361e2188d869b43 0x12c4472800111c5) (w 0x29142994da9894e 0x1c246f14dad8a12 0x36ee22b85e89b73 0x352a56ccad91a29))) (q (q (w 0x10f429c4d1589fe 0x37262e388b88a73 0xe52662ccc51a71 0xb1424d43958a22) (w 0xe40d94d398d12 0x290e2d38a428367 0x29225b0c32916c1 0x27844fe86d9127a)) (q (w 0x2fbc407880d05ae 0x24f635f86af17fe 0x34022adc59b0ab5 0x3c41674d018d46) (w 0x24a6e6c6ab051e 0x18ea6e7c16f04e2 0x2ec41ba463b94fe 0x34863648d2094ff)))) (q (q (q (w 0x20a66cc70919b1 0x1afc5a64dd58482 0x37861728234969b 0x124624884950dfd) (w 0x12564ea89e119bd 0xe9266fc2430c55 0x2192014c0290816 0x1f6a6f5c8e10192)) (q (w 0x8604e80210076 0x196c37a86cb0099 0x197c6628c80809b 0x27843f586dd0dc2) (w 0x2034055877b0e6a 0x1ac454a8819101e 0x3206182827b0b42 0x1f6a51dc4151475))) (q (q (w 0x25a26f6c0eb01ce 0x84411a4d519aa2 0x19b467b423585ba 0x12641694cf78ce2) (w 0x16cc0df89eb0a5a 0x57c73b4df18d52 0x15cc5dc8c8a9c17 0x15ce5818ac70af6)) (q (w 0x25c16c82b90509 0x19ac36e82970036 0x272427183b108e6 0xe0c645857d08ae) (w 0x278451e85090d7e 0x1fbc5818ac71062 0x284a70ac8330ae6 0x2ee62cf85751772))))) (q (q (q (q (w 0xb6415c82950509 0x19ac36e8393012e 0x138c1d8855f08e6 0x15f470a84571392) (w 0xe0c2b98bb91916 0x275451e85090d7e 0x2c0c563883113c2 0xa162a488330fde)) (q (w 0xa541c981251671 0x19ac23886dd012e 0x272427183b108e6 0x322c2c084571a1e) (w 0x2b1c41889e1147a 0x1f5441987ef1606 0x341a14ac549106a 0x167c509845709c6))) (q (q (w 0x142435f8285052a 0xa1641889e1147a 0x223214ac0611881 0x19c42bb800500a2) (w 0x12b434e8b3f167a 0x343215cc5b5097e 0x1c8216cc3c50852 0x26aa214c32d0646)) (q (w 0x1b322afc6a90776 0x90c169446988d2 0x15ce35481c31076 0x30d22bbc2dd1545) (w 0x1a540508577014a 0x2a8c04e8c348143 0x28434582e305ce 0x1a54143854d0d52)))) (q (q (q (w 0x24641808866813b 0x159410e8b788143 0x15340e181fd0342 0x29604e80130d2a) (w 0x1aa405282871151 0x159410e82b085c7 0x7f210ec6950342 0x1644171821d185e)) (q (w 0x1aa4009809d014a 0x30b204ec2870a9a 0x1a540d289a10c7a 0x18f42af8386814b) (w 0x68410e8569005a 0x27434a82870a9a 0x1aa40e2879e85c7 0x1f1a2bbc2870a9a))) (q (q (w 0x2742bb85818c82 0x3c143854d014a 0x15de34a8d84814b 0x11841f98b690021) (w 0x11c16982e70d16 0x1a54143858d078a 0x153459b857703fa 0x185c35480a5001e)) (q (w 0x15a45bd838685cf 0x69472a87c688c3 0xb9c2ca81c508c2 0x3c2a68695013a) (w 0x1182173c6a9014a 0x163c0e28389034a 0x27434a854d0b22 0x163635480a5001e))))))) (q (q (q (q (q (q (w 0x694335c2291009 0x15a2366c69508c2 0x1a2c0d0821d08fa 0xb4c5ed86f31572) (w 0x71449780470ae6 0x1a54143854d0d9a 0x1aa4052800f013a 0x26842c040a58b1a)) (q (w 0x163405282e70abe 0x29604e854d001e 0x274230819b10e5 0x87600786950a9a) (w 0xb4e35483c11355 0x159400586170bf9 0x15341c38ce10742 0x21cc2b442e78d2a))) (q (q (w 0xb8c0fe846505ce 0x39542c78cf10386 0x1a5414386a90b2a 0x294169821d013a) (w 0x73c2fe42e78a9a 0x2c23281fd0386 0x6942b485650742 0xa1c35482e30712)) (q (w 0xb4c10e809d0d2a 0x29417383bd0a9a 0x6040c38df8813b 0xb9c1dc809d0012) (w 0x153405282d3043a 0x16b4168409d8d2a 0x18aa04ec09d014b 0x2e0a0c3c6cf07d6)))) (q (q (q (w 0x87634a810f0f76 0x3082168c0eb1841 0x2dd461b42e381e6 0x19aa173c2871742) (w 0x1f5a061c0c301a6 0x212a069c29905f6 0x2d45aa43b982aa 0x2ae465244618f7e)) (q (w 0x15ce1f9856288fb 0x259447287bf10d1 0x25443df88648b03 0x16a43a38bd48b1b) (w 0x185e02381c50d52 0x368a366cda911e5 0x1b3e2d6803f032e 0x238c479800111c9))) (q (q (w 0x15ce34985728de7 0x331a046c08d02e9 0x15341f985731bf6 0x13743b341758b52) (w 0x13143fb43f388b2 0x1b9c1158633083e 0x20643c383590dd2 0xffc654880d13fa)) (q (w 0xbec5a086bf1a9e 0x2a921ffc80f13c2 0xb240f18573851a 0x16dc67180671c5a) (w 0xfe45434633837e 0xd841ad86e1044e 0xc22373ccc31962 0x1d5c1c2430985ae))))) (q (q (q (q (w 0x1b2c51f4385876a 0x3c4e743b58cfe 0x223c3098a0c8e8f 0x5ae0b58ca08c27) (w 0xbfc1ac82050db5 0x27141188a48840b 0xd643c18b4085ff 0x1a6236dc32b0602)) (q (w 0x1a5c546469981de 0x1d9e3648c6a8eaf 0xa523c1c5bb17f5 0xd1410e42958b8a) (w 0x1b3625e86cc843b 0x292a0f4c6a503d1 0x8d43ca479f856a 0x118618284608f2b))) (q (q (w 0xe12184c5d50611 0x175c30840398072 0x18462048cda870b 0xb9a2aac69d0aa9) (w 0x79c64e40b98172 0xb9e35483f083cf 0xc721f8c6a918c9 0x16f4562431d8b46)) (q (w 0x79e0f38e9e8f7f 0x20a373ccaf0dcd 0x8de049808b046e 0x351a04dc09b11c1) (w 0x315c1a0810f14e2 0x2eba1a0c00f037e 0x3c1a08347043a 0x112c6ba47c78b36)))) (q (q (q (w 0x18cc04f85468faf 0x65c0ce8bf91116 0x1f8a04fc88919c6 0x2d222a3c19717be) (w 0x179471147ef87fa 0xe3c2378f090132 0x19aa237c2fb13c2 0x379a2a9c28f0aa6)) (q (w 0x1fde2388473195e 0x30f23fdc5d50ff5 0x31445af48058732 0x34cc67f483b8a36) (w 0xf7426e85df15e2 0x203c4f08a3d08ae 0x8cc0e343dd8d66 0x30fa0e3c6570b22))) (q (q (w 0x29222efc7070d92 0x222628d8873976a 0x1acc40689db13fa 0x22a655c8c5a911b) (w 0xc7c497c15514cd 0x22a635288a89343 0x26ae2fb82651b55 0x33fa525c00f1571)) (q (w 0x137457883dd0aae 0x203c4f08a3d0002 0x8cc2c843dd8d66 0x8ce350867f16ae) (w 0x84c22284491579 0x1c1c2cd86150bbe 0x19742248bde89bb 0x9942fb87e3032e)))))) (q (q (q (q (q (w 0x166c26e88c317e2 0x74447044dd8e0e 0x55453282eb05f6 0x18546f888c2951b) (w 0x245c5468844958b 0x3604124826d04de 0x230c5f88abd0892 0x292c291851f158a)) (q (w 0x137438388911152 0x2a3623680010976 0x13fc25d8b9511f9 0x137c4614ac5951a) (w 0x111421944df9122 0x17d40e68df89673 0x386a59fc6530cb6 0x2cfc22480110a7e))) (q (q (w 0x1bd433686791672 0x14024804305ca 0x8ec0e581fd16ae 0x1c1c37d89ef08da) (w 0x1da44ee89f68a7f 0x9ec27880d381a6 0x2a40b381368ed3 0x2ce4071876a9673)) (q (w 0x386c17283190232 0x6240cd88e10ed2 0x1d436486f514da 0x11242278011074a) (w 0x2fc4461859b088a 0x27bc54684df11fa 0x1c1c37d8747063e 0x425d84dd158a)))) (q (q (q (w 0x36002800d08da 0x29ea08cc7691c35 0x59c096431990f6 0x135427e83190152) (w 0x59c069444f88da 0x9ec08c844f0a8a 0x15a40c4819b11c2 0x19b433c83a500ea)) (q (w 0x1e542fa826f1bc2 0x34329865b009a 0x230c2cd8457000a 0x2a3426f88fd17e2) (w 0x1bec3a3831f13de 0x13744488ac50e0e 0x3623680010976 0x196c120826f0101))) (q (q (w 0x34a026c4450866 0x1da408a408184f6 0x67447083ef0102 0x2fc446181890336) (w 0x425d8abd11fa 0x11c476c87b88103 0xac470d88e109aa 0xe9440482351bc2)) (q (w 0x19f42b4863d071e 0x1bd433686790102 0x250c0268abd0d92 0x1d1c29f800d0792) (w 0x120c37d89ef063e 0x1c1c448859b08ae 0x137c47e8bf11186 0x2a3423684dd158a))))) (q (q (q (q (w 0x2192006c0010976 0x13613d84570cd2 0x18f42b480290269 0x13c42698e1b0d0a) (w 0x2382040c2dd05ca 0x166c040804d115a 0x2a3447e8bf11186 0x2b1426f861b157a)) (q (w 0x3430e81fd05ba 0x12ec448846d09ba 0x59c09940818002 0x1343b4816b00ea) (w 0x6240cd819d11c2 0x1d1c17282dd0102 0x23f45f888c3063e 0x224430e81fd151a))) (q (q (w 0x137c006861b157a 0x12ec23684dd158a 0x45c02640818002 0x3bc418c40d38976) (w 0x34c70d84d509e2 0x115c0c4819b11c2 0x2a3447e8bf11186 0x186c55e861d03fa)) (q (w 0x316c33d84df001a 0x2b1423684dd0102 0x1c1c00084bb1122 0x191c0028d3481a7) (w 0x29b42b283a5004a 0x316c336867901a6 0x1c1c448859b0102 0x137c5f888c3151a)))) (q (q (q (w 0x423684dd158a 0x36006861d0976 0x22840b3804d11c1 0x23f4448854501fe) (w 0x11246c0826d151a 0x230c0068bf10e0e 0x12ec0008ac509be 0x238405a8318809b)) (q (w 0x21942b381890336 0x13426a84f5080e 0x2fc447e800d0bea 0x2a3456284df1186) (w 0x12ec000859b08ae 0x28f45d98484801b 0x1acc230880f11c2 0x13b460d8e971186))) (q (q (w 0x131c02386ce809b 0x2812040c54d1caa 0x306c04088fd0756 0x166c44888c31d2e) (w 0x425d800d0906 0x66c061851481a7 0x9e413d88e10d2a 0x6ec7438e971186)) (q (w 0x34c2ca81ad0382 0x21943bd808111fa 0x1a84359804d1032 0x230c74b8c1b0a9a) (w 0x115c2418891001a 0x3625d80010b36 0x230c24184c70715 0x306c74b854d0b36)))))))) (q (q (q (q (q (q (q (w 0x146c261404d8002 0x276c4fe804d0382 0x306c4b186b3101a 0x42cd84571186) (w 0x18bc1ee883a809b 0x203c52a856f009a 0x276c4fe85170d7e 0x344b186b3101a)) (q (w 0x2562026c4570976 0x20344ed89fd1112 0x3402689630d66 0x3600084570976) (w 0x258c4b088ab12a9 0x2060f58c2a809b 0x30e2e2870f1679 0x34e36084c50db9))) (q (q (w 0x246a08bc10f0595 0x4664948919001a 0xe12099c6bf179d 0x2f0411886310832) (w 0x4d65ff8a490a66 0x59e3848747151d 0x5ae2d5839d0ad1 0x71a120c0cd0551)) (q (w 0x163c0d2819b0796 0x344c57d854d0d4e 0x106a0e3c6950b4e 0x105c52442dd8aea) (w 0x39242b443198832 0xe2e349819d0746 0x2adc1d2cee703f9 0xa341d243c9974e)))) (q (q (q (w 0x142c6ae43a58d0e 0x2ff21e5c43d02ae 0x3ac16f8c1d0392 0x10661e2823e880f) (w 0x66c7458a7103b9 0x10ce3878cee8837 0xfc2227c05f1d21 0x3b5a1f8c1bf07a6)) (q (w 0x280421583d30d8a 0xa344f5893314e2 0x91e0df82470d0e 0xe21e9c0a91799) (w 0xa0c64c8dcb0aea 0x79201cc00101be 0x142c5ca40df833a 0x313407d8406890b))) (q (q (w 0x101e34f8c67050e 0x3332261c1130259 0x19bc68b44c58e12 0x134e3398c6c898f) (w 0xabc175818908a5 0x274a229c5e7055a 0x171c4a944dd837e 0x13c65e7839689bf)) (q (w 0x13d610f84110bfd 0x27542f882070109 0x48c49e408593c2 0x136417e853717de) (w 0x142440b87d5158e 0x81e28482fe8247 0x14f2117c22f0ff1 0x18fa17ec43d02ae))))) (q (q (q (q (w 0x205c3ea85330ede 0x238217fc8150ffe 0x12bc47144fd8956 0x145e36688e68a2b) (w 0x321229fc4af11c1 0x161c64745458eb2 0x2f0c15e45758bce 0x1b6a2d5c9dd13b6)) (q (w 0x14446cf45c589da 0x1afc318c33102b2 0x191e207812c8c7f 0xad42aa84971ca9) (w 0x15c472c45558dc6 0x38f21abc50906ae 0xc2436e4653832a 0x238a33cc6bf0e6e))) (q (q (w 0x19d41d2453f8a7e 0x14240a581468cf7 0x52e31988e0828f 0x27f40a388e501de) (w 0x2204357880d13b6 0x23cc47a88b9037e 0x28720a3c51710b2 0x137446d833103f6)) (q (w 0x3bc63f88e500b6 0x51c2cd88f501b2 0x220445c814b1172 0x16b40cb8ce2828f) (w 0x6fc329824e8297 0x51c440803f11c2 0x16b40a58bf8849f 0x2fe43298c7e8297)))) (q (q (q (w 0x220412788e10b6e 0x2caa0a3c1bf028e 0x22e2127c1fd16ae 0x29147624147828e) (w 0x8ac2e986d88a2f 0xda453385f3044a 0x33946618a87065a 0x113a1b4c7650fea)) (q (w 0x19c01f87bf04ca 0x13ac1ab80d911ea 0x239c27188b902b2 0x115c2cd88e111d2) (w 0x13f447286f3001a 0x23cc0a388eb1102 0x1bca01fc46d10b2 0x51c605846d09fa))) (q (q (w 0x287401f885911e6 0x113e373853c807f 0x278440c878706d1 0x1adc40687eb101e) (w 0x14cc1fc86d886d3 0x312c65e43f989ce 0x14cc4de815707ba 0x138c22b8d0f0b42)) (q (w 0x237447688e30de6 0x203c4f08a3d0a16 0x120c359880d13b6 0x28722e9c85911e6) (w 0x51c47585d308da 0x174e42c88f3148a 0x174c27ec4fd11c9 0x1e9433d82cc8ba7)))))) (q (q (q (q (q (w 0x37e02f80de8be7 0x1e24472800d0a29 0x26ac08780df0be6 0x1c4c136859b11c2) (w 0x22e4474803f11b6 0x220442c88f3028e 0x23943a888f48a2b 0x51c28a86ab0d4a)) (q (w 0x238228ac03f11b6 0x224a319c8b90b8e 0x51c3a888f502e6 0x174c473803f11b6) (w 0x179409346539172 0x13b436e86d905d6 0x22e4136813b10ba 0x239c35f87131102))) (q (q (w 0x238c01f88db0ba6 0x278432988e51b42 0x18cc40689fd101e 0x145442c88f30d62) (w 0x1972093c5d311ce 0x186c72185f91b92 0x148449f83470df6 0x23945cf86cb04be)) (q (w 0x1d9c3ad88810ca6 0x236c389812711ea 0x23842e988e7007e 0x11b425186f2807f) (w 0x23cc0a3803f1816 0x23842e988e710b2 0xfe2e988e70a7e 0x1fda093c3270e41)))) (q (q (q (w 0x4ee57886d90cc2 0x239c01f882d11b1 0x2c0c4f982c2828f 0xb0e41b88330ef6) (w 0x216447981471bb5 0x14562848e0e828f 0x100c11083671b01 0x65c3f185470052)) (q (w 0x2b7a014c26d0bee 0x376c47944038e12 0x3b24475453f90b2 0x10541d6866113ca) (w 0x2174246848909d2 0x9b43848d9b01c6 0x23d401f88d91102 0x276c4738507028e))) (q (q (w 0x2d222a3c8b90a7e 0x11cc23883af003a 0x12d447184571696 0x1f3c6a48a3d11c2) (w 0x276c3a183db0a66 0x236442c88f30a7e 0x23c421b8507007e 0x138c50e43af91ce)) (q (w 0x239c2a383af07b7 0xebc2f188da875f 0x14fc473803f11b2 0x14fe3848094875f) (w 0x236a1edc3db11cd 0x115c50e454793e2 0x220429f885d1bae 0xf6c0a388f51172))))) (q (q (q (q (w 0x239c01f88d901c6 0x239c01f88d90a8e 0x18d409d414787b6 0x27843e685330876) (w 0x35dc3de89db147a 0x23642d184b511c6 0x239c42c88f3007e 0x51c47883db075e)) (q (w 0x1bca01fc79111c2 0x2164241803f096a 0x1aca01fc4fd11c2 0x87c60b413b9aae) (w 0x9b42d984c4828f 0xf6e01e81ca875f 0x65c27ec1dd03ca 0xfa2a3c2650b7a))) (q (q (w 0x554565403f9c66 0xfac69045d38652 0x2b60568e9a8bf3 0x21a230dcbbd1759) (w 0x37ba319c9771946 0x325a31ac28b017e 0xaa2329c985177a 0x194c4e7819301fe)) (q (w 0x13a40a6831f1132 0x5944348355157e 0x350233eca8f14ee 0x137c31986551052) (w 0x2614327861d09fe 0x1fc27489651a16 0x5340b98abf06ca 0x21a4175826d06aa)))) (q (q (q (w 0x19f444c87bb0626 0x1b3661d89528c67 0x19f43dd86331616 0x167c4bd46339132) (w 0xbac1858bef14f2 0x186e522861a8cfb 0xedc21a8af31091 0x194c3388b2f02ae)) (q (w 0x11418f87c31202 0xdd457a897b058e 0x5942cf8a0902fa 0x186c434893d0192) (w 0x171c56e867d177a 0x25f44a9806715ca 0x261413683550526 0x138c38789830e12))) (q (q (w 0x1c4c4bb807f12ca 0x1eac0f243b78c66 0x25e42cb819b0b7a 0x278a1dbc26d076e) (w 0x195432d85e5086a 0x1c2417587bb0c3a 0x2cc434c89c08c37 0x14ec1018b228c67)) (q (w 0x32e45678a5b1c96 0x27f43ea86df072a 0x206440688170f0e 0xe56198815914ce) (w 0x381a329ca89007d 0x334c5f4467d816a 0x1eec01f46cf86f6 0x1b7e63c86b48db7))))))) (q (q (q (q (q (q (w 0x2dca373ce8b007d 0x169c2bb43fb87f6 0x138c43346f38a9a 0x52c39f46fb89d2) (w 0xfa0a5c1bf1c9a 0xa1c7174721938e 0x2cec3308b148e7f 0x14f43e78a3d060a)) (q (w 0x3ec485474389c6 0x30c5f58691080e 0x1c3c50880a91de6 0x12fc4488aa90d3e) (w 0x1a442038cba8ea3 0x1a7c38780c317d6 0x2a6413c8668880f 0x275c28589c901b2))) (q (q (w 0x20a4203803f15d6 0x11cc3d78abb13b6 0x224455488650ea2 0x138c25f895f08ae) (w 0x28443568a1b155a 0x366c77987e0880f 0x210c136877313ae 0x12fc4af870f1122)) (q (w 0x2ab45088a1b09c6 0x30c42146698d5a 0x19a625f895f0cd2 0x275a3a8c2851389) (w 0x19a434d87598ee6 0x19a650886ad155a 0x12fc334840711f9 0x81e1038308880f)))) (q (q (q (w 0x11ca2fcc5250bf1 0x1afc3db466989c6 0xd1c2c589628eb7 0x72e11d81ca8ecf) (w 0x3a6a11dc5091441 0xc0c1798231006e 0x313c05780b71b3e 0x2d4435f8d091cb2)) (q (w 0x138c22b85090476 0xc4c37d8d088ed3 0x2a3c461476b85d6 0x156463e89988edf) (w 0x179451e8479071e 0x29d45c8880f0312 0x25c23c4c4e30d66 0x128c4c0800d095e))) (q (q (w 0x15641fe8d308f23 0x278473380990dc2 0x198440780b71b6a 0x138c55086b30e4a) (w 0x12d44b8479584f6 0x26d44af87950f6f 0x12d44af47b9880e 0x372c16e80028f7f)) (q (w 0x12ac06c8981057e 0x1e2408280af016e 0x26a44af88d3181a 0xc1443a816504f6) (w 0x276c40c877b0f72 0x1efc4b886b3101a 0x2d22001c407136a 0xff400f85590066))))) (q (q (q (q (w 0x2e4423c866b08b6 0x2f40638a750cd2 0x203c51e84e30152 0x156469840338d66) (w 0x29d45c88479003e 0x116e359880f147a 0x1efc4b880330005 0x26d43dc830510ea)) (q (w 0x8b41784003880e 0x8b613d89f5057e 0x257c00184bb131d 0xbc63c889b48007) (w 0x21423c4c95f080e 0x5340ab87471702 0x142c3b98c4f136e 0x115c27182b5184a))) (q (q (w 0x2b745618a790616 0x3c4698c0d0ca2 0x263c001803f12be 0x2604000859b0f12) (w 0x257c3db8407136a 0x1e2620b853c8007 0x37141d4840b19f9 0x257a1d4c2a9005e)) (q (w 0xe001840b8956 0x7f43a38b5705d1 0x166c1a08c768f23 0x1f4456386af11a6) (w 0x260428584e90a6e 0x5344da89990956 0x1ee60b28875007e 0x1eda328c0670ca1)))) (q (q (q (w 0x27446687bf8002 0x1aac31947c3807e 0x87432887c31302 0xfc4da800f0f72) (w 0x1ee65e8841a8c67 0x24344c7863312bd 0x19aa319c4070006 0x142c51047c3851e)) (q (w 0x263c05a84ab1302 0x1edc0b28875029a 0x1eda319c95f0c66 0x97442881570ed2) (w 0x1b8c38a858b10ea 0x263c4a389a9001e 0x25c23f0c4ab1302 0x142c06c84b514b2))) (q (q (w 0x23323fac4ab1302 0x253c33581bd038a 0x422b8b4710ea 0x1edc25589810a16) (w 0x1fd454c8dfd051e 0x101c4da87e1136e 0x263c001890d12be 0x3bf446947b78c66)) (q (w 0x3c38a8c470f76 0xd0456147e1989a 0x1efc3fac59b1196 0x39c4c0866b1662) (w 0xfc3f084ab01d6 0x101c4da86330f6e 0xe001890d12be 0xa319c0e70cd5)))))) (q (q (q (q (q (w 0xbc6203895f05e2 0x17fa3dbcd8f115d 0x9a4150440d881a 0x261400689748543) (w 0x21a400688668f7f 0x33ec0068e408fc3 0xf401d82c88ff3 0x20b62e388c69013)) (q (w 0x20ee4bd800d12d5 0xdec6b78215021d 0x9b42d98efd037e 0x21762368a3090b3) (w 0x118401f487b8a5e 0x34253895288c3 0x12ec43d89511103 0x2226188846090f7))) (q (q (w 0x258c450c511192d 0xddc0a6831f068e 0x222443284e506fa 0x2192134c86504d2) (w 0x30b42e7446188c2 0x186c0f987b501ee 0x342c4b186a51532 0xa1c5f5814d06de)) (q (w 0x2194272889108c2 0x9a4087876f05d6 0x115c6eb40f79122 0x364077895308c3) (w 0x16c1c445cf89ca 0x16cc26e81f700da 0x2cd413488c30daa 0x2fc467441f79122)))) (q (q (q (w 0x11b4166831f0052 0x224435587a51752 0x2fc41828ad884d3 0xa1c1d2803f1de6) (w 0x186e43288910cea 0x186c166855b04d1 0x7dc43284e50f4a 0x2baa134c8c30d56)) (q (w 0x230c04d8b3b16c6 0x9a44a9800108ae 0x7dc07b870912c6 0x130204dc8650b9e) (w 0xa45f840f788da 0xc7c2888bff0b36 0x1e945d88ba906ea 0x2d14384896304da))) (q (q (w 0xfca014c89102ca 0x14dc1fc81350272 0x1afc2888bff0d8e 0x205c3ea880d13fa) (w 0x203c4f08737041a 0x1340fbc4e30d5e 0x3bc01488c2809b 0x26c23680f70d56)) (q (w 0x24b4026402992aa 0x5945a2870912c6 0x13644889550136 0x1b436a86d109b9) (w 0xa4026859b1186 0x101c04d8165168a 0x21ec4aa889105e2 0x137403686d08053))))) (q (q (q (q (w 0x224442c86d50b66 0x7a2026c2f11186 0x162c432406d85be 0x326a07bc1650137) (w 0x33640f484ff0b36 0x224407b8963068e 0x5bc422816510ca 0x1eec1b28bec84d3)) (q (w 0xfa16fc2870e06 0xbc402682df04d2 0x254443d89551122 0x1d9c4aa404d8052) (w 0x17ca134c16510ca 0x230c5f88dd701b2 0x142c17c8d5f0cc2 0x1284274889112a6))) (q (q (w 0x9a407b89630d4a 0x594432814d12aa 0xfc03f88c281ef 0x3de4a880f704d3) (w 0x7b2134c26912a1 0x2ef4246848908be 0x1ed4077801912a6 0x2ec216fc95b01b2)) (q (w 0x276c43282df0f4a 0x203427384e909b2 0x258c44886af17de 0x1ed41e442df85d6) (w 0x2194065830d0716 0x1a4c44884d509d2 0x27142b88a2a861b 0x207c4ed89fd1d02)))) (q (q (q (w 0x2fc418686dd1a12 0x254c28482df0b36 0x25641ba82eb0942 0x224c4b186bf04da) (w 0x33d43988a8685bf 0x104c26c807b80f6 0x41c08a85370292 0x2114053847f02ae)) (q (w 0x184416380710f96 0x35bc11081e5004a 0x1f8c2fb867f0d0a 0x1a4c1d28ee7032e) (w 0x166c5f88be30a56 0x35cc1fc86af0942 0x1d2c4f08ac70faa 0x20cc41a80cb062a))) (q (q (w 0x1ba443288371062 0xd140ff85111aca 0x1afc16f831f021e 0x230c136889312c6) (w 0x254402680f704d2 0x24b444882f10052 0xa643d895512b6 0x742026cd03007d)) (q (w 0xfe409a40f78f72 0x27844fe87d50e6e 0x203c40688170246 0x2fbc357830705ea) (w 0x90208ac4e90d7e 0x5f46434123833e 0x219c0b28e7b0626 0x135427184e914de))))))))) (q (q (q (q (q (q (q (q (w 0x399441f4135807e 0x2fba110c14d02fa 0x18b2134cbff0dda 0x9146c384311842) (w 0x51c134859b0cae 0x9c42268dcf0122 0x334064810109f6 0x4d4694814d0442)) (q (w 0x1b8c1438bbd096a 0xa4203803f0956 0xdd2048c2f110f6 0x6dc16387bb01f6) (w 0x406136800f1876 0x37b400b84e308c1 0x39c07580d90d32 0x313c22b88c4826b))) (q (q (w 0xa1c38186fb118e 0x1daa0a3c6e3177a 0x5940a388c7096a 0x88606c84ab029a) (w 0xc4c25a86fb15d1 0x13ea122c6bf05d6 0x43c0a3837504e2 0x4d40048241033e)) (q (w 0x4d6143870301b2 0x1cdc36e82071389 0x1ef459989e1106a 0xeac46386bf091a) (w 0x111c02e85b107b2 0x13e408b81a90392 0x34b426681ef03ea 0xaa426a8c61025a)))) (q (q (q (w 0x32449283a90cda 0x4840078e7b13b2 0x8841228703026a 0x3ac0738bbd0202) (w 0xd54255809101b2 0xa1c014887b05e2 0x202ec6e3007e 0x1944048c96714d2)) (q (w 0x23242e384b50682 0x171c4bf4101913a 0x4060808a34826b 0x350a0a3c1f31191) (w 0x4020cfc26d0b8e 0xa443d82f100ba 0x2f9c6d3405d807e 0x259a080c377151e))) (q (q (w 0x51c08041a98002 0xd1c76584ef17fa 0xa1c44e89930d4a 0x2a2407d8c4c828f) (w 0x1eec0db88d70306 0x54c6b341c98306 0x26145de82079bae 0x13a416486ab01b2)) (q (w 0x22dc43c810f022e 0xc4c18881c917fa 0x51e0a3828705d6 0x235a0e4c7c711ad) (w 0x4d645b810f026a 0x22dc5d780f711ad 0x315c46b42218b36 0x235a0e4c1c90442))))) (q (q (q (q (w 0x270462a8c01033e 0x44c286ab026a 0xa40a38d5b0392 0x402014c2f110f6) (w 0x1c242778bfd07ea 0x51c01486a5068e 0xa1c43d82f100ba 0x139c0f84029807e)) (q (w 0x1c3c382862a80bb 0x15941cf85fc8203 0x16a42a6868d198e 0x19ec1f84135834e) (w 0x2cdc3d686490802 0x365a0a3c54d0b52 0x520cfc1c513a2 0xe3c3f441c588d2))) (q (q (w 0xa8c6ce86430e5e 0xbec271854d0b52 0x28445e9809d007e 0x15342d482a3028e) (w 0x185c38c8d9c8393 0x7241aa852f1b2e 0xb34377871883e3 0x14bc34e80e71b3a)) (q (w 0xa3c2d4854d0546 0x7241aa81f10cd6 0x43616d810c83e3 0x1b245c381750029) (w 0x1a3434e8bc9030e 0x4d40f781eb0a9a 0x17f45b64135813a 0x331c0ce8d9482eb)))) (q (q (q (w 0x11aa110c1f10742 0x1a3411f824f096e 0x70c1d08d930bf6 0x141f083c50b2a) (w 0x3c2a685a90d3a 0x1c11083e50392 0x1ecc412422183e2 0x12b450884e31e12)) (q (w 0x942b28b010bca 0x884586838f19c2 0x153404e803f0d1a 0x1400381c90b52) (w 0x1b120e4c4bf03e2 0x6fc72a810d0aaa 0x7c62d4854d0d1a 0x2c12110cd6b0d89))) (q (q (w 0x51c45e41c98392 0x7242d4854d0546 0x22f2122cb050b72 0x27c45e42df83e2) (w 0xb7a04fc5a90906 0x91404f891b0952 0xfa204fc1c9160a 0xf846cb8b17026a)) (q (w 0x16a42a6810117b6 0x4d66ce8705001e 0x90c5a1819f0789 0x12cc09a81c30c4a) (w 0x91c0a54135893e 0x22d20cfc00f0b52 0x12b42358007097e 0x5d40f781870d16)))))) (q (q (q (q (q (w 0x30bc08083e107d6 0x4d4382809d0d3a 0x36742a682a3033e 0x1062080c68d0b52) (w 0x8640d383e1000a 0x1a746c98cc7161a 0x61e2d4854d0d1a 0x2ef47288d6910f1)) (q (w 0xb14082814d02ca 0x7ac2f28bdb0b2a 0xb401281750aca 0x1a3434e83a1005e) (w 0x1534151809d007e 0x67c6ce87050b52 0xf842c2862a804b 0x61c01288b511be))) (q (q (w 0x1c14007809d097e 0x1534151819f026a 0x40434685a91b3a 0x8fc2178d38804b) (w 0x284401282210b2a 0x3674382819f0202 0x1a741518245013e 0x9658285a90a9a)) (q (w 0x9601284bd1191 0x7c40a5855f0aa5 0x947698147001e 0x1a342a685a9160a) (w 0x38b424b82da804b 0x16d433886751266 0x24cc24b810c805b 0x1bbc165802f8d0e)))) (q (q (q (w 0x33240df869d153a 0xbc164409f8b6a 0x16d40df869d0596 0x25140138056805f) (w 0x3ac26e81e30c82 0x338c36a80fb01fa 0x10c449986871c5a 0x90c66f8bdb1a4e)) (q (w 0x16d40df800f013e 0x15e25f802d005e 0x78c013808b1289 0x3ec07e8ad309ba) (w 0x6fc0078ce30daa 0x10b4210802f0d3a 0x16d40168497078a 0xe22016c047097e))) (q (q (w 0x338a017c00f0daa 0xb45a9802f032a 0x27ac24c80470cfe 0x15c55a859115b6) (w 0x3c34e81bf097e 0x1c140c8402d8b6a 0xb60168b04805f 0x15e360850113cd)) (q (w 0x342a045c4b91185 0xd145f6409f85d6 0x4360ae8b4c8203 0xf0a016c02d1085) (w 0x4d62f389d513c2 0x25520a3cd2d0259 0x1774508414b8952 0x52c3cf897701b2))))) (q (q (q (q (w 0x232442b8993113a 0xfc20bac02d1206 0x10cc13686710cea 0x16bc4648175123a) (w 0x1ef20bac903005a 0x12f40ba41879622 0x646705885e82eb 0x2c1401281bf0571)) (q (w 0x27f474088c6804b 0xbec2718b41103e 0x284420388bd11ae 0x2c14633803f0c5e) (w 0xa8c300887f004a 0xb42d781750ce2 0x67c0128d94833f 0x2892012c02d1b16))) (q (q (w 0x67e01680250e1e 0x67c50884e30c61 0x1c044eb86bf02ea 0x1172012c025005a) (w 0xc14749402d8a02 0x27544f0875482eb 0x2542c6419f8bce 0x1a3c0078705097e)) (q (w 0x221c01f827b005e 0x632017c0250b6a 0xbc3ac418d844a 0x2ab2017ca11004a) (w 0xbe01781a78d5a 0x285427185e90049 0xbc48b8a1108ae 0x963568aad097e)))) (q (q (q (w 0x28f433b8a3313f1 0x37fc30c883105f6 0x138c22b82b511f2 0x70e3c38e24805f) (w 0x367a0e4c0ed0cd5 0x7c6288833d02a6 0x8865778db715a9 0xfa012c0251085)) (q (w 0x2f643be423f9bde 0x91627185e713c2 0x3234123c2eb1cb9 0x52c4bb42a389c6) (w 0xae641788508297 0x2632162c1f110c9 0xa440e242db85da 0xb7e1358d18838b))) (q (q (w 0x32aa176c3291a35 0xa6a17ace0113fe 0x2a9c4f084951872 0x4262f389e10212) (w 0xc1e4ed89fd10e5 0x282c40f843b0a05 0x180c2f3859d179e 0xeca186c6bf0a92)) (q (w 0xc3427385310c76 0x16742a48e010a1a 0xc3630185e70d7e 0xd0622b84e308e1) (w 0xfa093c321024d 0x88401f43138626 0xc865968e008443 0xe2e0d083110555))))))) (q (q (q (q (q (q (w 0xc3618689ff0265 0x1c8c2b685ef0f41 0x1b0405580b11cd6 0x2ba46df86e10cc2) (w 0x1cd413d83051cce 0x2ae40789e11032 0x2c621b85070a65 0x13a40a9850b1a51)) (q (w 0x2ba420a8bd6873f 0x20344ed83050156 0xe7e1cf88c68743 0x23521d2c6b311a9) (w 0x27d21cfc843073e 0x230a09fc141027e 0x12d446143a98956 0x110c1e1c8c50767))) (q (q (w 0x2354359880d13b6 0x155c3fb43c99086 0x278451e8a550db2 0xb7415f43e188ae) (w 0x372c00e83e10cc6 0x41a089f90072 0x28f440c877b09c6 0x1acc40689db101e)) (q (w 0xea41e488c68073 0xb7625a88c4857f 0xe7a1e4c28f1531 0xa3c029439f8752) (w 0x59454c8105129e 0x27e446180a902f6 0x276c4078a3d1176 0x235446386b3101a)))) (q (q (q (w 0xea41cf885b1086 0x14e46b82bf0786 0x231c0bdc4a31185 0x12bc46142bf801a) (w 0x23221cfc0531192 0x210c46a8053057e 0x2322029c39f118a 0x7dc5f7417b82f6)) (q (w 0xfcc54341f789c6 0xcfc09c8319057f 0x14dc29983f9041a 0x1afc39b89c515d2) (w 0x1f5440789e109c6 0x20344fe8a5b102e 0x109209cc5110d66 0x4e416e43198b62))) (q (q (w 0x12ec46488cf117e 0x230c029884311aa 0xe56288839485bb 0x23521cfc5b10fad) (w 0x22c46a43c39086 0xf86229803e8117 0x1c92064c0c9007d 0x17ac4f143f185f6)) (q (w 0xa2c01f43f38876 0x1b0426c8b4e8517 0x353c1008f0c8803 0x80617b84f706c2) (w 0xfa0c9c193007d 0xaac01f441393b2 0xabe157803e8557 0xfa20ac9c1007d))))) (q (q (q (q (w 0xc2c01f42ad855a 0xc46188803e8617 0xfa068c0d1007d 0xaa401f42b18562) (w 0x10664e1803e8553 0xfa05fc0bf007d 0x33401f40c5818a 0x35e06b803e819b)) (q (w 0xfa210c691007d 0x1a5401f44258d2e 0x6660cc803e8863 0xfa143c287007d) (w 0xc3c01f42898512 0x66e0cd803e861f 0xfa0d0c1a1007d 0xa4c0d541a5834a))) (q (q (w 0xa9e153803e8357 0xfa219cadd007d 0x318c01f444796f2 0x11765cc803e88a7) (w 0xfa230cb1f007d 0x313401f446998ce 0x11c65d0803e88d7 0xfa23fc801007d)) (q (w 0x30c401f44959892 0x126656a803e892f 0xfa24fcc0f007d 0x1bf401f44cd9822) (w 0x13e658d803e89ef 0xfa280caa3007d 0x314c01f40d581aa 0x1436643803e8a07)))) (q (q (q (w 0xfa295cddf007d 0x384401f45539ae2 0x156e441803e8aab 0xfa2c2ce2f007d) (w 0x1cac01f41318262 0x16be72f803e8b53 0xfa2dace39007d 0x165c01f45b99c6a)) (q (w 0x173e504803e8b2f 0xfa03fc07f007d 0x221c01f45ef99e6 0x17f6583803e8bf7) (w 0xfa308cb31007d 0x249401f461796ce 0x186e4d9803e8c33 0xfa315ca03007d))) (q (q (w 0x37d401f462d8c9e 0x7ce0f9803e8c77 0xfa320ce7b007d 0x74401f42b7856e) (w 0xa06140803e83a3 0xfa321cee3007d 0x15e401f46499c56 0x9de13b803e8af3)) (q (w 0xfa326c64d007d 0x1f0401f464f9516 0xe061c0803e8cef 0x122a33dc703007d) (w 0x315c01f448b8526 0x6d60da803e8d1f 0xfa348ccb7007d 0x174401f44818902)))))) (q (q (q (q (q (w 0x1a4e3ab803e8ba3 0xfa277c4ef007d 0xa4c3fd421d843a 0x2e605c803e8d2b) (w 0xfa061c0c3007d 0xa4c2c045778aee 0x27604e803e8527 0xfa0e3c1c7007d)) (q (w 0x131c01f441b8836 0x134e269803e898f 0xfa120c241007d 0x1cfc01f458198de) (w 0x3de07b803e8d2f 0xfa2dfc5bf007d 0x1fd401f43b7876e 0x48e091803e8d3b))) (q (q (w 0xfa31ac635007d 0x1bcc01f46518ca2 0x916122803e8d8b 0xfa151c2a3007d) (w 0x944b5403f8716 0x38c176438b92e6 0x260c0fc89b885db 0x5ae2a6816a83f3)) (q (w 0x1c9c19983390ebd 0x13a405586b28da3 0x141c1d085328157 0x205c2ed87d50156) (w 0x23e427486b315d2 0x1a2a055c305056a 0x36921d0c6cb0512 0x1a2e28682a909aa)))) (q (q (q (w 0x179c34582eb0269 0x28c022866a826b 0xa1c20a82cb0832 0x1a2e00786a50af2) (w 0x10644c18c9f1299 0x167422e802b0d16 0xb2c4d281b7008a 0x15e4143868f082a)) (q (w 0x26d44d6800f0d4a 0xa2418782b08833 0x1a2e2668568861f 0x11da1f9c4e707e5) (w 0x382a23bcccf16ca 0x287c700468f8cc2 0x1bb617889268dab 0x2ac2377c39b12c9))) (q (q (w 0x32240cf8cb3003e 0x194a0cfc5e713c2 0x149437a46f382de 0x116a37ac6a30d92) (w 0x116e51e8b91192a 0x260237ec7e110ed 0x2be2380c8c7076e 0x3a0c082470382a6)) (q (w 0xc540a381368e4b 0x16ec2b1414783de 0x19aa1ccc3990bea 0xf6408280470146) (w 0x1c9e01380748ac7 0x11aa395c4e31469 0x138c31f472f8d32 0x1d3239fc9650c7f))))) (q (q (q (q (w 0x1cd40e18b19024e 0x62414f4127816e 0xf9422882368387 0x31c037812f07d6) (w 0x160b18007000a 0x1d0a003c4e30619 0x11bc72e412f82ba 0xc3627183f105f6)) (q (w 0x1d1c1548193118d 0xc1404c8a4e88a3 0x254a237caad09d2 0x1f5417e884900c6) (w 0x135408286b3102e 0x21a40a38137194e 0x1c244bb898108de 0x2a9410b837d0e16))) (q (q (w 0x11441a187470312 0xbf4424446f955a 0x2c940d681db00c2 0x206440b877b0faa) (w 0x98429f89810d66 0x1d1c18f8899118e 0x12d44a94743955a 0x1cac3aac9650e9b)) (q (w 0x25dc23784510e86 0x9ec149446f946e 0x11bc3a6c74d0e87 0x65c4bc445188a2) (w 0x2a542cd85a303ca 0x1eac38483051302 0x2ab444c8ed104c2 0x32c0608869118e)))) (q (q (q (w 0x1144054874701a2 0x9843d581da88df 0x1dec59281ad118e 0x29d405e88190312) (w 0x1d1c18f87430d66 0x2ab423784510152 0x10d421e8aec8e87 0x76c2cd80431af2)) (q (w 0x64c13087ab0866 0x13940a988c7155a 0x16fc05f88691302 0x25dc3a180c90ca6) (w 0x11442378965146e 0x1d32021c7471132 0xd2402186db062a 0x1d52021c8990e8e))) (q (q (w 0x2ec454a8869016a 0x2ab444c82eb0db6 0x260439582fc862b 0x205c3ea84b512ca) (w 0x21244a98aad0d62 0xdd4385826b12ee 0x10c201831506f2 0x2a456c4315930a)) (q (w 0x1bec4b289790c56 0x2264189807f0ca2 0xd264bb82eb155a 0x2dc73386c30459) (w 0x3643958aa1015e 0x12d4082877b12ca 0x1ac40548819101e 0x25ec1a4827b152a)))))))) (q (q (q (q (q (q (q (w 0x24d44be8a7900ce 0x254c4bb82eb155a 0x95c1bd83750e16 0x260418a81eb03ea) (w 0x8b64c280430806 0xbf40d681791091 0x1f540be80d91776 0x206440b80330ef6)) (q (w 0xa4c359872b12ee 0x12d413d8965146e 0x254c4bc80670ca2 0x2604116859b0b46) (w 0x2ab435688990806 0x10e46389850086 0x66c266880312a5 0x231a0bcc8c701a2))) (q (q (w 0x2dfc533422d8a56 0x240413c83290576 0x66c0e880510556 0x1acc40c877b0862) (w 0x21a40a885bf155a 0xbac463822d0192 0xc561ca86b2845b 0x21a21a4c28b0559)) (q (w 0x5340a881050192 0x8b45328aac872b 0x100e2cb87ab072a 0xca44808287152d) (w 0x2e143c28985063e 0x100c12481e50b36 0x66c1168aad072a 0x3d21cac5970f56)))) (q (q (q (w 0xd62201c5bf0b72 0x9242cd83291592 0x3ac0ed81e11202 0x1eac1ca8403008a) (w 0x8b4556819b0b2e 0x19444634045918e 0x28dc35688990982 0x11448d8aad02f2)) (q (w 0x5340b284ca808b 0x7a403684ff0b36 0x2ab4384889919b2 0x28d2036c347146a) (w 0x33ea0bccaad1a2a 0x335449f86c90542 0x254c4168e2102f2 0x1c2444c836f09d2))) (q (q (w 0x21a40a68981146a 0x1eda0bcc91b02ca 0x37c34c422d951e 0x231c4a989790be6) (w 0xdbc0bc859b0b3e 0x1b4116897b155a 0x260438483470d4a 0x1b3a06fc8991236)) (q (w 0x1a9403680df1126 0x246c3848899068e 0x1b8c021406d9302 0x17940ba40df9202) (w 0xebc5ee8175886a 0x5e61db826d0e12 0x2c945dd80db0da1 0x122c2ae81ad0316))))) (q (q (q (q (w 0x331426f86550bca 0x1cd44ea87eb053a 0x2064407880d0ef6 0x25e42cf85490d62) (w 0x9b4384893512fa 0x25ec55683b704f6 0x2afc0b2886902f2 0x196a0c5c91b029a)) (q (w 0x62c2de865502ea 0x21a455f814d0e12 0x246c1db826d02ca 0x2a3c1758a5082eb) (w 0x151c27e87470312 0xedc13687090b7a 0x21a40bc8901155a 0x62e06f814d02ca))) (q (q (w 0x1fac44b81ad0d99 0x25e42cf86b1101a 0x5d4300861d0316 0x21a4463817912f6) (w 0x37c0a68abf02ca 0x246c556806d1202 0x87c018406d9302 0x217a06fc1a30ad6)) (q (w 0x20e439b4175860a 0x27846a0856682f3 0x68e2368a128317 0x1bda10fc50b1305) (w 0x3874154422d939e 0x87610e82c8853b 0xa8628486031cad 0x276c3f589fb090d)))) (q (q (q (w 0xdbe2838605075a 0x37a208ac5090229 0x144452d43958e0e 0x20cc56383a4875f) (w 0xe964218331138a 0xb761d282dd1179 0xb7402985171179 0x14e1e183b3118a)) (q (w 0x34045417b82f6 0x14c464817b118e 0x293a029c3b3118a 0x3b4082408b861a) (w 0x5641b4404f809e 0x14c006877e82f7 0xecc46283a9118e 0xd44fa40538786))) (q (q (w 0x399c0934035964a 0x1acc13d8819101e 0x5ea093c2fb07e2 0xac20bdc5050a1e) (w 0x250440742b196ee 0x156404c42dd8d62 0x138c17d8f091cba 0xc4c154409993c2)) (q (w 0x2724283803886d3 0x27e440689db163a 0xe6359880f147a 0xaa21d2c25700a5) (w 0xccc4fb43a98332 0xace0b782b28667 0xfdc36b832f1c6d 0x27f430183631c02)))))) (q (q (q (q (q (w 0x203c4f08b5b101a 0x16d4029432f8d7e 0x65e0cb805286c7 0x4221d9c5bd00a5) (w 0x74402943b785f6 0xf0e3608d1c83a3 0xbfa0dfc1bf00a5 0x138c5c842ff96ae)) (q (w 0xed41488e3a87e3 0x106a1dac747147e 0xfde2d686e716fa 0x1652201c4e311fd) (w 0x14f220dc59114ae 0x211c228c43d02ba 0x1acc330881088df 0x3448044879b6a))) (q (q (w 0x14a245c90311fe 0x17744b944cb80c2 0x137e25384b11306 0x1aca27eced300a5) (w 0x1f40a445058f62 0x16cc029407d8a3a 0x14762e380528a2f 0x278440c8787089d)) (q (w 0x113e40b87d5101e 0x25922a3c07f00a5 0x212421e85471dd2 0x2afc0b2816f10d2) (w 0x1b42d1814d02e6 0x246c0228979130a 0x1344344559955a 0x18ac39584e912ca)))) (q (q (q (w 0x240451a872f019a 0x2ab4371806d0086 0x13648d804512f2 0x25e455685a30e01) (w 0x4cc380456b808a 0x1abc407872b13c2 0x1144bc8aad0ad6 0x26142ac804c8ad7)) (q (w 0x15ac2a38964809b 0x28d42978355009a 0x15660cc8052809b 0x14a2b5c1e500a5) (w 0x12ac4aa45978752 0x16ce0c980528b5b 0x14a2dec05100a5 0x70402945bf8b82))) (q (q (w 0x17760cd80528b83 0x17ce33886870559 0xda2302c9df10a9 0xa2c15743698192) (w 0xc4409146c1817e 0x1b3667489748247 0x244215ccba50571 0x7dc4b146cf83ee)) (q (w 0x21d40f889b683ef 0x1c0c43246d1921a 0x6960d282408daf 0xba408280a30391) (w 0x29c40ea82890d96 0xea40c989cf06ea 0x324189816506d2 0x38fc37f40a3801e))))) (q (q (q (q (w 0x131c24986db06e2 0x66402d83a9139e 0x3a4076866b0246 0x72600786430d46) (w 0x126c3118627078d 0x352a1e3c6a30dfe 0x472249c4ff09f6 0xd9c24983c709a2)) (q (w 0x119c007830b0db6 0x12ac74b866b0aaa 0xf1e4e7837486cf 0xd9c154819303aa) (w 0x16c030866b09f2 0x1bec0e4810500a2 0x1fc00786430146 0x16242a741c98a5e))) (q (q (w 0x1b2c14486a30742 0x3af4734804a83ab 0x1bfc0ea8685091e 0x46a025c6cb0d46) (w 0x75c02541d58a4a 0x12e14482ab039a 0x126c1df83c10c51 0x75437f804b0ce6)) (q (w 0x1b9c14486cb05d2 0x1a8c1ba8a7104ae 0x1a2401f404b801e 0x1242e5849b0862) (w 0x64c21981db0382 0x1ab43a386f106d6 0xdc4372403f8d46 0xfc02586db054e)))) (q (q (q (w 0x2fc33580ed00a2 0x12ac32181c9019a 0x3a5a01fc0a3001e 0x2b1c357859b0702) (w 0x12e15c853d0fa2 0x35e460d83f71d2d 0xae4007804b0622 0x5bc255814d0097)) (q (w 0x1fc05186fb007e 0x229c5f8403f8a5e 0x340437d86db0926 0x66c379853f02ce) (w 0xfc25581810326 0xaa2051c52f00fe 0x13fc316836501fe 0x53440b87d50a6e))) (q (q (w 0x1bec0c186530d5e 0x2b041b481db0b36 0x13401f826d0146 0x28d4297805300fe) (w 0x4c08186528147 0x12ac05180510f96 0x1340298a35007e 0x1bec2cd84928147)) (q (w 0x1bcc29f8d011582 0x24091819900b6 0x1fc026803f0146 0x2651a852f00a6) (w 0x1bec01fcbef12c5 0x2b041b482eb0b36 0x1fc06681990752 0x1b5c4b140a38a5e))))))) (q (q (w 0x1bec35788170faa 0x14bc03f84ab0307 0x28d40298009009a 0x1afc16288fc8393) (w 0x66c5f8896309ba 0x1bec0e4859b03ca 0x134255826d0012 0x28d4297805300fe)) (w 0x393 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,131956429299824),(2,594278926820349149864434663557),(3,2576145826152975343767179863171138),(4,1148524015972433972),(5,119860593524869),(6,123703179010133),(7,163),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,954846144130785364),(18,2040039),(20,869295341517537332),(21,6235476935654773530676),(22,1540284404982276118),(23,38386973832974677137874972),(25,594258674693077128999063707701),(26,1396149973036736519),(28,20106541052833911133890032682597056516),(31,9371846775897359876156),(33,7896075746245157240887),(34,125908443381812),(37,326706300842949041863398901597354613702688),(38,117660696887348),(39,968361890748178567),(41,168),(43,3984933619668760584224),(44,62871559003799854209179781),(46,314470321470447075263718572076),(54,1148535560240545856),(57,136901412257846),(60,47522051017481406482645613344060481540),(61,4237294051835498385286702475698457062156673039),(62,86442881931259165788028945),(63,1008923427472744500),(64,105565801275548),(66,15385156571807825543213),(67,1008892638194090080),(69,70126146691423138038161461),(70,4543774792309250213739999916032136),(72,69521647352061661985636439),(74,9445881489758484709533),(76,15385039474368149200949),(77,900805695904686133),(78,127008962437172),(79,851250155071701024),(80,954868684588482621),(81,42207877422119911637828620857585180724),(82,15638257893),(85,4464548962834013659165),(86,17613995112392062015314716584002502660),(88,12987016787981905879119),(92,74357940782199408342237236),(93,3099179117818564100100),(95,10000425012),(97,9187586566719794389044),(98,117107988783156),(100,10537312308),(102,10000310324),(104,14295408692),(105,208913585365052),(106,7859114711802325475380),(107,117107988668468),(111,604183958513249633632395526277),(123,70126147015729595846770740),(128,1040437629077045423),(132,126034686127415642110263349),(133,63477573991950504935607605853692813374),(134,4685909895566684561425),(135,869299743725289634),(136,4685981954812272091156),(138,21103948867122305313340033091926130717),(139,74356059173768746019111074),(140,9150598488138068787264),(145,106114483003444),(147,2454434035556905195009824365404213),(149,995401083450130587),(151,3579051200252001624081),(152,990898031430942772),(153,1711437684973281372),(154,567628874429846228841137721692465712758820),(156,4686017988557764468802),(157,544988887534706720),(159,479169082663947104936486371586224104579105),(160,106389936706580898820784191),(162,32040223861371028388487172),(163,58337054090517623159799948),(165,136904230830166),(176,702640713217089569),(179,9408924951217557569705),(181,9003051565391755378821),(182,1085493418036633764),(184,4464621008333423632416),(186,819740898182479925),(187,15089819494550180372486),(188,69827109421148),(189,164715276931868145787161338650955530911809),(190,614085967227608355171910992020),(191,12987016787981436035104),(193,76774611865821900945817697),(194,14295523380),(195,188574432198716),(197,126039077015507370509041724),(198,4828255632155160073100154185134072239816581159),(199,1315079681447600132),(200,55011880726109111991148598),(201,95119098552372),(203,15369347237),(204,92919806599220),(205,125905424130100),(207,69288301455048676640336110339102179357),(208,125905692565556),(209,1745016),(210,125906698936372),(211,2039894),(212,8265096174670315257943),(213,1026915284114505781),(217,32039153918684608174850087),(218,761194658420269108),(223,15503646887),(225,6087839922223141265428),(226,74357940935334443680751763),(227,4888650045273899197649841059971124),(228,72844901777630176444334132),(229,1035932929870848134),(231,74357830281905344559308966),(232,125906699345972),(233,69825498456117),(243,18611342099260499994968268333807779889),(244,77077913376038257987870882),(246,262474421489161483201370275844),(248,4686022487209253724189),(249,74356059200793092361044020),(251,76774168788151172441219138),(252,9372062999811999072341),(253,572004987136622614),(254,102266259734690),(256,940931155286197499954991570976),(258,14020966714974589665325),(259,29319919527919613382991894),(261,13577312602188096577573),(265,9445818464106941382829),(270,69218124440399974285623348),(271,1117010363385913439),(272,77380661164097658315481140),(276,80273342496881),(278,633902378359595186576185196706),(279,13540410107939457957927),(281,631425288912419899384035377314),(282,105016045478050),(283,62871743399174749788635270),(285,4685909891720541372436),(286,1697924136976261173),(287,1121499673254854708),(288,103365099954228),(290,1032486727188765481096786386996),(291,1878104954972577860),(295,5172618633494152180603390147264674),(302,77378373722796522057474193),(303,1085473625552068770),(307,869296994543485073),(308,477898053803749957061915164764),(313,279808000370424893023302664236),(315,783716505988866100),(318,169328750534692),(319,1387144423049437204),(320,77077322904553426873745460),(321,1396163716931960851),(322,14130777974245820211287),(323,12282388532),(324,12550823988),(325,12013690932),(329,7896161312436369399858),(330,1121528809709158545),(334,8855504620653464682548),(335,3394583748519789887508),(336,38387564200849228763422752),(337,126034354072509317433032756),(338,572023680109568055),(339,103914923008052),(340,103365100077108),(341,1098981675118133300),(342,1098981675118002228),(343,1098976176620339252),(344,6896623436806820511134950149881908),(345,7674750864302959370382),(347,1040432130981806132),(348,1080973871396167761),(351,567608602201826483319018039991449652920346),(352,435612606965043340591911241923478046261254),(353,115758115607833857006813206),(356,104465886920854),(360,127005875388551),(361,8560329705974398378119),(362,3579060210201981804573),(364,631424986976031819071848169606),(365,2150187977402386592745276683116550),(366,544992735221162013),(367,9445602263832808628369),(369,1040449723704950919),(371,5030631864864080937448332884230327),(374,391848905400557600),(375,435580207154399965940830382033066233430045),(376,16107708528),(378,4685981958111746572348),(380,549492487161815069),(382,1585329197751697425),(383,34439476009491634409293380849469212009497193218096),(387,124826276821139776546201682),(388,32945590051500394952376348),(389,106115557187636),(390,126039077015452939381645365),(391,9002853371271070253108),(392,106115557072948),(393,106115556941876),(394,4686017988557764313153),(395,436896998315450397),(396,8892402627247341117606),(398,933445177480570522626735751197),(400,38387564200849228897681488),(407,7646782891502723818705830657146945),(409,1396163717200535605),(413,314473646274736963223181254703),(416,1531277205459083332),(420,1098981673104728116),(423,544971292596895776),(424,136898996650116),(427,314468508081717650022696755232),(431,1000352269977598010409617891360),(433,125906363514932),(436,106113879220276),(438,8264965586775809491040),(439,124825760307802113252712527),(449,67),(450,33854018585804027250196524),(451,887298196832829572),(452,896305396087570564),(453,116556286443604),(454,124804368744580),(458,1148550411231813822),(459,1459221259950268420),(460,9003096601389707141321),(461,8523538487),(463,9408924972110761762992),(466,12953460911),(467,1026932878649892996),(468,846769648611401780),(471,210015244525627),(473,16175145189),(474,347126566557031220971856716690849141072019),(475,126034686127415642110304309),(476,1008885487811174433),(481,208913316880444),(482,963883583378350214),(483,77076142290418560287391904),(484,1148524020133707923),(485,4464621029776719274001),(488,1711434934314868765),(489,87970057216021),(493,1035927981531652233),(494,544997133670604885),(495,15053020595190753755202),(496,604168541830983634356594769972),(497,923326993851793540),(499,118210252169382),(500,932334193106534532),(502,12618969115633971109943),(503,986377388634980484),(504,544994935049986068),(505,508960089374687264),(506,135252682399907),(507,69823915560819891239141428),(508,14021110830164813267021),(509,208915397189701),(511,113945944431076972180258869),(512,436900847008841760),(513,954863183070994486),(514,9445818464106941358256),(515,16711688304),(517,16107888752),(518,130307430523052),(521,1098984423897145396),(522,1107989974219931700),(524,347129225195458007138390291483175412211764),(525,5172623585556725316543522345894022),(528,16712114228),(529,1153061706366836926),(530,16443416628),(531,7637744768020833730696),(532,1751958533525987372),(536,16443547700),(537,8560158540048412770356),(543,13134590744420476813348),(544,831929559901757939104627564577),(545,1540284404713824311),(547,1098981675453677620),(551,7646708608752915729988242083643424),(552,12987016787981905403921),(553,1121499673590530100),(554,15089914069593136472110),(557,8458064420065571161767917276987412),(558,851275997957562420),(560,1121496923536261172),(562,74357940935341591244529842),(564,1153058409375260724),(565,1148524020133707828),(567,871573866038518542193975263261),(568,1098976177224319028),(570,824248351939559476),(571,2190757759856118276640972260999188),(573,314473646385412919117069566022),(574,77078097640790622163222690),(575,73751559406502079957729332),(576,990909030104334388),(578,544988887064944695),(579,544994934714441796),(581,7896161326732369723446),(584,9408965508355027689662),(586,9408663730892552978484),(587,1107986125392363572),(588,77378373754321719448969268),(591,124807187562548),(609,56826413324833400558870668),(610,77077913376038258994585776),(612,1026935627428962436),(613,1187977),(614,124805576818740),(617,116009483796532),(619,1585320401255964704),(621,12986944727088997072925),(623,9150598440303137923094),(624,1585320401323090000),(629,3579082729299630366742),(631,1148524020133584948),(632,940932357349792305212144787460),(633,4482939943200919493154118489407621),(634,15906668685),(635,963868736682508340),(636,1031417233333706804),(637,85771571437601),(638,130857387729079),(640,1098981675453546548),(641,1121500773101920308),(642,544986138151518268),(646,564567155770944674382266662964),(649,1022608294668062850242652594198),(650,4686017983609290891319),(651,16175145191),(652,12987016787982039916561),(654,16175145161),(660,123160269340877),(661,1031427680103465012),(662,1071984270166769830),(668,106389641527148872808505361),(674,262470492258846274375257702404),(675,123159598080052),(677,594281345004011761899538546821),(679,15436906723),(681,77378373745313420347080756),(682,118207835955252),(684,11074052148),(685,81922609545268),(687,8560329705973458854023),(688,631419546256333135290557579426),(689,39881545907619335471650735101381247108),(691,1062977070777794724),(693,127555161325704),(694,6247229765882061438279230744051718),(697,860288146155643045),(698,1010273924179175291839989817410),(699,8892375604550803234868),(700,631407152995700067127346233396),(704,9002835359620735737908),(705,1116992771199787031),(706,117109935079476),(707,208914457829467),(709,69825498357789),(710,954873082634739762),(713,140204444623077),(715,103364026212404),(724,7748326147773932134452),(725,15237402456538739040278),(726,15034146912),(727,959351393092788276),(729,11611185204),(730,1031424931324395572),(732,1031424930988851252),(734,1122439),(735,16712016101),(736,15503515783),(738,4685855836428371886109),(743,135802303709236),(744,1148518521635921972),(745,4464621029774571528209),(748,1040442026653720711),(750,15369281588),(751,1148550411634614491),(752,1711434935388569645),(753,1860039978256965687),(756,3579082729299630366775),(759,7084373966059404263476),(761,124807187431476),(764,77380661402831324217827543),(765,1148554809747972148),(766,959367337286344756),(767,130307430383788),(770,14094456465790796750864),(771,108203030288100962167349295),(772,111225344855152483302383633),(773,36176090920655234754074150310798284891184748314630),(776,125906363392052),(777,60819442221795472521859221434713882694),(779,77077322904563872234111028),(780,8412706195643724701748),(781,1148518521434718260),(783,631419243840446821342454792354),(784,9408884439714182652111),(789,5460781243502124826676),(792,572024229395660865),(793,1080964526017396868),(794,136901815328820),(797,633902377621486702609304911924),(798,604184865318429938479321612437),(799,69825498619969),(800,1031430429486587956),(801,77380661164101506740518964),(803,66800715545543184231907476),(804,72846082535909921343668276),(806,74659729681894429093560372),(807,1098981673708707892),(808,8449514115398290915380),(809,9408924951215812640820),(820,1531277205324840980),(821,131951194325124),(827,9002857880369061068852),(828,940872816646150947976446853148),(829,117110606282804),(830,1387155418165714973),(832,42540468476322859470383818767812706438),(837,73753035317174658703458356),(839,436900846472011805),(840,9002812794887784079412),(841,117110606028852),(842,1711473419705212981),(843,117110270623796),(844,100615448461398),(846,72543961761470703555387444),(864,134151425646644),(866,1085494519158644788),(867,1720444882952626235),(870,76774611510008941470449726),(871,628928550546346138807181000758),(872,628946082221467528849110343772),(873,544971292596912164),(874,4686017992406525075550),(877,869298643609600052),(879,4464580474287509905446),(882,792729753027379335),(883,1031430430090666036),(885,103374594981762691779411975),(886,16107044928),(887,963886877013344311),(889,9408924951215812517940),(890,1153061708313092311),(893,116558702321757),(894,9150598488138068492316),(907,34155733464323475093594165),(910,1751936540138848260),(911,4685855845775093276701),(912,9408969986661927780404),(913,1787965337157812228),(914,74959304481358209885454456),(915,918828893057712269),(916,29319919527918515348176916),(917,6241828949),(918,1878051627853185084),(920,208914457518133),(921,1535786852735688733),(922,3547445),(924,628947897750361596845895303334),(925,2400525),(926,7121298999746992775313),(927,7896161296494189264961),(928,262462330902642123870004674578),(930,436896998315532343),(931,140200686117036),(932,3547421),(933,3547423),(935,5571353610007513546817),(936,38387195256960555451867198),(937,876630),(941,572016532612694076),(942,1783483730447679532),(943,1819512527466643500),(944,1842030525603495980),(946,14942340130748496445506),(948,314468810091766587698415312928),(950,139654687866964),(952,1026930671908069381),(953,69824827531319),(955,38387896201690914952200230),(956,102266125434927),(957,3547447),(958,126034686127415642915774500),(961,9445818459157327061168),(962,4464580475937247166496),(963,3547457),(964,12986944729288356257824),(966,11806425149670295044141),(967,14647106643980540108804),(968,631407757643117854173751951514),(970,36574138550910940600524853),(971,453124442237842974866498371671),(972,3318097),(974,6715263423305535332406),(977,1878068121400131634),(978,869295345141883030),(979,140198672515126),(980,8227797349361487675424),(986,109963444936836),(991,9371959417022582866041),(993,1080964527896445060),(996,1026900988382969956),(997,109960961769604),(1001,34156213156237184156049425),(1002,3514721),(1004,16711942240),(1005,954843394345042004),(1006,864771401797632064),(1007,1143994578694602878),(1010,3449189),(1011,1873550777474801729),(1013,3383655),(1014,1153058410315161769),(1015,4021840605965778468868),(1016,9371648620261259255829),(1020,68010121097625910757654649),(1022,4538408008819061309486),(1023,3481969),(1026,9003096602489420095689),(1027,963850593599782998),(1028,104465886683271),(1029,819735405523927094),(1033,1035908187637710950),(1037,1008886589873487968),(1038,1603343596663906372),(1040,1540314091997552725),(1041,657604719426961424),(1053,8486515701484524347494),(1054,1040435979809554582),(1063,5172482445580949881309593787973768),(1070,1744992),(1073,4169455102501000355844),(1085,1843321),(1086,14647097636781151133702),(1088,123708480888917),(1090,9445602257236074447005),(1093,864791743903596608),(1094,4686017988008411324498),(1095,13208413748962578186278),(1099,13208413752811003355174),(1101,1843320),(1103,6937217986827230880150140731670550),(1104,572010485164523552),(1105,968374537145360519),(1106,8486529200182671515712),(1108,77380661380303427321823394),(1112,229254953082957),(1114,4949502224636011730339409711136900),(1120,1117012568181407864),(1125,1080989266169765993),(1128,6752310062980900307046),(1143,1711434935388610605),(1148,1491011),(1149,1116993323036344440),(1162,1396163717603188786),(1175,544971293200875537),(1179,9445881521099398504543),(1181,69824827285557),(1185,77380144857964065217847501),(1188,1148554810553671849),(1190,1116972980930379896),(1198,208914457567291),(1207,905303798443966550),(1227,4203856546495656648142715130291400734453121068),(1232,860254053643714577),(1239,9076667379610442629270),(1245,4990069519723467428909853051265186),(1246,12618036870511105556559),(1247,8855473083358559150134),(1252,1540282755446382614),(1253,6383316631413488566420),(1254,9408924972660719100111),(1255,1148524020670759074),(1258,3416421),(1259,17047691390),(1261,3383639),(1263,210015244525623),(1264,3416445),(1265,3984933619668022165536),(1268,4501460470880117825568),(1269,1071984270166614182),(1270,14905541226988472623148),(1273,1540282755446104086),(1274,1396149973036736534),(1275,1396163717401862197),(1276,1531277205459083284),(1278,3383679),(1283,1396151622304178214),(1286,13208364209916567396422),(1287,16711843924),(1288,2039892),(1289,983124),(1290,2039904),(1291,16644841592),(1292,16643981408),(1293,983136),(1296,3579091736499086163988),(1297,3468402264857574031380),(1298,16711680064),(1299,8855464099249048592480),(1300,38387896273767753061204000),(1302,15033172052),(1303,1843284),(1304,786516),(1306,786518),(1307,15101247574),(1308,1843286),(1309,108211478896886720404004943),(1310,3416405),(1312,12885590080),(1313,1085494519158989007),(1314,2891897),(1315,29319919527919614859722784),(1317,140200551833772),(1318,1008923424519667808),(1319,3407993),(1321,2793593),(1326,12214501430),(1327,12618716914054838526007),(1328,1720444882952658999),(1329,314470925933311831188466696224),(1331,544971293200875552),(1332,8486529217774857560160),(1333,1585320401457348673),(1334,1112516666678870180),(1335,81919253839900),(1336,869296994543542434),(1337,9371490978331517165623),(1338,544965795038658580),(1340,8523301091694270054569),(1341,1387138925356941332),(1342,109961162686516),(1343,58337681351883070110957725),(1344,1116974629257904180),(1345,1585320400987529281),(1346,1080945831702069300),(1347,262470492037476332793191841836),(1352,1144051201059856437),(1353,5387097861545668386849),(1355,1148522370866495638),(1356,1148524020133937302),(1357,8560329707621518287023),(1359,16712073328),(1360,549505681502937148),(1362,105015844151461),(1363,3416373),(1365,13489864790),(1366,983126),(1367,42539210835689464898702162003615252512),(1369,8560329707622524969126),(1372,1148522920622260386),(1373,3514709),(1376,8892375584755768656008),(1377,1080990369707925609),(1382,3088725),(1384,116010759012502),(1387,38387564191842029642883104),(1389,8781695141205171814550),(1392,6936816843473492813817582807203844),(1393,1035927981732978822),(1395,1531271707766267924),(1397,1711437683899146269),(1402,869298093920936096),(1403,14093884496544566927454),(1406,86321663098964),(1407,8855473069064907989020),(1409,3449175),(1412,544988887064780855),(1413,1153027619224346784),(1415,1071983720276877513),(1417,194071990337596),(1418,4501442453731889610784),(1420,1387141674270367780),(1422,215421516141055859897210675204),(1424,1531270608053313556),(1426,1396149973036736550),(1427,13825794191),(1428,1144000075715584033),(1433,3514711),(1434,8523265057398753345686),(1437,12544222866021097578525),(1445,1540282755446382662),(1446,4685909895566684586013),(1448,38386973855493775927328800),(1451,1148555905367113890),(1452,4501491978483175751712),(1453,1711434936193916973),(1454,945901049773382146248086618167),(1456,4464580493529634537527),(1461,77380144857964065150337196),(1463,131956697792621),(1464,14020912666833674739757),(1466,9408663734191759048854),(1476,869299194305052705),(1477,9150553435095270719608),(1478,1950091627691679780),(1479,6715317451105015078933),(1481,15089945617330784911409),(1483,1396207699544776759),(1485,208913383972924),(1486,4464580486932228972564),(1489,1396220893684228149),(1491,124807321936022),(1492,74356059173766546995822742),(1493,869299193499615293),(1495,9371981942711529709673),(1496,869298643609600157),(1499,1396163717603188774),(1501,1396146124611698710),(1502,139652338819167),(1503,1855536379099578400),(1504,314470321470415540720478142508),(1506,1585320400987488321),(1507,8412417925680926089244),(1508,75566940623001156706558099),(1509,1711427238203236381),(1510,87970863448087),(1511,1711434936194211932),(1520,544997684097597508),(1521,1035937873579024485),(1522,77378373722804218773110941),(1523,9408924972108614082722),(1526,1040435979809603759),(1527,572023680109609020),(1528,1035953272043544681),(1529,4464580491881843572791),(1530,8855464061865653248028),(1531,4464580491881843671062),(1534,1148524020133937318),(1535,572023680109625406),(1537,544983388030165045),(1538,8855473099851636269140),(1539,8892344050210917433480),(1540,9076843046387410083975),(1545,77380661420849018577494191),(1546,631424987049895369756034728126),(1548,572007736049893431),(1549,1080990367828877417),(1551,4464580493531110973495),(1553,210015244443710),(1555,1144019871287713966),(1556,135252212474006),(1561,262474118261451783627883208710),(1565,1085478024068276390),(1569,8855464081656862548032),(1570,108203030288100962368938063),(1573,1711554781082427469),(1575,29319919527919614859411478),(1580,1878063173799215164),(1581,633902378211998707192077582498),(1582,1035913683047817277),(1583,109961632292925),(1584,125355601207437),(1588,14942340133497879494722),(1592,8855464076159304409142),(1593,1026930674324349033),(1594,8855464092651978825812),(1597,109963377123391),(1600,299615645461909786437234368541),(1601,6493974569610130817105),(1604,15385071003414905454628),(1607,123314603042287727034376258),(1608,1008926177124515936),(1609,9150454357554480742416),(1611,4685909895569302077472),(1612,1396163717401862163),(1621,1711437684973281340),(1622,1860038328989442086),(1623,25502244956),(1624,208913383825467),(1625,208913383776285),(1626,7896071221203576725568),(1631,3099395315889445421062),(1632,1396146124343336982),(1633,14020966698481915109408),(1634,886458763716739102561779728391),(1637,886471457437845056170932953120),(1640,13134550210374026240036),(1643,136904298889300),(1646,72846340826363998915141768),(1647,1144046262788145343),(1650,175926223003680),(1651,2150158270771006118244577152737324),(1653,9371815281487770419216),(1654,4464580475936307413021),(1659,9408942992007232037030),(1660,905303798443966548),(1666,118207298977924),(1668,4685909894469454888992),(1671,1585320401457291296),(1672,1585320401457127453),(1679,4501442454831736946748),(1681,572023680512360542),(1682,66498484090639526938181777),(1684,544988887534764064),(1685,544988887400448032),(1686,121508518387858),(1687,1067478469435760772),(1691,11437445232199360462895),(1693,1711429986982141981),(1694,1585320400517718048),(1695,9445602263833949544608),(1698,77078097884011393944461510),(1700,194071923400805),(1701,4464580493531580956704),(1702,544971292731154468),(1704,13872978480700976848980),(1705,12986944728738130567197),(1706,17047396478),(1708,117107787350148),(1709,17046683732),(1711,4464580493531580465181),(1712,4464580493531111112726),(1713,572008835897081916),(1716,3579091735397427052573),(1718,1860038328989687830),(1721,824251651279978631),(1722,77077913376038260135559344),(1724,4464580493531446640672),(1725,114860497194348781022847008),(1726,29319919527919613383016470),(1727,8560194581487600410695),(1729,206716307120229),(1732,28413151353713248545513494),(1734,27649843304),(1736,1396149423549374502),(1740,1080995317645303982),(1741,9445881489758954471581),(1743,38387896215219308503482400),(1750,4686017983609626615888),(1751,13134590746619634556964),(1752,436899197472735254),(1753,69827109437502),(1754,544986138151632964),(1756,9408965510005369061569),(1757,3579082729299831693367),(1758,544969643463712790),(1760,15034130528),(1761,66526963736643),(1763,1441187618577842208),(1765,544983389372465174),(1766,118209782268051),(1768,9445881516150320775343),(1769,1585329197751713809),(1770,113262516625542),(1771,3579082729299630071830),(1772,3579082729299630284829),(1773,3375225),(1774,9408884439714182586569),(1777,9445881521099398504670),(1778,32040223973969267557703684),(1781,109961162424348),(1782,954863736451006548),(1785,122608030015634),(1787,1441205211435032624),(1790,1148524020133838998),(1791,14093884482798926438455),(1793,1044931881915957383),(1794,69827109330999),(1796,572023680713678910),(1797,549492487161913373),(1798,544983388030165042),(1801,4464404832802060869649),(1807,106113677393948),(1811,1107986124788383891),(1827,1144046262788145329),(1829,1585320401457225760),(1830,1040435979809603750),(1832,4685959436814605000736),(1833,1396163716932083750),(1836,4685968444013859741728),(1837,1711437683563700277),(1838,1878054376632254524),(1842,614085967227608350223437562001),(1843,1878051625705553965),(1854,9076667379610442653865),(1856,1720444884026662999),(1857,1116979029250982008),(1863,74357498236005667703169159),(1866,8486529194685113376822),(1867,1080989268317249641),(1883,4464580493531580956701),(1885,113945944521174806136946767),(1890,1585320401457291329),(1891,720662262109503621),(1893,1157565304919687264),(1898,13909236889828251312135),(1899,963883583378350217),(1901,1697904892435685429),(1902,1108003718115508390),(1903,1012748896604056054748563283989),(1912,900805693085753365),(1917,7121168344774156394517),(1919,1441187619047645232),(1922,72845197015620544095158408),(1924,1711427238203236405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721400 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41407480ed0f95 0x28c0e480c902ca 0x14c51a84ab0012 0x144455740a3809a) (w 0x7264b186bf013e 0xb940c189bb17e1 0x17cc1ba819303b2 0x12ac13685cf0552)) (q (w 0x1554009852f00fe 0x258a0c1c0bf09f2 0x40c2558183013e 0x17fc2088136813f) (w 0x35e421a8657081a 0x7f44dd824317e2 0x19c41ba819303b2 0xc4c1b481130cda))) (q (q (w 0x155427c809f0826 0x1f2c00980bf0516 0x16c02884ab04da 0x13402980a30206) (w 0x254204fca350012 0x55c302413783ee 0x20344fe86cd0d9e 0xc7c0878bf10d5e)) (q (w 0xdd40c981d91376 0xda408985cf0be6 0x2fc2aa84f90626 0x27c3e584fb0026) (w 0x1fc255826d0706 0x18402d80510a5e 0x14c00480a30206 0x2542009c04d146a)))) (q (q (q (w 0x134255801309c6 0x28d4297805300fe 0x5942a981308027 0x1c5437d80c90626) (w 0x219204fc4d50a5e 0x27a051c95109ca 0x27e297807f0d5a 0x29c43738e97026d)) (q (w 0x14bc03f800f0706 0xdf40a681c88207 0xfe74b803f05d6 0xdf40a6816f0095) (w 0x4da025c52f00fe 0x12c18883f71836 0x1fc1c18103007e 0x14bc38a809f001e))) (q (q (w 0x2400984ab0d5a 0x2651a804d00a6 0xdf41bc82891549 0x4e0b283690c82) (w 0x125a01fc0bf0691 0x76c029404b81de 0x27e0dd8052809b 0x14a004c0091559)) (q (w 0x3342cb41038a56 0x60e28580088227 0x2b669d8cb30159 0x138c05481830e51) (w 0xafa0c1c00908ae 0xcdc0a1841d0462 0x34244f487cf041a 0x367c5148c4f148e))))) (q (q (q (q (w 0x26b40a68d0f1ca2 0x1afc22b84e31296 0x25ca0a1c9b90a12 0x14245ff41bb8a8e) (w 0x19bc34182ac8393 0x25c437d862a83ab 0x37620ebc96712d2 0x2fd463881d98df6)) (q (w 0x115c000869d144e 0x19946b041d783ae 0x27540be855d01b2 0x168c2f3880f026a) (w 0x2424181891b06 0x3a3c3e4413582ca 0x232c0c983a9076a 0x42cd8ac31d2e))) (q (q (w 0x6a20edc18112d2 0xc00485a3026a 0x173c0b2865303b6 0xaa40c086170be6) (w 0xab4218867b047e 0x64c0b341358012 0x59e1aa86ed00a6 0x4d40b3862f03ad)) (q (w 0xaa40c086170012 0x4d615684310cf6 0x243c23580d91bad 0x6a627184571bb2) (w 0x266c317841911a9 0x64c13583c683b7 0x313c0ab88d510a6 0x115c0ed890f01c6)))) (q (q (q (w 0x21dc0b2850b09c6 0x264415684310352 0x2415481810c2e 0x10415941a9847e) (w 0x39944b0843509ee 0x1f344298c930a66 0x142c62789db02ae 0x243c27180e30886)) (q (w 0x120c69f87051322 0x11b415481810c2e 0xa1c144800908ae 0xb5443b40418352) (w 0x76e22b8991121e 0x273c0fe8c1306ed 0x6840c985cc83ef 0x17ec38284bf03ee))) (q (q (w 0x5940ed81a1804a 0x6a414482870082 0x185c0ea85cf0012 0x10631782a90302) (w 0x68614481810341 0x6a60968d2d0c31 0x7542e781a10375 0x18bc15481810c2e)) (q (w 0x19ec4b942438082 0x1060208243047e 0x1f14059874b00f1 0x243c07184431446) (w 0xddc0ff831f068e 0x142c4d6825f03ee 0x10bc46040798e12 0x316c37b8529099e)))))) (q (q (q (q (q (w 0x1e40f7834305d2 0x1c240b2885310ee 0x25cc27186530de6 0x8fc33d8991136a) (w 0x173c00484830706 0xaa40c0861703aa 0x16cc0fb40798082 0x173c4da81f78e12)) (q (w 0x104154818103aa 0x14a020c0790512 0x1040d082439292 0x7542e780790cea) (w 0xa240fb40418552 0x10409a85cf03aa 0x75a03cc2a90302 0x185c03c807f0a56))) (q (q (w 0xaa40c080410012 0x99c393407980a6 0x37cc1ba812d1396 0x34fc0c086f10a52) (w 0x1d1c10b81468343 0x120c0b281a10dfe 0x185c0ea85cf0012 0xa2c14482a90302)) (q (w 0x1d1a0a3c041026a 0x51c03c41a18b66 0x7de2858966828f 0x8e41ba816500f1) (w 0xa24154818103fa 0x16cc0a38041026a 0x10615481a10552 0x21d435f84e90da1)))) (q (q (q (w 0x256203cc9b7131e 0xa8209ac025097e 0x12fc432815309d2 0x6ea0a3c009026a) (w 0x286c004814703b6 0x264c18b8878828f 0x1e40a389111ab6 0x2b5a0a3c0410012)) (q (w 0x25cc4cd850902a6 0x26444da88771372 0x140411f867b0862 0x1040048147050e) (w 0x51c2a381d6828f 0x1d2081c1030012 0x9c630840f05be 0x154c0f78131025a))) (q (q (w 0x59415480131a7e 0x2bd435c8e028027 0xea433b8a710cd6 0x4c0b282a90302) (w 0x8fc14486350842 0xaa463081a8804f 0x191c098407582ca 0x1ae445a83e5023e)) (q (w 0x1d40d284bf096e 0x8fc31a8289004e 0x1042f987150842 0x9e081801302ca) (w 0x25ca03ac00d12a1 0x120c03a810383f2 0x18cc4d7411f8012 0x47c096c2871ae6))))) (q (q (q (q (w 0x12ec0c983a90962 0x5cc15480410b9e 0x4c601380130e22 0x143408f82870c81) (w 0x1042a084b10976 0x4c4009871102e6 0xfac08d4013804e 0x7f413a82e9046e)) (q (w 0xde41ba8af50a86 0x19ac091810f022e 0x5cc07580fd01ce 0xfac0414117850e) (w 0x29c2a1808f023a 0xf43358d3f00d2 0xb3c01181ef041e 0x45c08289af092e))) (q (q (w 0x1404339843118c2 0x12ec25e811f050e 0x1040ea85cf0962 0x9c0b982a90302) (w 0x19ec08f40138026 0x47a034c041047e 0x34fc388808f8962 0x12ec09680690512)) (q (w 0x5cc00981930752 0x10415485cf004e 0x120c2a384c08027 0x13a40f840278012) (w 0x1afc4878877022f 0x25cc0a1899a8237 0x46c4dc411f9322 0x2ef437d8d9e8237)))) (q (q (q (w 0x30c02941238d7e 0x9e00985cf004e 0x30e029807f12cd 0x244c989030ee6) (w 0xcf407182c2825b 0x5f2098c8ff13be 0x20cc0a68b031042 0x1afc24186e9192e)) (q (w 0x15c41c2414389c6 0x352c10682d7083a 0x34245a8833f023e 0xdd40a68e511cb2) (w 0x115c2718143063e 0x9b403f81ad0262 0x2ef4317852b1876 0x12fc09680090906))) (q (q (w 0x50e0208013004e 0xdc3ae80b30e45 0x83411882d70612 0x2d4462780970baa) (w 0x8ec7288e591a12 0xde2718457192e 0x37520a1c14300a5 0xf641598047085a)) (q (w 0x10d4732806306ea 0x14cc3028ceb071e 0x20d40a681570682 0x2ccc6278a3d0f9a) (w 0x115c2cd87bd13b6 0x4071844308da 0x26e44888d5b09c6 0x120c0968bbd0286))))))) (q (q (q (q (q (q (w 0x9c25f80090c5e 0x23ea0a1c0410026 0x9c4732844d00b2 0x54c0ab887710a6) (w 0x47c4b98bbd006e 0x19ec21889911372 0x50c14385010052 0x18bc241838306aa)) (q (w 0x4c01384bf0012 0x12ec03440278082 0x1c4c3248d3f0512 0x604009802702e6) (w 0x12ec04740138552 0x22441404027897a 0x5cc25d8053004e 0x2424184c1004f))) (q (q (w 0x256c015403788da 0xdc2fd859b00a6 0x2b0c00040378012 0x243288a7903b6) (w 0x12fc18583110626 0x17fa020c053001e 0x10d432c865b0b76 0x110c4ed87cd0a6a)) (q (w 0x37440a684ff0a52 0x273c12f86530c3a 0x22cc48786fb0db6 0xc4c00484831322) (w 0x12fc236830b0622 0x1bec4f140698082 0x19442f284351192 0x18745b586550cb6)))) (q (q (q (w 0x166c18982eb0db6 0xc443a3837b029a 0x1a4000800f04be 0x2423680370082) (w 0xde01380130616 0x35f2020c1851129 0x7dc37d806981c6 0xbac004896711fe)) (q (w 0xdec0a685470626 0x10418889cf004e 0x212a047c013006e 0x47e27d886b029e) (w 0x23c1858a7100a5 0xde00980370082 0x1afc2848b130a71 0x219c4ba88470df6))) (q (q (w 0xc4c17580090a8e 0x13b460c408f8186 0x50e4c9890310d6 0x23c18982eb0012) (w 0x51e0098027006e 0x142468f87730f39 0x1e3c627414f8d7e 0x27e400e875d0a0e)) (q (w 0x397436187fd0bda 0x1f3c58a89e3147a 0x2154228843d02ba 0x53c4d8891110f2) (w 0x23c22b814709c6 0xc4c17580090706 0x1b6c1118037004e 0x21e2047c013001e))))) (q (q (q (q (w 0x358c0a3c9111bb2 0x115c24184e3177a 0x54c09141438286 0x14c03f886712ea) (w 0x126418f8143025a 0x120c007808f02de 0x4c18982eb0012 0x1302047c037004e)) (q (w 0x120c61d807f052a 0x2c2c02981238012 0x1e4138837b06a6 0x9c009830b0626) (w 0x23e0b7808f006e 0xbac68485470df5 0x1a20a7c0090626 0x53c488887909d2))) (q (q (w 0xbac0048483177a 0x47c01b812d0626 0x4c1898027011e 0xbac0a180c2806f) (w 0x240c19e86e30626 0x1a601380130012 0x2622047c0270a8d 0x42d088c907ee)) (q (w 0x2644047896703ae 0x264c38487051d96 0xc4c004889d00d2 0xdc01380130622) (w 0x13e437280f480d3 0x1fc0be81d70336 0x9c18980090906 0x1b6c382837306e2)))) (q (q (q (w 0x4c01b8709001e 0x13a410340c380a6 0x243c43b850b01c6 0xbac00487050186) (w 0x1a400980370626 0x23fc35f81f08187 0x3d637d897510ce 0x1dcc4fe8af7120d)) (q (w 0x51c35f86dd103e 0x23c37d80f508ae 0xbac3178715004a 0x4c01b80270626) (w 0x120c03480c3177a 0x1c3c08d408f8012 0x4c189808f00f2 0x30c0348037004e))) (q (q (w 0x207c6b6813080f3 0x1afc09186dd035a 0x3646be8b2909f6 0x14c03f817d0df6) (w 0x2ef403c86ad0e2a 0x2424180690186 0xdcc013831305d6 0xaa013c013006e)) (q (w 0x29a201bc001135a 0x42cd88c901ee 0x7cc0294069913a 0x40403489910d3e) (w 0x2444e89670db6 0x1a601382870026 0x19b434f858111f5 0x1b6c0298e7d0f4a)))))) (q (q (q (q (q (w 0x9c143801308ea 0x1a74317802880f3 0x25d435281f280ff 0x1fc0008bef0082) (w 0x4c17580090b6a 0x1bec03c8053004e 0x151c009831300d2 0x1c2c321863a80d3)) (q (w 0x23e258806880ff 0x23c4b4851b05e9 0x1e4006801305d6 0x9c1b1800900d2) (w 0x23c4b5897112ea 0x1b6c324810100fe 0x5cc03c800d0082 0x4c013828700d2))) (q (q (w 0x12ec53e40138012 0x285c0098009001a 0x54c11d4027897a 0x21dc540846b1372) (w 0x2401488fb1322 0x4c06480cd0152 0x276c2214029880e 0x264448789f90f5e)) (q (w 0xa420380130152 0x3ada034c009004e 0x25a40fb86fb0b3e 0x245408a6f12ce) (w 0x194401380d10192 0x14c0078013080e 0x3a543b98bae80f3 0x1e4034803702ce)))) (q (q (q (w 0xa42e38ac1054e 0x241aa84070dda 0x19c013856f0026 0x1a600780530ca2) (w 0xda03cc5a10001 0x266a03fc009097e 0x1e403f859d097e 0x3c02986510012)) (q (w 0x181c47f407f80d2 0x25d469d84ef033e 0x203418e89e10fd6 0x12fc5408d83101e) (w 0x25a437d859d0a92 0x1fc537896712da 0x14c32880690452 0x34406480cd0706))) (q (q (w 0x9c0078013017e 0x1fe0098a7d00d3 0x2114047c7cf08a1 0x28c5908221147a) (w 0x2a46f5896312aa 0x3c00980d10192 0x24034807f08ae 0x4444aa40c3804e)) (q (w 0x4c05480c301eb 0x9c004806900fe 0x1c1407a89628187 0x3d407f80c281eb) (w 0x1a401380130152 0x9e203800900fe 0x230c028819b1581 0x42cd8c1b17e2))))) (q (q (q (q (w 0x33400489610f96 0x1a42b78013017e 0x2132013c02700fe 0x2c841358a3d011e) (w 0x21b44c38e0309ca 0x32405483f70382 0x10cc00684570026 0x146004805300a2)) (q (w 0x14460d86511329 0x19ac00185a300a6 0x4c05f80cd001e 0x24006859b004e) (w 0x21bc0ec89068007 0x4c06880c91312 0x18bc0148457004e 0x30ea028c009001a))) (q (q (w 0x1fe02980698382 0x23f2028c00300a2 0x37ac4aa80a31bb2 0x4c06880c900a2) (w 0xc317802908ae 0x202a028c009001a 0x14440d801703b2 0x34001862f0052)) (q (w 0x2fc06880c9019a 0xe00484570026 0x286c429843d0305 0x1764034826b136a) (w 0x4c05f80cd129a 0xc0298027134a 0xb42001c00312c2 0xdc0294029850e)))) (q (q (q (w 0x11ba001c0090006 0x17644b4826b1a92 0x32437d80530ca2 0x25ac020855b14de) (w 0xc4b380270716 0x29f425d801301a2 0x4a004c0130006 0x2a1403f800314fa)) (q (w 0xc2ad896b0012 0xe013801301a2 0xc0128959097e 0x1ccc2394003804e) (w 0x254778886516de 0xc00787ed097e 0x101c317869b0e0a 0x115c50a84e300a6))) (q (q (w 0x1e4c27883408013 0x10ec0bb8a3d13c2 0x2bdc19083b11062 0x1afc271845708f6) (w 0x4d408880b70a12 0x2400189d70706 0x1ab45568a15080e 0x23f2004c4b7141e)) (q (w 0x17240294013896a 0xc1427486e0804f 0x1060f08052806f 0x149c310867f1b71) (w 0x14c0338ac080a3 0x1d1c30a86550432 0x25545f387090b62 0x108c6484069913a)))))))) (q (q (q (q (q (q (q (w 0x22745f38405098a 0x1a8403486f70d92 0x1a628b87090c2a 0x1fe3bd818d1649) (w 0x2ea047c0ef0929 0x2566de80350036 0x1172051c02512f5 0xa1c1fa82cb036e)) (q (w 0xac25388688177 0x544433887110d6 0x7942c282770b36 0xa1c0f582630326) (w 0x118437e402b80c2 0x30e0da819910d6 0xfa41378b27180d 0x3d6030866b1036))) (q (q (w 0x334061c5fd0185 0xb2c073815101ea 0xac55c808f092a 0x56400786a5050e) (w 0x1bf408f402b8ba2 0x213c07782c70176 0x16c120810508c2 0xa1c06681990bfa)) (q (w 0x130205dc6a5029a 0x15e421084250dfa 0x105408280b900ce 0x129c08f40f58d4a) (w 0x105405f857901ea 0xd5405d8a9301ce 0x5442e886a5029a 0xae029800f0056)))) (q (q (q (w 0x12f425381510df9 0x3442340bb8962 0x55407ac84910a6 0x129c25884bd00c2) (w 0x137c4dc406180a6 0x41406c84bd10f6 0x53405d80c900c2 0x56440d402b8056)) (q (w 0x2ee0ac83b880c3 0x5440ac80c31191 0x18405d80cd01de 0x18601580eb01ce) (w 0x412061c8a300a5 0x21ac06480f78996 0x1840a881590176 0x30a015c14d0056))) (q (q (w 0x6f40294061850e 0x2a1c6478d3c8187 0x3fe0ac82f708aa 0xc8c3ea84d7150d) (w 0x1e1440b84370876 0x9340ac86b71af2 0x2f4261410184a2 0x47e18a89668237)) (q (w 0xe1a091c1df00a5 0x34c200412d801e 0x4d677d80028263 0x1a520a1c59d1889) (w 0x1a8c2fc41478bb6 0x54600185ee829f 0x2ea20aac16904b9 0x10c4345415d9852))))) (q (q (q (q (w 0x5ce0128c1482cf 0xcea0bbc2fb0d21 0x94173417d8c1e 0x60e1bf85448303) (w 0x106a0c2c06f09e5 0x167c309418d8d42 0x15e26c80568327 0x3220ccc5a10f2d)) (q (w 0x1e9c5ba40338066 0x14a0cdc287056a 0x98c029419f84c2 0x69613280528343) (w 0x14a0cac19500a5 0x9b402941a984d6 0x6ee2e18052836b 0x14a0dec5b700a5))) (q (q (w 0x73402941c184de 0x75612d8052839b 0x14a0ebc25900a5 0x19c029406580ca) (w 0x16e02d805280cf 0x14a02ac05500a5 0x6e402941b7836e 0x6760ce80528373)) (q (w 0x14a02fc05f00a5 0x78c02941d983ba 0x10c42ee856880a7 0x7760da805283b7) (w 0x16520efc08b0fb9 0x19466e41e1837e 0x1a946ad41e38a3a 0x23dc06187dc83cb)))) (q (q (q (w 0xbac5c487dc83e3 0x1e546a681cb1a56 0x72e2718229056a 0x7ce0b2810f14fd) (w 0x72c40581b703be 0x6240cb812f002e 0x14c21a881b1046 0xf6425d81e30ad6)) (q (w 0x1f243e581db00ce 0xe34096859b0b3e 0x15bc335800f0712 0x2e3440c40178fb6) (w 0x1acc331823c825f 0x1a846a241cb8da6 0x3414000880683bf 0x7e63e4859f03c7))) (q (q (w 0x22c3ee81b5002d 0x34142dd88070002 0x19ac25a87db03f2 0x7e6000896e802f) (w 0x5c2ee87c90b3e 0x77c40984b50fb6 0x5e335838d0712 0x166c2cf81db0f91)) (q (w 0x77c409812d03f2 0x7e6335838d0712 0x17dc32586450459 0x29b41ec87dd0cde) (w 0x19c04585690ace 0x4b42cd859f0f92 0xe341c481df1026 0x78c0fc80170cd6)))))) (q (q (q (q (q (w 0xa1c33d401799f2 0x76e1d981da83c7 0x7e640d8d050ff1 0xf643ef84351b59) (w 0x4b43e58067002e 0x42cd84e30712 0x1f6c0078d05100e 0x1aa40f040179ab2)) (q (w 0xfa400b81f883c3 0x356400783e307de 0x5c1a8894c802f 0x3c1c4858e802f) (w 0x1f7c1c6866b0c2a 0x81e0db8bb083f3 0x1a84335851703f1 0x2784069844e83f3))) (q (q (w 0x1f5429e8417101e 0x83669480d3902e 0x32b20fcc1f90fbd 0x373400b4219835a) (w 0x882011c0230443 0x19c029422180b6 0x8b603380408453 0x1047268195021d)) (q (w 0x8e63558edc846f 0x7f211ec0c3002d 0x3c2211fc1a503aa 0x179c1cb424189c6) (w 0x6fc02942578bd6 0x6741ce854a84b3 0x9760df8bfc84b7 0x43c1e280471079)))) (q (q (q (w 0x31a43af425f83c2 0x92453189b884c3 0x2024165804d0d4a 0x1a1c08542638186) (w 0x36416482cf063e 0x276c35481bf0a26 0x9966c6810b93fa 0x146c359810b1019)) (q (w 0x99e4ac839b11fa 0x99c28d85a10da9 0x9ae0ce81d884cf 0xffa136c1950099) (w 0x3cc164426f8662 0xbdc3c640f38186 0xa061a3837a84eb 0x3ac14ac0e7002d))) (q (q (w 0xa9e0df82388543 0xace1dd85c10a59 0x37f215fc5590d2d 0x772161c0eb0186) (w 0x166c5138a69037e 0x7f41468236858b 0x1040cf83a50356 0x6ae0de81bf00a6)) (q (w 0x102110c1bf0441 0x14a11bc56b15c6 0xb4616482cf0ae6 0xa3416481b703f9) (w 0x15aa146cb751572 0x451842d5834a 0xb7e3ec899105af 0x12d44b384571119))))) (q (q (q (q (w 0x1f644c882df12aa 0xb140ce804085cf 0x206c28d82650b36 0x1f644c880eb01ce) (w 0xb161738989037e 0x24e4137c26f0d65 0x7ec15f896685d3 0x364073831f1036)) (q (w 0xa1c01482cf0596 0xb9c4c481bf0d52 0x146c2cd826483f7 0xb1459a819f00a6) (w 0x24744c481bf113a 0x264417381fb05d2 0x39c71341fb8fb2 0x9962de805b002e))) (q (q (w 0x262435481bf03f6 0xe6c48141fb85ce 0x166c00041fb83f6 0x19ec2f989670b2a) (w 0x6bc1d589890d42 0x38c5db85ab035a 0xaa42d981fd0512 0x1acc40c880d0ef6)) (q (w 0x7ec4c9889d064e 0xb163ec89910446 0x289c4aa81bf19ed 0x259c218800114d2) (w 0x264414381e3055a 0xab60fd89930fb2 0x330442580d901ed 0xd6c1ac814d02b6)))) (q (q (q (w 0x240a07bc7870ef6 0x2b9a156c2ad058a 0x3244b3886b14a6 0x1f644c880a901a2) (w 0xb2c10a8a4a858b 0x29a44aa81bf045a 0x1f644c886af0b36 0xb9e0fd89930d4a)) (q (w 0x262428b84cb04b1 0x92c44b898f1096 0x9241158225049a 0x20343c387eb06ba) (w 0xd8c4c382e71032 0xab417587d91322 0xcb4143802b058a 0x1acc07b881884b3))) (q (q (w 0x21ac12c8903064e 0xb1415682eb08ba 0x1f644c88223113a 0x34dc03f82c081ef) (w 0x9ec01a83591932 0x1cd43bd8787064e 0x6fc28b805280ff 0x30c1b6828c84b3)) (q (w 0x15ac0298197033a 0x262444b89870766 0x263c42584cb04b2 0x8ac112824d0496) (w 0xd62115c89d0492 0x1e1c17d822b065a 0x1acc40687eb1032 0xbec40c807f1206))))))) (q (q (q (q (q (q (w 0x24e448e80f70d66 0x264c3ec89911316 0x4516407f83f6 0x8ae2cd82de81ef) (w 0x624125c4ed053d 0x15ac435813505d6 0x19c442837b06ee 0x263c7658955036a)) (q (w 0x26246e0896700f2 0x264c3ec8991113a 0x1fc001822303f6 0x102126c22b063e) (w 0x240c14f81bf0312 0x4d419c830509da 0x240a09ac0031c3e 0xab602081bf0672))) (q (q (w 0xa462b182910f21 0xf3c1e6881b010e 0xdd40e685950776 0x19c03486a11762) (w 0x92a043c89d03fa 0x21ac125c305016a 0x6240cb819d010e 0x25540338135055a)) (q (w 0x88c0008a270a9a 0x2644115831f0006 0x1fc12680690fb2 0x21e51681fb1326) (w 0x65c0ce836d02b9 0x263c03381b50ad6 0x166c2d08a6912aa 0x264435282c305be)))) (q (q (q (w 0x88c0fd89930fb2 0x21aa09ac98900fe 0x6d444289670cfa 0x25544c78ecb096a) (w 0x1b7c3ba85a1154e 0x227413d81af0576 0x6be4c480030446 0x26440d781351205)) (q (w 0x1fc0fd89930fb2 0x16c1364135810e 0xa3c1278017033e 0x6fc33a86870d12) (w 0x1aca0d7c25d0586 0x4d40d789031db6 0x88c03f8003010e 0x264c3ec8991113a))) (q (q (w 0x7453d407f83f6 0x19c4aa4087803e 0x37046e58966826b 0x2942a685950756) (w 0x26440fd89930d42 0x289c07b422b8fb2 0x264c03480e30456 0x3de3ec899103f6)) (q (w 0x1dec07b81ad1ca5 0x264400186b31032 0x6f416c40f78fb2 0x1a0c343861f0b22) (w 0x6fc0f581f50c46 0x1a840d7825d0586 0x3dc48181af868e 0x7ec4c98483113a))))) (q (q (q (q (w 0x21ac0c4824a81ef 0x6d44b38d9b0ad6 0x16844c78ecb096a 0x1f644c8889d0b36) (w 0x262400181fb1326 0x255416b806701ee 0xf2207bc7d91322 0x6fc56d41f581ce)) (q (w 0xa32115c5170c2a 0x15ac0cb819d052a 0x30c534895500ce 0x92e2cd889d037e) (w 0x166c125826500a5 0x1f644c886a505be 0x14a125c1fb1326 0x255209ac59b026a))) (q (q (w 0x187432b424d8a3a 0x12040fe8d2f0992 0x3f4053812b05c2 0xa2c34985dd0b66) (w 0x293400b8d4d08c6 0x16f4033805b0312 0x259c126805303b2 0x264444e81350002)) (q (w 0x24740fd89930fb2 0x2e5c125890301ee 0x240c35988190ef6 0x264407b891d0496) (w 0x1dec5db412b8fb2 0x3dc48e86b31032 0x4d60d687d91322 0xd3c15f86110121)))) (q (q (q (w 0x30c07380170176 0x4d4481828d037e 0x264c3ec8991113a 0x92407b891d03f6) (w 0x4d6352847c8123 0x20643c380bb1b8d 0x264c09a89030d66 0x264407b891d03f6)) (q (w 0x70404882490fb2 0x4ac0d2889d047e 0x98409e89f28123 0x276c3c38eff069e) (w 0x1cd413e86d3101a 0x17b42f586b31032 0x29455940bb8396 0x18dc16f412b837e))) (q (q (w 0x262c49c81cb0176 0x2474048898f00fe 0x1fe3ec899101ee 0x9242b581bb12a9) (w 0x263c129884b0996 0x62407b891d0122 0x264205dc98700fe 0x3dc48e87d91806)) (q (w 0x198406c889e827b 0x7fc5ad828d0d7a 0x640a241cb8d4a 0x262c07580e71036) (w 0x1be46cc86f6828b 0xb240f58683037e 0x72c0a2828d152e 0xc7c09e89030d4a)))))) (q (q (q (q (q (w 0x276c03f80bb1dfe 0x203c406878713c2 0x264c44e86b31032 0x1c6c4c7891d03f6) (w 0x1f6407b89910122 0x240c13c8e0c80ff 0x26442ee85b9055e 0x3dc48e82c50fb2)) (q (w 0x1fe4c3807f0862 0x263c03f85a305ad 0x1fe3ec89910122 0x16cc00b8ab90a05) (w 0xb4402040bb8ab2 0xb2c11a81d881ef 0x51624e8954827b 0x72e1a381b506ed))) (q (q (w 0x7720fdc34701e5 0x15602a851d0186 0x92e28e86150565 0xf40fe85b30ad5) (w 0x16cc0ec403d8372 0x3ee07d828c849b 0x73a097c12f0d69 0x1f720e7c517013e)) (q (w 0x197201fc113007e 0x6961d985f7034a 0x93e1d985dd0acd 0x223c506822f0325) (w 0x8be2d389428327 0x18546ba82130465 0xf601e81d88427 0x54008800b002d)))) (q (q (q (w 0x4602d80168017 0x2c9c04440158b7a 0x15ac0298217084e 0x8f2044c4cb0342) (w 0x520d0c2d1032a 0x2fc05c4217851e 0x33411e423381ce 0x1a9411980b90c36)) (q (w 0x976356871a84a7 0xbec271810106c1 0x1adc40c878712be 0x25441c18c1b02b2) (w 0x25542418753122e 0x98600089528203 0x9b660d826592a2 0x25da13cccb51231))) (q (q (w 0x404136427d80fe 0x44c108856a8203 0x4742aa801700b6 0x16cc21882770b96) (w 0x12c030825303de 0x1a8c00780ef011e 0x974356814f11fa 0x4480408f8202)) (q (w 0x23c132410191fe 0x2e4c1ef408f9836 0x2642718126829f 0x306c17d8b60824f) (w 0x20643bd813e83df 0x35e435a88170faa 0x23c0f78916827f 0xedc06d856c83df))))) (q (q (q (q (w 0x6c44fa827505f6 0x24744c78a070652 0x23e40f789671312 0x1e1c407827b056a) (w 0x1ad440c87350ef6 0x172a06dc08f1836 0x6c602680530bba 0x36443338ccb150d)) (q (w 0x1e140d881ad0576 0x135c0b8824904a2 0x5646fb832902fe 0x1e1c15a88f90d5a) (w 0x20343f588190ef6 0x1adc4ad88170faa 0x132c42241719836 0x256460d85d302e2))) (q (q (w 0x16cc13b417192be 0x36c0b889508363 0x23e4aa8917011e 0x36e0e084cb0ad5) (w 0x94a0b8c17b12b1 0x7be218836301f2 0x35ec6948caf02e1 0xe0c047862f09c6)) (q (w 0x1acc40789e1147a 0xaa41c7824682e3 0x59e1d985dd02ce 0x91e2f2838f049d) (w 0x11e20b8c15902e1 0x59c05483f1048e 0x166c5f884e30116 0x1acc4078a3d02e2)))) (q (q (q (w 0x442b5408f811e 0x9dc18781d5007a 0x10c436083b30192 0x34c29b40118bba) (w 0x1f5449886fb0142 0x178c47f403d902e 0x23e047895082cf 0x245a09fc13f0a65)) (q (w 0x28e2047c955011e 0x22040474171801a 0x34dc66280ac811f 0x2b605986630cbe) (w 0x762047c08f12a1 0x5476340b3835a 0x7d4123c0ef002e 0x2194127c16503f6))) (q (q (w 0xc16e825191fa 0xe9417f42539836 0x9761ba8249033e 0x5c0a0806f1905) (w 0x41406c80e913ea 0x21140d484cb009e 0x138c019816505fa 0xd544aa86ed10ca)) (q (w 0x1f5440c877b05ba 0x306c12986b5102e 0x1a02019c08f0006 0x3bc0a98d6909fe) (w 0x23f4128834703f6 0x1632027c7090006 0x366c001804f04f6 0xcc38481b5001e))))))))) (q (q (q (q (q (q (q (q (w 0xce2538955011e 0x24c443386fb1901 0xce0198950809f 0x1be0198c1b04c1) (w 0x7d40c480150ad5 0x2ac18288fd053e 0x366c2718865016a 0x1c240da800f0122)) (q (w 0x18bc03680010b36 0xcc047835500de 0x1d451b406f92a2 0x23c001803300de) (w 0x26418689048067 0x9ec733845a80df 0xca03ac6b3101e 0x10dc69e408f8956))) (q (q (w 0x3fc0a7836081d3 0x1d941af832d0646 0x20643c3817f01d2 0x205c3ea84d70706) (w 0x1acc4be80e982b2 0x34a07fc9810002 0x205c3ea8d0f09c6 0x56435983830283)) (q (w 0x54e047827d05f6 0x54c0fdc4bb0065 0x379462584e082a7 0xd044fc89bd003a) (w 0x28f44f089db0faa 0x1acc407880d102e 0x138c22b892307ba 0x246c48e85a10b3e)))) (q (q (q (w 0x54c490811904f2 0xa320a9c08f0d5a 0x57c01e42519bda 0x339a01ec91910ce) (w 0x100467287851476 0x2f147258201069e 0x24c44b681f702b2 0x278440c87350f0e)) (q (w 0x20343f589db101e 0x259c35888170faa 0x24644b2896b05f6 0x94e0fd8153011e) (w 0x89c21c876304a9 0x33941ad81e70852 0x392c2008201069e 0x7dc0ac8255978a))) (q (q (w 0x1e1c4b3893112da 0x203c4f088190e6a 0xbec35988170faa 0x4d2136c91912ca) (w 0x1e0c0b6823f039a 0x22a41ca851f0ff2 0x112c38381a51496 0x5b460188fe82db)) (q (w 0x167c4b8896904da 0x25ac4b282530b42 0x3c04781531232 0x16cc16a41538066) (w 0x69605483f082db 0x1144bc82450bce 0x1abc407800112ee 0x64a129c08f02a6))))) (q (q (q (q (w 0x35e4661838f1afe 0x332c27182a31962 0x1144bc854902b2 0x25ec0a986e300ce) (w 0x1e1c13c897712fa 0x1fac40789e11032 0x1abc40b87d5101a 0x23c12989810a3a)) (q (w 0x2e720c9c0330002 0x13b41e88301015a 0xe3c34382b0815b 0x179421885670aca) (w 0x4f40db845c84a7 0xa1c0dd85dd03a2 0xcc25d8192827b 0x27845cd86688327))) (q (q (w 0x8da136c4e3147a 0x19c13b80410372 0x1774007859b04eb 0x1a9409e428b9586) (w 0x2b0c007828b027b 0x203c1c7818a8517 0xc040c5c6b30a0a 0xa2c57f84ed052b)) (q (w 0x54c0198ac30bba 0x25e2145c1930b36 0x3c00842a38b3e 0x27e400e8038855b) (w 0x25ea158c3dd0682 0x203c51e82b10546 0x23e45348e950d66 0x48431782ad0547)))) (q (q (q (w 0x125c0d8819a8567 0x7542b5419b8d4a 0x39c00b855904ee 0x3c033819b01d6) (w 0x166c0a980330566 0x6c6145808f0326 0xa2415582eb0315 0x9f42b586fb047e)) (q (w 0x10c42ee800f00ce 0x57c10642b38b36 0xa8c37d86b30602 0x18bc47c82b314d2) (w 0xc045e38c5c841b 0x205c3ea8d0f01a6 0x29a437d86b31b86 0x6c4106802b03de))) (q (q (w 0x64c0a980330516 0x2b3415841b1811e 0x4f448988f70d66 0x23da09ec00f0242) (w 0x21840f784571bb2 0x22942d084e3027a 0x6c4490891b123a 0x23c0c981530066)) (q (w 0x167c0228978827b 0x23c09e800d1076 0x9d209ec1530326 0x64e0dd85dd03de) (w 0x24620d8c0190305 0x6c2106c96707da 0x37b45f08e4b1b62 0xac0cd81f701b2)))))) (q (q (q (q (q (w 0xdbc3ea820d11fe 0x203440b877b13b6 0x25a46a885491032 0x22540a980330326) (w 0x16844b2896d1232 0x4f44b3896b12e2 0x64e01984bb011e 0x17742b5824919d9)) (q (w 0x25ac4b885a10376 0x57c0a9803300ce 0x24640c9886712ce 0x57c26d419b827a) (w 0x1f540fb8d108363 0x259c0cd8d51102e 0x25ac04789651232 0x64e09e819310ce))) (q (q (w 0x22542d9855904a1 0xb1c11a804c8337 0xcc25d8192841b 0x23fc60f89648327) (w 0x23c09e89671232 0x4401e86b284a3 0x259c128859f12d2 0x64c4b5889502a6)) (q (w 0x12411b4011827a 0x12ec00840498082 0x1bec6a540118066 0x12ec4b2896703ee) (w 0x15ac2cf81d504ee 0xac0f7819b12d2 0x22540a980670022 0x23c09e896b1232)))) (q (q (q (w 0x4601981930a3a 0x21a442484e508a1 0x404021816502de 0x205c3ea808f04fa) (w 0x1b8c2d080790d5e 0x25ea09ec01105e2 0x20344ed84ab0886 0x4f44c489070d66)) (q (w 0x2eaa09ec1710066 0x6240cb812f0e8e 0xa5c1f8412f8ad6 0x1e44bb41538efa) (w 0x4d43bc416f9312 0x159c0d681b3032e 0x9cc2f2857f0afa 0x199422c83fb0db2))) (q (q (w 0xbcc181838f0cc2 0xad413684790cd2 0x203c4f08a3d09c6 0x4d6357880d0fd6) (w 0x14a0c9c1a90e79 0x6a40328193040e 0x96c05481348337 0x19c0fa82c3002e)) (q (w 0x5bc1c1813d001e 0x25ec4be801105e2 0xcc0dd808f0002 0x198414b8472826b) (w 0x2f3c2f3877d0dc2 0x278451e80010e56 0x1abc407813512f2 0xbc4047816f0002))))) (q (q (q (q (w 0x67c14641358022 0x67412d856b01f2 0x7d4161881301f3 0x1684561800f00ce) (w 0x4417881350b36 0x28da09ac13d0066 0x23c09a813d801a 0x6a4032856a826b)) (q (w 0x6ce175825282df 0x4d600881350005 0x6a40328169025d 0xf2c42340658376) (w 0xbc44b585a100ca 0x13c09a80330022 0x25ac47f808f12ca 0x4d44b3801105e2))) (q (q (w 0x23c1e58964809f 0x1684007819b108e 0x259c01982f112d6 0x4be0088347026a) (w 0x7d416180f9002d 0x3e60dd800f00ce 0x7ec0198011009e 0x15d4273813e809f)) (q (w 0x1cc42c387610306 0x2f842f38b71010e 0x25b425589650286 0x206439a89671262) (w 0x205c3ea880f13c2 0x1ac440687eb0c0e 0x168402789690a92 0x25ac019801105e2)))) (q (q (q (w 0x6a402c4087826a 0x25941eb83cb108e 0x1684097824f02ca 0xcc4b382f112d6) (w 0x23fc0fa82c3002e 0x1660088135010e 0x203c4f085e7006d 0x16443385a10d5e)) (q (w 0x25a44b5801105e2 0x7ec09a8967009e 0x70a027c0110006 0x366c2b58b8f02ea) (w 0x3c481840300ce 0x1b4221827c80b3 0x1acc40689db06aa 0x1474317808f00b2))) (q (q (w 0x13c38481b50066 0x85407d40598022 0xdec28e80670ad6 0x1b60da8709068e) (w 0x1c2400781cb0066 0x21ec0088059009e 0x14c0fb821880b3 0x2594359880d00ce)) (q (w 0x6d4019851d011e 0x16447f8011009e 0x72a02cc0330976 0xcc007805900da) (w 0xc008804f0e12 0x256c07440118022 0xb6a019c9170d66 0x8941ad80350406))))))) (q (q (q (q (q (q (w 0x281c0ac83291bee 0xcc4d48927006b 0x1acc40c877b0f0e 0x255400888fd0ade) (w 0x13e74b82608067 0x6fc077822101ed 0x1a84052854d05a6 0x3a404c899880b3)) (q (w 0x1adc40784830ea6 0x255400880591d2e 0x3da02cc033122e 0x2acc0c68c09008e) (w 0x6fc350854d014a 0x1b600080fe808f 0x245c13e80471d2e 0xce008803300b2))) (q (q (w 0xcc0068953094e 0x22a02cc4ab0067 0xcc13e8011037a 0x2dc3f7408780b2) (w 0xd041208ed5015e 0x28f44bc845713f2 0x31c404c880f13c2 0x21c03686b3101e)) (q (w 0x1582036c05904fa 0x8b4029820f1496 0x21e0df81bd00ce 0x3c008803300da) (w 0x21c24288f680db 0x164036891d1236 0x12ec0088033001e 0x27ac11c40338066)))) (q (q (q (w 0x49c4aa4059837e 0x1acc40789e1028e 0x1b402c88fc80db 0x4401985170c2a) (w 0x96202cc4ab122e 0x39c1a58015047e 0x6fc4f58adb1c9a 0x23f4047c6150a2e)) (q (w 0xcc0368011001e 0x21c0378a4e80db 0xbec13e87950a2e 0x18bc008800f00da) (w 0x23da036c0590066 0x1b448b800f010e 0xe44305406f8022 0x1f543cd87f30b4a))) (q (q (w 0x205c76f887d13b6 0x3b546da8075101a 0x115c271806f0d66 0x248c48e82791236) (w 0x15bc02c806d1226 0x166019862f0022 0x84c31084490015 0x1c1c2908de30cfe)) (q (w 0x344a9406d8bbe 0x2122037c00f00da 0x9240e086f71342 0x1bc225839f0426) (w 0x3438386150d42 0xcc28b805900da 0x1b408c800f0022 0x1ab4019851700b2))))) (q (q (q (q (w 0x1242019c011001e 0x2ec41ba819f16ae 0x1a842c8858f013e 0x6fc1f3405982ca) (w 0xcc00888fd068e 0x1be0b2837480db 0x1d60cf81970165 0x2ce18f87470dbe)) (q (w 0xc7c3a380751649 0x9740c982b880eb 0x1a8402c86231762 0x2cc052854d02ca) (w 0x422059c6b3014a 0x257c4ab8b6f02a6 0x138c359880f0166 0xbf442240b392be))) (q (q (w 0x1643118bb10326 0x1f5440c877b00ea 0x31cc2a686b3102e 0x257c2c680b30b36) (w 0xcc008800f09c6 0x12ac4aa806d04f6 0x21040ab8a4680b3 0x14c2ca81a90756)) (q (w 0xf4c627406d8a16 0x115c21e81570e52 0x2243a340758a16 0x2ec403a88410326) (w 0x115c350806d013e 0x1b62a6806702ca 0x624228816f1081 0x217c136829f0f9e)))) (q (q (q (w 0x31c40368b8f02ea 0x40447e84e30b36 0x6bc13e8901121a 0x1640198011001e) (w 0x10c0b2829280db 0x276c13e844304f6 0x16403686b3101a 0x2a021c0330dc6)) (q (w 0x185438486f500a2 0x1af427f8db880a3 0x27843ea86d90a66 0x138c359880f102e) (w 0x131432a84350bca 0x1c2430a851700d2 0xcc0088043036a 0xa1c153403382e2))) (q (q (w 0x18f4204829c8087 0x177421885650ad2 0x23f202cc54d014a 0x10e01980110086) (w 0x15a42f2838f090d 0x15342ee84310aca 0x10e255804280d3 0x18f40fe8289055d)) (q (w 0x1b142ee8431039e 0x1b628b800f0a9a 0x13946a9878905dd 0x2260bf82b511f2) (w 0x255a034c0a500d1 0x1b82059c0c90c56 0x2cc4ab85e718be 0x138c359880f13c2)))))) (q (q (q (q (q (w 0x4403484ab12be 0x245a059c4e30066 0x255405980e98956 0x79c29e40b38956) (w 0x3b1426b8df70a1e 0x23e44ab88b102b2 0x1f5440c8787056a 0x203c4f08cb1102e)) (q (w 0x1a431784e30d66 0x1acc40789e1195e 0xcc07484ab09c6 0x10e00880b30086) (w 0x145c0ea809f00a5 0x12ac02189548167 0x138c034804e8087 0x1a46388100809f))) (q (q (w 0x2c74016803881f7 0x57c0d8808881ff 0xd044fc801d01fe 0x18aa00ec9791332) (w 0x22627185e7034a 0xac40af83010281 0x203c51e89810213 0x1f54657801d0112)) (q (w 0x1e1c51e89e113b6 0x2064407880d102e 0x7627180690d66 0x7413c80691885) (w 0x13c04388f901f6 0xcc008800f09c6 0x76021827d0086 0x115c47e874f0455)))) (q (q (q (w 0x13e00884e312a6 0x37740fe81c503f1 0x10c4402816b039e 0x1b8c2a686c50bba) (w 0x22612585170d42 0x240407dca451505 0x44007804f010e 0x2f2a027c01d0086)) (q (w 0x1dc44ab80ff0aae 0x23e4000834113f2 0x20344ed8a3d056a 0x138c359880f13c2) (w 0x3fe271806912a6 0xc7c53384d703cd 0x14f427f841702e6 0x25e40ac88b11a52))) (q (q (w 0x1f5415a88f90c5e 0x27846588caf102e 0x49e27186b3101e 0x28f415a88f90211) (w 0x49a084c6b3101e 0x19c0b680b316ae 0x13c03480ff0212 0x18bc0218033001e)) (q (w 0x138c008801d0a2e 0x46c27a8656809f 0x5340928861079e 0x77c0e683ab148e) (w 0xaa42f981f919ee 0x1b841758113007e 0xd044fc85570152 0x145c3718a3d13c2))))) (q (q (q (q (w 0x247c125845709c6 0x4b201fc6150a16 0x4141ec80cd017e 0xeac06c814d086a) (w 0x2d2c2448d0f0a66 0x142c01f87bd0f9e 0x19c0b680b303fa 0x92c22b84e30a2e)) (q (w 0x246c13c89170112 0xcc008800f009e 0x10c13e801d0086 0x14200ec0330006) (w 0x1c2430a8517080a 0x31ec1ad4033836a 0x28dc253801c807f 0x1b200ec01d001a))) (q (q (w 0x10e350800f0112 0x13e00e84ab12a1 0x44007808712a1 0x1acc4068167003a) (w 0x2464028c04f12ca 0x6ba044c01d12ce 0x3fe1a381bf07ce 0xa0c5dd80e5197d)) (q (w 0x29d46448cd1087e 0x25a40c481ad0bce 0x6a4032816f00a6 0x20643bd83cb108e) (w 0x219c359880f13aa 0x3c07f88ff0156 0x25440338011037a 0x142c6e94065803a)))) (q (q (q (w 0x2eec57e8bcc81cb 0xa42084c1ad0b82 0x7f45d881f915fa 0x6741dd83cf079a) (w 0x1042ca819f074a 0x31d42a6810900a6 0x25440de806700ca 0x2594055886702ca)) (q (w 0x1acc40c877b009e 0x3c37180ff11fe 0x25c44b380110d42 0x2542032c089003a) (w 0x19430a81bf0632 0x252044c01d0022 0x9fc6a6877b0652 0x206401e81210e6a))) (q (q (w 0x259c04488ff0d66 0x194019801d1232 0x3c04740338022 0x2260088065007b) (w 0x9ec019891512c9 0x23fc35988190ef6 0x219a047c01d0112 0x6d43848d9b0156)) (q (w 0x259c007808f1232 0x23fc019896500ca 0x74517801d0112 0x19600e89508067) (w 0x1ada044c0031231 0x20346fb8bc50c72 0x23e2f187810f9a 0x2740438c7504c9)))))))) (q (q (q (q (q (w 0x13c0198011001e 0x23c4b84087803a 0x23fc027896712ca 0x74044801d010e) (w 0x12ec03240878066 0x8fc1264065810e 0x6fc726834b1572 0x259a043c517050e)) (q (w 0x27ca028c01d00a2 0x276c15e8213126e 0x38c19484490ef6 0x1acc3fc8819101a) (w 0x177c3838043139a 0x13c4b2851700a2 0xcc032808711fe 0x22400e800f0022))) (q (q (w 0x349200ec01d0066 0x127c31e403382c6 0x13e14484648087 0x198422f83f903d9) (w 0xb4244848d0032 0x664b680d91bda 0x2a028c0ef0829 0x185438385df045e)) (q (w 0x21e250801c80cb 0x1acc40c8787007d 0x34a01fc15905f6 0x1f541808d1109d2) (w 0x6742b54089902e 0x17e02f81bb012b 0xa02044c15f0111 0x3a5c35840d38e12)))) (q (q (q (w 0xce06580328213 0x25d2067c0cf002d 0x10bc2cc411b89c6 0x8e456886870936) (w 0xef435380ef037e 0x31e0638d048243 0x91a092c0ef0209 0x1aac07982cd051e)) (q (w 0x2f605e80c681e7 0x31e0438383026d 0x258a093c1970ad5 0x30c05e412d810e) (w 0x2f635580f7024a 0x120c092c7530629 0x2282097c12d0706 0x245c0b280f3063e))) (q (q (w 0x4bc27188fd01de 0x55c42240f3825a 0x23f407780bd0996 0x3cc0a680c70b36) (w 0x2f404d812c817b 0x26c702812c8137 0x16fc35d409b92a2 0x67409140bd8d1a)) (q (w 0x2464271891c818f 0x48e271897081e7 0xef400b8e4704d5 0x7841698dcd0b22) (w 0x294355854d037e 0x2f940cf810e825f 0x3c0fe4135801e 0x4fe007845c826f))))) (q (q (q (q (w 0x2ec20a0c00f0db5 0x3c06a4143801e 0x43e007810e81ab 0x2cd20a9c00f04ed) (w 0x3c0f44163801e 0x556007815482cf 0x8720b4c00f0469 0x3c0d7416b801e)) (q (w 0x5ce007825e82e3 0x7ca0bac00f1b35 0x3c05d417f801e 0x636007820c8177) (w 0x8fa0cbc00f0355 0x3c109419b801e 0x6ae007828c834b 0x2582007c00f01fd))) (q (q (w 0x6ec09340ff8956 0x5d63848174824f 0x15aa0d7c4ad01fd 0x5ca0d8c1d907b6) (w 0x1ce42c881eb0c4a 0x153405286a9037e 0x2fb402f87c282e7 0x157c39c8345074a)) (q (w 0x1aa40df81bd0a9a 0x7e00f81828387 0x17820c1c1af043d 0x3a041d78bc10606) (w 0x6ec4cd41c58d7e 0xdc42985e702de 0x1f3c0c4882908a2 0x2cec136829f1576)))) (w 0x6bc4c18457016a 0xde25a897309c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,1581108),(2,594278926820349149864434663557),(3,2576145826152975343767179863171138),(4,2040001),(5,14631420108),(6,123703179010133),(7,140203236270263),(8,140203169316985),(9,14295679030),(10,1196169),(11,9798992004),(12,517287690688750027102193085037096454512724),(14,17114497145),(15,32039855012066195602448421),(16,954846144130785364),(17,7932924201697455186054),(18,2040039),(19,16712016073),(20,127005875036212),(21,100609676443681),(22,1540284404982276118),(23,38386973832974677137874972),(25,8117526771865392226449),(26,792375320804832673815572439093),(27,5030535291936505511953063972610077),(28,20106541052833911133890032682597056516),(30,140203907670199),(31,7379517351142965649461),(32,127554490237064),(33,4949482416688061493138746183426100),(34,125908443381812),(35,9408879935014238224567),(36,8560325187529149284488),(37,1108003718115483700),(38,96768164659336),(39,74357940935341591244529716),(40,1108003718585311284),(41,127555161342088),(42,1085478024068391047),(43,486442092177580064),(44,8855477612802817458228),(45,1122437),(46,314470321470447075263718572076),(47,125907571703941),(48,118209782014004),(50,9408924972111030395086),(51,1646729),(52,8523427152895108882484),(54,74357830277400644480991284),(55,869299194305052829),(57,136901412257846),(58,396181920218589645765247410193),(60,544997684231725141),(61,4237294051835498385286702475698457062156673039),(62,86442881931259165788028945),(63,15033172055),(64,105565801275548),(66,15385156571807825543213),(67,17114521721),(68,1697910390262341661),(69,70126146691423138038161461),(70,4543774792309250213739999916032136),(71,4464621025927757307959),(72,132506184319063),(74,1044961019443609733),(76,15385039474368149200949),(77,7933054824775393484853),(78,127008962437172),(79,15503581351),(80,954868684588482621),(81,136903559790678),(82,15638257893),(85,4464548962834013659165),(86,34714656141969723136454551154583689696834583191581),(88,12987016787981905879119),(89,132506654728328),(92,74357940782199408342237236),(93,9408960974515474677812),(94,140754200477925),(95,10000425012),(97,12282290311),(98,117107988783156),(99,8560320671284064223365),(100,10537312308),(102,10000310324),(103,117107988775046),(104,14295408692),(105,9408924951217222058144),(106,959364588843016244),(107,117107988668468),(109,132506721747089),(111,604183958513249633632395526277),(114,1585329197751656465),(116,14429978688),(121,1008922877649199168),(122,9150598488138068394000),(123,9076843019995104592008),(124,9408920467410012086455),(125,544988887064944705),(127,16644759672),(128,7896161326732369788982),(129,9372062999814012846200),(132,1693485416589099129),(133,15238051037011849756759),(134,4685909895566684561425),(135,106115691372716),(136,4685981954812272091156),(137,12617556020),(138,21103948867122305313340033091926130717),(139,572024229395357725),(140,9150598488138068787264),(141,1144030862041161821),(143,554661215354307927057958977601),(144,127008023109815),(145,1080980466318450781),(146,4686017983609223790657),(147,1031434827399012488),(149,127008962560183),(150,118210922791033),(151,9372026980363983839415),(152,1711421190822133792),(153,1711437684973281372),(154,9445602265483015618717),(155,12483674284),(156,4686017988557764468802),(157,544988887534706720),(158,123709420413013),(159,103915527053364),(160,106115557081140),(161,106115557081245),(162,123159732461664),(163,208920095055925),(165,136904230830166),(167,2292174755704676234238833057022001),(168,824241754936442932),(169,95668518756404),(170,1153027619761135761),(174,9076667379610174193814),(176,702640713217089569),(177,1040437629076996246),(179,9408924972660920164535),(180,12819341489),(181,8449478081103512387636),(182,1085495065156059188),(184,1148544912935362743),(185,628946084029577261428885692599),(186,1148550409084076189),(187,1098976171250950205),(188,69827109421148),(189,164715276931868145787161338650955530911809),(190,38387896246749454301323311),(191,7121267467952397320349),(192,594283158466672309414565298359),(193,136347495702623),(194,547233879785268492816664821893),(195,188574432198716),(197,70126146885091116624551996),(198,7047507517102942773384),(199,1315079681447600132),(200,55011880726109111991148598),(201,869299194304897169),(202,11611185285),(203,69823878703372086650404917),(204,55313042265361691200700503),(205,16174760113),(206,15369281669),(207,12953460909),(208,609136623778232288175509880968),(209,1745016),(210,633902378396466153429483135184),(211,2039894),(212,12953460881),(213,140200014872726),(215,1761400),(216,8560325178182897877156),(217,6896593738636850556526258238758964),(218,16174817457),(219,12282355879),(220,11745419399),(221,15638241481),(222,15638257865),(223,15503646887),(224,16174686353),(225,76775645023141754673045687),(226,520014597561114821516810282160521910698037),(227,4888650045273899197649841059971124),(228,4686017987458252857406),(232,125906699345972),(233,69825498456117),(234,16174686383),(235,11879702673),(236,127555161342116),(237,1085493419445878836),(238,1085495066498482312),(241,117110606323764),(242,135801967984724),(243,18611342099260499994968268333807779889),(246,262474421489161483201370275844),(248,7084301905715446415414),(250,140200686051475),(256,940931155286197499954991570976),(258,14020966714974589665325),(261,13577312602188096577573),(267,12282388617),(276,127556839145638),(278,127556839063716),(281,9076897068139576188980),(283,8560325178182092259462),(284,118209782366374),(285,4685909891720541372436),(286,100616522317956),(288,14020011938111033974837),(289,140204444647665),(290,1032486727188765481096786386996),(298,2329656649020704615446126834052066479590249870779706941472),(299,1459228408990441476),(300,1085494516071661704),(305,22655394198539126877038185515125629465855902842912),(307,900789752583561303),(308,477898053803749957061915164764),(311,4686017986356660674613),(316,7896161332229927927872),(318,15034138720),(322,14130777974245820211287),(323,12282388532),(324,12550823988),(330,574473395282666427388329992221),(335,3394583748519789887508),(336,12282159236),(338,572023680109568055),(340,103365100077108),(341,1098981675118133300),(342,132506520363060),(343,1098976176620339252),(347,1040432130981806132),(351,117110270369844),(353,140200686051463),(356,104465886920854),(361,8560329705974398378119),(369,1040449723704950919),(374,391848905400557600),(376,16107708528),(380,549492487161815069),(387,124826276821139776546201682),(394,4686017988557764313153),(407,7646782891502723818705830657146945),(409,1396163717200535605),(423,544971292596895776),(427,314468508081717650022696755232),(433,125906363514932),(439,124825760307802113252712527),(449,67),(450,33854018585804027250196524),(453,116556286443604),(460,9003096601389707141321),(461,8523538487),(466,12953460911),(467,1026932878649892996),(473,16175145189),(481,208913316880444),(482,963883583378350214),(494,544997133670604885),(496,604168541830983634356594769972),(499,118210252169382),(505,508960089374687264),(508,14021110830164813267021),(512,436900847008841760),(513,954863183070994486),(515,16711688304),(517,16107888752),(522,1107989974219931700),(528,16712114228),(530,16443416628),(536,16443547700),(544,831929559901757939104627564577),(545,1540284404713824311),(547,1098981675453677620),(553,1121499673590530100),(564,1153058409375260724),(568,1098976177224319028),(571,2190757759856118276640972260999188),(575,73751559406502079957729332),(576,990909030104334388),(581,7896161326732369723446),(587,1107986125392363572),(613,1187977),(614,124805576818740),(617,116009483796532),(629,3579082729299630366742),(638,130857387729079),(650,4686017983609290891319),(651,16175145191),(652,12987016787982039916561),(654,16175145161),(679,15436906723),(682,118207835955252),(684,11074052148),(685,81922609545268),(693,127555161325704),(699,8892375604550803234868),(705,1116992771199787031),(706,117109935079476),(707,208914457829467),(709,69825498357789),(713,140204444623077),(724,7748326147773932134452),(726,15034146912),(727,959351393092788276),(729,11611185204),(734,1122439),(735,16712016101),(738,4685855836428371886109),(750,15369281588),(756,3579082729299630366775),(772,111225344855152483302383633),(776,125906363392052),(781,1148518521434718260),(792,572024229395660865),(798,604184865318429938479321612437),(799,69825498619969),(806,74659729681894429093560372),(807,1098981673708707892),(828,940872816646150947976446853148),(839,436900846472011805),(843,117110270623796),(844,100615448461398),(864,134151425646644),(866,1085494519158644788),(867,1720444882952626235),(885,103374594981762691779411975),(887,963886877013344311),(893,116558702321757),(894,9150598488138068492316),(907,34155733464323475093594165),(910,1751936540138848260),(911,4685855845775093276701),(912,9408969986661927780404),(914,74959304481358209885454456),(918,1878051627853185084),(922,3547445),(924,628947897750361596845895303334),(925,2400525),(927,7896161296494189264961),(928,262462330902642123870004674578),(930,436896998315532343),(932,3547421),(933,3547423),(936,38387195256960555451867198),(937,876630),(941,572016532612694076),(944,1842030525603495980),(948,314468810091766587698415312928),(950,139654687866964),(953,69824827531319),(955,38387896201690914952200230),(957,3547447),(963,3547457),(972,3318097),(977,1878068121400131634),(980,8227797349361487675424),(986,109963444936836),(991,9371959417022582866041),(1001,34156213156237184156049425),(1002,3514721),(1004,16711942240),(1010,3449189),(1011,1873550777474801729),(1013,3383655),(1016,9371648620261259255829),(1023,3481969),(1028,104465886683271),(1038,1603343596663906372),(1053,8486515701484524347494),(1070,1744992),(1073,4169455102501000355844),(1085,1843321),(1093,864791743903596608),(1101,1843320),(1106,8486529200182671515712),(1112,229254953082957),(1128,6752310062980900307046),(1143,1711434935388610605),(1148,1491011),(1149,1116993323036344440),(1162,1396163717603188786),(1175,544971293200875537),(1181,69824827285557),(1198,208914457567291),(1227,4203856546495656648142715130291400734453121068),(1247,8855473083358559150134),(1252,1540282755446382614),(1259,17047691390),(1261,3383639),(1264,3416445),(1270,14905541226988472623148),(1275,1396163717401862197),(1278,3383679),(1288,2039892),(1289,983124),(1290,2039904),(1291,16644841592),(1292,16643981408),(1293,983136),(1296,3579091736499086163988),(1297,3468402264857574031380),(1298,16711680064),(1306,786518),(1307,15101247574),(1309,108211478896886720404004943),(1310,3416405),(1312,12885590080),(1313,1085494519158989007),(1315,29319919527919614859722784),(1317,140200551833772),(1326,12214501430),(1327,12618716914054838526007),(1328,1720444882952658999),(1333,1585320401457348673),(1337,9371490978331517165623),(1347,262470492037476332793191841836),(1352,1144051201059856437),(1356,1148524020133937302),(1357,8560329707621518287023),(1359,16712073328),(1360,549505681502937148),(1365,13489864790),(1366,983126),(1392,6936816843473492813817582807203844),(1397,1711437683899146269),(1412,544988887064780855),(1415,1071983720276877513),(1420,1387141674270367780),(1446,4685909895566684586013),(1452,4501491978483175751712),(1454,945901049773382146248086618167),(1463,131956697792621),(1477,9150553435095270719608),(1489,1396220893684228149),(1491,124807321936022),(1495,9371981942711529709673),(1501,1396146124611698710),(1503,1855536379099578400),(1506,1585320400987488321),(1508,75566940623001156706558099),(1521,1035937873579024485),(1527,572023680109609020),(1528,1035953272043544681),(1529,4464580491881843572791),(1531,4464580491881843671062),(1535,572023680109625406),(1538,8855473099851636269140),(1549,1080990367828877417),(1553,210015244443710),(1555,1144019871287713966),(1561,262474118261451783627883208710),(1575,29319919527919614859411478),(1580,1878063173799215164),(1583,109961632292925),(1594,8855464092651978825812),(1607,123314603042287727034376258),(1611,4685909895569302077472),(1621,1711437684973281340),(1622,1860038328989442086),(1643,136904298889300),(1647,1144046262788145343),(1650,175926223003680),(1671,1585320401457291296),(1681,572023680512360542),(1701,4464580493531580956704),(1706,17047396478),(1709,17046683732),(1711,4464580493531580465181),(1726,29319919527919613383016470),(1729,206716307120229),(1732,28413151353713248545513494),(1751,13134590746619634556964),(1753,69827109437502),(1754,544986138151632964),(1757,3579082729299831693367),(1766,118209782268051),(1771,3579082729299630071830),(1773,3375225),(1777,9445881521099398504670),(1782,954863736451006548),(1791,14093884482798926438455),(1794,69827109330999),(1796,572023680713678910),(1797,549492487161913373),(1801,4464404832802060869649),(1827,1144046262788145329),(1829,1585320401457225760),(1830,1040435979809603750),(1832,4685959436814605000736),(1836,4685968444013859741728),(1837,1711437683563700277),(1843,1878051625705553965),(1857,1116979029250982008),(1885,113945944521174806136946767),(1890,1585320401457291329),(1899,963883583378350217),(1922,72845197015620544095158408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721400 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf0c37080b110c5 0x276c4f0872d0f9a 0x214a058c0b70f7a 0x1c54081807502aa) (w 0x260c4b989b50a5e 0x2c451140b582ca 0x142c271890f0886 0x1ef2058c1af1306)) (q (w 0x3e44e4899b18b2 0x21dc28580b50162 0x12d44b984e3006e 0x260c4da896100ce) (w 0x5d2058c929035e 0x61c4e440b5836a 0x162c43b40f989c6 0x3e44b941559372))) (q (q (w 0x142c4dc86bf096a 0x3e60d7898312c2 0x13a425a8d8912e5 0x142c07c80b510ee) (w 0x6bc4c180b112c2 0xb0c2c140b19252 0x2a474181111372 0x25cc43b8165020a)) (q (w 0x6bc4c184b5006e 0x1c9201bc06701b2 0x1a940d040f982ca 0x3e40aa81f50356) (w 0x15ac071890f00aa 0xdc4da81b50a3a 0x6bc4c1896100ce 0xde05880d91252)))) (q (q (q (w 0x9c4038810f06e9 0x12d409a810280ab 0x1c54494816506f2 0x6bc4b082eb0a5e) (w 0x1c601b830510ee 0x214c3bd8ba30325 0xbac22180750f8a 0x138c0d78983136a)) (q (w 0x258403384b512e6 0xdc182887702ca 0x1d442940b19252 0x2c448783470326) (w 0x19c25a897309c6 0x260c4da896105d6 0xc1443b8165035e 0x1c60388929006e))) (q (q (w 0x14c18f81ad0eed 0x6d4033851d00de 0x21dc038896105d6 0x14244948037060a) (w 0x9ec35f81af1306 0x15404940759372 0x214c031844d04e2 0x12d44b9876902ae)) (q (w 0x252c4dc8075121e 0xbac0d78983135a 0x21dc0b2807112c2 0x2d44948037060a) (w 0xdc038830510ee 0x85c07b40379252 0x1aa428b81bf059e 0x18e06080ce80ab))))) (q (q (q (q (w 0x1c64dc81d3006d 0x291a03ac3b3018d 0x24e0af84e90d1e 0xdc0d782ed1305) (w 0x2c601b8159121e 0x95a060c4b512c1 0x1cb438e82410f16 0x2bc05b80e113c2)) (q (w 0x3b145108d7d0f9e 0x25cc17d84e302b2 0x252c4da81830182 0x2be0d78983006e) (w 0x278439683fd0481 0x1f3c06e80b703da 0x13ac5108401148e 0x26940ac850b1d8a))) (q (q (w 0x2c403889ad007a 0xbec2718457015e 0x6bc4c180c112e6 0x5201bca1b006e) (w 0x2448b407181ce 0x2542057c0370013 0xe0c05781a30e2e 0x2be0d78aad04fa)) (q (w 0x257c05784bf006d 0xda057c037097e 0x241a057c0af097a 0x110429940b18736) (w 0x2643f340b78a6e 0x12fc004409989c6 0xda063c0370013 0x164c4ab40cf9522)))) (q (q (q (w 0x2bc01b80cf097e 0x2ab40578091018e 0x284c05780910132 0xdc25e80c7155a) (w 0x2660978172806f 0x2442057c1b70595 0xb8a063c901010e 0x76401182d30d0e)) (q (w 0x6fc28b81b503ba 0x269c043897a8047 0x24ac043891a819f 0x59c011898481bb) (w 0x21c4c940238a2e 0x21c4d840e192ee 0x21c4bc40e792fa 0x4ac47f40f7933a))) (q (q (w 0x4b44a940f992d2 0x21e404388688207 0x4d600e8974825b 0x5562838a3b0a75) (w 0x396a0b3c3830629 0x19844cb416f89c6 0x12ec1e241738af6 0x378a075c05501d6)) (q (w 0xbec6554175834a 0xf040ca80168307 0x540cf8181009a 0x37340b1868719be) (w 0x12ac090823907ce 0xdc04381bf01de 0x11142918174810f 0x486258807e81df)))))) (q (q (q (q (q (w 0x9240e0892f01e9 0x37b402d82590662 0x21744b8848b00aa 0x1fc00684830d5a) (w 0x77207ac037146a 0x145c0df805500e2 0x4844b8848b0232 0x3424186ad01ea)) (q (w 0x24ec01b8a3500fe 0x27840c140f5946a 0x48601b86b1101e 0xdc1338067032d) (w 0x5d649d848a82c7 0x31d4090811902c6 0x3d4317885d12d2 0x1fc00684830d5a))) (q (q (w 0x356a07ac037146a 0x12c409a403d807a 0x28d403f800d01ea 0xe0c13740f5806e) (w 0x3b5c54d80528243 0x13f409587390856 0x153405286a9037e 0xdc133890c80a7)) (q (w 0x1c1c07780648257 0x11e023805280cb 0x14e27e842b01d5 0x14c0238e470451) (w 0x3e40df84fd0856 0x7405285510916 0x744ba893b006e 0x3424180f510ba)))) (q (q (q (w 0x11e01b8a3500fe 0x120c03f84b11075 0x11e0238037146a 0xdc029c75302cd) (w 0x11c01b84b50206 0xfc02340a58ade 0x257a01fc0370ade 0xd6c1138761191e)) (q (w 0x33941a782010262 0x56401b838305f6 0x11b401f803d178a 0x1f5440c87350f0e) (w 0x203c4f08147102e 0x2942b780470d66 0x23f201ec03706aa 0xf4284803f8216))) (q (q (w 0x15bc02386b3101a 0x95201ec037014a 0xf2075c1590a16 0x2c24023403d896a) (w 0x3be01e80370ade 0x1e1c3bd8035008d 0x3bc07386b31032 0xd601b803d0ade)) (q (w 0x11c01a85150149 0xd601e80370ade 0xf625a8103006d 0x276c3bd86eb15c1) (w 0xa6c14c801b101a 0x1acc40c873504f6 0x2ac285801b806e 0x245a052c047006e))))) (q (q (q (q (w 0x30cc5dd40ef806a 0x20643bd80e313ee 0x142c37580370d66 0x276c40c877b04f6) (w 0xdc02386b3101a 0xf405282f30606 0x12d44ad856f08da 0x23f40b88962807b)) (q (w 0x12d4241803d01de 0x26140978086814b 0x31c06e800f0046 0xd401b803d014a) (w 0x3ba011c39b001f 0x8c47e4035896a 0x1540388258807b 0xf601a81b5007a))) (q (q (w 0x42c04c880d0211 0xdc371803d0256 0x15bc023800f0a12 0x3e25a80350046) (w 0xdc2b78e05008d 0x128400789528047 0x1dcc48c400f896a 0x12ac04d40358a2a)) (q (w 0x25d452f8984807b 0x1acc40689db003a 0x3c2b78047006e 0x15bc023803d0046) (w 0x23fa011c037001e 0x278408588f702de 0x3c011880f101a 0x1acc2b780470a12)))) (q (q (q (w 0x48448d4055806e 0x24ac07d898480e3 0x15bc023801d12ea 0x154043c037001e) (w 0x21c01b856f00e2 0x65c0ee81c280ab 0x166c4b1806700e3 0x26144888001037e)) (q (w 0xdc007801d12ea 0x2032043c0550046 0xdc01186b3007e 0x15bc02380870a12) (w 0x740df8070807f 0x6f40338037001e 0xe0c09c803680e3 0x1c447f89090133))) (q (q (w 0x3c2b78047007e 0xfe04380550046 0xfc48080710981 0x11c29786ad00aa) (w 0x8c01b800f0ade 0x15bc023800f007a 0x245448b400f806e 0x1acc40c877b04f6)) (q (w 0x3c4ac4023806e 0xdc2858bf2807b 0xb419c8172807f 0x27dc01f8bf7195a) (w 0xe0c199850b01c6 0x256c4ed88190ef6 0x2d460d895f06de 0x3c4b180ab10ca))))))) (q (q (q (q (q (q (w 0xdc01e86b3101a 0x2c64298820a805b 0xb473383030036 0x219405a8c1b12be) (w 0x11b400780ab12c6 0x206439a880f04f6 0xdc35988150ffe 0x12c413e401b8046)) (q (w 0xdc081801b0047 0x53c0f3401b896a 0x392c200834f02aa 0x142c0ac8bc519ca) (w 0x20643c3838305f6 0x1f5440687eb13b6 0xb601b86b3102e 0x51c01685a101d5))) (q (q (w 0x1e1c39a89e10faa 0x1acc40c880f102e 0xf417d80370706 0xb625a8023122e) (w 0x357a00dc01b11f9 0x34c0a688650a16 0x258c0da8037016a 0xb400d84b104fa)) (q (w 0x160c28004807f 0x6a400282f910c9 0x39424488450cc2 0x276c06c895f0a16) (w 0x1abc40b87d5101a 0x5c00a80370962 0x37a002c2c303ea 0x6542b585cb0746)))) (q (q (q (w 0x6ac5d38675033e 0x5400b80051532 0xb0c0fa834700c6 0x258c00780370d5a) (w 0x6c258827d007e 0x25400b4005805a 0x6d416181f5002a 0x166c5f88c1b12c6)) (q (w 0x3c01b801b000a 0xdc08184b5005a 0x24ec47e4005896a 0x245a00dc4b5000a) (w 0xe0c01b895b062a 0x8e25a80050046 0x1bc16481b70285 0x3f403a87b4805b))) (q (q (w 0x6dc0e282c912ae 0x1bc134814309b2 0x2bac1fc886502ca 0x205c4f089fd0faa) (w 0x1abc18f880f101a 0x6d435f83830392 0xf4284819905e2 0x1f403d403f806e)) (q (w 0x13643a589e10292 0x7fc41b883109ce 0xc7c0878c23192e 0x21140838157005a) (w 0x3f4231828f014e 0x256c1c180150996 0x2f8c0cc82f1036a 0x2194065800f007e))))) (q (q (q (q (w 0xdc01e85090b16 0x15ac0ce87b4802b 0x32c0b28015020a 0x166c5f8858b10ca) (w 0x66417881b5007e 0x142401b800f007a 0x8c258827d096a 0x12d44a9801b000a)) (q (w 0x56183880c800b 0x1efc4888a7304f9 0x3c002801112ea 0x3c058401b806e) (w 0x5400040238036 0x376a00ac6b308ae 0x40401ec457060e 0x1424011839b11fe))) (q (q (w 0x5d400d8005006e 0x6e00d8005006e 0x1fc443c8305053d 0x49c2b5817f0312) (w 0x24ac0ee81b5036e 0x2ebc4db811b0116 0x1e413e80670b36 0x1efc4d389630002)) (q (w 0x3c002801112ea 0x25aa011c01b006e 0x1564cf803f8132 0xdc48c803d04f1) (w 0x3c02a81d30a12 0x254201ec023000a 0xf413e800d0976 0x11a01ec005006e)))) (q (q (q (w 0x14007899f007e 0xb4433403f8046 0x276c3ea8aeb0032 0x203c406881713c2) (w 0x140e486af063e 0x14240cc82f1036a 0xfc01180370036 0x3c144234019807a)) (q (w 0x2d340868077029a 0x2e9c433866d0732 0x37b4087817f02ba 0x167c4b4805f024e) (w 0x14740ee81b70032 0x6d4002895100ce 0x6c284819905e2 0xf401f8023006e))) (q (q (w 0x8c01b8509002a 0x21ec13e4015807e 0x9f200ac037002a 0x25941c18a370272) (w 0x4400a898512fa 0x1601b800f000a 0x23f2007c4831469 0x12ac00240118956)) (q (w 0xdc250809a802b 0x1400a800f000a 0x112007c04f000b 0x15dc18d4015800a) (w 0x6600283b3055a 0x12d44af808f122d 0x13342c282890032 0x11406885dd0552)))))) (q (q (q (q (q (w 0x128400184b104fa 0x6625a8961000a 0x142ee86970025 0x5a440440198032) (w 0x6e06181d90082 0x62a00cc4b70031 0x644a8896118be 0x1a143d4849a8047)) (q (w 0xaac15782eb0c7a 0x7040cd81610512 0x16f4076856b0092 0x193403686fb0862) (w 0xab425583b30bba 0xb600286bf0032 0xde00b805b046d 0x26e401ec29510f1))) (q (q (w 0x1b401b802d12ea 0x1b0437d84ab0c9a 0x177400c8431055a 0xb600a80050766) (w 0x64016801d01fd 0x2b443c402d802a 0xfe06380cf136e 0x6e40a986fb0045)) (q (w 0x1b0401b85bd0082 0x6402c85dd0862 0x2d740914023800a 0xbac0818bef0806) (w 0x1e1c00c80c90552 0x27f440789e11032 0x11600286af101a 0x25d2023cc5f17dd)))) (q (q (q (w 0x11437d8047007e 0x1dec4f087eb12b6 0x1abc40c880f101a 0x166c4b088f90032) (w 0x177400c80590046 0x1400a802d0956 0x6400e89608047 0x8e00a84ab0046)) (q (w 0x3cc55081b302f1 0x1afc29780191232 0x14359880f147a 0x14001891a805b) (w 0x1400180e8807f 0x24a2011c023007e 0x1afc0c840458006 0x25d2023c5090a2a))) (q (q (w 0xab437d8047007a 0x6400e85dd0766 0x10201ec0050046 0x19c4df8153013e) (w 0x23f408080470376 0x177424180190a2a 0x1a44d34047800a 0x25d44db84e300f2)) (q (w 0x1400c801d008e 0x325a01ec023007a 0x1424195802f02be 0x1d14487402f89c6) (w 0xf4011801912e6 0x166c2ee802c807b 0x74495848304f2 0x8c00280190006))))) (q (q (q (q (w 0x1401e8045007a 0x2ab2016c4bf0047 0xaa201ec6ad1b76 0x284401140438086) (w 0x642188042808b 0x138c01e4043800a 0x8a01ec023008a 0x23f2004c03d0012)) (q (w 0xab2004c009005a 0x384c4234023800a 0x2842b582490382 0xecc36080370b7a) (w 0x24642b784310bba 0x6401188670006 0x6466b402d800a 0x56c06d8846807b))) (q (q (w 0x2842f286bf16b2 0x1774156856510ce 0x4d400189190862 0x244b3803d12e6) (w 0x15342d380050032 0x4d4016832b12d6 0xc48c803d12e6 0x2400c897112ce)) (q (w 0x14155402d800a 0x11e00282ae808b 0xaa2024c0050829 0x1405f404f800a) (w 0x17e00280c480ab 0x35a031c0050199 0x140c74069800a 0x1c6002842080df)))) (q (q (q (w 0x10c203ac0050849 0x141434077800a 0x1f6002828880f7 0x114a043c005088d) (w 0x1409f408b800a 0x2560028140811f 0x11c204cc00508d1 0x1423f409b800a)) (q (w 0x2960028496813f 0x1d02053c0050e41 0x1406a40ab800a 0x2c60028554815b) (w 0x16ba05ac0050b51 0x1430840bf800a 0x31e002861a818b 0x54a065c005056d))) (q (q (w 0x1432640cd800a 0x34e002864e819f 0x2e206ac0050901 0x1406840b9800a) (w 0x276002809c81a3 0xf8206bc005038d 0x1433c40db800a 0x37e00284d281bb)) (q (w 0x452071c0050d89 0x1412240e5800a 0x3b6002855a81d7 0x322077c00502a1) (w 0x140b540c9800a 0x3d600285dc81e7 0xe2001c0050005 0x140144039800a)))))))) (q (q (q (q (q (q (q (w 0x3e600285588053 0x16ca015c0050055 0x1402540fb800a 0x3f600286c08097) (w 0xd8a083c00503a1 0x140f14109800a 0x43e0028112821b 0x5b2089c0050465)) (q (w 0x1405d4115800a 0x46e00281da8177 0xafa030c00500c1 0x1402c4121800a) (w 0x1b6002806c80b3 0x2642002c00500a1 0x21ac25684ed0316 0x285a028c0f504fa))) (q (q (w 0x12f42538015001a 0x1f402282eb00a2 0xdc2de856b0336 0x2403b802301fa) (w 0xb41d980f50ade 0x342058014806f 0x263c01684bd136a 0x4da01bc0370012)) (q (w 0x2c1c2800f0446 0x35c2f285f512ba 0x29841028601083e 0x27844fe86bf1b66) (w 0x2064407880d0f0e 0x247407086b30656 0xc52186a71322 0x244012854d01c6)))) (q (q (q (w 0x1dc4c4898f04fa 0x2e01b80090032 0x269c0d882490b89 0x10c036808110de) (w 0xecc01184ab019e 0xdc001801901ea 0x3e0168019003a 0x128c353801900d9)) (q (w 0xdc00789210087 0x3400a800b0006 0x2692007c02d0016 0x1c7a021c4a50086) (w 0x8c08d86fd071e 0x26e42a684570032 0x2ab425e85a700ca 0xdc4d2802d0086))) (q (q (w 0x24a4007800b097a 0x2c001800f097a 0x8e00c8058801f 0x26d400689810946) (w 0x2c00789a3004a 0x2f2005c02d006e 0x3d400c870d019e 0x42007c4b90766)) (q (w 0x128c48140118016 0x3c487402d8012 0x243400c80110916 0x2e004800b1206) (w 0x26243008b0f0045 0x12b44c88e091b66 0x18bc001891d0656 0x9f2005c0090016))))) (q (q (q (q (w 0x129c005c00b0012 0x4603e8136801f 0x1bba011c4bd12c1 0x3c005813d0032) (w 0x2c0048a1a8017 0x3e05189828017 0x40a01bc13512e5 0x11600a80438956)) (q (w 0x3fa028c0e11321 0x1160058015008a 0x1664c1801d1309 0x3600e800d1325) (w 0xdc00480451436 0x2852005c0190016 0x142005c00b0012 0x2c016404580fe))) (q (q (w 0xb400588fc805b 0x122c039890e805b 0x2c0048019005a 0x2e1d9801a8013) (w 0x3d400c897101da 0xb60048109020e 0x1dc06280fd002d 0x184028c00901ea)) (q (w 0x6c02840658012 0x3d4000859b0037 0x5600a8009020e 0x3d44da800b00a1) (w 0x6a005c009020e 0x54005801b8b7e 0x41c07a802d00ca 0x840c6400b8012)))) (q (q (q (w 0x640db80a50596 0x42408380f500f6 0x75c0ec402d8012 0x1f4c4a888470376) (w 0x259407a89670a12 0x25cc2d081b700ca 0xb434f80370c06 0x2404e801912d6)) (q (w 0x14246a5402d8016 0x25944b980370b42 0x23c37d8a1112ce 0x2c0838967005a) (w 0x2744b580650056 0x1aba016c0190012 0x25cc01b85a1065e 0x1944b2893112da))) (q (q (w 0x2c004809d12d6 0xb6016803d0032 0x5601680650029 0x30c13181690099) (w 0x3d403d80510b7a 0xac005810705d6 0x260c004809d134a 0x6a00ac065002a)) (q (w 0x2400a810701ea 0x13401080f2802b 0x246404a83a5036e 0x42408380f50032) (w 0x31a010c0150012 0x3bc07e892b03e2 0x9f40888003018a 0x3d415a8077007e)))))) (q (q (q (q (q (w 0x2c00481090152 0x2e0108065002a 0x6400580030231 0x41c00d8065002a) (w 0xc52004c00901ea 0x128448d8aad12fa 0x5144bb400b91f2 0x47c4b9400b8016)) (q (w 0x23e4005896d1232 0x1a407c80468017 0x17c05c401580ea 0x18400a8b8b002e) (w 0x1aac029897300ea 0x260a00cc00b00f6 0x1d4c00c8935062a 0x17c07880b88033))) (q (q (w 0x1ec0308015002e 0x25dc00dc6ab00ea 0x66005801912ce 0x6448c801b1235) (w 0xc544bb400b8016 0x16b447c81248033 0x4da010c0e901fe 0x2c402782e501f6)) (q (w 0xb6087801700aa 0x205c3ea802b1a1d 0x8400585110d66 0xb201ec0e90b5a) (w 0x138c64b402d984e 0x264401583310a22 0x2c010803d1252 0x260c4be80188017)))) (q (q (q (w 0xc005891b126a 0x254a00cc4ad0017 0x246c39f80218966 0x259201ec00b0032) (w 0x1ab400780070042 0x244bc897d126a 0x2c01e814a800f 0x14025802c801f)) (q (w 0x2c203800e800b 0x2c00c8977000e 0x266c28a891e800f 0xa146ff400b8012) (w 0x17406e400f800e 0x203c19a89e1010a 0x2ffc0728d2302fa 0x248c49488a50d5e))) (q (q (w 0xad447c80070a12 0x2435f85490ade 0x3e003800b001e 0x664da8515124d) (w 0x2cc08a80110159 0x19c48b40118a2e 0x45c43040218022 0x1afc28a89210042)) (q (w 0x1a010c0070346 0xbc1c5402d806a 0x1c010802d1252 0x3e00780070032) (w 0x75400cc51d0451 0x1ec0568957036e 0x2da010c009120a 0xfe44f6805d0f32))))) (q (q (q (q (w 0x18344f080850faa 0x203c40b83250bae 0x15243578bff1a46 0xb635f85090b3e) (w 0x25a2017c3570001 0x21b4015802f0042 0xe0c0168999120a 0x2435f85091c16)) (q (w 0x48408980168043 0x2414014c0290d52 0xb60048075132a 0x241c008806711f9) (w 0x1ed406589588023 0x2b40db81d50032 0x46008807b0242 0x1ec0df809f1c99))) (q (q (w 0x243200cc85f10de 0x6400889a30052 0x1424705807501a2 0x1f3468740118d7e) (w 0x24144b4810b0056 0x660048509132a 0xa635f84030c61 0xbe284813b12d5)) (q (w 0x254401ac0f90459 0x1f341678d0f1bda 0x42c0df86a90a2e 0x142403d802b005e) (w 0xac5df40298052 0x268c48681230216 0x8428480110052 0x167c0008a408023)))) (q (q (q (w 0x245a010c009123e 0x145c167888b006a 0x8449081bf0d52 0x4449388f700f6) (w 0xb2418f87508023 0x8f2010c509036e 0x27c17082c9017e 0xa840108137015a)) (q (w 0x344090810d0136 0x1e8a010c07b00ea 0x1f3c30785f10156 0x394464b8c4f012e) (w 0x138c11d8d0f1cb2 0x1524010897308ae 0x266c4d686bf0a12 0x24494890f0056))) (q (q (w 0x3e402d80408043 0x1aa428b82cf11f6 0x1ec01089a5037e 0x1c00889b5121e) (w 0x18fc508400f801e 0xc0078011944a 0x862d182a4801f 0x35401984b5074d)) (q (w 0x43c34484d510a6 0xbac0bb81330a32 0x1d6c43b89e10faa 0xcac7058831106a) (w 0x179c010892914c2 0x11b435f85090016 0x3c003800900ea 0xb40cc89048017))))))) (q (q (q (q (q (q (w 0x8600485091336 0xfe454388ef1481 0x175c65585870d8e 0x27844fe87d50462) (w 0x205c75d8bff1a46 0x360c2d1880f101a 0xe0c23686bf0a12 0x1c01080c10bce)) (q (w 0x25ca005c00b001e 0x863b989190a2a 0x247c4b480790031 0x301200cc0091336) (w 0x40808d230216 0x120c6c185a3101a 0x3942014c62f0a12 0x24a44b9890f0056))) (q (q (w 0x142400c85e70052 0x3c003800b0042 0x2005c0030022 0x2c13e400f8b46) (w 0x21ec003c0070906 0x18435580048017 0xc49440058006 0x6607c818c8023)) (q (w 0x1e005889b000d 0x7458484b1130d 0x1c00480f7133a 0x2448280091336) (w 0x3ac0bd8a6a8017 0x224458812d0192 0x23e425a803709c6 0x205c3ea880f01ce)))) (q (q (q (w 0x1c005859f0d62 0x40a010c0070206 0x1c01080e10976 0x844b08aab0043) (w 0x2c2425780448043 0x12c458480448053 0x2c2cf8001006e 0xda016c0070042)) (q (w 0x167c01080010026 0x2e003802d0016 0x24a009c4b10089 0x112016c507075a) (w 0xdc005890f0e8a 0x12ec0038021096a 0x6aa005c00b12c2 0x5404d89850d32))) (q (q (w 0x1ec03a801b01a2 0x1402c401b800e 0x1c1aa801b003a 0x5c0538bc8800b) (w 0x79405c401b81a2 0x1d400a80d10542 0x86003807b08da 0xdc00e8baf0001)) (q (w 0x15bc1aa80050042 0x600380090016 0x1a9403d834d015d 0x1a9403a801a800b) (w 0x3ec0c680868037 0xb3c165803b1496 0x54056801b0186 0x14352807b00ea))))) (q (q (q (q (w 0x16400080fe802b 0x2c00089b9002a 0x1c1aa856f0a9e 0xf5c046401b8012) (w 0x19c082856b0976 0x4741f5808312c2 0x37c05a82110436 0x5c0668055009e)) (q (w 0x6ac1a580c301f6 0x1a9447d8049018e 0x5e00389b9000a 0x86c2b583d50061) (w 0x1a9402481ab02d2 0x3e4087805b00c6 0x3646eb8a1a805f 0x21dc2768457005e))) (q (q (w 0x1400b810f011e 0x26e400a80370036 0x15bc2a7800b0002 0x2584004800706aa) (w 0x10c4c240018002 0x355401b400b800e 0xe4c01c4017800e 0x138c04483dd1b6a)) (q (w 0x115c006800f0d66 0x24003899d08da 0x23e4488800b002e 0x12d4081400b800e) (w 0x36003800b003a 0x297400380290039 0x2c00e800d08da 0x4c584800c801f)))) (q (q (q (w 0x23f4003800b003a 0x3fc4c1400b801e 0x2c060400d8016 0x3c3a2838a801f) (w 0x34005890f0002 0x72005c00b1432 0x3600389a70042 0xa8402d8019021d)) (q (w 0x340df88d11c9a 0xd54000800700f6 0x634087400d8016 0x292c07d82a100b6) (w 0x6fc4688e4d1372 0x34005807b134a 0x275c000c0070002 0x2844000400b800e))) (q (q (w 0x3e0d38000801b 0x138c22b85e911f9 0x12f4006800f0fb2 0x257a006c001097e) (w 0x244ab895901b6 0x1c3b68000801f 0x2c1218a9e8027 0x2ea005c00100e2)) (q (w 0x1c4047808b01a6 0x1600680050002 0x1f9440e801f0ab9 0xb41f986e1104a) (w 0x1443380a10df6 0x179c254896500ae 0x25a44a885490b3a 0x4c00a896b12da)))))) (q (q (q (w 0xac012854f06aa 0x240058001001a 0x9c38c80988027 0x34000835512c6) (w 0x12fc0004015800e 0x1bc39d806a802f 0x4a46d786090412 0xe4c3a487e50ffe)) (q (w 0x20ac41288270722 0x167405486e108ee 0x3c5b7886518be 0x1bec00b895712b2) (w 0x4c2368015000a 0x1c4012800b0c5e 0x34015807b0002 0x2552002c0090a5e))) (q (w 0x435680170046 0xc4954001800a 0x2902002c0070002 0x42003c0030002) (w 0x1c236801d0002 0x448b84bf000a 0x6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h20 h28 h36 h44 h58 h59 h62 h64 h76 h79 h92 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),(R u37 Z1915 37),Z2806⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3984,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u57 Z1248 57),Z2168,(R u121 Z2940 121)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4055,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u62 Z1516 62),Z2383,Z3295⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4129,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2618 u59 59),Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,(R u101 Z1985 101),Z2849⟩,⟨⟨(R u65 Z441 65),Z4002,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1314 u28 28) u58 58),(R u108 (R u76 Z2253 76) 108),(R u121 Z3036 121)⟩,⟨⟨Z671,Z4072,Z671,Z671⟩,Z1554,Z2414,Z3319⟩,⟨⟨Z927,Z4149,Z927,Z927⟩,Z1757,Z2652,Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3902,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1169 85),(R Z2034 u36 36),(R Z2885 u64 64)⟩,⟨⟨(R u76 Z489 76),(R Z4021 u20 20),(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1366 u28 28) u59 59),(R u108 Z2270 108),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u15 Z734 15),Z4092,(R u15 Z734 15),(R u15 Z734 15)⟩,Z1580,(R u108 Z2473 108),Z3403⟩,⟨Z972,Z1811,Z2688,Z3721⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3946,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1219,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨(R u15 Z530 15),(R Z4038 u36 36),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u85 Z1481 85),Z2340,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z797,(R Z4111 u36 36),Z797,Z797⟩,(R (R Z1632 u28 28) u64 64),(R Z2567 u58 58),Z3525⟩,⟨(R Z1039 u92 92),(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1082 21),(R u101 Z1937 101),Z2814⟩,⟨⟨Z400,Z3988,Z400,Z400⟩,(R u121 Z1268 121),(R (R Z2193 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u15 Z619 15),Z4059,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1521,Z2388,Z3299⟩,⟨⟨Z883,Z4134,Z883,Z883⟩,(R u101 (R u65 Z1698 65) 101),Z2632,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1132 21),(R u101 Z1995 101),Z2855⟩,⟨⟨Z459,Z4007,Z459,Z459⟩,(R Z1335 u92 92),(R u108 Z2257 108),(R u121 Z3040 121)⟩,⟨⟨Z697,Z4076,Z697,Z697⟩,(R u15 Z1559 15),(R Z2430 u79 79),Z3327⟩,⟨⟨Z932,Z4154,Z932,Z932⟩,Z1763,Z2675,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2051,Z2894⟩,⟨⟨(R u76 Z497 76),(R Z4025 u20 20),(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1388 u92 92),Z2299,(R u121 Z3143 121)⟩,⟨⟨(R u15 Z748 15),Z4096,(R u15 Z748 15),(R u15 Z748 15)⟩,Z1588,(R u57 Z2490 57),Z3458⟩,⟨Z985,Z1815,Z2693,Z3737⟩⟩,⟨⟨⟨Z190,Z3951,Z190,Z190⟩,Z1223,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z542 76),Z4042,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1496,(R u62 Z2345 62),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z817,Z4116,Z817,Z817⟩,Z1640,Z2591,Z3563⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),Z2766,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),Z2829⟩,⟨⟨Z404,(R Z3994 u36 36),Z404,Z404⟩,(R u121 Z1280 121),(R u108 Z2201 108),(R u121 Z2976 121)⟩,⟨⟨(R Z643 u5 5),Z4064,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1537,(R u15 Z2392 15),Z3309⟩,⟨⟨(R Z906 u20 20),Z4138,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1729,Z2642,Z3639⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,(R u21 Z1144 21),(R u101 Z2000 101),Z2862⟩,⟨⟨Z476,Z4011,Z476,Z476⟩,Z1339,(R u108 (R u76 Z2262 76) 108),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z720,Z4081,Z720,Z720⟩,(R u15 Z1563 15),Z2437,Z3335⟩,⟨⟨Z956,Z4160,Z956,Z956⟩,Z1785,Z2679,Z3708⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3914,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1197,Z2058,Z2905⟩,⟨⟨(R u76 Z501 76),(R Z4029 u20 20),(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1392 u92 92),(R u101 Z2322 101),(R u62 Z3166 62)⟩,⟨⟨(R u15 Z780 15),(R Z4103 u36 36),(R u15 Z780 15),(R u15 Z780 15)⟩,(R Z1603 u79 79),Z2541,Z3495⟩,⟨Z1021,(R u108 Z1852 108),Z2699,Z3760⟩⟩,⟨⟨⟨Z287,Z3955,Z287,Z287⟩,Z1228,(R (R Z2138 u44 44) u58 58),(R u121 Z2932 121)⟩,⟨⟨Z554,Z4046,Z554,Z554⟩,(R u62 Z1504 62),Z2359,Z3247⟩,⟨⟨(R u76 Z821 76),Z4120,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1647,Z2600,Z3570⟩,⟨(R u85 Z1064 85),(R u101 Z1901 101),(R u62 Z2771 62),Z3789⟩⟩⟩,⟨⟨⟨⟨Z35,Z3864,Z35,Z35⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z2839⟩,⟨⟨(R u1 Z414 1),Z3998,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1310 u28 28) u58 58),Z2214,(R Z2998 u126 126)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4068,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R Z1548 u126 126),(R u15 Z2400 15),(R Z3314 u126 126)⟩,⟨⟨Z923,Z4144,Z923,Z923⟩,Z1750,Z2646,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3896,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),Z2020,Z2878⟩,⟨⟨(R Z480 u12 12),(R Z4017 u20 20),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1355,(R u108 Z2266 108),(R u108 Z3095 108)⟩,⟨⟨(R u15 Z727 15),Z4085,(R u15 Z727 15),(R u15 Z727 15)⟩,(R u15 Z1570 15),(R Z2459 u64 64),Z3353⟩,⟨⟨Z968,Z4166,Z968,Z968⟩,Z1799,Z2684,Z3715⟩⟩,⟨⟨⟨Z180,Z3942,Z180,Z180⟩,Z1214,(R u57 Z2070 57),Z2909⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,(R u21 Z1452 21),(R u62 Z2332 62),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R u15 Z787 15),(R Z4107 u36 36),(R u15 Z787 15),(R u15 Z787 15)⟩,(R (R Z1628 u28 28) u64 64),Z2560,Z3517⟩,⟨Z1031,Z1867,(R u37 (R u21 Z2719 21) 37),Z3764⟩⟩,⟨⟨⟨(R u15 Z305 15),Z3960,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1235,(R (R Z2143 u44 44) u58 58),(R u121 Z2936 121)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4051,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1512,(R Z2376 u126 126),Z3260⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4125,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1655 u92 92),Z2610,Z3578⟩,⟨(R u85 Z1069 85),(R u37 Z1908 37),Z2795,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),(R u101 Z1932 101),Z2811⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3985,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1251 57),Z2170,(R u121 Z2941 121)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4056,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,(R u62 Z1518 62),Z2385,Z3296⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4130,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),Z2626,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u101 Z1986 101),Z2850⟩,⟨⟨(R u65 Z443 65),Z4003,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1319,(R u108 Z2254 108),(R u121 Z3037 121)⟩,⟨⟨Z674,Z4073,Z674,Z674⟩,(R u15 Z1556 15),Z2416,Z3321⟩,⟨⟨Z928,Z4150,Z928,Z928⟩,Z1758,Z2658,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3905,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),Z2043,Z2887⟩,⟨⟨Z491,(R (R Z4022 u20 20) u36 36),Z491,Z491⟩,(R Z1367 u59 59),Z2276,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u15 Z736 15),Z4093,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1583,(R u108 Z2478 108),Z3412⟩,⟨Z980,Z1812,Z2689,Z3722⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3948,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1220,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨(R u15 Z531 15),Z4039,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u85 Z1482 85),(R u62 Z2341 62),Z3211⟩,⟨⟨(R u76 Z814 76),(R Z4113 u36 36),(R u76 Z814 76),(R u76 Z814 76)⟩,Z1634,Z2588,Z3545⟩,⟨(R Z1040 u92 92),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),(R u101 Z1938 101),Z2815⟩,⟨⟨Z401,Z3990,Z401,Z401⟩,(R u121 Z1271 121),(R (R Z2194 u44 44) u59 59),(R u121 Z2945 121)⟩,⟨⟨(R u15 Z621 15),Z4060,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1527,(R u15 Z2389 15),Z3300⟩,⟨⟨Z901,Z4135,Z901,Z901⟩,(R u101 (R u65 Z1703 65) 101),Z2636,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),Z2856⟩,⟨⟨Z465,Z4008,Z465,Z465⟩,(R Z1336 u92 92),(R u108 (R u76 Z2258 76) 108),(R u121 Z3041 121)⟩,⟨⟨Z707,Z4078,Z707,Z707⟩,Z1560,(R Z2431 u79 79),Z3328⟩,⟨⟨Z934,Z4155,Z934,Z934⟩,Z1765,Z2676,Z3694⟩⟩,⟨⟨⟨Z139,Z3909,Z139,Z139⟩,Z1190,Z2054,Z2899⟩,⟨⟨(R u76 Z498 76),(R Z4026 u20 20),(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1389 u92 92),(R u101 Z2304 101),(R u121 Z3144 121)⟩,⟨⟨(R u15 Z749 15),Z4097,(R u15 Z749 15),(R u15 Z749 15)⟩,Z1592,Z2511,Z3467⟩,⟨Z988,Z1845,Z2694,Z3756⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3952,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1225,Z2112,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z546 76),Z4043,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1500,(R u62 Z2346 62),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z818,Z4117,Z818,Z818⟩,Z1641,Z2592,Z3564⟩,⟨(R u85 Z1060 85),(R u101 Z1895 101),(R u62 Z2767 62),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z1958,Z2830⟩,⟨⟨Z405,Z3995,Z405,Z405⟩,Z1288,(R u108 Z2203 108),(R u121 Z2980 121)⟩,⟨⟨Z650,Z4065,Z650,Z650⟩,Z1538,Z2394,Z3310⟩,⟨⟨Z920,Z4140,Z920,Z920⟩,Z1732,Z2643,Z3641⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,(R u85 Z1156 85),Z2009,Z2863⟩,⟨⟨Z477,Z4012,Z477,Z477⟩,(R Z1340 u92 92),(R u108 Z2263 108),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z721,Z4082,Z721,Z721⟩,(R u15 Z1565 15),(R (R Z2456 u44 44) u64 64),Z3337⟩,⟨⟨(R Z957 u20 20),Z4161,(R Z957 u20 20),(R Z957 u20 20)⟩,(R Z1787 u36 36),Z2680,Z3710⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3915,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1202,Z2059,Z2906⟩,⟨⟨Z502,(R Z4030 u20 20),Z502,Z502⟩,Z1393,Z2325,(R u62 Z3167 62)⟩,⟨⟨(R u15 Z781 15),(R Z4104 u36 36),(R u15 Z781 15),(R u15 Z781 15)⟩,(R Z1605 u79 79),Z2547,Z3500⟩,⟨Z1022,(R u108 Z1853 108),Z2700,Z3761⟩⟩,⟨⟨⟨Z288,Z3956,Z288,Z288⟩,Z1230,(R (R Z2140 u44 44) u58 58),(R u121 Z2933 121)⟩,⟨⟨Z558,Z4047,Z558,Z558⟩,(R u62 Z1507 62),Z2362,Z3252⟩,⟨⟨(R u76 Z822 76),Z4121,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1648,Z2601,Z3572⟩,⟨(R u85 Z1065 85),(R u101 (R Z1904 u69 69) 101),Z2776,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),(R u37 Z1969 37),Z2840⟩,⟨⟨Z429,Z3999,Z429,Z429⟩,(R (R Z1311 u28 28) u58 58),Z2222,(R u121 Z3026 121)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4069,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R Z1550 u126 126),(R u15 Z2401 15),(R Z3316 u126 126)⟩,⟨⟨Z924,Z4145,Z924,Z924⟩,Z1752,Z2647,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3898,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),Z2025,(R Z2880 u64 64)⟩,⟨⟨(R Z481 u12 12),(R Z4018 u20 20),(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1363 u28 28) u59 59),(R u108 (R u76 Z2267 76) 108),(R Z3100 u92 92)⟩,⟨⟨(R u15 Z728 15),Z4086,(R u15 Z728 15),(R u15 Z728 15)⟩,Z1571,(R (R Z2460 u44 44) u64 64),Z3375⟩,⟨Z969,Z1801,Z2685,Z3716⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z3943 u20 20),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1215,(R u57 Z2074 57),Z2910⟩,⟨⟨(R u15 Z524 15),Z4035,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u21 Z1458 21),Z2333,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z791,(R Z4108 u36 36),Z791,Z791⟩,(R (R Z1629 u28 28) u64 64),(R Z2562 u58 58),Z3519⟩,⟨(R Z1036 u92 92),(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37),Z3765⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z3981 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u57 Z1239 57),(R u108 Z2147 108),(R u121 Z2937 121)⟩,⟨⟨(R u108 (R u76 Z598 76) 108),Z4052,(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,(R u62 Z1513 62),(R Z2379 u126 126),Z3261⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4126,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1657 u92 92),Z2613,Z3579⟩,⟨(R u85 Z1073 85),(R u37 Z1910 37),Z2798,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z2812⟩,⟨⟨Z353,Z3986,Z353,Z353⟩,Z1256,Z2188,(R u121 Z2942 121)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4057,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R u62 Z1519 62),(R u15 Z2386 15),Z3297⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4132,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1678 1) 37),Z2627,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R u101 Z1987 101),Z2851⟩,⟨⟨(R u65 Z447 65),Z4004,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1322,(R u108 Z2255 108),(R u121 Z3038 121)⟩,⟨⟨Z683,Z4074,Z683,Z683⟩,Z1557,Z2420,Z3322⟩,⟨⟨Z929,Z4151,Z929,Z929⟩,Z1760,(R (R Z2670 u20 20) u36 36),Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3906 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),Z2045,Z2888⟩,⟨⟨Z495,(R Z4023 u20 20),Z495,Z495⟩,Z1381,(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨(R u15 Z739 15),Z4094,(R u15 Z739 15),(R u15 Z739 15)⟩,Z1584,Z2485,Z3420⟩,⟨Z982,Z1813,Z2691,Z3724⟩⟩,⟨⟨⟨Z186,(R Z3949 u36 36),Z186,Z186⟩,Z1221,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z532,Z4040,Z532,Z532⟩,(R u85 Z1487 85),Z2342,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z815 76),Z4114,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1635,Z2589,Z3557⟩,⟨(R Z1041 u92 92),(R u101 Z1891 101),Z2753,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),(R u101 Z1939 101),Z2823⟩,⟨⟨Z402,Z3992,Z402,Z402⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),(R u121 Z2974 121)⟩,⟨⟨(R u15 Z622 15),Z4061,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1529,Z2390,Z3307⟩,⟨⟨Z903,Z4136,Z903,Z903⟩,(R u101 (R u65 Z1704 65) 101),Z2639,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),(R u101 Z1997 101),Z2858⟩,⟨⟨Z466,Z4009,Z466,Z466⟩,(R Z1337 u92 92),(R u108 (R u76 Z2259 76) 108),Z3052⟩,⟨⟨Z718,(R Z4079 u36 36),Z718,Z718⟩,(R u15 Z1561 15),(R Z2433 u79 79),Z3331⟩,⟨⟨Z936,Z4156,Z936,Z936⟩,Z1782,Z2677,Z3696⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3910,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,Z1191,Z2056,Z2900⟩,⟨⟨(R u76 Z499 76),(R Z4027 u20 20),(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1390 u92 92),(R u101 Z2311 101),(R u121 Z3150 121)⟩,⟨⟨Z777,Z4098,Z777,Z777⟩,Z1597,(R u121 Z2516 121),Z3488⟩,⟨Z1016,(R u108 Z1846 108),Z2696,Z3758⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3953,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1226,Z2117,(R u121 Z2930 121)⟩,⟨⟨(R u76 Z547 76),Z4044,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1501,(R u62 Z2348 62),Z3241⟩,⟨⟨Z819,Z4118,Z819,Z819⟩,Z1642,Z2593,Z3566⟩,⟨(R u85 Z1061 85),(R u101 Z1896 101),(R u62 Z2768 62),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z2837⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,Z1294,(R u108 Z2204 108),(R u121 Z2981 121)⟩,⟨⟨Z651,Z4066,Z651,Z651⟩,Z1540,(R u15 Z2395 15),(R Z3311 u126 126)⟩,⟨⟨Z921,Z4141,Z921,Z921⟩,(R Z1734 u36 36),Z2644,Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),Z2011,Z2871⟩,⟨⟨Z478,Z4015,Z478,Z478⟩,Z1341,(R u108 (R u76 Z2264 76) 108),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z722,Z4083,Z722,Z722⟩,Z1566,(R Z2457 u44 44),Z3339⟩,⟨⟨(R Z959 u20 20),Z4162,(R Z959 u20 20),(R Z959 u20 20)⟩,(R Z1788 u36 36),Z2682,Z3712⟩⟩,⟨⟨⟨Z177,Z3917,Z177,Z177⟩,(R Z1205 u20 20),Z2064,Z2907⟩,⟨⟨Z504,(R Z4031 u20 20),Z504,Z504⟩,Z1447,Z2329,(R u62 Z3168 62)⟩,⟨⟨(R u15 Z785 15),(R Z4105 u36 36),(R u15 Z785 15),(R u15 Z785 15)⟩,Z1606,Z2551,Z3501⟩,⟨Z1027,(R u108 Z1858 108),(R u37 (R u21 Z2710 21) 37),Z3762⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3957,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1231,(R (R Z2141 u44 44) u58 58),(R u121 Z2934 121)⟩,⟨⟨(R Z564 u79 79),Z4049,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u62 Z1510 62),Z2370,Z3258⟩,⟨⟨(R Z827 u79 79),Z4123,(R Z827 u79 79),(R Z827 u79 79)⟩,(R Z1653 u92 92),Z2604,Z3574⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),Z2791,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z2841⟩,⟨⟨(R u65 Z434 65),Z4000,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2251 108),(R u121 Z3027 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4070,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R Z1551 u126 126),(R u15 Z2402 15),Z3317⟩,⟨⟨Z925,Z4147,Z925,Z925⟩,Z1754,Z2648,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3899,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),Z2031,(R Z2881 u64 64)⟩,⟨⟨(R u76 Z486 76),(R Z4019 u20 20),(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1364 u28 28) u59 59),(R u108 (R u76 Z2268 76) 108),Z3105⟩,⟨⟨(R u15 Z730 15),Z4088,(R u15 Z730 15),(R u15 Z730 15)⟩,(R u15 Z1572 15),(R (R Z2461 u44 44) u64 64),Z3380⟩,⟨Z970,Z1808,Z2686,Z3718⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3944,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1216,(R u57 Z2076 57),Z2911⟩,⟨⟨(R u15 Z525 15),Z4036,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u85 Z1475 85),(R u62 Z2335 62),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨Z792,(R Z4109 u36 36),Z792,Z792⟩,(R Z1630 u64 64),(R Z2563 u58 58),Z3521⟩,⟨(R Z1037 u92 92),(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101),Z3773⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z3982 u20 20),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u57 Z1242 57),Z2152,(R u121 Z2938 121)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4053 u36 36),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1514,(R Z2380 u126 126),Z3262⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4127,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1658 u92 92),(R Z2615 u59 59),Z3598⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),(R Z2803 u126 126),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R u101 Z1936 101),Z2813⟩,⟨⟨Z374,Z3987,Z374,Z374⟩,(R u121 Z1265 121),(R (R Z2191 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,(R u62 Z1520 62),Z2387,Z3298⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4133,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2630,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),(R u101 Z1988 101),Z2852⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,Z1331,(R u108 (R u76 Z2256 76) 108),(R u121 Z3039 121)⟩,⟨⟨Z694,Z4075,Z694,Z694⟩,Z1558,Z2425,Z3325⟩,⟨⟨Z930,Z4153,Z930,Z930⟩,Z1761,Z2674,Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3907,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,Z2049,Z2889⟩,⟨⟨(R u76 Z496 76),(R Z4024 u20 20),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1384,(R u37 Z2290 37),(R u57 Z3118 57)⟩,⟨⟨(R u15 Z747 15),Z4095,(R u15 Z747 15),(R u15 Z747 15)⟩,Z1586,Z2488,Z3445⟩,⟨Z983,Z1814,Z2692,Z3735⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3950,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1222,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z541 76),Z4041,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u85 Z1488 85),(R u62 Z2343 62),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u76 Z816 76),Z4115,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1636,Z2590,Z3560⟩,⟨(R u21 Z1052 21),(R u101 Z1892 101),(R u62 Z2764 62),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),(R u101 Z1940 101),Z2824⟩,⟨⟨Z403,(R Z3993 u36 36),Z403,Z403⟩,(R u121 Z1277 121),(R u108 Z2198 108),(R u121 Z2975 121)⟩,⟨⟨(R u15 Z630 15),Z4062,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1532,(R u15 Z2391 15),Z3308⟩,⟨⟨(R Z904 u20 20),Z4137,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1712,Z2641,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u101 Z1998 101),Z2859⟩,⟨⟨Z469,Z4010,Z469,Z469⟩,(R Z1338 u92 92),(R u108 Z2260 108),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z719,(R Z4080 u36 36),Z719,Z719⟩,Z1562,Z2435,Z3333⟩,⟨⟨Z954,Z4157,Z954,Z954⟩,Z1783,Z2678,Z3707⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3913,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1196,Z2057,Z2903⟩,⟨⟨(R u76 Z500 76),(R Z4028 u20 20),(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1391 u92 92),(R u101 Z2317 101),(R Z3155 u126 126)⟩,⟨⟨(R u15 Z779 15),Z4102,(R u15 Z779 15),(R u15 Z779 15)⟩,(R Z1600 u79 79),Z2537,Z3491⟩,⟨Z1019,(R u108 Z1849 108),Z2697,Z3759⟩⟩,⟨⟨⟨Z284,Z3954,Z284,Z284⟩,Z1227,Z2135,(R u121 Z2931 121)⟩,⟨⟨(R u76 Z548 76),Z4045,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1503,(R u62 Z2349 62),Z3246⟩,⟨⟨(R u76 Z820 76),Z4119,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1646,Z2594,Z3569⟩,⟨(R u85 Z1062 85),(R u101 Z1898 101),(R u62 Z2770 62),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3863,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u37 Z1960 37),Z2838⟩,⟨⟨(R u1 Z408 1),Z3997,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1305,(R u108 Z2205 108),(R u121 Z2982 121)⟩,⟨⟨Z654,(R Z4067 u36 36),Z654,Z654⟩,Z1543,Z2399,(R Z3313 u126 126)⟩,⟨⟨Z922,Z4143,Z922,Z922⟩,(R Z1735 u36 36),Z2645,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1158 85),Z2019,Z2872⟩,⟨⟨Z479,Z4016,Z479,Z479⟩,Z1353,(R u108 (R u76 Z2265 76) 108),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z723,Z4084,Z723,Z723⟩,(R u15 Z1569 15),(R (R Z2458 u44 44) u64 64),Z3341⟩,⟨⟨Z967,Z4164,Z967,Z967⟩,Z1797,Z2683,Z3713⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3941,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1213,(R u57 Z2067 57),Z2908⟩,⟨⟨Z505,(R Z4033 u20 20),Z505,Z505⟩,(R u21 Z1449 21),Z2330,(R u62 Z3178 62)⟩,⟨⟨(R u15 Z786 15),(R Z4106 u36 36),(R u15 Z786 15),(R u15 Z786 15)⟩,Z1609,Z2553,Z3505⟩,⟨Z1028,(R u108 Z1861 108),(R u37 (R u21 Z2716 21) 37),Z3763⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3958,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1232,(R Z2142 u58 58),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z592 76),Z4050,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1511,Z2373,Z3259⟩,⟨⟨Z830,Z4124,Z830,Z830⟩,(R Z1654 u92 92),Z2606,Z3575⟩,⟨(R u85 Z1068 85),(R u37 Z1907 37),Z2792,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R u37 Z1972 37),Z2842⟩,⟨⟨(R u65 Z437 65),Z4001,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1313 u58 58),(R u108 Z2252 108),(R u121 Z3029 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4071,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1553,Z2411,Z3318⟩,⟨⟨Z926,Z4148,Z926,Z926⟩,Z1755,Z2649,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3900 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R Z2033 u36 36),(R Z2884 u64 64)⟩,⟨⟨(R u76 Z488 76),(R Z4020 u20 20),(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1365 u28 28) u59 59),(R u108 (R u76 Z2269 76) 108),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u15 Z731 15),Z4090,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u15 Z1573 15),(R u108 Z2472 108),Z3399⟩,⟨Z971,Z1809,Z2687,Z3719⟩⟩,⟨⟨⟨Z183,Z3945,Z183,Z183⟩,Z1217,(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨Z528,Z4037,Z528,Z528⟩,(R u85 Z1478 85),(R u62 Z2339 62),(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z793,(R Z4110 u36 36),Z793,Z793⟩,(R (R Z1631 u28 28) u64 64),(R Z2565 u58 58),Z3524⟩,⟨Z1038,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),Z3774⟩⟩,⟨⟨⟨Z345,Z3983,Z345,Z345⟩,(R u57 Z1245 57),(R u108 Z2154 108),(R u121 Z2939 121)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4054,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,(R u62 Z1515 62),Z2382,Z3263⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4128,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2616 u59 59),Z3613⟩,⟨Z1076,(R u37 Z1913 37),(R Z2804 u126 126),Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
