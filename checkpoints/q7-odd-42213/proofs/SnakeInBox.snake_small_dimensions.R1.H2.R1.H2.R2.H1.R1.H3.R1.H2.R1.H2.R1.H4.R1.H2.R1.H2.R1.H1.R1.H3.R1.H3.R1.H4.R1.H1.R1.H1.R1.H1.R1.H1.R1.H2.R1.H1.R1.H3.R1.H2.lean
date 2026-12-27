import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506535) (lf 57349) (lf 57349)) (lf 1333088032240467976) (lf 13490512009) (lf 132507192058063)) (node (node (lf 7379382255801213173892) (lf 98966515908636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695672361) (lf 62128917192721) (lf 16577650871)) (node (node (lf 30238247673875) (lf 2031683) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651925142) (lf 16980353243) (lf 9482770504547611443392)) (node (lf 12953329809) (lf 106115691405495) (lf 9076870068535266164902) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 1679555) (lf 62129722499121)) (node (node (lf 13892722831) (lf 1597603) (lf 13892722831) (lf 13892722831)) (lf 106114751766697) (lf 6107586579) (lf 16846119099)) (node (node (lf 1261021641035644936) (lf 138553498501216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280873) (lf 69825498701903) (lf 3178761)) (node (lf 55528088969221) (lf 1581121) (lf 136904835899561) (lf 3473729))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 7315496973) (lf 141303419347121)) (node (node (lf 7674638247921714299016) (lf 11275165736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 1540278906820018198) (lf 1720444884831944766)) (node (node (lf 981886983818403986) (lf 17047683198) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550824091) (lf 6913040483) (lf 3277083)) (node (lf 8412490009117514285188) (lf 565315) (lf 62129722662989) (lf 3293515))) (node (node (node (lf 13745036271623) (lf 92369177608216) (lf 13745036271623) (lf 13745036271623)) (lf 12819243183) (lf 14027448519) (lf 2023635)) (node (node (lf 15944596496389) (lf 131953610063926) (lf 15944596496389) (lf 15944596496389)) (lf 101167217918100) (lf 6241869907) (lf 141304358969585)) (node (lf 12819112091) (lf 8389042221) (lf 1062975421309026468) (lf 3522857)) (node (lf 127005338443943) (lf 15369543813) (lf 130307497500845) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (lf 92919941079177) (lf 13490495625) (lf 132507191861423)) (node (node (lf 112710479126669) (lf 13423050780) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446953) (lf 114912858284177) (lf 1153058410315186360)) (node (node (lf 47832447000599) (lf 15302459492) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719541) (lf 15101304989) (lf 3195139)) (node (lf 123708011454621) (lf 12953575607) (lf 128108608659657) (lf 3506487))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (lf 1433763) (lf 1794255) (lf 1657386792661942320)) (node (node (lf 13892968591) (lf 15302156388) (lf 13892968591) (lf 13892968591)) (lf 132504104607917) (lf 1728709) (lf 1711436586065690716)) (node (node (lf 153933305790472) (lf 16644866148) (lf 153933305790472) (lf 153933305790472)) (lf 7084382990303170461848) (lf 17114587355) (lf 3457297)) (node (lf 88255274378863047984037892) (lf 106115691389089) (lf 9150666052579048063144) (lf 3178821))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (lf 1062946280693858444) (lf 15906480325) (lf 8892402629997261095088)) (node (node (lf 1204243) (lf 105565196386356) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 1761481) (lf 141304358887615)) (node (lf 6241361941) (lf 4362559517) (lf 1603340847750594628) (lf 3195173)) (node (lf 56628003282983) (lf 1614019) (lf 68726792429645) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 13423018008) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 14966972615) (lf 2056371)) (node (node (lf 99516339626131) (lf 117660629778496) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 14967087323) (lf 141304358772929)) (node (lf 14966595735) (lf 11658900732827557789724) (lf 1612349146651181126) (lf 3260715)) (node (lf 100617059360903) (lf 56630687883271) (lf 9298226494919463764140) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 128105521160357) (lf 8560226109437932765320) (lf 140203773255855)) (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 91882494582086001678942224) (lf 132505178579089) (lf 8523833435)) (node (node (lf 12282175639) (lf 16107765872) (lf 12282175639) (lf 12282175639)) (lf 106115288719513) (lf 16980353181) (lf 3293443)) (node (lf 1368227) (lf 17114341567) (lf 132506789404841) (lf 3211583))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 1679437) (lf 132507192107217)) (node (node (lf 10035389090457605750796) (lf 2031651) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030800529) (lf 1810629) (lf 140754468946156)) (node (node (lf 1270046982634954770) (lf 138553901154406) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 9150449853405299277976) (lf 1843297) (lf 3375385)) (node (lf 125905692598437) (lf 141300197695665) (lf 876643) (lf 3227975))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 15906480269) (lf 1007699)) (node (node (lf 10403094675) (lf 16644472884) (lf 10403094675) (lf 10403094675)) (lf 3557187605) (lf 1843353) (lf 9445881521099733975230)) (node (lf 121506572230797) (lf 8389091357) (lf 1603340847750348836) (lf 3211559)) (node (lf 30239724199943) (lf 1613893) (lf 139104396091621) (lf 3490135))) (node (node (node (lf 92919001325703) (lf 126454038577176) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 14966972559) (lf 1126035161941164210)) (node (node (lf 99516071190661) (lf 16644571200) (lf 99516071190661) (lf 99516071190661)) (lf 1396146124410372118) (lf 1810525) (lf 141304224686305)) (node (lf 14966546575) (lf 35738356211759) (lf 131407277777063) (lf 3178801)) (node (lf 8486285992611741450374) (lf 127007083520135) (lf 62129856897071) (lf 3391845)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 745551) (lf 1974385)) (node (node (lf 1216014783430647814) (lf 139648446742556) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030849705) (lf 8855446076609772716176) (lf 16980599003)) (node (node (lf 118209782145159) (lf 16644751446) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297241) (lf 53332690034775) (lf 3449251)) (node (lf 29140078370853) (lf 12819292335) (lf 136905372803301) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 6241755205) (lf 141303419363505)) (node (node (lf 97316510998665) (lf 105564391079976) (lf 97316510998665) (lf 97316510998665)) (lf 3959857203) (lf 1761367) (lf 2089087)) (node (node (lf 12550643867) (lf 2031851) (lf 12550643867) (lf 12550643867)) (lf 4228341787) (lf 1585320401457348688) (lf 3490073)) (node (lf 125906229502117) (lf 1153027620231119008) (lf 1925347) (lf 3162443))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (lf 4228243471) (lf 7449747535) (lf 679987)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740197) (lf 16711950537) (lf 141304359002361)) (node (lf 990879889489084556) (lf 4362444829) (lf 130307497435301) (lf 3408169)) (node (lf 88859811084653856798556166) (lf 15369576645) (lf 139104396091565) (lf 3178845))) (node (node (node (lf 92919001325701) (lf 138548666662936) (lf 92919001325701) (lf 92919001325701)) (lf 35737416622097) (lf 62128917192783) (lf 16712130743)) (node (node (lf 12147990677) (lf 1638595) (lf 12147990677) (lf 12147990677)) (lf 105015777091735) (lf 53332555702301) (lf 141303956119745)) (node (lf 999903581619536014) (lf 69823216672815) (lf 9076870068535266394310) (lf 3391797)) (node (lf 26940786663433) (lf 8486466157489704943750) (lf 69826438291503) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 155653) (lf 155653)) (lf 1333091880732508168) (lf 128106595147913) (lf 132507192058031)) (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (lf 62126769446957) (lf 12396644407632502292496) (lf 17249018089)) (node (node (lf 47830433718291) (lf 2031811) (lf 47830433718291) (lf 47830433718291)) (lf 9076626847213796245654) (lf 14832853149) (lf 9482761497348356702400)) (node (lf 15101075617) (lf 12953575611) (lf 9076870067985174806694) (lf 3408183))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 1794253) (lf 1657386792662171728)) (node (node (lf 113811198713999) (lf 1638435) (lf 113811198713999) (lf 113811198713999)) (lf 97318390276241) (lf 1794259) (lf 9372081034554964132026)) (node (node (lf 1261021641035644936) (lf 139653010145376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280857) (lf 69825364451415) (lf 3211529)) (node (lf 55528894341157) (lf 4362592305) (lf 128108474212521) (lf 3506497))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 14832771277) (lf 132507057660081)) (node (node (lf 7674638256168252850316) (lf 16644374568) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 16845856923) (lf 15504023779) (lf 3293467)) (node (lf 8412526040113556504708) (lf 581699) (lf 62129722662957) (lf 3342667))) (node (node (node (lf 22541666164743) (lf 98966247473176) (lf 22541666164743) (lf 22541666164743)) (lf 16040468655) (lf 14966989007) (lf 2023603)) (node (node (lf 29139004497941) (lf 16644489270) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 8255152219) (lf 141304358969569)) (node (lf 14966595739) (lf 8389042205) (lf 1062977070777794724) (lf 3162411)) (node (lf 100616656707719) (lf 8412634141899923931268) (lf 139104127393965) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 15638077641) (lf 140203773452495)) (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (lf 62125695639569) (lf 132505178595473) (lf 2056315)) (node (node (lf 47832446984211) (lf 15436677222) (lf 47832446984211) (lf 47832446984211)) (lf 101717107974313) (lf 139103322218653) (lf 3227907)) (node (lf 303139) (lf 140200686117047) (lf 128108608659625) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 1925327) (lf 1657386792527724592)) (node (node (lf 927837190414786694) (lf 15436374118) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833297) (lf 1728661) (lf 141304224768221)) (node (node (lf 153933305774088) (lf 139653278580836) (lf 153933305774088) (lf 153933305774088)) (lf 9150449853405433594008) (lf 17114587351) (lf 3522833)) (node (lf 88255274414894044026257412) (lf 141300197744825) (lf 8855486620552901755048) (lf 3227973))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 13758931085) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 13423247412) (lf 1543675923) (lf 1543675923)) (lf 6863008549520194945170) (lf 2040023) (lf 140204578824383)) (node (lf 6241361933) (lf 8389140539) (lf 1603340847750594596) (lf 3227941)) (node (lf 30239321546759) (lf 1630403) (lf 68726792429613) (lf 3408215))) (node (node (node (lf 9740061023700435124228) (lf 117657945423896) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040583343) (lf 16040714439) (lf 1859795)) (node (node (lf 10537312403) (lf 123158187999296) (lf 10537312403) (lf 10537312403)) (lf 34638307581975) (lf 16846135515) (lf 141304224751857)) (node (lf 14966595727) (lf 1564735) (lf 1612349146651181094) (lf 3309867)) (node (lf 127005875364007) (lf 12027736546106338197510) (lf 1957999) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 647245) (lf 8855513644349823500462)) (node (node (lf 918828892453732493) (lf 10469859356) (lf 918828892453732493) (lf 918828892453732493)) (lf 91882494649641645491191824) (lf 132505178546321) (lf 8523833403)) (node (node (lf 12282159251) (lf 2031816) (lf 12282159251) (lf 12282159251)) (lf 136902151184567) (lf 139103053652125) (lf 3326211)) (node (lf 1466531) (lf 12819325111) (lf 136904835915977) (lf 3244351))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 5436448837) (lf 132507192107185)) (node (node (lf 10035389090457605750792) (lf 2031779) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607889) (lf 1810581) (lf 140754468946140)) (node (node (lf 1270064576834273307) (lf 139653412798566) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 516155) (lf 53332690051153) (lf 3408153)) (node (lf 99517145063557) (lf 141300197695649) (lf 1007723) (lf 3260743))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 14161191059) (lf 139650057355316) (lf 14161191059) (lf 14161191059)) (lf 29140480991253) (lf 2040009) (lf 9445881521099197104318)) (node (lf 720662262378037388) (lf 4362510381) (lf 128108474425509) (lf 3227943)) (node (lf 56628540203047) (lf 1459208065340948484) (lf 132507057823949) (lf 3539287))) (node (node (node (lf 110512261111943) (lf 10201423896) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622121) (lf 16040714383) (lf 17114800375)) (node (node (lf 12147957909) (lf 138551351017536) (lf 12147957909) (lf 12147957909)) (lf 1396149973036613654) (lf 68725987057755) (lf 141304224686273)) (node (lf 855771900466610318) (lf 69823350956087) (lf 128108608413863) (lf 3211569)) (node (lf 8486322021408760414342) (lf 127008023109831) (lf 69826572574799) (lf 3424613)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 745539) (lf 62129856946257)) (node (node (lf 9731956871) (lf 11275624488) (lf 9731956871) (lf 9731956871)) (lf 106114751783057) (lf 1728595) (lf 16980598971)) (node (node (lf 7896026202252887867526) (lf 126458870415456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288703145) (lf 69825498701915) (lf 3514795)) (node (lf 55528357437477) (lf 140200551833775) (lf 132506789388489) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (lf 368677) (lf 7315497029) (lf 141303419347177)) (node (node (lf 97317584773257) (lf 13423149096) (lf 97317584773257) (lf 97317584773257)) (lf 3557187603) (lf 52232641372183) (lf 69826438225983)) (node (node (lf 14698127515) (lf 16644964464) (lf 14698127515) (lf 14698127515)) (lf 8254906427) (lf 193520556818512) (lf 3522841)) (node (lf 125905692565637) (lf 1153027620231053472) (lf 2056427) (lf 3195211))) (node (node (node (lf 13356032135) (lf 16644177936) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 6375989319) (lf 1666398938913718322)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 99517816152213) (lf 1117015867253129368) (lf 141304359002353)) (node (lf 990878240020267148) (lf 8389140525) (lf 1062977070778040516) (lf 3424553)) (node (lf 88859811120685952352403462) (lf 13490495621) (lf 132507057627309) (lf 3277149))) (node (node (node (lf 110512261111941) (lf 139648178307096) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446959) (lf 53331750412305) (lf 17114783975)) (node (node (lf 12147925125) (lf 15033983072) (lf 12147925125) (lf 12147925125)) (lf 101717107859607) (lf 68725987057693) (lf 9482770506747171700960)) (node (lf 999903581216882830) (lf 11732417495893935570990) (lf 9076870068535266394278) (lf 3473717)) (node (lf 26940786647049) (lf 13490512069) (lf 110620845065368920025317422) (lf 3408231))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (lf 1333091880732491784) (lf 14027399365) (lf 140203907735759)) (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (lf 62125695672337) (lf 12396716465226540220432) (lf 17249018041)) (node (node (lf 30238247673863) (lf 14362935382) (lf 30238247673863) (lf 30238247673863)) (lf 9076653869361651826838) (lf 139103053766813) (lf 3162371)) (node (lf 88521223381137) (lf 140200686117051) (lf 132506789404901) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3473779) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 1925325) (lf 1657386792662171696)) (node (node (lf 11745222791) (lf 1638563) (lf 11745222791) (lf 11745222791)) (lf 132503030833321) (lf 1728659) (lf 2072701)) (node (node (lf 153933305790484) (lf 126459138850916) (lf 153933305790484) (lf 153933305790484)) (lf 136902151184553) (lf 69825364418639) (lf 3227913)) (node (lf 55528894275589) (lf 175926223028272) (lf 136905372803241) (lf 3522881))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 15906513101) (lf 9445818464107210014928)) (node (node (lf 7674638256168252850312) (lf 139649252048936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 14967038151) (lf 14093884496544365527102)) (node (lf 1946329101) (lf 1126004372998078618) (lf 8634112179769926238370) (lf 3522845)) (node (lf 1368103) (lf 680003) (lf 68727060930637) (lf 3178833))) (node (node (node (lf 13745036271621) (lf 100065759117336) (lf 13745036271621) (lf 13745036271621)) (lf 12819226791) (lf 16040730831) (lf 2056419)) (node (node (lf 29138736029701) (lf 139650191573046) (lf 29138736029701) (lf 29138736029701)) (lf 99517749035156) (lf 8255135771) (lf 141304358969537)) (node (lf 10805764239) (lf 8388976669) (lf 1892455) (lf 3195179)) (node (lf 127005875314855) (lf 1630279) (lf 8855504637150434525356) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 101716705222821) (lf 14027399305) (lf 140203773452463)) (node (node (lf 112710479093893) (lf 123155772080156) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446929) (lf 132505178579145) (lf 8523849851)) (node (node (lf 47832446984199) (lf 1638507) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297269) (lf 16980353229) (lf 3252619)) (node (lf 319523) (lf 12953575599) (lf 136905372803303) (lf 3178813))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 1794243) (lf 132507192107241)) (node (node (lf 1187857) (lf 1925283) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 14832787605) (lf 141304224653533)) (node (node (lf 12416458905) (lf 15435915366) (lf 12416458905) (lf 12416458905)) (lf 9150418326558640242840) (lf 17114587343) (lf 3391763)) (node (lf 99517413531813) (lf 141300197744817) (lf 893035) (lf 3293509))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 15906611405) (lf 9445818463007429755056)) (node (node (lf 82814444134824463330082835) (lf 117659824472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482805) (lf 1843401) (lf 9445881521099734106334)) (node (lf 10478164980977407000588) (lf 3959857181) (lf 1603336999258325028) (lf 3309861)) (node (lf 56628540153895) (lf 1728707) (lf 110016824881924623630434348) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 123155503644696) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 13893165199) (lf 1859763)) (node (node (lf 12147925139) (lf 126456722931776) (lf 12147925139) (lf 12147925139)) (lf 1396149973036711974) (lf 14967070875) (lf 141304224751841)) (node (lf 10403111055) (lf 35738356244535) (lf 1612345298024710182) (lf 3326251)) (node (lf 127005875298439) (lf 127007486189767) (lf 69826572574823) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (lf 8560118009301034123428) (lf 630851) (lf 9372026984762365821102)) (node (node (lf 918828892453707908) (lf 131951865233436) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 8855446076609906966728) (lf 8255135803)) (node (node (lf 118209782145171) (lf 16913072252) (lf 118209782145171) (lf 118209782145171)) (lf 101717107875993) (lf 9298167940976811278492) (lf 3350935)) (node (lf 1859747) (lf 140200551866551) (lf 136904835915945) (lf 3277119))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 6241787981) (lf 132507192074417)) (node (node (lf 10035389090457605734408) (lf 98967321215016) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1466419) (lf 1613973) (lf 139105000063196)) (node (node (lf 1270064576834265106) (lf 16107044971) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 483379) (lf 1585320401457348688) (lf 3424537)) (node (lf 125906229469349) (lf 869299194036617376) (lf 1941739) (lf 3293511))) (node (node (node (lf 13355835527) (lf 13422952464) (lf 13355835527) (lf 13355835527)) (lf 3154436111) (lf 1695823) (lf 811091)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (lf 3557072917) (lf 1646745) (lf 9445881518900173848766)) (node (lf 8117288054694580748428) (lf 4362510365) (lf 130307497681061) (lf 3309863)) (node (lf 56628540137479) (lf 13758963909) (lf 132507057823917) (lf 3359067))) (node (node (node (lf 92918464454789) (lf 131951596797976) (lf 92918464454789) (lf 92918464454789)) (lf 26941189333009) (lf 8781650092566125265038) (lf 16712130791)) (node (node (lf 99516339626117) (lf 139650862661696) (lf 99516339626117) (lf 99516339626117)) (lf 101717107957927) (lf 53332555816989) (lf 141304224555201)) (node (lf 999903581619568790) (lf 69823350956079) (lf 127008828350631) (lf 3326257)) (node (lf 8486322024707295297670) (lf 127008023044231) (lf 69826572574767) (lf 3457381)))) (node (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 12175328519692063703106) (lf 62129856946225)) (node (node (lf 113809185431687) (lf 12080930868) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607919) (lf 6107619411) (lf 17114816731)) (node (node (lf 1253401) (lf 15772418144) (lf 1253401) (lf 1253401)) (lf 136902151184565) (lf 53332690001999) (lf 3547567)) (node (lf 29139809902597) (lf 17114325175) (lf 132506789388457) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 892973) (lf 7315628109) (lf 132507057856689)) (node (node (lf 6493974569610265067656) (lf 117659019165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959873587) (lf 1540282755446358086) (lf 1720444884832075870)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 8254873627) (lf 193520556802128) (lf 3195163)) (node (lf 125906229436549) (lf 9445602264933327044768) (lf 1941613) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 138548129792016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91277957943850287122137102) (lf 7449731143) (lf 2056439)) (node (node (lf 15944596496403) (lf 126456051843126) (lf 15944596496403) (lf 15944596496403)) (lf 101716973625493) (lf 1794139) (lf 141304359002337)) (node (lf 990879889489035404) (lf 8389140509) (lf 1062977070778040484) (lf 3457321)) (node (lf 100617059377319) (lf 125907571875973) (lf 139104127590605) (lf 3293533))) (node (node (node (lf 110512261177481) (lf 10940022812) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688721) (lf 62128917192781) (lf 17114783927)) (node (node (lf 6641530511650192507012) (lf 15301640259) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7010591510958326464662) (lf 12839492374438441861196) (lf 9482770506747171569856)) (node (lf 10805813393) (lf 11732696719620923932718) (lf 8781695141208057757862) (lf 3506485)) (node (lf 10920688686960707141640) (lf 110514274869385) (lf 110621361574202983892762670) (lf 3424615))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335525) (lf 15638012101) (lf 140203907735727)) (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (lf 35737416572945) (lf 132505178595529) (lf 16712016057)) (node (node (lf 47830433718279) (lf 15034024032) (lf 47830433718279) (lf 47830433718279)) (lf 9076653868811560468630) (lf 16980386013) (lf 3187075)) (node (lf 106113677893777) (lf 106115691372719) (lf 136904835916005) (lf 3473719))) (node (node (node (lf 4630683653) (lf 3506547) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 1695939) (lf 13577312605488510795824)) (node (node (lf 13892706439) (lf 15033720928) (lf 13892706439) (lf 13892706439)) (lf 106114751766673) (lf 1810643) (lf 8389501021)) (node (node (lf 1261021641035644936) (lf 15301697636) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614182553) (lf 15101321423) (lf 3293455)) (node (lf 88253503491431971867082756) (lf 106115691389105) (lf 132506789159081) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 14832738501) (lf 9445818464107210014896)) (node (node (lf 7674638256168252833928) (lf 100067638165556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 14430036119) (lf 141304358887647)) (node (lf 51129237020685) (lf 4362559541) (lf 1876069) (lf 3178789)) (node (lf 30239724216359) (lf 811075) (lf 68727060930605) (lf 3244369))) (node (node (node (lf 22541666164741) (lf 105563317338136) (lf 22541666164741) (lf 22541666164741)) (lf 11745419407) (lf 14027448463) (lf 2056403)) (node (node (lf 10182836931262867980292) (lf 13423345728) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101167217803412) (lf 104576584825608357357961242) (lf 141304358904001)) (node (lf 12819112087) (lf 11658900736126495326236) (lf 61029808136231) (lf 3244331)) (node (lf 127004935774343) (lf 56630687948871) (lf 9298240007368015970476) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (lf 101716168319113) (lf 15638012041) (lf 131407143362735)) (node (node (lf 112711552966797) (lf 125354795368476) (lf 112711552966797) (lf 112711552966797)) (lf 91880723694654925561987088) (lf 114912724066449) (lf 8389615707)) (node (node (lf 100615582834835) (lf 1925320) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719529) (lf 14832738461) (lf 3260675)) (node (lf 1351843) (lf 140200686117039) (lf 132506789404873) (lf 3277117))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 1532067) (lf 1053962173398220994) (lf 141303419363565)) (node (node (lf 44533509398537) (lf 16107462768) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607913) (lf 14161584277) (lf 1153060609606910172)) (node (node (lf 1269787) (lf 16644882534) (lf 1269787) (lf 1269787)) (lf 9150449853405433495704) (lf 9371954918371161194702) (lf 3277077)) (node (lf 95119098552453) (lf 141300197744801) (lf 909419) (lf 3342661))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 14832738445) (lf 1007715)) (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (lf 3557187621) (lf 2040033) (lf 9445881521099734106302)) (node (lf 88521223397525) (lf 8389091381) (lf 13134568224772871192612) (lf 3326245)) (node (lf 56627600613383) (lf 1859779) (lf 110016824868412175078228012) (lf 3473751))) (node (node (node (lf 110510650499207) (lf 125354526933016) (lf 110510650499207) (lf 110510650499207)) (lf 8781505959783715618958) (lf 16040845519) (lf 1728691)) (node (node (lf 10537345173) (lf 131954281152576) (lf 10537345173) (lf 10537345173)) (lf 1396149973036711958) (lf 9224371956933029675162) (lf 141304224751809)) (node (lf 12819062935) (lf 69823350956091) (lf 131407277777095) (lf 3457327)) (node (lf 6715398561535624495238) (lf 113812943986823) (lf 62129856897103) (lf 3375461)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 745549) (lf 9372022478413690945710)) (node (node (lf 1171471) (lf 16644276252) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 8855446076609906933904) (lf 17114833147)) (node (node (lf 12282159239) (lf 17047289982) (lf 12282159239) (lf 12282159239)) (lf 136901614297257) (lf 1826911) (lf 3416479)) (node (lf 1351717) (lf 17114325179) (lf 128108608430249) (lf 3309887))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (lf 401453) (lf 7315529805) (lf 141303419363537)) (node (node (lf 97316511015053) (lf 100066832859176) (lf 97316511015053) (lf 97316511015053)) (lf 3691421747) (lf 120960373522580) (lf 140754468831452)) (node (node (lf 10537361555) (lf 2031723) (lf 10537361555) (lf 10537361555)) (lf 483355) (lf 193520556818524) (lf 3473689)) (node (lf 125905424130181) (lf 1153027620231119024) (lf 1958123) (lf 3342663))) (node (node (node (lf 11208417415) (lf 126453501706256) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 5436465223) (lf 811059)) (node (node (lf 14161207443) (lf 13423263798) (lf 14161207443) (lf 14161207443)) (lf 1387137825643986964) (lf 2039961) (lf 9408965512754617893054)) (node (lf 990879889489084564) (lf 8389140533) (lf 130307766132901) (lf 3375401)) (node (lf 88858040197222780681601030) (lf 125907840344261) (lf 139104396091597) (lf 3391835))) (node (node (node (lf 110510650499205) (lf 16644243480) (lf 110510650499205) (lf 110510650499205)) (lf 62125695688745) (lf 1712209) (lf 16712130775)) (node (node (lf 10537312389) (lf 1638467) (lf 10537312389) (lf 10537312389)) (lf 105015777091751) (lf 68725987057741) (lf 141303956250817)) (node (lf 999903581619568782) (lf 69823216705591) (lf 131407143297191) (lf 3375413)) (node (lf 1384489) (lf 7896134315035445444742) (lf 69826438291535) (lf 3539301)))) (node (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 1695949) (lf 62129856716849)) (node (node (lf 11745239183) (lf 12215148598) (lf 11745239183) (lf 11745239183)) (lf 132503030849681) (lf 5839151123) (lf 17114816699)) (node (node (lf 13745439023113) (lf 16644833376) (lf 13745439023113) (lf 13745439023113)) (lf 101716973658265) (lf 69825498701911) (lf 3383707)) (node (lf 55528894308389) (lf 17114325167) (lf 136904835899593) (lf 3440961))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 6241755149) (lf 141303419347153)) (node (node (lf 7674566190327676371080) (lf 125355600674856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405331) (lf 1540282755446358038) (lf 1720444884832075838)) (node (node (lf 14698373275) (lf 16913465468) (lf 14698373275) (lf 14698373275)) (lf 16845889723) (lf 1859683) (lf 3244315)) (node (lf 6641602578041397330052) (lf 1153027619828400288) (lf 68727060930661) (lf 3260747))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 7449862223) (lf 2023651)) (node (node (lf 29138736029715) (lf 12214689846) (lf 29138736029715) (lf 29138736029715)) (lf 101167217918116) (lf 6376104027) (lf 141304359002305)) (node (lf 10805797015) (lf 3557138461) (lf 1044961022799544484) (lf 3506473)) (node (lf 96218610196615) (lf 15369609413) (lf 139104127590573) (lf 3318163))) (node (node (node (lf 6198790635083801870468) (lf 92369446043676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416605737) (lf 53331750395921) (lf 16577781943)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 9076653869361651925158) (lf 12839492372788972978204) (lf 9482770506746634698944)) (node (lf 12953329821) (lf 11732696719070832541742) (lf 9076843046387410583718) (lf 3522869)) (node (lf 1333091880732508196) (lf 15638012103) (lf 140203907735783) (lf 3457383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25161f3851d0979 0xd5435a8511112d 0xbf43318304928f 0xc1641687e485fb) (w 0xb0418047e58e6a 0x252e34686c09293 0xe161c2838f0461 0x1fc21c7c6510d81)) (q (w 0x253640a87f1906e 0x1cc438f87c90985 0x2424a8c129129f 0x210c3e4444b8896) (w 0x2556421878092a7 0x49417789578e62 0x20dc41a4959856e 0x257635487e312b7))) (q (q (w 0x172427b895f8a6e 0x18c033800692c3 0xde40e382ec92c7 0x1d1c3b381a90442) (w 0x1c1438587070e1a 0x19b42bd4965800e 0x254c39849678cc6 0x194c1774969897e)) (q (w 0x211c3c4896b8d82 0x1f343e887190e36 0x25be32c84be92db 0x1aba4b8c2b705dd) (w 0x210c42049738d2e 0xb9410782e092eb 0x1aa44ad8814841f 0xb1c0a049778c46)))) (q (q (q (w 0x1b644b949798592 0x1bbc37688ea92f7 0x248437c88f292fb 0x197435746f992fa) (w 0xe0c1c6823092fb 0x26062a0856892ff 0x23444c1c4d31195 0x261e26988e6930b)) (q (w 0x1354489498991e2 0x134c434498b89ae 0x262c4c7c877131b 0x21a426c886c9323) (w 0x1a5c36f86b290db 0x247c0c188f09327 0x1b9436c88f2932b 0x250c37788f491e7))) (q (q (w 0x20c43dd48f391e6 0x250e34b86b28f77 0x21044cbc8430fc1 0x196a4cdc53b1333) (w 0x230a410c71f1042 0x23c218fc31f0646 0x23cc49f89410dbe 0x1ffc40d87ce8647)) (q (w 0x267e1ce82fc933b 0xc024d0c39d02e5 0x156a4d1c67d073a 0x265c3e449a58b46) (w 0x1fa24d3c4bd132f 0x26a63d187e98fd6 0x1fa429c49ab8a76 0x139419e81348a73))))) (q (q (q (q (w 0x23d44d188d4826b 0x1c5c3bc82d6867b 0x26b632886bc89cb 0xc7c45a832711a1) (w 0xc9e34b86b0863f 0x1e6a45ac3730d81 0x20c439e49af9086 0x26c64aa879a8e7b)) (q (w 0xb82440c0f31101 0xa8411849b38cc6 0x96412a82ec936b 0x26de3c082ec84ab) (w 0x194c15c86bd06fd 0x26ee42188129373 0x1ac24dec5d10d6d 0x1f8429d49bf8cd2))) (q (q (w 0x1dac3ef87c09383 0x8c24e1c221083a 0xb824e2c5b70c0e 0x272607689c7858a) (w 0x1db24e5c0ed0035 0xc023b6c2210e2a 0xe3c25e49cd8cfa 0xe240f182fc939f)) (q (w 0x25041c8817893a3 0x275634d823093a7 0x1de2440c0ef1101 0x240c00d49d7906e) (w 0x175c35b49039166 0x19fc2c049d98a26 0x77417e49db83ca 0xe561ca823093bb)))) (q (q (q (w 0x12da4d7c9af1081 0x1b6434449df8cde 0xc8434449e18ce6 0x2796157821c93c7) (w 0x279e0c781910431 0x1fe24f4c5bd0d6d 0x1a4436049eb9086 0x1984337830293db)) (q (w 0x1dae3b5822093df 0x18a44ddc9bb1081 0x27ce0f3821a93e3 0x6b410e49f58b2e) (w 0xe3c25f49f78542 0x1c7c3e4884113f3 0x169c157821a93f7 0xfcc1f6890493fb))) (q (q (w 0x1c7c3c082f093ff 0x14ae29589168f03 0x272a500c82d1071 0x17a432449cb81f6) (w 0x99412f83b49407 0x1d6c416879e940b 0x13b6276852e940f 0x28260bc817308d2)) (q (w 0x202a505c3d90abd 0xdd42fd841d0f76 0x211c3e889ce8f77 0x1e143c487190e36) (w 0x1c661b9851f05da 0x211c38dc82d0f99 0x194c32c88b5097a 0x1b3238cc51f0e32)))))) (q (q (q (q (q (w 0x20b43c247cd8d2e 0x1b041768785908e 0x1d9c415870a9017 0x9142f34a0d800e) (w 0x872507c55b0abe 0x28462f38241048a 0x205c509c82d0eb5 0x14ea50bc1ff142b)) (q (w 0x257429a4a198fd2 0x286e33486d692bb 0x12f250ec3e1141d 0x17742ad4a1f8a3e) (w 0x288e15b82ec9443 0x1532512c17d02f1 0x26643604a27833e 0x1c4e38a87129453))) (q (q (w 0xb8238ac2c501b1 0xb1c3384a2b8582 0x1f463f587d0945b 0x3a44e34a2f8f12) (w 0xdac34586c0938f 0x28ce0cf81fe9463 0xb5a51ac2c70461 0xe041dc4a37832e)) (q (w 0x269e4d385369473 0x191c23085db085d 0x191251dc3cb0c96 0x14da51ec64b0482) (w 0x131436a4a3f932e 0xc841ab88cc898b 0xbdc1c881ef11d2 0xfdc23486d504ca)))) (q (q (q (w 0xf2c265868909a6 0x232a520c05b0322 0x7bc190898906ae 0x1b5413282f70722) (w 0x6441e583f708d2 0x1a2452084b900b6 0x19d42b9857709a6 0x290e26983f69483)) (q (w 0x2412522c69f0461 0x28bc1784a4789a6 0x42415b84c3145f 0x292e26988d69493) (w 0x29361f2851f1492 0x2934527c4d3122d 0x147c5244a4d930a 0xc4c18e8a4c94a3))) (q (q (w 0x1c645254a53838a 0x29560e283e51312 0x261252bc4d31175 0xc3452cc98906ae) (w 0x293c5238a5314aa 0x294e38c88d6948f 0x296e46a8a491191 0x291a39dc71d0e75)) (q (w 0x2906520898d0996 0x4a2523c17f077d 0x120429d4a5d81fe 0x19d4520868894bf) (w 0x11dc29e4a418ae6 0x1c34385800694c3 0x26de38f89b694c7 0xeda532c7330255))))) (q (q (q (q (w 0x5d2533c26504be 0x16fc4884a698272 0x1a40944a6b9212 0x29be3b6881094db) (w 0x492538c5bd0c91 0x28d41804a7381fe 0xb7a53ac19103d6 0xc143ad4a778582)) (q (w 0xb1c19f8670860b 0x7ac0c8823114ea 0x1d8638e87608eb7 0x6a3c5c71d0f15) (w 0x7841184a79858a 0x29f609c815894f7 0x88238ec71d0efd 0x1d9c110477f941a))) (q (q (w 0x29fe32b82ec941b 0x2a0645d81e511ad 0x1072541c64f0a91 0x6cc53c47bd8f7a) (w 0x206253cc2e705c2 0x2a163f388199036 0x28b2543c53d0c56 0x82c11881ef0d36)) (q (w 0x6443258a3d04be 0x13be09d84ee8417 0x1cca51ec69d0a52 0x28ca3bcc779106e) (w 0x1fc43ac4a898512 0x2a3601c82e09517 0x2a3e37783250d11 0x2152548c6531169)))) (q (q (q (w 0xc3453b4a938902 0x2a5e3f2853c952b 0x157254cc30d1291 0x194c3604a9b8bbe) (w 0x2a7e4ab8128953b 0x1c163838705000d 0x1cdc383c81b0eb9 0x2a8651784c08ebb)) (q (w 0x2912551c0ff0985 0x14a436b4a458b76 0x2a9e0828128954b 0x1cd2554c1810769) (w 0x2aae3cf8735905a 0xd12556c3a5024a 0x1a5c3674aaf858e 0x2ace32986bc9563))) (q (q (w 0x132c55ac3cb1485 0x2ae602d89ff156f 0x134c52aca55122d 0x9940f58ab11572) (w 0x1aca55cc6750aee 0x29ba55dc671094e 0x1b0412d85fb06de 0x28944444a6f8d7a)) (q (w 0xfb4234885506aa 0x26145218a2588da 0xf2c3f0853b0902 0x7bc17b82fb061a) (w 0x19d4344805b0322 0x1de416b4abd8ae6 0x3940ce8abf8256 0x1c34385800712c6))))))) (q (q (q (q (q (q (w 0x261445182210ece 0x2ad41f688bb0e17 0x1a6c2d782310466 0x1af41b783750b76) (w 0x127c1c781070ce2 0xf1424d86510cb2 0x1f2442084bd0986 0xf9428f8abd0e3e)) (q (w 0xbd418684b90aea 0x1a2402d819103de 0x1c364c685730cea 0x2ad43b3c3ed122d) (w 0x2ac425c89870e1a 0x64455c81ef05ee 0x15dc2b9868900b6 0x199c55d470d8cea))) (q (q (w 0x7bc17a89110416 0xfdc21584610322 0x134c02d84b90796 0x15cc3448ab90aea) (w 0x82e38686750aee 0x245c28f8a5314b5 0xf2c1fb84690f9a 0xc8426984b907ca)) (q (w 0x16c0e2820b03ca 0x19d4344898d0aee 0x132c482420b8ae6 0x82c4b1c4d30e1b) (w 0x296e15b82f08417 0x132c2698a4d1209 0xc4c0f782651562 0x1a241058a8f063a)))) (q (q (q (w 0x16c0e281910cea 0x82e4c685770ae6 0x132c269851f1209 0xdbc1ba870a949b) (w 0x210450f838f0cb2 0x2a3e08381030f92 0x14ec1b584811449 0x28963cd87e1074a)) (q (w 0x126c54782330eb5 0x1c7c3e48a1f0986 0x10ac2ba83e5144a 0xa244c288f7121a) (w 0x1c2a2bac1e51176 0xb441b7837506a6 0x4941d2806301be 0x1c7c398879b0252))) (q (q (w 0x15d407f84c30f92 0x22ec48688f70512 0xfdc0f283e5130a 0x261a2bac05b0796) (w 0x15d4488470b8dde 0x132c26989050e16 0x293437586750d0a 0x14ea2bac98d0416)) (q (w 0x1c64482461f8c3e 0x23a2385c3e511ae 0x1c2c46a88c914a2 0xf942ba84cb09a6) (w 0x82c377898d038a 0x1c2e36c8a4e8aeb 0x29e22bac20b0aea 0x1c7e0c887198642))))) (q (q (q (q (w 0x1d6e1e584cb07ed 0x1f260c88a2b03dd 0x1f240f58a531311 0x1d6c1f989050d0a) (w 0x1bbc0e283e509a6 0xf2c0c8805b1396 0x7dc10585750e16 0xfce269890e8417)) (q (w 0x272c105871f14ad 0x16c0c883cb0aea 0x16c4e587188417 0x14da2bac3cb0322) (w 0xf842af47198fc2 0x1d6e32c84c08e3f 0x1a1436a8a5513fd 0xfdc23485770cea))) (q (q (w 0x280a464c05b0796 0x1b5c00d86ff037a 0xb841738669058a 0x15cc33a88c90d12) (w 0x82c0c889cb0aee 0x97c13282230a62 0x11a4230841f03d6 0x134c1e584cb07ee)) (q (w 0x1452116c05b045a 0x6c01d84b702fe 0xb84173866f058a 0x10a4116831d076a) (w 0x134c26583f7083e 0x16c4e5826504be 0x14c410583cb0322 0x7bc1868a2a845b)))) (q (q (q (w 0xf2c4e58575045a 0x1c62116c05b0322 0x20d4354457589f6 0x1b5a38bc5bf0e2e) (w 0x3940954835873a 0x23a60bf83b49193 0x55a501c05b1569 0x27fc5014a25826e)) (q (w 0x7144c684cb14a2 0xfb446b4a4d87ca 0x293402d83cb1486 0x21c0614a438996) (w 0x280e2658a02949b 0xd5c50183ed1229 0xfb44734a518416 0x280a529ca511406))) (q (q (w 0x294c37287678ece 0xa9c0614a439486 0x4e400d82310116 0xe2450481770226) (w 0x10ac0c8888910aa 0xfdc234846108da 0x2822045c05b0796 0x265c29d442b8712)) (q (w 0x120428f8a538986 0xf944ff89170116 0x11b421580ff03d6 0x14c402d83cb07ee) (w 0x2222045c91106c6 0x13ec444442b86c6 0x29560bf842a93ff 0x1bdc26584d30116)))))) (q (q (q (q (q (w 0x22e4c48a430dca 0x22c521c4d31229 0x3fc0bc408b8416 0x147c4624a798252) (w 0xb2433848bd917a 0x4dc06c4a8f894a 0x129416480d981d6 0x8b452888ca956b)) (q (w 0x22c4654a5187da 0x22e1f6822d14a2 0xfb40458a411229 0x135c02d8ab70416) (w 0x31404484948117 0x14f2105c185017a 0x1d5a116c3a51352 0x1bac32544959086))) (q (q (w 0x290609d81569353 0x19c2528c5bf0d51 0x2aa1a0c3430682 0x26ec31240ab84ce) (w 0x17d413b82678d7a 0x2ae62348ab68687 0x6440f782650daa 0xd5c4754abb80b6)) (q (w 0x248255ec4cf119e 0x2af634b8abd099e 0x26c61d289b105e5 0x16c55e8ab90d99) (w 0x22c55d832513c6 0x2ae633a85730aee 0x233c47583571241 0x1b5423483f709b2)))) (q (q (q (w 0xbdc1868ab1098a 0xf2c33a8ab90626 0x1a24045857700b6 0x248a17bc5730cea) (w 0xbde04582f7099e 0x1892262c30d0d11 0x285410144d98b7a 0x233e3b081fe8ae7)) (q (w 0x1d9c37183ed120d 0xbde501808b05ee 0x152a371c8430fdd 0x248616b87678cae) (w 0x280e32584450c8d 0x1b162b4864f0d89 0x31255cc6550ad1 0x17b435e4abb813e))) (q (q (w 0x1b8e3718840957b 0x211a420c9f10d79 0x150c2bf49f1905a 0x8c2560c6750b0e) (w 0x28043f94ac38c1a 0xb045468a949403 0x2b160348854951b 0xb7a19ec0ff0679)) (q (w 0x2b1e11282c30382 0x2b2602c805b0605 0x270a565c46b0c29 0x272a566c5f70bf2) (w 0x150c2bd49cb8796 0x18944168816959f 0x189240bc56b0ffa 0x28e41184ad1929a))))) (q (q (q (q (w 0x28e61df82a9053a 0x1fca569c64f0ad1 0x16f435847f3905a 0x27c64f887fc95ab) (w 0x25fa420c68d1081 0x2b5e1dc83bf0552 0x1fe23ffc81b0ffd 0xf942c14495892a)) (q (w 0x1fd256cc5eb0ff3 0xa9c4bf47f59036 0x15fa56dc3b9077e 0xbfa56ec1c507ca) (w 0x126c2604adf83d6 0x2b8e1c0823095c3 0xbfa572c1390689 0x55a573c67d0716))) (q (q (w 0x17443584ae98272 0x2bb6028857e95d7 0xb7a577c6650d9d 0x19b41714af18cda) (w 0x2bd613186ce95e7 0x1a57bc4510129 0x9042b047138e26 0x2bee0f6830295f3)) (q (w 0x31257ec09f02f1 0xe6c1ca4aff8136 0xe6e0de82e2872b 0xc0a580c26905fd) (w 0x2c0e160894904ca 0x15aa582c9af0d85 0xdac17e4b078a82 0x17b43124b09838a)))) (q (q (q (w 0x2c362f586d69617 0x2c3e144828710b1 0x25223d2c7a70f49 0xd40ae4b11872a) (w 0x2c56143885a9627 0x2522588c67d1621 0x11d24a4c38b0cfa 0x29143674b178142)) (q (w 0x244414588549633 0x2c7602b82fe9637 0x156a3fec82d0ff9 0x1afa416c5d307ae) (w 0x181c5224b1f8d1a 0x2222590c6d50da2 0x2c9648a8b2386ba 0x1582593c2a9077d))) (q (q (w 0x1b42594c6af0cca 0x2cae5228231072e 0x1b4e369865d0da9 0x2aa225c0370895) (w 0x6440f940ab80a6 0xb2e0c982ca83e7 0x185a351c5bb0d45 0xf2c1fc46178b6e)) (q (w 0x184e2db861287f3 0xfda2a2c3cf0a89 0xf241f143f78796 0x7be0c881ee87c7) (w 0x7c20fac19103e9 0x16dc30a41f18322 0x17962da85e48c2b 0x17a22f3c5b50bcd)))))))) (q (q (q (q (q (q (q (w 0x63c0e045e98b6a 0x6fe0c781be8383 0x2a620e1c18f0385 0x19e426246d58cf2) (w 0x25261848948898b 0x173a54cc5b71595 0x16b42e645cf8b5a 0x75e0c681d68b9b)) (q (w 0x7620edc18d03b5 0xf0c1f5418d831a 0x69e0c581a683b3 0x17f21e9c3c107a5) (w 0x16bc2fd43eb8b5e 0x6a60c581a88bf7 0x27420d5c18b0355 0x1cc4fa45fd822e))) (q (q (w 0x27d618d89f693a3 0x29d24fbc30d1519 0x89c51d4a758cfe 0x16d62da8a10844f) (w 0x2b1a19ec1090679 0x60456d422f845e 0x28ee2d78acc9423 0x25924dcc2b71371)) (q (w 0x1c44003418b8316 0x1c2638480068e23 0x332003c70f000d 0x1d8c11040cd8e5a) (w 0x1cb63b282208e1f 0x972110c7690441 0x1ee420e425d8ede 0x1d963df841c8ec7)))) (q (q (q (w 0x10723b4c7c10839 0x1f54273441d8f86 0x139e3eb84e68edf 0x196a3dcc8230cb5) (w 0x209c32d47bf9052 0x196e412865a8f83 0x3323b7c8430edd 0x20dc27340cd906e)) (q (w 0x1ee641b87b889cf 0x972394c81b0e51 0x1fac39c425d9036 0x1d163d387448e73) (w 0x1c3a395c7a70e55 0x20bc3b1470f905e 0x1d2641887488ec7 0x1cb2384c8310e11))) (q (q (w 0x20ac392472d9062 0x1d2e415874a8e4b 0x1eaa3a9c82b0ea5 0x20ac3d847a79056) (w 0x1ec640687b28f57 0x882003c80d000d 0x20343b24221901a 0x1c9e3ef87268ecb)) (q (w 0x1eb23a1c7df0e85 0x1f7c3da47ad8fbe 0x1ed63ef87dc8f67 0x1da2388c7df0e21) (w 0x1e643a747698fbe 0x1dd63cc87748e9f 0x6a213c4270035 0xf2400d43cd879a))))) (q (q (q (q (w 0xf2e1e5801a8793 0x6a1e7c3cf0035 0x10b400d44218842 0x1e6647c801a885b) (w 0x6a3e1c8fb0035 0x64217401b910e 0x1f56450842e8033 0x10ba007c00f085d)) (q (w 0x22b43ea4015802a 0x15160ca8544885f 0x17f21e7c195079d 0x22943cc45fd861e) (w 0x1f0e45387c28f33 0xbf200dc87d0035 0x67c49047d594ea 0x1f760cf85508faf))) (q (q (w 0x3c00a80191205 0x1fc42a547df9272 0x203633f857e8fd7 0x1e2c177481b83ca) (w 0x8fc0e14823909a 0x79c2cb89d10432 0x209e33482e0904b 0x15ea414c3951399)) (q (w 0x18aa415c5ff03ca 0x1204102882f942a 0x1ada418c28b00d2 0xa9c57148378a22) (w 0x210e1df83b90536 0xb0c443c03905bd 0x193c354422f845e 0x22863f8895b0a96)))) (q (q (q (w 0x22b60cb80f905cd 0x113447cc2450bc9 0x1ac435982df11f7 0x2752490c65d0cc6) (w 0x259635b86b30482 0x27460e481cf0efd 0x7024eac6970da1 0xb7c1708039048a)) (q (w 0x29d635b86b30cd2 0x8be161822f05c1 0x2a36153829b0461 0x27b2563c10114c5) (w 0x11f420e49ed8a36 0x17043114acb88f2 0x2b6e070812a959b 0x2b92571c1cd160d))) (q (q (w 0x1aec29d4b2d8586 0x16bc31246bb8c52 0x1cec40f4b2f8b5a 0x2cce03789029663) (w 0x2a3442d4b3580ee 0x1aea59bc8b31272 0x173a35dc7ed103e 0x14da403c769100e)) (q (w 0xafc1774b399332 0x14da080c1011677 0xe44472451b8a36 0xc2453b4b3d8712) (w 0x2d0622685e4967f 0x19641774b438d62 0x2d1e34d86b2968b 0xda61b482210f1d)))))) (q (q (q (q (q (w 0x146a397c0070e5d 0x5f4442451b89ea 0xe44369485390a6 0x2d262648912910b) (w 0x1f7a5a5c44d0d65 0xc9c359844d0a02 0x2d2448c4b4d8d2e 0x2d4606e8710969f)) (q (w 0x2d4e2a085ed0ad1 0x2d560428077018d 0x2bfa5abc6df13a9 0xe441dd4aff80de) (w 0x2d6e04380bc96b3 0x14f25aec3090601 0x7ec0954b5f88fa 0x2b1e0828ac696c3))) (q (q (w 0x1f843c5897512d5 0x16fc2a4496b8fda 0xdf4110879496c7 0xdac1dd4b658666) (w 0x2d5457f890296cf 0x2dae264891896d3 0x2db612782510d85 0xcba5b7c6df064d)) (q (w 0x2dc617382e50582 0x2d625b9c17f16b1 0x1c3c3b84b758dce 0x1d8c3e242938526) (w 0x8e42e64771890a 0xf4c38987ae96ef 0x2dee1e0802716f3 0x2df6160830905c1)))) (q (q (q (w 0x152a5bfc39d13a9 0xe2c1db45b18b62 0x10725c0c6e70612 0x6045ba4b838eea) (w 0x39e39780e6970b 0x2c1a397c0490ad9 0x15a2126c251049a 0x1cba22fc45b08be)) (q (w 0x10cc1e9472f808e 0x2e2621b8b76970f 0x12125c5c5410a91 0x13fa20bc419082e) (w 0x1d9453187db01ba 0x17644bf44198f7a 0xb9433486b2890b 0x2ddc3b68808971b))) (q (q (w 0x16bc35e4b778b5a 0x1a4c36045b38b66 0x17fc3694b8f86de 0x14ec22c86bc9723) (w 0x16b42d845218a42 0x2d761608b5c8b63 0xf225c9c0cb01cd 0x18c5534b958076)) (q (w 0x2e5e0128200954f 0x1b4436b85ff0e05 0x68403382049733 0x1a063408b5c9737) (w 0x2e7639b87070405 0x2e7e095875d0409 0x1b025d0c64f0a41 0x63c5ca4ba386d6))))) (q (q (q (q (w 0x2e9634986be972b 0x21725d3c5d9064d 0x250a42ec84f0a22 0xaa41dd4ba98db6) (w 0x1b9c1c8817f1642 0x17ee40885fa9757 0x12161dd84850c99 0x2eb6139827f0ed5)) (q (w 0x2ebe30181eb0af5 0x2c825d8c6db174d 0x19f41c58b810552 0xe241db4b818dce) (w 0x2da25dac3091767 0x1e541bf4b6982fa 0x2ede2c7891286ff 0x281e1d28a070405))) (q (q (w 0x270a5dcc6650dad 0x2aac0954b8f971e 0x2eee4ba86c29557 0x1ad2582cb050749) (w 0x2a441774bbd8d36 0x4a2548c95512ea 0xe145904bbf8e76 0xe1458c4b218dce)) (q (w 0x2c6637382a9053a 0x2f062a68a8b0401 0x1f7a5e1c0f916f9 0x2a7c1794bc58a1a) (w 0x1aa45008548953f 0xeea500c5c90866 0x12125e3c2b30302 0x1bcc15984930302)))) (q (q (q (w 0x2b8c22e856c890b 0x280a5e4c1cd0a82 0x17fc58c858f0bfe 0x17ac35e4bcb8dce) (w 0x31c0b280c0979b 0x15e4134823082cb 0x1764332869b0afe 0x1f7a5e7c6b70d66)) (q (w 0x1ac25e8c487091a 0x2ce44a54bd38d36 0x29dc4fb81c097ab 0x2aac1d24bd7861a) (w 0x2f662ec86b09557 0x545ca4bdb8462 0x1b34332857a97bb 0x2f7e2c686e10bfe))) (q (q (w 0x22c36686650af1 0x1b842c68bdf0bfe 0x2f863c5880297bf 0x15324dbc9b70ead) (w 0x2eec3f04a8b9516 0x2f8e36c83269777 0x80c3aec75d0251 0x1cd452e830297cb)) (q (w 0xe94503879f038a 0x29762df862a940f 0x14f25f3c46b0dad 0x13ec29b4be988fe) (w 0xaa414e823097d7 0x64c0c782de97db 0x2e9e5d3838497df 0x4ac5f8c7e50a75))))))) (q (q (q (q (q (q (w 0x20c25fac0db17e7 0x284442a4bf7832e 0x1aa2487c8a5121e 0x1a3c3544a118d16) (w 0x2a461b98a9097f3 0x15fc2bc826903dd 0x15162dc854497f7 0xdcc548879b0749)) (q (w 0x2ffe0e689b097fb 0x184a443c88705c1 0x2d2c5f14c0184d6 0x13ae27586a29697) (w 0x266629b89990d79 0x572601c68d0d79 0x14344b94c058112 0xe7c3674c078bae))) (q (q (w 0xe6456f4c098c0e 0x302e07c82e095bf 0x2a52606c963169d 0x1a5c5eb86b1048a) (w 0x9341d24bd78db2 0x304622483e2981f 0xbb222fc45f0a75 0xbc2609c37103a6)) (q (w 0x1c445638c1583aa 0x15a2563c76b141a 0x117e22f845908ae 0x20aa60bc5ff0c91) (w 0xbdc2bd482b8b22 0xbde33986b90af2 0x12da60cc4fb12bd 0x1a344bb4c1b8ab2)))) (q (q (q (w 0x1a3413349778bda 0x11a41fc42678bda 0x307e33e8ab0983b 0x2bea357c5d10d5d) (w 0x17fc58c4afb8cfe 0x13c5764c218cf6 0x308e2e9864c95db 0x12fa612c651097d)) (q (w 0x15224cbc537132e 0x18cc5b74c278b7a 0x18aa614cab1076e 0x12045434c2b8902) (w 0x17b43614c2d851a 0x30c6542853c985f 0x30ce59383850771 0x31a61ac651132d))) (q (q (w 0x128c25b4c37810e 0x17540dc855c9873 0x30f633a86889877 0x19d461fc58d0d11) (w 0x15e4045857a9883 0x310e2cc86888117 0x31162c385430ab5 0x2b02580c26b1601)) (q (w 0x2c7436a4c4783da 0x310a58ec2c10cf2 0x2e9c6144c498dd6 0x312e02b81f0974f) (w 0x14da626c5111325 0x150c0454a299452 0x1a22627c6750b0e 0x1af2628c6750b0e))))) (q (q (q (q (w 0x18f41db4c538be6 0x130c4ce85688c7b 0x17444be8c4898ab 0x2d8e2a08b6292fb) (w 0x188a4cec99d0ad9 0x315e2f68abd1376 0x31660bf83910771 0xed262dc67313a9)) (q (w 0x1b4262ec181151a 0x97c0f84c5f8dca 0x1afe4f886be98c3 0x265a631c5410a95) (w 0x319e28c8c65893a 0x4242604c6989e6 0xb841628b9498d7 0x38c0924c6d85ce))) (q (q (w 0x31b663684b698df 0x31c628f837312d9 0x1b4a639c6ef0d65 0xfb42bc4c758c0e) (w 0x31e633d860b18ef 0xf1e1e383c1144d 0x1b4a63dc245037d 0x1ad263ec6050a5a)) (q (w 0x177c1934c7f8a22 0x233e46787f69903 0xb82641c31d110d 0x1b6462d4c85863a) (w 0x1dec3fa854c98b7 0xf1e3f883c68ef7 0x22d2643c2870749 0x1f443e04c898d1a)))) (q (q (q (w 0x15244a686228f83 0x322e2f081be929b 0x30063668c010da1 0x2f4a646c1090251) (w 0x91c2f34bd38ba2 0x32462a1855e991f 0x324e23184650da5 0x325615b837305dd)) (q (w 0x266c3614c978212 0x124404480c69933 0x326e26988f68923 0x240264ec31d0d11) (w 0x31ec2ad4c9b9936 0x86264fc66b0abe 0xe741834ca183ca 0x329637586889947))) (q (q (w 0x3292653c1e50605 0x90c0df4ca98b1a 0x20d633e88349957 0x157a651c67d1945) (w 0x286c6514cad896a 0x15b42b481c50bd6 0x286e4b782f08ad3 0x2cb652283971659)) (q (w 0x32be155829f0462 0xb7a658c2630c29 0x26d2659c1b50586 0x19fc17f49b5852a) (w 0x32de33d8578996b 0x32e621e84df0839 0x1602516c67f1459 0x270a65dc5ff0cf6)))))) (q (q (q (q (q (w 0x6fa65ec37706f2 0x1bac4de4cbf8076 0x330e2a1881a9983 0x266258bc489162d) (w 0x1bcc35b4cc58d1a 0x2ef65de8230998f 0x332625280ed0e29 0xbba60fc395183d)) (q (w 0x254c4aa810912de 0x6bc15182169997 0x162c6614ccd80ea 0xeec57289b49987) (w 0x333e336866502fe 0x184e13684730c25 0x27e2668c45703b1 0x33561b98cd38a3e))) (q (q (w 0x228a66bc5bf0a95 0xf9426148a389a6 0x1a41438aaa99b3 0x228e45188b09557) (w 0xbf2458c67f15bd 0x2b3a56fc1dd0732 0x26b425f4acf83d6 0x336e034812a935b)) (q (w 0x33762ff867b1561 0x1a2266fc00907c5 0x338e2d28ce18dc2 0x2af2672c7eb0eb1) (w 0x1af2673c68d0a3e 0x3272674c68d0a3e 0xc6c6594ceb8dca 0x33be23583f699db)))) (q (q (q (w 0xf6425b4cf18af6 0x33d63c0875699e7 0xbfa67bc5ff05ed 0x91c2f24cf9858e) (w 0x311267ec45119f7 0x199c25b4cff8962 0x340e1f28a1e9a03 0x2aea682c4e50f05)) (q (w 0x10d427f4d07852e 0x115c3288a1e9a13 0x19fc5674d0b8a42 0x34361638ae4959f) (w 0x26b2687c4770a75 0x30fa56cc4c315b2 0x163467b4c3f8dc2 0x1934232861699ef))) (q (q (w 0x27c455e4d118c8e 0x323e2288c8e93e3 0x2c725c4c6211711 0x1b7c6404b1d861a) (w 0x337636d8cdc9903 0x30fa675c67319d5 0x1bcc4ec4c3f8cf6 0x2e161598b8493b3)) (q (w 0x22a5efc67b17bd 0x19ec415408b8cea 0x317e3398c5e9057 0x32e24bec6eb12f9) (w 0x1a5c5a54cb98b5a 0x209600488249697 0x2f2a403c5ad100d 0x10d45004bcb8cf6))))) (q (q (q (q (w 0x30ce3738c329403 0x2e62667c195199d 0x1b9c5d34b998cf6 0x30a636f8c28974f) (w 0x125e24c841f092d 0x12662be865f0b01 0x20922bec6d91695 0x10945e5458180e6)) (q (w 0x16e62dc8cce884b 0x2096461807d10b5 0x2d2e46180731205 0x2d42513c541144d) (w 0x306a5a8c8a301c2 0x1acc35b8b8d0cce 0x2f725e5c0f90a22 0x101432586090032))) (q (q (w 0x17941f18211041a 0x8c401d84490382 0x63c12284b705c2 0x199c334869b0d32) (w 0x1acc5c686b70b76 0x21a2106c51101f2 0x33f40ae4211958a 0x1dfa2ddc6b7080b)) (q (w 0x93c19980cb0e5e 0x288c17881ff05ae 0xadc3c587610e3a 0x7fa304c8a3039a) (w 0x7343b08609046e 0x96c4db81fe8c13 0x93657181cd049a 0x9c39780cb0e21)))) (q (q (q (w 0x255416b854d05e2 0x1d643ab89d70fe2 0x67c2a08c9b056e 0xb5a397c8a3039a) (w 0xadc38e8609003e 0x10ec1e946099936 0x1fdc2a6854b0046 0x1eb439782010c12)) (q (w 0x9342a081cd0ed6 0x2b8c2d7819f056e 0x12843df424d9146 0x1e9c1e944a18d2a) (w 0x1cbe21d86958f7a 0x93439784a116f1 0x15342a5843b0472 0x2f2464d86090fee))) (q (q (w 0x1140ff8ae30b5e 0x15040e6856d0402 0x69416b443b9146 0x73c03182008943) (w 0x19e418b86888c13 0x1dfe300808a8e5f 0x1ada3d6c5a51949 0x12cc17047bf8892)) (q (w 0x254c50d49b794ea 0x40c2604ac592aa 0x16943974b79893e 0x1dee3bd82d6971b) (w 0xbb25bfc67d16fd 0x15aa176c333066a 0x29fe128824f14fe 0x1a5c5e4c67d0ce1))))))))) (q (q (q (q (q (q (q (q (w 0x306e2ec86b697bb 0x4ac09480cb16f5 0x40c25f40cb9146 0x1c40f18218999f) (w 0x344e1fd84b680e3 0xafc1784d159396 0x95c1f54d178216 0xf422780929a33)) (q (w 0x14a43ef40938962 0x183436b444f8a5a 0x25de2df89769a37 0x19ec2c185b71585) (w 0x2b0e24089108b6f 0xbf268ec6d90f99 0x314a68fc389061e 0x1fc43eb4c538ca2))) (q (q (w 0x266e4cd8abc9a43 0x348e34885230d79 0x270a692c7b703b1 0x349e45185230a4a) (w 0x14da694c66b096d 0x29ba695c53b086a 0x228c51d4a6f9146 0x274645189d09477)) (q (w 0x1a382c8a30e09 0x228c38440079146 0x1c4e45187128e13 0x1c42531c8a314c5) (w 0x228c3b547119146 0x1db6451876c8ed7 0x1c3a506c8a31419 0x228c396470f9146)))) (q (q (q (w 0x88645182208e5b 0x270a5c7c8a3171d 0x228c5d649c39146 0xa4e4518292975b) (w 0x2dea1b4c8a306d1 0x228c20c4b7b9146 0x39e45180e68833 0x2dda5c9c8a31725)) (q (w 0x228c5b24b779146 0x2b1e4518ac696cb 0x86a451c8a31979 0x135c43a4cbd83c6) (w 0x34be3758b8c9a5b 0x632698cd2b0839 0x1f6a3aac7110eaa 0x34d66848d338eca))) (q (q (w 0x329269bc7110ed5 0x21e643288790cf2 0x15ea69cc9670605 0x34ee2a181e50b16) (w 0x90c32484730181 0x8fc32442438bb2 0x1c143904d3d848a 0x1d4c0eb472180d6)) (q (w 0x19cc68e41d7941a 0x34fe28f86c29a3b 0x6400780150f85 0x1c4c20e491d923a) (w 0x56c0b1815c9a83 0x111e22387be82c7 0x8523dfc19f05ad 0x5726a1c21b005e))))) (q (q (q (q (w 0x64453d4d45848e 0x351e0dd856294f7 0x29da1bfc22106fd 0x14643de4d498616) (w 0x77451a4d4b8a3a 0x1b5a51ac2fd1052 0x19fc6534d4d872a 0x353e07d84b6994f)) (q (w 0x3546332866d0689 0x354e15b810905dd 0xfda6aac67f1a75 0x16142bd4d5780a2) (w 0xfce1f989389ab3 0x24e62bd805b0af1 0x356e3de87ab03b1 0x270a6aec1cd1445))) (q (q (w 0x14e440e45c78b8e 0x1b9433986ce8a73 0x45c0f882fe903b 0xddc11e824c9abf) (w 0x1d5c4f589551aba 0x67c3ac87f10a96 0x312c1804d618a82 0x233c2a54c4b85fe)) (q (w 0xb046af8b5c919f 0x358e39c81249abf 0x1b3a6b2cd6103fd 0x4245624d678cf6) (w 0x35ae08484c29ad3 0x32e26b6c0690405 0x1c4c6924cb98e26 0xc1c1f28aa29a4b)))) (q (q (q (w 0x35be33f85831547 0x31aa6b8c5bf0c49 0x156a6b9c2f10cb2 0x1ee265fc55d197e) (w 0x42c25f4d75893e 0x147c0848bfc9aef 0x147c63884c297fb 0x2d165a28c6a9af3)) (q (w 0x273e4a98975139d 0x152a012c025034d 0x270a11dc23b047a 0xd4c3b64d7b84b6) (w 0xcc0ab4d7d868e 0x67c6b2403382b2 0x17e45064d65839a 0x36064e881fe9aff))) (q (q (w 0x2c1a6c1c5f11385 0x49224aca33092a 0x208c3614d858e62 0x4241b98c7112de) (w 0x159c4054d878a3e 0x147c6388d7912de 0x362608483731b0e 0x14d26c5c4f31475)) (q (w 0x17044e14d8d8a3e 0x25bc4114d8f8b86 0x424644882392da 0x67c66b496f86e6) (w 0x147c6b54cd78a82 0x357e1848d5e9ad7 0x8126c8c0e507a5 0x36213fc19b04fe)))))) (q (q (q (q (q (w 0x36625282c90226 0x364e09580670e21 0x365650681cb14c5 0x365e08481cd1435) (w 0x14dc29d84f31595 0x40c08387129b33 0x36760338a629b37 0x270a6cfc34f1385)) (q (w 0x1a3455e4da188f2 0x3696565853a9b47 0x42402280431ae5 0xdd41b7876a9ae7) (w 0x1bd428586b69b4f 0x100c1fe85628a17 0x100e01b815c87fb 0x17b455e864f0ad5))) (q (q (w 0x2fa627b8be89b53 0x15aa6d5c10d14c5 0x49a6d6c25304b6 0x80a6d7c063020e) (w 0x36c60ec80450096 0x300a410c4e31041 0x36ce29284bd08ba 0x8026dac0690409)) (q (w 0x1e441be4db78096 0x1ad434586bc9b73 0x36f609c81729b77 0x1e3e1b382210f1d) (w 0x36fe1f381c91385 0x2c266d48b09185d 0xee26e0c1ed0afd 0xc02518c6b31462)))) (q (q (q (w 0x370e32e868b1746 0x32ea5cbc01f172d 0x11743114cbb8b1e 0x6640c54dc588ae) (w 0x1720c5c19f056e 0xccc3604dc78136 0x150c65b4dc98d26 0xc1a6e5c5850bfe)) (q (w 0x9dc5064dcd8cfa 0x166c2b14dcf8502 0x96404c4dd18ba2 0x96632986a88133) (w 0x1b5a6e9c69715d5 0x36da6eac17908e6 0x1041004db7808a 0x1066db84c1008e))) (q (q (w 0x2d5a023c0351955 0xbfa655c67d0716 0x35626dbc1930322 0x356633d85430bfe) (w 0x2cea2c2c5850ab5 0x177c0df4b3b8216 0x37660e681d89baf 0xe122c2c5430b09)) (q (w 0xfcc118438587e6 0x25fe1f9897e8463 0x1f5250ec3f31439 0xfcc50747d587e6) (w 0x2b5e1f98ad6941f 0x28e21cac3f30729 0xfcc5954a3987e6 0x2c461f98b109657))))) (q (q (q (q (w 0x3a414c3f31051 0xfcc421400f87e6 0x25961f989649087 0x52546c3f31519) (w 0xfcc00c401587e6 0x12161f984848033 0x2c625e7c3f3179d 0xfcc5ed4b1987e6)) (q (w 0x2c861f98b2097b7 0x2fb25d3c3f3174d 0xfcc6194bed87e6 0x30861f98c209867) (w 0x307a62ec3f318b9 0xfcc4da4c1f87e6 0x32be1f98cae936b 0x35325dec3f31779))) (q (q (w 0xfcc53d4d4d87e6 0xfce1f98a3494f7 0xbf211ec23d1145 0x7240ff4a35822e) (w 0x3776144862a9bb7 0x17926efc3710ed5 0x378635a84511a8a 0x5726f1c15d1752)) (q (w 0x1a5c6f14de19bc2 0x6040bf884e9bc7 0x17542ae484f90a6 0x158a429c59d0362) (w 0x16762ce81b10baa 0x2caa1f9c39d07e5 0xe7c63a4de59812 0x379e1cf823098eb)))) (q (q (q (w 0x19a416189c50dad 0x32462c58c909bd3 0x37ae1a383530ed5 0x63e0c9818f05c5) (w 0x1b4a6f6c5410a99 0x1b6c6e94def873e 0x21c04485e49ba7 0x346a6f8c15d0d6a)) (q (w 0x1b4a68dc67b073e 0x16fc2a84df38bd6 0x37d6042815c8aa3 0x8c26fbc0610251) (w 0x8c26fcc299054a 0x5740ab80870272 0x35260da8d489bf7 0x37f61cc83930461))) (q (q (w 0x3c00c80150035 0x37fe22284108037 0x2732273c68f09cd 0xcf607f833d167a) (w 0x288a700c2c9194d 0x34661f58d1906e2 0x16442ff82a50c8d 0x38161c082309c07)) (q (w 0x206a703c5f10c51 0x38262cb8ca70cda 0x345c59d82530319 0x38366fc821a9c17) (w 0x33b42d189b50439 0xa844bf4ced836a 0x38161c38e049c1f 0x1f0e08981170f85))))))) (q (q (q (q (q (q (w 0x19fc6618a991a75 0x10041638e0c9a77 0x169c0f28e09194e 0x37f453482309c13) (w 0x64c65388aa94d3 0x384624386169c1b 0x240a709cbed0775 0x15fa70ac1170226)) (q (w 0x15ea678c59519e2 0x2a143144e179532 0x386e08387109c33 0x5da586c5171619) (w 0x1b644a14e1d8c26 0x1ffc4258da89c3f 0x86a710c7cf0fa2 0x8c41528e091aae))) (q (q (w 0x206c1358a9908d6 0x19b417e859512ce 0x382633c8303058e 0x30f2711c01d0e21) (w 0x13408d4e258b2a 0x38a6301857a9c4f 0x31aa596cb2d0461 0x77c10d499d933a)) (q (w 0x4240924e2b8532 0x38be146885a9c5b 0x2b4a718c0c510b5 0x177c1184ad38bda) (w 0x2bc454d82309c67 0x86410e825f1966 0x2a0e5418a5084bf 0x2a6e2ae84490bcd)))) (q (q (q (w 0x207a659ca631a95 0x17945f14e358f4a 0x279c12f4e378afa 0x8d4312425f836a) (w 0x19cc36c89e29c73 0xb0c0d682309c77 0x294a71ec2e105ce 0x147423c8e3f87ce)) (q (w 0x31cc32e86889c83 0x74c2b54c738dde 0x17142e34e438be2 0x317e1c88c5e8b8f) (w 0xe92722c6050fbd 0x184436b4e4784f6 0x28f43ef852d1c93 0x1b12725c6630cde))) (q (q (w 0x1f3c3e887ff1096 0xf9c29285f7097a 0x1b160f189028bef 0x1f7a3e7c7eb0e65) (w 0xf5c2b147eb8c16 0x19cc6714e4d8ba6 0x393e2f5849899c7 0x394629283e718a9)) (q (w 0x394e0bc86130dad 0x168c0db83dd0ac5 0x395e0f28cf09cab 0x259a72cc65f0abd) (w 0x79465382fd0d92 0x39763bc81249cb7 0xf2a35fc6bf160d 0x165472d4ac99592))))) (q (q (q (q (w 0x39862c58ca09cbf 0xbc45b2c25316c9 0x14f2732cd531cc7 0xeb467c4e678902) (w 0xe6418343ad936a 0x395e33c8e5699f3 0x33c2734c36116c9 0x100410d4cf18cea)) (q (w 0x3502735c1e51036 0x160a736c3e907ce 0x2a6440d4e6f8cda 0x393e1f28e4e9ce3) (w 0xe92739c4810c51 0x2840624e75851a 0xb5c1a981a89cef 0x12044d58e748353))) (q (q (w 0x1bd428f891e9357 0x39e635288f10646 0x369a3a4c7490e45 0x39f60328e7b8e22) (w 0x17ac4978d5511c5 0x1a446918abd116a 0x39fe13c8b04916b 0x3a060ea83e91541)) (q (w 0x377a615c28d1855 0xe7c5584ddf86da 0x2592558c67b0c1a 0x38a41184e83852a) (w 0x37f4183866d058e 0x298c39f4e858cfe 0x147c5bf89408e7f 0x386452f4e878a2e)))) (q (q (q (w 0x14ea744c481051a 0xee2542c623150a 0x2f340454e0f9c1e 0x60c70783be9d17) (w 0x383e4f5843a8307 0x12fa0c5c19d0315 0x4347404a2f945e 0x9861308964821b)) (q (w 0x30f2740c7d10979 0x3a3643488710b26 0x15e40e283e51541 0xd40a94e8f8af6) (w 0x12fc07f8b089d23 0x2c264a989eb12ea 0x3a4e46b859f11b5 0x1fdc3f787611c1d))) (q (q (w 0xadc2a0819f0a96 0x3a5664083849c1f 0x275231ac6351631 0x3a5e34b86cf08de) (w 0x2592677ccef17f5 0xa6c153869b1686 0x336a5a1c3bb151a 0x210a74cca5f0fca)) (q (w 0x299c6254e9b8302 0x27a43eb4e9d85fe 0x3a7e300849893d3 0x56a0c5c18b05ad) (w 0x49a0afc15d02be 0x17644bf47798ef2 0x1f7a750c6b1076e 0xc9c4c9844d09d2)))))) (q (q (q (q (q (w 0xe14193c9d51d2e 0x28224eac8b31902 0x375c2af4c8184da 0x6f42af4dd78ab6) (w 0x26d410d43dd87ba 0x18342bd4ea393ce 0x27ac4ba8da89d4b 0x3aa670288e29d4f)) (q (w 0x15fa70bce170afd 0xbd44b382311902 0x12245b442f5858e 0x4dc0448c818fbe) (w 0x3aae0ab815d0276 0x384a756c5e50d69 0x543cc4e1392fe 0xeea757c019001e))) (q (q (w 0x2f4c5f64e839d06 0x3a7e1f68e9e97a7 0x3a92701c5d91c05 0x3a9633d823114f6) (w 0x1dfa510c3d71441 0x10bc118477f8cca 0x1a6c04586030c02 0x175c2ec86650d32)) (q (w 0x3ace2ec82309d63 0x199434d8baf0d6e 0xe5c1184eb58d66 0x2ede2c68bb69d6f) (w 0x34e275cc29f1575 0x23c3ef4d398cfe 0x3aee0ab815d0276 0xb5a63bc60118ed)))) (q (q (q (w 0x34341184ebd953a 0x3b0615c8d369d7f 0x307a5bfc44f16fd 0x8fc2ae462d8c5a) (w 0x141435a4c1f997e 0x71472745058d32 0x18b62ec862c997f 0x8c26f3c3971bcd)) (q (w 0x393e332869b175e 0x3a2a761c3e512a1 0x318a745c6650d16 0x37f43ea4ad195a2) (w 0x37f433682f49d8b 0x11ec29d42f59d8a 0x16cc37185b09d8f 0x7143b08a888b63))) (q (q (w 0x19a46e18303109a 0x3b260348b9e8dc7 0x102765c7111bd5 0x38ca766c7590f96) (w 0x37f475f4e338d36 0x3aba75fc6b50bbe 0x369a767c5290a5a 0x1e146174ed18ed2)) (q (w 0x369276acd5d1da7 0x18c0944da58eda 0x1acc71986b69daf 0x3b6608189d09c67) (w 0x2cba67cc1eb19f1 0x37aa4ddc5b31376 0x18345674b2f84f6 0x360e2f78d829db7))))) (q (q (q (q (w 0x144c247808908a5 0x346a289c5dd07ae 0x19fc67c4edd889e 0x39362cd8e4c99f3) (w 0x2dea74fc58f1d3d 0xc540384edf8872 0x31ce18e8c7280e3 0x31da5d7c67f175d)) (q (w 0x8e45bb4c778b1e 0x353633e8d4c96ef 0x33b2692c3c31a49 0xc5c72f4ced8636) (w 0x63e0c78e3c9cbf 0x3ac271ec6e50e5d 0x18ec3164eb18b1a 0x356e1e18d5a8c5b))) (q (q (w 0xeb26f4c6631bd1 0x165c73543ad8762 0x171e2d685c69cd7 0x39b26c7c5ad1b1d) (w 0x16bc6c14e6d8786 0x24e25980929b07 0x90a53fc1d314fd 0x19a46e142438556)) (q (w 0xcf6174833c9b87 0x10ea705c0051c15 0xf0c6df443b833e 0x392e3348e4a9b7f) (w 0x29ba755c17d1d55 0x16445e74a6f8b66 0x101c71585e4979f 0x8c422483e30812)))) (q (q (q (w 0x9140e08bef0586 0x12dc2ac8c6d0012 0xb8433486b50cde 0x112607c82e70a22) (w 0x37a2106cbcb0419 0x1bd40c145598326 0x90e24582428307 0x392a19ec6b90679)) (q (w 0x5f46fa4bcb873e 0x32a633a8ca898db 0x8c25edc39717b5 0x1a6c7594de984c6) (w 0x10426fac6b30d6e 0x340c4a04e2b87de 0xc1a681c82b1036 0x37d2725c65d0cd2))) (q (q (w 0x17b46924eb398ea 0x2bf45344ee18be6 0x72c6924a699bfa 0x15b65f0856c95fb) (w 0x33722e6c8090b99 0x1b6c34b8ab117b6 0x14b43058b169563 0x3b8e1f88dc697b7)) (q (w 0x3af2772c7810e61 0x1e6c3ce897513ae 0x267432b8aa09d7b 0x17c208499d8212) (w 0x15f47674ee78252 0x19cc34b8de51dd3 0x37ba6f2cbb10db2 0x37be4598b2d089e)))))))) (q (q (q (q (q (q (q (w 0x3926296839f1c91 0x1edc6688d4b134d 0xbda3dbca630e26 0xbde2a185870c16) (w 0x1e6a775c5f51609 0x4a2776c3a51996 0x254c39a8eef9ae6 0x3bc63cd879f12aa)) (q (w 0x1b6c66e8bd90729 0x19b41804bd98d2e 0x380c1ca4ef38cbe 0x20aa701c6db19ba) (w 0xfca415ce03032a 0xdac36143f3862a 0x126433685eb060e 0x12fc1f280ff0afe))) (q (q (w 0x19fc4a98975143e 0x2d1c1184e038a3e 0x6400783ce968f 0x19943594ef5802a) (w 0x19b41638ea49def 0x3be60f28395196a 0x250269dc26b1a75 0x18dc3584efb89a6)) (q (w 0x4ac02f84110c62 0x26643f6868b0e76 0x1ad277ec5eb0a6e 0x13c46fa862f1a02) (w 0x144475a4efd9dfa 0xf543ef4eff8cfe 0x3bf431785051e03 0x3bf63758c770af2)))) (q (q (q (w 0x40c0338e7b1539 0x4ac6d782d706a6 0x1cec38e884b024a 0xf9450f87d30fa2) (w 0x24a40cf8efd1202 0x1bac49b88d11186 0x147c33f8baf1dfe 0x31fc2ec8ec4953b)) (q (w 0x3fc77f86eb0662 0x3bf628f84bf1cf7 0x1f4c39d8e7b0249 0xe8454e86651dfa) (w 0x39ee2698896953b 0x14ea77ec4d3123d 0x148466d8d2b0ee2 0x1df44ba87390fd2))) (q (q (w 0x24a40cf82d70eee 0x3c0e49b88d11186 0x18bc782c6650d69 0x7b41f884990afe) (w 0x144407580f71206 0x3c1e375858f0cfe 0x22cc74f8ab70afd 0x163c0098191032a)) (q (w 0x134c1aa88d09e13 0x19fc7848eff1cf6 0x1a442d4f0b8b1e 0x3c3e2668efc9e1b) (w 0x3bec4c88f071539 0x1bc477e8f0917b2 0x2a76785858f0cfe 0x234454e83551cf5))))) (q (q (q (q (w 0x3c0a54ecf0b0dd6 0x2a7432c8651093a 0x1bc44808efd0a3e 0x264477d8f0b0dd6) (w 0x19fc30c8f0917b2 0x3bfc1aa8888953b 0x14843dd4bd99196 0x34ac2d9838f0d7a)) (q (w 0xf1432887ed109a 0x2f6437589128f77 0x39ee267890697b3 0x67c55f4eff9226) (w 0x1bc6378891e957f 0x27a64eb87f113d1 0x229454e8bb717b1 0xca46544a9d953a))) (q (q (w 0x2a761d08a9d11c6 0x4944a080ff0dc5 0x27a435987330d2e 0x23441aa88970a22) (w 0x230c494893b1d0e 0x19fc1d084d30662 0x25a64b481248dc7 0xe9250ccacb1431)) (q (w 0x397416b4bd99d7a 0x3c0e15d81031d7b 0xb5c329852114dd 0x275c4ba87ed06a6) (w 0x67c39987310e76 0x2eb46d38bd88a43 0x194e0cf834706a6 0x4ac6d780670e22)))) (q (q (q (w 0x147c47f89350a42 0x13fa290c19f1e06 0x105420d89a706aa 0x1ed438883c3078a) (w 0x2e7c329806300ce 0x3c0c29082890b62 0x105628f86a5033e 0x2f6438883751bd5)) (q (w 0x19c031851f1e06 0x369c775876a8837 0x127c08189688a43 0x1c441a385208b63) (w 0x18c033841b0332 0x194e28f85b10512 0x23fe1a383530a41 0x12f249ac94f0249))) (q (q (w 0x1ecc3b48cd109c2 0x23fe59788fe929f 0x253c2708107097d 0x275c690494f8ed2) (w 0xe941298a3292d3 0x37ac4b4879d0eb2 0x18c03385bd0e22 0x1a5c7818b9f128e)) (q (w 0x24ec380819f0512 0x24dc48088c31252 0x2eb629883a109a6 0x2c143cd8ee1139d) (w 0x23424e7c51f074a 0x2a743718bad09a6 0x2eb620a89088dc7 0x348635985111111)))))) (q (q (q (q (q (w 0x3bae34b8daf86aa 0x245c77586d91225 0x232c2b288bb175a 0x247a371ca9d0dc6) (w 0x3c3c77f4bad899a 0x164c45d46e38dc6 0x76e02181da9e0f 0x1aec16b861b1371)) (q (w 0x1d844eb896912ea 0x186e0cf87590eae 0x186c54481db0409 0x88439687950ea2) (w 0xd1c1a98bd906ea 0x186e28f8289033e 0x144430d8e1f10f5 0x1594439835510be))) (q (q (w 0x1a64359461b90da 0x21bc30d88748d77 0x1b8c43b886310c2 0x164c46b461b953a) (w 0x236420a88e513c2 0x231c4328329099e 0x186c47188b711b6 0x10561d08565153a)) (q (w 0x1fb41a98d231b49 0xdd4398873b12ea 0x194c582812b06de 0x33fc660461b8a3e) (w 0xa2430d46538ba2 0x1a5c36c8dae8c37 0x23dc486861b122e 0x17ac26986531222)))) (q (q (q (w 0x134c77f4653989e 0x194e20a86530dc7 0x217e51684a30fbd 0x15e411883ed0d36) (w 0x288433f88b3159e 0xf642ad8a0b048a 0x8c2431c5890a86 0x1a5c76d8c7910be)) (q (w 0x218c2f5861b1282 0x156c12285d11276 0x162451083d91416 0x22cc48089370a86) (w 0x244a42fc8e31226 0x21be48f886d899a 0x105620a865310be 0x1054329ca571185))) (q (q (w 0x14ea20ac98f130a 0x2acc16b485f9c32 0x1fb43f0871d12ea 0x21d60378dc690e7) (w 0x21ee0f683f1022e 0x30f4463c31311ad 0x3a5a46dc8e70dde 0x3a6c42a48e58716)) (q (w 0x245c28f8e99131f 0x14042868eaf11ca 0x336c4c749b9914a 0x22944dc89e90e66) (w 0x235c37783131212 0x22944c749b991ce 0x232c4dc8910931f 0x105426988db0b1a))))) (q (q (q (q (w 0xc4c47548db8cea 0x19d434484cf11b2 0x299237cc6a50df2 0x236c37148eb93d2) (w 0x26e63f2812491b7 0x3c1c61e4a2d8a76 0x22dc45c83130dde 0x299628f8bf29173)) (q (w 0x261c37788c70d11 0x22e446d858709a6 0x3a3245cc675082a 0x219443383130dde) (w 0x219620a85651172 0x1fb429b84f11d69 0x216a433c67f0e76 0x2edc4338cdb090a))) (q (q (w 0x24ec74388b31226 0x2d0a433c8c310ee 0x1a445cc85b0302 0x22e2463c8b317e6) (w 0x22cc1c488c70902 0x2a6245cce870c32 0x11dc20880bf04da 0xbc01a88730a76)) (q (w 0x282c6eb85eb032e 0x23442c483d910c6 0xd60c089410a86 0x275474c885b1226) (w 0x21dc33f88c31172 0x9b643386191d0e 0x28ca431c69b166d 0x18742fa875103b6)))) (q (q (q (w 0x21cc384876112d2 0x18c03387ed0fc6 0x76e0cf8bf30a76 0x212c2e18dc906cd) (w 0x13d43e587d112d2 0x2b2c24e87b7097a 0x1c143898d250f1a 0x16c4352806300ce)) (q (w 0x25a21b3c47908fa 0x4ac5cf87330c42 0x24a40cf81db06ce 0xd42d88901126e) (w 0x1b7c46885651226 0x1a941918e9910b6 0x1bcc49d88c31cf2 0x105447888e304da))) (q (q (w 0x3b8a01ac86510ee 0x3ac70a890303da 0x218c75541db81ee 0x76a136c85b1be2) (w 0x9b407b80eb1666 0x2c4a0edc51110b6 0xf645058dd70072 0x9b62a185110b12)) (q (w 0xd9e1dd829b12c9 0x21ba20ac5bd1651 0x2b2a01ac865006a 0x182c36b461d8e26) (w 0x234a3a8c39d0c43 0x1e361ce88f506aa 0x1ede76285d90d69 0x64e0c981910605))))))) (q (q (q (q (q (q (w 0x287a431cd0b0a75 0x21d2432c3c3078a 0x3492433c1ed07e2 0x11746bd487388ba) (w 0x369c59783a490eb 0x19fc0c98ec49173 0x21407b815c8327 0x234e0508178918f)) (q (w 0x236e2a185891415 0x2840bc84630189 0x17741ef856088c7 0xee413083be91eb) (w 0x25961aa889684c3 0x165439749d591e2 0x38224eac9d5153b 0x165418b8e5f13ce))) (q (q (w 0x251c47849e783ca 0x1cec095805f13ce 0x397c7068e0893cf 0x2ca60f28565062e) (w 0x2ca43ef87511281 0x1fb429b85170a3e 0x275435586ad13ce 0x13c433f84b901fe)) (q (w 0x1ab6288850d0a02 0x18823a8ca9d1d0d 0x1f7c310c9410f1a 0x1d44355870b112e) (w 0x1fb429b85170a3e 0x143435681250e76 0x19fc27885110a02 0x34ac4a7853a8d5b)))) (q (q (q (w 0x1fa422a88ff0a6e 0x212c3ef893b0e36 0x1b042f185d9108e 0x22cc47889411bfa) (w 0xdac18b89371202 0x159407f8e4b194e 0x1a64345866903ca 0x25d456c470b8d2e)) (q (w 0x2504092873112a6 0x1d4434b870b153a 0x19fc77b86b70d66 0x16440d470b83ca) (w 0x70a3c6c5951cae 0x275610a8d43048a 0xbfc4ea82411bf9 0x19b40ca85430d6a))) (q (q (w 0x2ca4269878d0cca 0x19fc25c8595062e 0x28f43f549e783ca 0x1764380844f0dae) (w 0x2f2c38047eb8bc6 0x69449485d111ea 0x8c41258deb0e22 0x65c1aa88970fd6)) (q (w 0x19bc16386b505ae 0xc1c72582b50cda 0x22cc48089370cfe 0x196451b48f591e2) (w 0x1c6c0478d030492 0x1b0423588470fbe 0x1a2c34c881b0af6 0xd5435a88970cca))))) (q (q (q (q (w 0x147c2ec85911bf2 0x37f41c989410e02 0x41c47a836b073a 0x79433f80ff0206) (w 0x23d647888b30e16 0x336251bc63b1d09 0x1c0468d85b70a2e 0x22cc3f58231146e)) (q (w 0xb1c337866d1c96 0xd5444b867f060e 0x1c2c0f28e4b0d6a 0x23c4092873112a6) (w 0x28de66989408b6f 0x25d44a9836b073a 0x1eea56cc1250e62 0x12fc30c8b2f893a))) (q (q (w 0x23c44a087010a3e 0x1204636885a9667 0x189c0be8e2e966f 0x1b5c75f85eb080a) (w 0x2cdc29d85171a36 0x1a5c459867f01ee 0x38542de882b1276 0x1fb439b881912ca)) (q (w 0x1a5c35a81250e76 0x254c56c85b71666 0x23d409287310e76 0x1ab438589e711e2) (w 0x2f122dbc0350aca 0x13c438546ad8a02 0x2ca2385c7510a6e 0x18823a8c4b914e6)))) (q (q (q (w 0x14dc44b85170a3e 0x13c428886ab0d5a 0x2cbc70146218cfe 0x250438086190b22) (w 0x1aae47881e50aca 0x219c7528ccd1205 0x120442d89130b2e 0x24ec33682c70592)) (q (w 0x14ec355882b1946 0x136a355c8b303ca 0x90410b882b8b2e 0x8c435a81e5048a) (w 0x1a5c6518d1b058e 0x1aac28b851f1282 0x49402f80ff0c42 0x1c2c3a888b30256))) (q (q (w 0x1df438e87390fd2 0x79425c85b70eee 0x1b8c48f45b7806a 0x16de4c285b70c43) (w 0x238a355ceb10d65 0x2a722dbc5b71496 0x238a376c86d0dda 0xd42db86ed099e)) (q (w 0x1bb63778a9c8b6f 0xb1c4da882b1a85 0xe2468f82ff1c2a 0x22cc0f2867f061e) (w 0x60c376870b8972 0x60e18786ed1166 0x1bb619286ef1c49 0xd42db818311c6)))))) (q (q (q (q (q (w 0x1404286801a806b 0x91412082168037 0x12644b38aa28307 0xe3c35e836b0bd6) (w 0x19fc28f8e030ca2 0x15ea2dbc97512a6 0xf2c40d47519ce2 0x8a43a8482b879e)) (q (w 0x6560f2867f032a 0xbe46fe81af1941 0x8a608b81131056 0x2fa17ccd3b1aa9) (w 0xd643b5417182e2 0xd7c3b547518692 0x8c2a64867869a 0x1a5c36e86b291eb))) (q (q (w 0x22e410f8dea8dbb 0xe9245cc711043f 0xb1c18349e784f2 0x19b465a4a73872a) (w 0xf942f5836b0b06 0x12fc26189ad071e 0x160e33f895312ea 0xe3c2f587f90979)) (q (w 0xd44c8438f8d86 0x1b0e28386dc806b 0x26b23fcc49f0ea9 0x35ac5628a9d997e) (w 0x2b661c88e969547 0xd2512c0eb1449 0xde43fc4b2f9c5a 0x254c6658ac5097e)))) (q (q (q (w 0x25023fcc1091936 0x141c26786dd8dba 0x14a42be891c966f 0x248c36c8c5b1d2e) (w 0x248e28886b2923b 0x151c5a1c4310bc9 0x14740d487eb0ed2 0x130c359849b093a)) (q (w 0x4025851118d6 0xd544a3818d112e 0x377c506874b0ea6 0x1a5c33d8cdd06a6) (w 0x159449b891f1282 0x1ccc4eb81f71936 0xdc41b6836b12a6 0x2cdc15b82f11aa6))) (q (q (w 0x2cbc3988955192a 0x245a0c6c0350212 0x42464a81a99df6 0x33443d887da8e97) (w 0x12741aa804b09fe 0x130c29b8d2b0a76 0x1d2c62d8517097e 0x2cdc0c68675123a)) (q (w 0x354c1788c9506d6 0x1cec4aa89530fda 0x15943528b2f0e62 0x63601a82b70212) (w 0x4244a989751545 0x6344c4474b8a3e 0x1e2c42686c0831b 0x1f6e1928e248f63))))) (q (q (q (q (w 0x354c1b589951d05 0xe84716873112aa 0x1f6c28388b30a62 0x12843fc47eb8dea) (w 0x35ac2c5804b1252 0x275c4a9874b158a 0x147c71687330e62 0x7dc0848565123e)) (q (w 0x354a3f5c7eb056e 0x3a5c1b5812512ae 0x250433d89930d5a 0xe8437687eb0646) (w 0xd408486a5031a 0x2b2c313418d930a 0x326c28e85191a32 0x334426147eb9022))) (q (q (w 0x251c2de87eb0a76 0x1ecc34b893b0512 0x25040e58cdd0eda 0xdac1b683711bbe) (w 0xd4c6a98c9505e2 0x25544a988190fda 0x49439887370e76 0x230c478886d123e)) (q (w 0xadc0848565126e 0x204626989068fd7 0x164c48b8ee918b5 0x255e4f08a4e923b) (w 0x354c64a836b123a 0x424092873112aa 0xd417483290fd6 0x62a3f5c989031a)))) (q (q (q (w 0x147c1bb84bf093e 0xadc17881cb1936 0x250433d83268317 0x354c1b5818b0646) (w 0x1cc44eb895512a6 0xe8408486a50e66 0x21b448f8125126e 0xd40c681091186)) (q (w 0x247626783278fd6 0x332c28f85b30315 0x275c4aa895312ea 0x147c71687330e62) (w 0x143475749958212 0x245c4c98e970a02 0xdac377867509a6 0x49439889551aa6))) (q (q (w 0x42452b8811132a 0x1fac1938035031a 0x130a01ac985123a 0x1d4c705418d8096) (w 0x21da193ca0d0e22 0xd601a898d006a 0x1d4e0c881e11be9 0x15ec235801507ed)) (q (w 0x12dc53d83df0afe 0x1974333869b0d32 0x206a3f5c58b0a86 0x165c33286671a26) (w 0x19fc2c88eb4923b 0x2f346b749958a22 0x2e8c33286690d16 0x2a8e345895312ea)))))))))) (q (q (q (q (q (q (w 0x141e28384cd0fd5 0xf223f5c0e3112d 0xf7c21780150032 0x7ac6fa43df87c2) (w 0x39403188b8965f 0x2a8c4914b3781be 0x16ea551c51f03ca 0x1f4442588b502fa)) (q (w 0x216c23c8769129e 0x297c695853b043e 0x2a8c3cd87e10a6e 0x225c478893b0a22) (w 0x159447189371202 0x7942db48b58a3e 0x174414c89d4929f 0x144435b8df50ea6))) (q (q (w 0x164444f88830656 0x22cc4ca889693ab 0x38c06d88b513aa 0xf2245ac86f006a) (w 0x38524cac4db07b6 0x199c6e184b707b6 0x12e44ba84db1246 0x2756288851f0a62)) (q (w 0x2cdc10f8e1b0251 0x37c072879b0e62 0x23c449d88c313aa 0x225c47189371202) (w 0x2cba4eac0e301b6 0x163c26d4aa38322 0x37d430188b112ce 0x22cc44b85111546)))) (q (q (q (w 0x22d419889d511c6 0x14c401a80e30972 0x41c45c48b590de 0x20aa45cc0df01ca) (w 0xf1425e49d58226 0x2b8425b43c58786 0x2b8602c82fc9547 0x22d435c886d0e01)) (q (w 0x1ad2378c8b50de2 0x19ac2bd8b2f8c5e 0x2cbc24c4ba38cce 0x12dc26d891d07f6) (w 0x79444b85111746 0x164429884b90cfe 0x2e8e0228d24965f 0x38c06d8b2f11c5))) (q (q (w 0x2cbe35c85310e02 0x2f1629884b909b5 0x117409480631a49 0x2ccc26189ad0e76) (w 0x14c435c895312ea 0x105c6844b338a3e 0x18c38287c50fb2 0x4a453685370a76)) (q (w 0x1a9459987310fc2 0x14c438086190a3e 0x12da20bc9010d72 0x19943338c771e02) (w 0x64c2ec87b70a0a 0x3fc28888b30cfe 0x225c4618bc5082e 0x39407180db0aca))))) (q (q (q (q (w 0x1ae4298870101be 0x2cbc1988b2f11c6 0x105e01a88b50de2 0x1acc2dd85df0a0d) (w 0x982283c50b0312 0x38141b3450b8312 0x112e0ae8d450896 0x24ec494819f1061)) (q (w 0x247463b8cf31186 0x61c48f84db10b6 0x111c3ef844b0312 0x16f43338699096e) (w 0x144441b8ef70d66 0x238c45988970cfe 0xd407180db0972 0x67c5e0444b882e))) (q (q (w 0x3b8449480630096 0x12dc1e884db19e6 0x130c4d6849b0caa 0x254c28884b9097e) (w 0x1cac3f643d192ea 0xa2c24085bb816a 0x244c13681db14be 0x47c0bf815d0106)) (q (w 0x247c288803501b6 0x20e49d870b1186 0x183c14d80a304dd 0x14145de87df03d6) (w 0x3814489826d080a 0x61c0ae8089010e 0xf443988a6d10b6 0x144438588c30106)))) (q (q (q (w 0x22cc44b8e791276 0x112c37a86f311c6 0x39406f84170742 0x20e01a80db01c6) (w 0x130c4d6806310e5 0x41c76b41db8252 0x20e04188d084db 0x144434c84a309dd)) (q (w 0x213466a886e882f 0x32543c4878b0fa2 0x3352225c10911e2 0x112c46844ef8212) (w 0x1bd4283444b8106 0x12c6b545078a22 0x4244a98ac50ff2 0x213451b46f18a3e))) (q (q (w 0x1ae46a9896d0f16 0x4a2385c51f0212 0x3b823aac7550086 0x12dc01b8903007e) (w 0x194424d884d0d7a 0xbc45248a2f0f16 0x5fc512815d0eaa 0x1bc4398870b06f2)) (q (w 0x147c15b8c9b0212 0x12e40fb8507123e 0xde288893b0aca 0x37ea283c6f50a15) (w 0x5fc42d83b50536 0x424385836b14da 0x22cc2888507123e 0x247c28f83d10e62)))))) (q (q (q (q (w 0xdc19688c30a0e 0x22cc44b893b0a22 0x112c08482e901b6 0x37c07280e30106) (w 0x6242014037806a 0x1f7c63b84db1822 0x19743338699096e 0x20dc4de8ef70d66)) (q (w 0x1bcc44b851113b2 0x36c25c80e3006e 0x1fe201bc44b006a 0x254c0848ac5031a) (w 0xde01b88d08107 0x626441894f1119 0x34a465a80310451 0x45c2698cf10cda))) (q (q (w 0x2ca418b81e50f86 0x12e446c88a70e5e 0x2a020c6c595099e 0xf942f5849909a6) (w 0x63428f84c3135a 0x25d44a9859503ee 0x1654594872e831b 0x341c03e88d68537)) (q (w 0x214423b817d1bf6 0x1e8c3f48a5f0a76 0x236447088b90a3e 0x326c44f88df11aa) (w 0x6240c680ff0536 0x1bb407180db0972 0x32d20c6c595099e 0x4a4336805f0452)))) (q (w 0x65414d84d30f1a 0x1ae425c831703ca 0xa6c07f80370b2a 0x12e40c687311496) (w 0xc6c037006a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1139532215585308700),(18,10773132750418941878293),(25,990879889489084549),(26,9335092931777203462164),(27,626472621802425019665935425561),(32,103374078441400680801665031),(35,98967322140813),(56,8560113501852780404871),(65,8376949633909195151582347344945156),(69,9187550532977523703905),(73,66799497952345728448790661),(76,1216014784571498502),(85,113260906021007),(101,10330518992783858008070),(102,126033542186047456325828627),(108,12282208403),(115,19949194611137382822494212),(128,1396149973036507155),(134,3800421137435417001991),(154,155039394127890),(175,990878239818940556),(177,1004423673719980172),(178,7674638251220450508936),(184,67405289009711401925705864),(193,8744801621170975981704),(196,68626101373420333357643629766975602716),(197,31243054532702801814395578513162217144529706991636),(198,2821370977072288882440939265701669927943315481),(199,828761848916811924),(201,1040432681274671254),(211,10773132750418941878276),(212,2080894),(213,10773348927599370608644),(223,810742502202318980),(224,1026915284316102788),(225,1026919682631049348),(235,262460819745340580137078677510),(236,1468229558850871302),(237,4259907885722852834911240381212542137863913476),(247,819750800968704134),(248,1035923583082487942),(249,1035927981128999046),(250,1035927981531652230),(261,39881383643390443131807643919503704200),(262,140754468380829),(263,815249400431542409),(264,900803498021822473),(271,122113314269304002955452469),(272,1806001728584532012),(275,633898146676441616215547707565),(276,574474000741979680196495859848),(278,3579082725450198794288),(279,1026923531727184040),(280,102266259734690),(285,195719848542253),(286,2576135922632181341784726577864759),(289,626470506219255790949660500104),(294,886396201694690895436865437737),(298,1396146124410445839),(300,1711436585126035507),(302,128452426897000134244352014),(303,76473118411300978417803400),(304,77380587498735597457260704),(307,38388006967749042118574128),(310,1261055727171215367),(319,10920927390935567114248),(329,277330607695589446404865884176),(333,9187518997881305768086),(357,837769598330101906),(374,170428262178854),(378,2832529516614737011465909914832707029879226518),(379,1148554809681158351),(380,76775645023141754001875113),(382,855785096552431766),(386,2892073),(399,101715093651496),(401,141295700901952),(403,36997716954740925359774937684648262051865944965124),(414,631405037375556232685008658455),(416,1108009767241474203),(417,38387896287284599256899625),(435,633901772789642017668414570641),(436,37480611379034499618013212),(447,38085074311363111413989420),(450,1148524020670759074),(455,63477573991950504935607605853692813374),(458,1148522920622260386),(461,8449437547608159715461),(470,636375536251859229494211821730),(482,188022797295683),(483,1878056574447427625),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(489,178125984538628),(494,8560320698774204096645),(495,125908712800453),(497,1026932878649892996),(501,13503584176538181550126),(505,77075773283475643096572054),(507,963883583378350214),(508,1035945575865442438),(510,8707894637619850805385),(514,72544293960510360868069524),(522,77380587539282838315892845),(523,139103120875677),(524,168797668150216573936684183442075429158916),(525,11601851317853579094846516602816652825531158528009),(526,15053020595190753755202),(528,923326993851793540),(530,77077913371520365246292130),(531,932334193106534532),(533,109961632784437),(534,986377388634980484),(535,119860593524899),(541,7261835529744121302002566739337220),(547,140754468577477),(548,139100570427549),(551,140204377366732),(559,13209454080476299665487),(561,62568921720526574835605640),(578,76473450466214450725929105),(584,72845344589573134576918664),(586,33249260523574189116170278),(587,1080987069898621072),(588,1071984270166769830),(592,11363649242107861958661),(610,1153058409375260853),(620,1657454962584436784),(626,1878030185027371028),(627,126035128804232467466305562),(629,1144052860663341242),(630,9371954918370892693659),(631,945889557857517472536567668761),(642,139104060399773),(649,9335083938325132976273),(653,1585336894333083677),(656,8194407950801318875095517500932140),(661,122609976541310),(668,1661881595122647120),(674,15436906723),(680,13134644792563807584292),(684,77077913330979720920457388),(692,59488125434957518210386168877912178758),(694,1400676115538296870),(697,1661854653530554376),(698,1855551772463710237),(702,140204713124045),(704,69823878703367138647023751),(705,8377207150223629689048501349703702),(706,1085497268072390852),(718,1085493417432424617),(728,423386195406520339),(729,210015244607582),(730,623994324093810174514053849224),(731,1022608598670481767612419940439),(732,9445755388970327679133),(733,13023761630398553096200),(739,309519165997544756919495245870),(742,15053101672080754704428),(743,13429788191944442740780),(754,1080994217999302828),(755,1135039063399170220),(756,1135037413527748780),(763,4685936913318104653886),(765,15053047628335000698926),(766,106115154387079),(772,10920936384940078211079),(777,131957436235919),(778,1144046262788145326),(779,1144045712428351662),(781,1416251146015577951320248078331387962582048788),(782,2292174757820739162940198124306436),(783,12987016795678822875185),(784,1835104),(790,77078356138431724882682018),(794,77078097884012491241300130),(798,77380144853461012930085048),(809,1376296),(813,1909593318791725106),(832,7932969250889076744342),(842,32039854985043497856811012),(849,1144052860663316666),(853,633901773859769372568836604001),(854,139104865722574),(855,9445872513900143747292),(861,140754468700379),(863,38387896273771052065603622),(865,17114833121),(866,9150409312211687325828),(873,1153061708313116862),(874,1121500773102297238),(878,1139547060267876478),(881,2039904),(886,1139547610426122409),(888,8376949633909305832046789602254852),(892,76473745614136116242808886),(898,1751936540138848260),(899,3481897),(900,1769950938648330244),(902,16711745622),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,7748447747163028619411),(907,15385147574504980783196),(908,226505905651804),(909,3449175),(910,3547445),(911,1044961022799282309),(912,19948751844240868136501252),(914,3252489),(915,3318031),(916,3481873),(917,3547409),(918,1769972931565568044),(919,1153058409375260841),(922,3449113),(924,3514649),(925,3547417),(926,3219739),(927,1274554979637575684),(929,3318043),(930,3547421),(932,2400521),(933,1022608598670229528097451335705),(935,3350821),(936,1819512527936405533),(937,77380587593332082768945319),(941,1540278906014556182),(942,163279154626568),(944,3547433),(945,14352044320389790793794),(946,14794766178158820032578),(947,1603340847750209572),(948,14942340130748496445506),(949,1819512527466643500),(950,1842030525603495980),(951,124826092304153396034289690),(952,277330608654923736974124138512),(954,3350833),(956,1391626030229389320),(957,30528992813381748808515604),(959,75869282744861757118472289),(960,1860016886029533206),(962,3137847),(965,3547447),(966,616563963369094323335022846103),(967,37480611406059395917119516),(972,109960961769604),(978,3547457),(979,3252549),(981,3252551),(982,9335174032860353331369),(984,1400689311288639550),(985,3318087),(986,3318109),(988,1878068121400131634),(989,8762315419401186631636537515335745),(990,14610298737421724516418),(991,11363649242107862130708),(992,1544801748974714930),(996,55617266207346330241761414),(998,9445881522749001547998),(999,1265570875697807396),(1000,3514711),(1002,8523251547150365327510),(1003,107605761626495690282967060),(1005,1153058409308233897),(1006,13134568224770857803817),(1007,136354073264332),(1010,2892057),(1012,3514721),(1013,1116978473051824149),(1016,3416421),(1017,3449189),(1018,3481957),(1022,3449191),(1023,3481959),(1027,307042076661112988414421516332),(1029,38387896201690914952200230),(1030,8560329705973257527462),(1032,16711942240),(1035,34156213174254881468710950),(1036,3481969),(1037,8560329705973257527465),(1038,9408965514403885097150),(1040,15237452008780970213426),(1041,115759333124481663594061846),(1042,1117003217700716560),(1043,138001058799764),(1044,77075810226508334890238102),(1045,574474000446768720772995268740),(1046,8892375604550803497161),(1047,1337631218984419376),(1048,34156139337704901708029969),(1050,1148555359906676919),(1051,140754468831389),(1056,38388006967750141026107440),(1057,77378373727311666691178641),(1063,88514981232656),(1065,1085493419445690537),(1070,995374690807808016),(1071,4169459609949992255536),(1073,945892588104301574292937302095),(1074,1540300898059345987),(1075,1819512527131099165),(1078,2031841),(1079,2031712),(1082,2251609936497299083896645445173292),(1084,616566985904869154411413684248),(1085,1040442027123286151),(1088,84122639171612),(1090,1153061708313116865),(1091,101167217918085),(1104,15385147566807594008612),(1105,2576128490155799620174094440783916),(1110,101167217745957),(1112,1040432681274720431),(1116,435582533445409073570140943573091996590101),(1118,9371909852130196578344),(1123,990879889489010821),(1124,1261037034399662085),(1127,32644723813277031559643172),(1129,8191286718314249896081),(1133,127008962584740),(1138,77380661434359818600587447),(1140,869299194036617373),(1141,5192923322689352590770411141234696),(1145,1157562001888608320),(1146,13134536697922050924549),(1148,1080994217999302821),(1149,1080994217999442085),(1151,122106193763037307189338165),(1153,136349240836228),(1159,1153031468723142672),(1168,77380587620358628872487093),(1169,140754468946077),(1178,3468379737509561810964),(1180,9076870068535266394247),(1185,140754603188444),(1186,12618036870511105556559),(1187,9335178537559155810357),(1188,1148524020133961878),(1189,1720444885033271358),(1190,34156213174253781957345348),(1192,3468379737509561810952),(1193,3383639),(1194,3383607),(1195,1139547610493157502),(1196,2287643992258225815572),(1197,3416445),(1198,37783433354953239219109968),(1199,4612235516962065334364),(1200,4612235513113774637133),(1201,2039894),(1202,136349911359541),(1203,1071984270166614182),(1204,15385071001762416369684),(1205,13023973324872827199510),(1206,12655038443398636167190),(1207,38388006882169101775986713),(1208,1396149973036736534),(1209,1153061709319864540),(1210,3383679),(1211,38388006967746293205270608),(1212,981885336094474395),(1213,1148557009912430812),(1214,9335174030110769250488),(1215,106115691282594),(1216,1612349146651205702),(1217,16711581748),(1218,1474612),(1219,16711680064),(1220,1572928),(1221,153),(1222,16711352344),(1223,9445633791779986137104),(1224,24),(1225,140204712886465),(1226,614085967227540797328672833670),(1227,3579091739247999860758),(1228,4686022494356415168604),(1229,38387896287281850679541840),(1230,31133049957879182753316889),(1231,1148519072331514006),(1232,9408663724294946341006),(1233,1148519072331612310),(1234,8707894651363880632489),(1235,3579091739247999860806),(1236,76473745654672370307825840),(1237,4169401061503622692881),(1238,115465033918161135642271766),(1239,3137857),(1240,2398355982998929981462),(1241,135802035544212),(1242,869296994543542434),(1243,77380587534759446472704168),(1244,194065480204308),(1245,572019282264440880),(1246,1153060609002873052),(1247,140754468831411),(1248,226505905651792),(1249,262470492037476332793191841836),(1250,9408924976506190790818),(1251,101167217746067),(1252,12349513875),(1253,896315842521899142),(1254,9408695262688423854230),(1255,21103786585557416277402213784951504900),(1256,2150190453584585897409895756611588),(1257,74961592039758434952921214),(1258,574474000446768720773330813060),(1259,3416373),(1261,8781695141206178586793),(1262,7010591510958125162646),(1263,120959433859220),(1264,1148557009912398008),(1265,9445854497302006636713),(1266,72846340790327503502999688),(1267,1441187619047596049),(1268,1032519373351505834276999733268),(1269,3383655),(1270,1720444883154198590),(1271,950360688727212182),(1272,13245334269153927553118),(1273,70126220762169645747732615),(1274,8560158544446727987336),(1275,136901480063109),(1276,115465033918152339079282710),(1277,15237582613719651172374),(1278,72845197092194933510815880),(1279,900805695770468445),(1280,4612235513113841639501),(1281,9445818464106941358256),(1282,869295894897680544),(1283,40877493286893088974928084159380529160),(1284,628941247698974383220416757902),(1285,1044961022799585444),(1286,1783483730447679532),(1287,76171182117838041390874820),(1288,1711505855499567196),(1289,3449129),(1290,3023145),(1291,1661854653530554404),(1292,1062275868309898563590751469634),(1293,103374594981762691779313686),(1294,76171182117838041390874757),(1295,12618144956902162448454),(1296,9335097462319832735945),(1297,1396149973036736550),(1298,120957017759891),(1299,13134545706772720951337),(1300,4686022487209388245054),(1301,101167352160404),(1302,3579091732646768853012),(1303,28412966863738020437475350),(1304,7748514370367727743962219736457310),(1305,10920927384338698674214),(1306,855785096552431751),(1308,77380144655275690619584672),(1309,314470321470415540720478142508),(1310,1148538865957093533),(1311,188572754493532),(1312,990912325283455124),(1313,16913473660),(1314,1148555905367113890),(1315,1153027619828400285),(1316,28412966809694825110355993),(1317,16711598134),(1318,62870636653085369849487502),(1319,17047691390),(1320,14020088513050473963612),(1321,3579091736498750930966),(1322,900826039151730741),(1323,16711483432),(1324,12886376573),(1325,1396146124611698710),(1326,13577366650332836921392),(1327,1585329197751713809),(1328,193528073035868),(1329,1787965337157812228),(1330,38386973832971925674164232),(1331,1153027619828392103),(1332,549700692145365843807141281937),(1333,1080989268317282413),(1334,1261030437330010129),(1335,7748194942241286616875219410231340),(1336,8892402627796626964589),(1337,631423775873356776761120276630),(1338,77380587534779237883355304),(1339,101167352160420),(1340,84632998583164668930629640),(1341,1040433780048076967),(1342,990894733097410700),(1343,13209264929289064030255),(1345,940942028867029695485570678852),(1346,4169459615997507649616),(1347,4169450602750603296816),(1348,89464680070542517336350758),(1349,1337624621243465764),(1350,869296994543485073),(1351,1126035161940942995),(1352,15237582613718174720022),(1353,900799097895395409),(1354,136901480063140),(1355,154487894016080),(1356,1144046262788087982),(1357,623994323909329235073576566948),(1358,63477573957288180182837350397078986774),(1359,2287643984011888607240),(1360,26297162157928486757777430),(1361,103371275027230123304206358),(1362,9408965512754617868478),(1363,1261038134985170951),(1364,869299194036617361),(1365,2398355975300804935697),(1366,2398355979149095649300),(1367,1126004372998119578),(1368,1148557009375518882),(1369,1720444884026638387),(1370,100615851262099),(1371,136903023714438),(1372,1612349146651058246),(1373,7674638264415596716168),(1374,14093884496544566927454),(1375,30527332525343722908581896),(1376,1121523316177813670),(1377,1080973868241920017),(1378,15237433991081509568534),(1379,3456759802610970293228846808983953707041439748),(1380,609126650177158998776142250116),(1381,123314603042287727034376258),(1382,13577312605488041033805),(1383,8781695141208258961583),(1384,34156213174254881670037540),(1385,13208440781556264263750),(1386,140754468946029),(1387,9445818439364708155552),(1388,9445881522749001294017),(1389,1261023840260128773),(1390,9076843046387409543207),(1391,828762948495548566),(1392,7342659926432953974919),(1393,13208364209366676987945),(1394,1126004372998078621),(1395,9408708773487305965734),(1396,990894733097410708),(1397,1153060609606951141),(1398,9076843046387410083975),(1399,9445881518900173889726),(1400,124806919266468),(1401,1022418282630906004),(1402,77380661420849018577494191),(1403,1067447680156934276),(1404,8449626707038779580580),(1405,8523224525002509566087),(1406,252563344687385440337195581444),(1407,7674750854956036792455),(1408,9076874545743393079471),(1409,9076626847213997645974),(1410,4685968442362645954608),(1411,1612349146651205670),(1412,8377090783555639134358773678399570),(1413,13577375657532561612848),(1414,9408965512751395758175),(1415,1080943079768596521),(1416,77075810226509984157679766),(1417,8117310574342186369157),(1418,1116971876787560489),(1419,8781650092015966797969),(1420,77078097884015240020369570),(1421,1080973871395774505),(1422,1121500773102297223),(1423,1720444885033402430),(1424,77078097884006443927306402),(1425,109961632784449),(1426,138551888150593),(1427,9445818439364708245664),(1429,77380661402821424854696098),(1430,9408654724793481052317),(1432,3023129),(1434,1117003218305556617),(1435,435582533445409067223243443058348812050441),(1436,210562987049052),(1437,1396163717401862163),(1438,106115690905654),(1439,106115154485412),(1440,1080994217999442092),(1441,1080994217999040589),(1442,846844681832268996679970267158),(1443,9445872497402972569762),(1444,2031831),(1445,9150490364358582894632),(1446,1153061709319962830),(1447,2031702),(1448,14942159953224739758086),(1449,13208440776058035019846),(1450,62871559003799854209179781),(1451,9408979023552426025150),(1452,1153061705292841120),(1453,53199119357155448965939336),(1454,9076667383459068944534),(1455,1585329197751697485),(1456,10330397380201561661460),(1457,13134644792563942072388),(1458,4649056923323908587559),(1459,1153027619291398207),(1460,74961075566961964667256977),(1461,16644644950),(1462,1720444882952527919),(1463,140204713017537),(1464,74960485181075215837495444),(1465,1153061705292841117),(1466,1148550409084076192),(1467,37480832969660160073408558),(1468,1540278906014343187),(1469,342311506240749574),(1470,106115154485396),(1471,9445881522749135487159),(1472,77077913330981370322133154),(1473,11252991316006586122306),(1474,140203907358865),(1475,178126320082948),(1476,1639378441399312433),(1477,1603340847884836932),(1478,1153058409979240617),(1479,519972560299795235629690440237428496515116),(1480,9445881516150925017278),(1481,19949194611138482535448580),(1482,108312969494662),(1483,1333088032240345093),(1484,5172638446277990141194655717916862),(1485,10920927381589449711621),(1486,1265537886321950728),(1487,1771072098453726330888),(1488,14094897809208564785231),(1489,3763487110841554247684),(1490,1720444884026376251),(1491,77078356160951919358443682),(1492,140204713058524),(1493,77078097884006443927224477),(1494,16644644960),(1495,8892375605650314944687),(1496,140204713058477),(1497,1153027619828457648),(1498,1153027619761332400),(1499,16175145191),(1500,9408947493957323702462),(1501,1589840494832894014),(1503,238045945315336),(1505,106115154485405),(1507,1153054008711561361),(1508,9408965501757622247602),(1509,77078171576397250046582941),(1511,5192923330552536308345291024965794),(1512,1117025213370474697),(1513,77380587593330981445443746),(1514,4686035998008270356542),(1515,77078356174455570743861416),(1517,9408879922918737887377),(1518,9408979012556504359090),(1519,9408961006405741690977),(1520,2941239),(1521,140204713124076),(1522,1771072099553237975048),(1523,77078245480477032680317118),(1524,1585335794821341201),(1525,1585335794821480477),(1526,1085473625552068770),(1527,12349513891),(1528,154487894032464),(1529,3579091732646768836616),(1530,5497566634811716739080),(1531,49872359509706200636923921),(1532,1711436585126035547),(1533,609136625549358428175966994566),(1534,38386973832963681350451225),(1535,31132238211059700178690070),(1536,633902378359595187678180262094),(1537,1720444885033402462),(1538,8117490718327281189009),(1539,1153061709319905485),(1540,9445881521099734130863),(1541,101167217918109),(1542,86),(1543,108210667235642776568184879),(1545,11437445232199360462895),(1546,11437445226701466550279),(1547,77077913394053208803508400),(1548,4612235516962065334301),(1549,1153060609002799277),(1550,1035950524204638342),(1551,71335183677961894102442152),(1552,9408924972108614082722),(1553,77380144830940816776732848),(1554,1540298698834763798),(1555,1603411766250586180),(1556,77078356160951919358492856),(1557,13577312604388260847633),(1558,4169450602750603173905),(1559,14093884491596093440062),(1560,202866405638224),(1561,9408924951217289052320),(1562,4538335942979625869334),(1563,62870636653085369849487496),(1564,120960977502356),(1565,8892375604550803300525),(1567,1148554810352263352),(1568,1153058409979633848),(1569,9445854497302611009720),(1570,1121526065091354820),(1571,9187519006128649724039),(1572,9335174032860353700024),(1573,609136019573626447386241253544),(1574,140204712665245),(1575,1121527164602982497),(1576,1153058409308528824),(1577,14093884491595489370191),(1578,33249260510085932839911446),(1579,38387896287284599861264464),(1580,1153061705292906653),(1581,1148557009912316094),(1582,7121298998648018059409),(1583,1148555360644874433),(1584,1035925232349929606),(1585,1603340847884836900),(1586,3579091739248268337174),(1587,436899747497435158),(1588,563003285842878486),(1589,12617964804669589348377),(1591,1261037034668236822),(1592,103670074941846170930438166),(1593,9335174025162362724533),(1594,1153061708514443439),(1595,9076883578784056991945),(1596,9408884439714182586569),(1597,1067452079008948356),(1598,1153061708514320574),(1599,139105000063133),(1600,614084153469894516006146162833),(1601,1121502422235496581),(1602,1121502422235496596),(1603,1441187619047546897),(1604,14093884498192558989367),(1605,71637304344289428509073540),(1606,1261055728110739464),(1607,138554573168781),(1608,1040457421158686884),(1609,1153061706366836926),(1610,11437553318590417379350),(1611,93696436884977388666396697),(1612,4685968444013859700798),(1613,67),(1614,9445854497302006735029),(1615,70126147096801536703266948),(1617,1148518522240155798),(1618,9335174032860353724600),(1619,8523224525002509721750),(1620,1139547611097522360),(1621,1148557008100139191),(1622,1044961022799282325),(1623,77077913146324988097437841),(1624,1144046262788145329),(1625,2150175607069896720337864199553028),(1626,8523251547150365376678),(1627,9408911461862038323398),(1628,269899643983874462136911577092),(1629,9408924972109151125670),(1630,70124486763723117422510215),(1632,1139547611097506012),(1633,1040457421293019305),(1634,4686036005155297280092),(1635,1139543212715376833),(1636,99516138307731),(1637,15237433991081979469849),(1639,12617996332616565071891),(1643,107599010140683813456879657),(1645,1261030437329993745),(1647,1026932878649892999),(1648,9408961009155191931064),(1649,1148554810351878313),(1650,1337628469735735332),(1651,115457101809203891151839319),(1652,14093884498193632993367),(1653,1148554809747972277),(1654,69218419633349396719222920),(1655,40878608940755437874414784485063458950),(1657,1031445275041407124),(1658,1337599329254555670),(1659,1148554810352263394),(1660,1040432131183337622),(1661,1080994217999302797),(1662,131957302001805),(1664,138003474841748),(1666,1400648624526098452),(1670,1126004372998119581),(1671,193528073035870),(1672,633902075796053850299794063534),(1674,66498668616648501276983430),(1675,1396163716931960851),(1678,1148557009912447198),(1680,1153060609606615068),(1681,1720444884026613847),(1683,2576128491667288936085707345477676),(1684,124809335308436),(1685,193520556818509),(1686,136905304703000),(1687,1139547611097129129),(1688,1010265461440143036158426333250),(1689,12876304794493026664514),(1690,2515281262251981717995589676318748),(1691,262463237744553761983627837444),(1692,71939646596753318401589398),(1694,8892402627796626940069),(1695,14093884489946423287870),(1696,262470492037476332790507159556),(1697,8560118009301034123397),(1698,8744747577974843482260),(1699,8707908163811694452869),(1700,125906363785385),(1701,119687567288493311217205314),(1702,77078245444448234050519202),(1703,990907379897245829),(1704,124807321968794),(1705,11437373172956055117849),(1707,963883583378350217),(1708,1148550411634647206),(1709,32040297760945562395926534),(1710,11437445230550093045801),(1711,609136019684333933426464112808),(1712,89767428043307229095829545),(1713,235846922059796),(1714,38387195256937462955900969),(1715,9445881521099197178046),(1716,15237433991081509568537),(1717,103367843486942513972305945),(1718,10920688686960707051537),(1720,13577366650333441073200),(1721,103374594950219900188172295),(1722,15385134050510213890067),(1723,12617996332616565317651),(1724,38386973832966430800666646),(1726,1842030526073315374),(1727,119688342114800850189107244),(1728,402911936794586905668454704529741002719236),(1729,279808000370424893023302664236),(1730,226501073223700),(1731,38387453493357689371549721),(1732,314473646016451012195346997273),(1733,21104030009139818081447655068085469228),(1734,12987079838376689066064),(1735,279807395833728110513388732462),(1736,11953832471272177737749),(1737,1002816059063685925770140729350),(1738,17613609726801645310645872814238875652),(1739,846844682422672907173628289049),(1740,1010265462141191375150966882370),(1741,15089828501747556081668),(1742,119988322751631005075972102),(1743,2535563670948496279326199267049516),(1744,18777495616067495222851165422361100332),(1745,14093884498193834369118),(1747,14905541226988472623148),(1748,115465624213973144219402278),(1749,119989097627488584571437060),(1750,1612345298024652847),(1752,98538375230493961503506473),(1753,115465033918169381509677135),(1754,10920688686960572833809),(1755,1107989974287311011),(1756,14462814842529937571886),(1757,115461750888668850079776862),(1758,7010605009111415439502),(1759,17614360255194815450199064448174727207),(1760,74357498236005667501957255),(1761,115461676867485035196833886),(1762,1657386792527716423),(1764,210015244501051),(1765,1148550411634647238),(1766,9408695262138332397718),(1767,14610330271413866733609),(1768,9335137994714801275044),(1769,140204713058533),(1770,631424986976067851716553605270),(1771,626467786025566774630070681732),(1772,98530332310453589293457414),(1773,10920936388789107236900),(1774,13577312604387119996969),(1775,14905446628856175190060),(1776,626473226597592430475019002004),(1777,77078356079875578978869396),(1778,9408979025202968592546),(1779,140200551743650),(1780,1076462577402609826),(1781,1819512527936462894),(1782,1603338098971279396),(1783,633902378285772162791825047709),(1785,1153061707239112815),(1786,9445872508950931685538),(1787,1261021641035620359),(1789,66497340275413366634348689),(1790,105015642783906),(1791,71637415024765417651994760),(1792,8523224525001905586323),(1794,869299743725289634),(1795,13577312601638340788271),(1799,32644797613767974375989252),(1800,76775681952659249403863214),(1801,77380144655276789393014944),(1802,136351724003460),(1803,628947897750361596845895303334),(1806,72544367756494956485935258),(1807,140204713124060),(1808,12655038453846748413990),(1809,1824030971037630470),(1811,7896026202252887867529),(1812,74357830281905344559308966),(1813,70125372315538792245166215),(1814,1261055728110739476),(1816,74961075454363176883257360),(1817,9445872502353861918882),(1818,3023169),(1819,9408979025202901713068),(1820,13577312605488510509093),(1821,9408979025202364457129),(1822,9408961001455388909737),(1823,31133418946813199999688726),(1824,4169428084752130891798),(1825,13208377720165357772847),(1826,9408956502806651158732),(1827,1441214007528112175),(1828,1148555360443424943),(1829,1130507972356915350),(1830,1085493418036633764),(1831,5132071149981424160061995609325730),(1832,38387453520385335926317078),(1833,5172633493308612027649046307143830),(1834,1062975419631083653),(1836,1112516666678870180),(1837,636378257774015576790543966358),(1838,169876224393236),(1840,69823915520293541906776200),(1841,6287858970060813434039046880198678),(1842,421971072473048146018337963683278921867286),(1843,1585329197751697425),(1844,38085775481295995492802599),(1845,69823804916390844010201257),(1846,262474421489161483201370275844),(1847,9076870067983295602854),(1849,13577312605487772336145),(1850,1441214007528112145),(1851,7674777876553801015432),(1853,16711745632),(1854,172881056005580874663032708443925809012742),(1855,38387453479834795660140561),(1856,1932095923027591238),(1859,77380587624830883626475607),(1860,4169459609949992132625),(1861,945862059296734858826667008094),(1863,40878588658345834222172338505426288662),(1864,6088146206586530070661),(1865,1121524412534521910),(1866,9408979014204631015586),(1867,9445881522749001294014),(1870,5192905994554511962464472683397288),(1871,1085494517682479270),(1872,633901773896662836523845419170),(1873,70124818818631641123307656),(1875,15237582624166085640230),(1876,9150454360302924611638),(1878,76473782543651419736080556),(1879,119860593524936),(1880,76473819477679111768170593),(1881,77380661434357070828372130),(1882,5192923330552536312854939442798754),(1883,1148522920018280610),(1884,8892267488468502978696),(1885,74961518311336082767323284),(1886,1955580071587468197908),(1887,626473226191728011716364353693),(1888,2150098842092411620113823582699524),(1889,7342227527531808079880),(1891,1585320401457242129),(1892,1771072098453726330897),(1893,262463238002839705312464781316),(1894,15348082927576656674823),(1895,140202699489480),(1896,2576128490155799620174094575067180),(1897,11474446833129337110590),(1898,314470925933343354736255344681),(1900,144296839149656700434263349706304727998468),(1901,9408884439714383716527),(1902,9408965513853659611311),(1903,418872699906048006),(1904,38387564236863727164506116),(1906,1265541735216627734),(1907,693316547372101469488722157590),(1909,9445881522745913122869),(1910,28412966787180675398500377),(1911,846844688952788766475218501639),(1912,11843201538727361036295),(1913,1022421581367271574),(1914,124809201172684),(1916,631419546256306113692793381026),(1918,15034032224),(1921,3209972179398599802899),(1922,139104060465372),(1926,1116971875176751113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6240cac51f0e31 0x6262788511111a 0x11841f18009156d 0x175c2e889a91a52) (w 0x2f3c30182991c52 0x1d4c44f8df50d6e 0x6343758b8d09a6 0x19d406d84cf0312)) (q (w 0xdc2ca803501c6 0x6363ae82048313 0x1c1c1e8c2d50409 0xda201c1290e6e) (w 0xa24201444b8dc6 0x1cec3d187bb166e 0x37c07281db0e72 0x130c1e189750b66))) (q (q (w 0x254c28f84bf093a 0x159426988bb11ce 0x1186509827e83b7 0x22e43888da70f3e) (w 0x161c47b89cf1212 0x47c08380df01ca 0x118448445078512 0x144475f8da70f3e)) (q (w 0x22244e788b90e22 0x3a2c0c881eb11ee 0x38c14485070b6e 0x25d42d980df01ca) (w 0x244408f81070a3e 0x134c0ed88bb11ce 0x243447b8b368323 0x4a426989111176)))) (q (q (q (w 0x6444c487310f36 0x243447b88b883b7 0x64c34382f488c3 0x5f46fd822319f2) (w 0x19d4457889510b2 0x64c23088e68327 0x14ec27884d31586 0x1f840ed80ff0a6e)) (q (w 0x36c25c81910f36 0x147c29880e30d72 0x62401b80351496 0x3a2c69041918896) (w 0x64e28f80e312ea 0x14dc27888a51d69 0x134c19481930fc2 0x64465486eb0b1a))) (q (q (w 0xdc33a844b0a3e 0x28c20c4c189006a 0x2224189851102fe 0x134c4ba86ef11ae) (w 0x64607186e30a3e 0x9840c38a5f10a9 0x244444483130a22 0x6443f088d7114a)) (q (w 0x134c07186e30a3e 0x1aac66341918dde 0x1be444181938a22 0x644654858d0626) (w 0xdc0c483a10dde 0x27e20c4c03501c6 0xdcc64a8c710f0a 0x1bb44c441918a3e))))) (q (q (q (q (w 0x25fa0edc1090322 0x35aa17ac3671a8a 0x4244a98ac515fa 0x61c17a44618a3e) (w 0x11843988a6d10aa 0x12dc2238eaf08aa 0x20dc35986670d32 0x295c45288890a22)) (q (w 0x76c4c486ef09a6 0x36c2b2844b0322 0x37c07280e3006e 0xde0c48109006a) (w 0x14820c4c6eb0325 0x64614483590692 0x1b7201bc0371309 0x1b0c44641938a22))) (q (q (w 0x64c48f41db9132 0xd4071803703b6 0x76e34b89228327 0x250217ac25b09b1) (w 0x14745d14447806e 0x12da225c4bf0982 0xbf433781ed132a 0x36dc2888ab5139a)) (q (w 0x1792230c39d0cf6 0x33cc1ea8c7f0306 0x165c2888697096e 0x60e28884b70812) (w 0x4dc63f8cfb02b5 0xf6c1ea85810792 0x144434b84b719e6 0x141e1ea84b689b3)))) (q (q (q (w 0x1b24046815f1b99 0x15ec1f883cb0fbe 0x1294251881b18f2 0x165c0c1866f0cd6) (w 0x76c288867b03ca 0x20c442d408d9166 0x10140cf817d02bf 0x3afc63f89290b7a)) (q (w 0xf6c25b866f1162 0x1a5c29884611c2a 0x230c49d88b30a22 0x12e40468331011a) (w 0x1fac626891301b6 0x2360c98447006a 0x31fc57285e30461 0x31e4364860d0fbe))) (q (q (w 0x126c33584a31d1e 0x1a5c2cb84d90cde 0x60e45981db0cf6 0xe9455383711d95) (w 0x3b72202c7a50e76 0x5f425b8dfb07aa 0x1a4225885b0936 0x22cc28886970aca)) (q (w 0x10143e984031226 0x36c0c188c30512 0x240449b80df01ca 0x313447889131276) (w 0xcac47182b70212 0x111c3f58c4d011a 0x76a046c193006a 0x250444b81838db6)))))) (q (q (q (q (q (w 0x23401a80e3006e 0x64e3b083d0811b 0xde01b8a4f0119 0x34721e8c0e31111) (w 0x76c1e844038a5a 0xd401b86d909a6 0x17ac41a4035811a 0x260c01a88d0806f)) (q (w 0x127425f408d806a 0x35da1e8c52303b7 0x5f46fd4405893e 0x2360468990888f) (w 0x112e1bc81c71445 0x3802230c4f91385 0x2fa087c315021e 0x1db42fd44d98136))) (q (q (w 0x148670287d48a17 0x1adc34d85d91c25 0x19f447245818d66 0x73477281248b6f) (w 0x2d922fdc109056e 0x1602355c2f106be 0xbfa35ec51102fe 0x17ea361c6610cde)) (q (w 0x13b40bc45fb81c6 0x118e04f846302e6 0x13b6157831b076d 0x19c236ec10914d9) (w 0x17645f146f58946 0x134c3cc46f9870a 0x31f400c800f002a 0x1c2e4a18501180e)))) (q (q (q (w 0xb2a201c6050805 0x19c43858397073a 0xf3c339842f079a 0x6434b800f002a) (w 0x301c4a185010806 0xf3407e84b6872f 0x10bc00c800f002a 0x1ac21e7c5dd07be)) (q (w 0x2e5c3df44038c7a 0x318c3fb87610e3a 0x73415b819f1c1e 0x94c56386f08c7b) (w 0x25545628ccb0942 0x494399873113ae 0xd7c1a681090b62 0x21fc45f886101c6))) (q (q (w 0x12e446288bd1182 0x10ea378cc9b056e 0x67c3ff820100ce 0x226444787871ac2) (w 0xadc0e685fb05e2 0x39743df470b8212 0x2494448875381c6 0x29b429f87ce8eab)) (q (w 0x2f1c300885d0116 0x1764359897f0036 0x163435285bd1d62 0x1dfc00d475d90fa) (w 0x1d4c3ae86b70d62 0x332a00dc58d033e 0x275c4aa89530316 0x38c09287330e62))))) (q (q (q (q (w 0x24ac493888f0a3e 0x42438587550036 0x6e15b86f11322 0x226c454863d1155) (w 0x5fc66385810b7a 0x6e00d85110312 0x3a720c4c6791495 0xe2434484030cd2)) (q (w 0x134c2b288d70626 0x134c48441898312 0x62600d81888317 0x235c1898ca91215) (w 0x6e00d818909a6 0x12c42ad866515d5 0x62666085d10b32 0x6e0c484d70035))) (q (q (w 0x156a0c4cad50c79 0x100e2e8897d0962 0x1aba2c0cac51b09 0x180425883df0d32) (w 0x12c62e88c4f188a 0x2a8417886550ad9 0x134c4528de48adb 0x267432c856c8d5f)) (q (w 0xbcc5f08ae28adb 0x316c68e836b0bd6 0x23e435846f1839a 0x32143348ea08e17) (w 0x8bc53a8bed0966 0x100a3a9c31d17de 0x1d5662484038cbe 0x262418e87530b32)))) (q (q (q (w 0xb9c334870a8ea7 0x14342598c850e17 0x31d23aec31d14ea 0x2a423a477f8a5a) (w 0x1eee1c88c7c8f6f 0x7342b6c1090ad9 0x1f1606780fc8f87 0x1f3e45d863d1195)) (q (w 0x2d12217c42f0799 0x12644aa895307ca 0x2a7c09481c50e62 0x1dfc75b47d98212) (w 0x13e429e477f98fa 0x1fe613983a48fd7 0x364a428c54108bd 0x353a42ecb510b62))) (q (q (w 0xdd43fc487387b6 0x21f614f82308ff3 0x235a43fc0e10831 0x146c3b448838212) (w 0x33ca0c8cd2b0322 0xcec1bd488d81b6 0x2c2219dcc2f157a 0x2272447cabd0ca2)) (q (w 0x3cc25b489597de 0x226623e87ea81e7 0x226e28880f91bc5 0x378244ecd3309fd) (w 0x19c6cd489f8a22 0x22a60338ada914f 0x2602455c0671191 0x218a457c5ef07ce))))))) (q (q (q (q (q (q (w 0x1302431c97512a6 0x22c66cd8713093e 0x12f425f80491ab5 0x22d603382028093) (w 0x33ca45cc2c117b9 0x2b2a45ec67105b6 0x22fe29d853709ea 0x391a460c5ed1a45)) (q (w 0x1da446ac75106e2 0x42e0858daa91b3 0x221246fc04314c5 0x1da46f548858dbe) (w 0x23e644c88d891cb 0x1c4a48ec10918dd 0x1062493c0e501be 0x34ac261845709ea))) (q (q (w 0x1faa495c53b0a6e 0x1ac4958d4b08fe 0x37453187090e46 0x122473b4723803e) (w 0x24ae36d8eb28fd7 0x253e2d183d90821 0x223a12fc5a304bd 0x127c073488f92ea)) (q (w 0x130c00f80450e46 0xf140948125097e 0x23240d288f4878b 0x23d62d18a0a8e47) (w 0x25b439885af0789 0xdcc3a58d8712d6 0xb5a1e2c1090a3e 0x223615a866f111a)))) (q (q (q (w 0x1d424bec36f13a1 0x128c51e498396a2 0x267608b8306932b 0x2834388810b1829) (w 0x3a4d4c36d1bbe 0x130a4e6c487091a 0x333a4e7c10707d2 0x260c09249d9893e)) (q (w 0x36d2511ceef1307 0xe045574a318516 0x26760f6899c8703 0x23c251bc4d71225) (w 0x239a51ec6eb0de6 0x2422540c9130dde 0x232a3e7c90b0f9e 0x242c48488bb0312))) (q (q (w 0x147c1b98ed48313 0x22ec46589171222 0x1b64375890b120e 0x301c5bf4aa19226) (w 0x17ec41b8888955f 0x242c3e788690b7a 0x232c5408a371176 0x6c37c8c288bf7)) (q (w 0xc4c33c86890b56 0x241c45288e711ae 0x232c2fd8a811226 0x27841cb85aa8037) (w 0x244c1d082e90652 0x36222fdc01b146e 0x21a448b81890d16 0x6c2fd890b120e))))) (q (q (q (q (w 0x62600d8aa1146e 0x243406f80e51d95 0x37d4475824b11ee 0x22941aa88890a22) (w 0x45c04287988bf7 0x27c23180bd0226 0x37d414f839902fa 0x229407188890a22)) (q (w 0x3c0c1398eca853f 0x19c108829f0836 0x243425c85fb00be 0x245c434819f11ee) (w 0xfa44a8429f920e 0xa7c20dc10700c6 0x244c1cb89170a3e 0x25f214fc90710d2))) (q (q (w 0x125406f80e50b86 0xe5e30d8ad1160a 0x3bac48b851f0bda 0x243414f89110512) (w 0x67c0c488d711ee 0x21a448488bb1216 0x62600d8907146e 0x147c2f68289072d)) (q (w 0x1b6437589171222 0x22ec434819f0312 0x241c484890d11ee 0x28dc00d89131216) (w 0x133c489401b9196 0x218200dc01b0313 0x35e214fc8c309ae 0x12cc6fa43978212)))) (q (q (q (w 0x2362231cb031456 0x31c461245fb8f46 0x186e28f81091b12 0x146c695836f1385) (w 0x1fb44fc827f0ff2 0x254c4ba87070f46 0x1cc439b87390e76 0x147c4a8812907ce)) (q (w 0x1fe442e875084ff 0x1be63f687a50e76 0x34ac3b884591ca1 0x1a437c851b0a76) (w 0x118c07f827f00c6 0x186c46b830d0cf2 0x1d4c35789170a3e 0x23dc452890d0c32))) (q (q (w 0x222445d89090a82 0x244c26b8869041a 0x1cc44c1427f920e 0x145c7768ac506e2) (w 0x186c1f489170de2 0xa240e681090f86 0x1d7426288e711ae 0x21a413f85ab1222)) (q (w 0x6c10684d71112 0x23dc48689071226 0x9fe45d890b1212 0x22240c8c7e10321) (w 0xc3423c8449111e 0x21a45fe88d710be 0x147c2f684d70512 0x1b6437589171222)))))) (q (q (q (q (q (w 0x23dc45d827f1502 0x244c4858907121a 0x7a4481401b8036 0x6e0c4801a84ff) (w 0x31c2231c7f90ea1 0xd2450684050216 0x1fe41ac84630e22 0xf1445b410b8a3e)) (q (w 0x42a14fc2cd053e 0x1cc409480451152 0x1d2c08483970f36 0x2434444886911ae) (w 0x326c10686a5053e 0x163426b808d098a 0x244c40886eb0036 0x42c35789168217))) (q (q (w 0x145c776410b9226 0x182c74b87cd06d6 0x250c280850d1d5e 0x24445eb828911ae) (w 0x19d445d8869122e 0x6c046810b1226 0x23214fc91309ae 0x6c489839789ae)) (q (w 0x21a45fe88d6878b 0x295c231c9110512 0x1434259870a8d5f 0x1aba37cca75136e) (w 0xf1426b86f9061a 0x2044489810b053e 0x3b43cc429f9226 0xbfc0f587c913ee)))) (q (q (q (w 0x19d418682c1163a 0xdcc45b43c5811a 0x1a1422446af918a 0x118e23189168df3) (w 0x6c1b583c50d5e 0x118e23188ba878b 0x2764357c713117d 0x1e6c3d189530fd2)) (q (w 0x281c1d2806700c6 0x245c488851f0512 0x23dc45d888910d2 0x118c160830d121a) (w 0x19d404686f9078a 0x241c26b86d90036 0x42e489829f0216 0x1d74473429f9502))) (q (q (w 0x244c14f810b011a 0xa7e48984d70036 0xa7c3758753072d 0x133c00d89130216) (w 0xddc360401b9226 0x89c118410b8d26 0x1a7434f8baf0af2 0x17fc6108d670cca)) (q (w 0xe6a113c38b0dce 0x18b42f2429f81f6 0x2f8c2be8557048a 0x12c21cbc4c5152a) (w 0x185c69e439b8dd6 0xf16111841f091a 0x1afa0e3c1c71b29 0x7ba231c37903a6))))) (q (q (q (q (w 0x7be2bd857900b6 0x12c632e866315c9 0x277230bc65f141d 0x16c183462d861e) (w 0x1afe267886c8cc7 0x265237cca6705fd 0x7c092470b8a06 0xfa42b6401f8252)) (q (w 0x7c389456d83aa 0x1e7c4aa87350202 0x2bc29d47538f36 0x332c39887e10252) (w 0x237c094475d8212 0x1cec08082f3003e 0x10745f487ed0f16 0x28343b6875d0a3a))) (q (q (w 0xe941ad834b04f2 0x35023aec10918d2 0x7c0948be90086 0x1fa408082f30a3a) (w 0x1e8c4aa8ccb0e6a 0x31a43ae879b0f3e 0x1a5c38040438212 0x3562080c6b70d6a)) (q (w 0x10723aecdcb00b6 0x20242e7477189e6 0x11f456647998eda 0xd7444082e08f93) (w 0x161c2af47cd859a 0x21761c583b88f9f 0x7ac3ea826b1a71 0x1e441548618446)))) (q (q (q (w 0xc540f2821900e2 0x16944f24079821e 0xc5618d818e821f 0x4c00b800d1205) (w 0x4e3ba828e801b 0x2fe23bac7af07a5 0x1c0c367482b89e6 0x1fc43b384a09103)) (q (w 0x22923b3c1a513ae 0x3600688b789a6 0x3212462c289173d 0x21346d448cb8582) (w 0x237e3c3878b0ffe 0x18aa475c08702a5 0x240a4bec4810516 0x14744e1498389a6))) (q (q (w 0x14ec279827d050a 0x12047338be90c56 0x10b44c18eae850b 0x10b60068421084e) (w 0x2be24c1c2c11791 0x19442604995847e 0x1bd634e86f4936f 0x277618581e30425)) (q (w 0x11140df802f0821 0x2786507855b048a 0x2b9a4f2c5f31805 0xb04184894900ae) (w 0x281e06f870893f3 0x326c59d8d5301cd 0x15046d68c0e946f 0x69c3a4806a94cf)))))))) (q (q (q (q (q (q (q (w 0x1362001c0050006 0x67c781400580de 0x1b44f944d981be 0x27ce27b853c8e93) (w 0x233e0e68541119d 0x2f252dc1cd14b5 0x119e0c380c708ce 0x19e418986f71885)) (q (w 0x2a862e9855a9503 0xa240ff4ab58b32 0x2b364db86a8956f 0x3a56acee50251) (w 0x2b6e287850308ce 0x2b8e2878503001d 0x120a57cc34f038d 0x189431485c51a96))) (q (q (w 0x1eac40787c707d6 0x7e422d8db10f66 0x345c12984c1039a 0x39c51b89d9093e) (w 0x7e603380630212 0x1f3a1f5ce6305dd 0x10a428a44838a86 0x30d44cc47c7883e)) (q (w 0x35a456e84c28f9f 0x286a407c10912a6 0x237e0e68e2111be 0x131c4308a991a71) (w 0x286e00480fc90c3 0x28de536848117e1 0x2b763398aef0115 0x2bbe0d08ce51735)))) (q (q (q (w 0x2a9c08281cb1dc9 0xa2c6b641058cb2 0x208e411894a95fb 0x208a581c17f15ad) (w 0x308a584c51f0212 0x26e429e4b29891a 0x2cbe0db88f49373 0x1d766e5875d07ed)) (q (w 0x1612599ce1d0dad 0x17c41bf45858baa 0x2d163798bd2966f 0x253a5b2c6db180d) (w 0x12da5bfc07307de 0x2e5e1ec84a501d6 0x37244e1835b06f5 0x1a343608c0304b6))) (q (q (w 0x286a360c7690f2e 0x26c0614a1b8022 0x29f653e8a8c8187 0x114a5c8c6e71721) (w 0x27146a64497892e 0x2e8e1358614938b 0x218a503c0e5140d 0x123c00248638a3e)) (q (w 0x2a341c18dbc800b 0x2ac0b94bbd82fa 0x2ae1638139060e 0x233443580e31115) (w 0x233601183d29117 0x2f0633f83f11b81 0xb0417082fb0e29 0x2b3c135830685f7))))) (q (q (q (q (w 0xfda38ac67f03d6 0x2a6408a8019105a 0x20342bd830708d6 0x291419f86a10022) (w 0x150c16084a50ce2 0x89411580170cfe 0x1a8407682fa8d43 0x150c33f84a50682)) (q (w 0xd0607682e485f7 0xb040f582310372 0x2e8a350c2fb002e 0xb74365855d0baa) (w 0xc1c18186710462 0xb0406780d30e2a 0x203423582fb002e 0x19fc2a186a10af6))) (q (q (w 0x20b60dc82e481a7 0x2b3e51086990031 0x19c456784eb1a29 0x1c5408a80d707ee) (w 0x34c41682311db6 0x1a84406857b08d6 0x19fc008801705f6 0x52069c2c10a86)) (q (w 0x19c425183df1542 0xfdc02c8307067e 0x30ec11882c10aee 0x19fc0068543175e) (w 0x6f448140d78c02 0x1c7c1e442fb83da 0x131417d433f8abe 0x15fc0f6833f0c5e)))) (q (q (q (w 0x342a180d301ae 0xcfc5ca855b0cfe 0x150c06b857f03da 0x35e33f800d01a6) (w 0x7b41e581bd067d 0x34c2a1857b0af2 0x10b217dc67f001a 0x157a19fc33f037a)) (q (w 0x19c40dc882d095e 0xc1c54c86cb072a 0x7b440680590e2a 0x34c1608543067e) (w 0xf2617d867f001a 0x156c31784c51205 0x35c5e083dd07b2 0x34c2a182fb0792))) (q (q (w 0x150c069833e81af 0xfd46e040d3801a 0x150c06b80d30cfe 0xf607a803c81a7) (w 0xf2a06bc3891969 0x162448942fb8226 0x1852069c0d30b0e 0x1ad21e4c6a30852)) (q (w 0x19fc4ce43cb8a1a 0x38140dc8b3e8853 0x182c37a8014895f 0x177434b83ca89d7) (w 0x2b0448943cb802a 0x7b433f857f0b12 0xd5c49f45778a86 0xe2c46888f10aff)))))) (q (q (q (q (q (w 0x4b60f6812d05fa 0x156a2bbc5770859 0x8c42f086a187be 0x1b3c163856f0c1a) (w 0xe2c3748e4b060e 0x8c2351c5430cfe 0x324476d81b114e6 0x267a365c67f0b16)) (q (w 0x34c1ef86cb0662 0x7b400a80590d46 0x10b42bb800d099e 0x120c63d8c448d47) (w 0x1a8c26d829b07be 0x1641f883f501a6 0x26821fac42d0aee 0x4b626b8141025a))) (q (q (w 0x4b4287820b092d 0x6fc11f82250bc2 0xf2c00a80d3008e 0x15402c805107e2) (w 0x13441ef842d0aee 0xc44440412d87ea 0x15bc1ca87d51c96 0x4b42b0855f0bc2)) (q (w 0x19fc1ef84d709a2 0xf2c00a81ed0a86 0x10b42bb8059001a 0x6c4038412d87ea) (w 0xfd4096858b07e6 0x10b4006857700b2 0x1a84645848280e3 0x4b62c3854307be)))) (q (q (q (w 0xc1c17e82c10661 0x82e1ec85848283 0xc4620f84230a5d 0x22a41e5c26d14c5) (w 0x252c12d8c0287e7 0x125e09c817687eb 0x16da268ca7d018d 0x1b9c3dd452f8dbe)) (q (w 0x15de1c3862c8adf 0x2ca2087c325021d 0x1bcc35e45858b36 0xe5e36c83968b6f) (w 0x1e62113c67d044d 0x16bc28545e18b5a 0x10ee15b843a8a17 0x29a22d7c65d1c9d))) (q (q (w 0x1bcc4de462d82fa 0x1a8e1438ec88d43 0x160235ec0df1e05 0x10d469a45818212) (w 0x1b062d986c08d97 0x3272374c00f0859 0x176c22946f58dee 0x8d42a5408f811e)) (q (w 0xc2470282fe846b 0x176e3468a5088a7 0xcd619a833305dd 0x28e2002c0890009) (w 0x34a42af47158626 0x8c21f0c1b707c2 0x1c7e33682c710a6 0x10ea3ccc06917c9))))) (q (q (q (q (w 0x1e0c4eb87bf01ca 0x10ee3c387ff0e0e 0x45c57d47bb85e2 0x1f562b389ac822f) (w 0xc6c10d89f514f5 0x39ac4308d568fff 0x206c4da8ea308d6 0xc5c33682c712ce)) (q (w 0x218a406c1e51c7a 0x20b6398873b0fda 0x2822429c1b70439 0x304c4d4486180b2) (w 0x42428f88de9103 0x1a7409d8b3291a3 0x26760cd88ce91bf 0x268637085ff15b9))) (q (q (w 0x1b4634e85290da1 0x2e4546813d02a5 0x26a623c87bc827b 0x26d61eb8dff0ab5) (w 0x1c4c4facd4b117d 0x321a504c0e714c6 0x229c0954a398f4a 0x2b2c4f948a7824a)) (q (w 0x366428e8519083a 0x91c22885e893e7 0x229c3d788cc8bd3 0x29a61368b7b0196) (w 0x15ae2f881c90ad5 0x20ae2df882b1595 0x27ca4b7c51f12dd 0x1e8c0e887e90ea6)))) (q (q (q (w 0x42413d83a51362 0x1d4e0848ef083a3 0x25544a9875b05dd 0x1d6e0f4823085df) (w 0x21f24d8cb011895 0xc1451842ab8556 0x26be4d787f890fb 0x1e6c3d187e910c5)) (q (w 0x1d7617b875c90c7 0x29ce28c849d134d 0x1e62c581b100f1 0xff404080311a8d) (w 0x85473082a30482 0x16477c81b100f2 0xc60f28cc30b16 0x156c03cc44d141d))) (q (q (w 0xff634b87028103 0x1aa22b4c67d0ad1 0x10de27b8535086e 0x2bfa29ac4a519e5) (w 0xc022c5c2b30926 0x214a2bbc5770e3e 0xdc4387471f80f6 0x91e1238af690a7)) (q (w 0x2fb253dc6f70771 0x8be1578b45045e 0x217a4dec9bd14e9 0x290c49f4a7d8bda) (w 0x2b3e01386949543 0xb9a56ec2a70775 0x290257bcaf1195a 0x14b40bb4a418a06))))))) (q (q (q (q (q (q (w 0x25fc24b4afb9bce 0x302153ca8d054e 0xc417c4497810a 0xc60f28cb5194e) (w 0x261217ccad31579 0x36cc0244827904e 0x5a436940498a3e 0x2c9c4bf8a7a95a7)) (q (w 0x22de45b831d0dee 0x244253dc5671ad5 0x261445b8aff89a6 0xa4e0348292916f) (w 0x2c0607b80eb0859 0xa4a3ddc1cd0f75 0x16b411c844b05da 0x35946b0843b0402))) (q (q (w 0x73415b819f0c7a 0x19341358e108527 0x1c52176c3a70c8e 0x344221dc8a50dee) (w 0xe9c4bf838d0baa 0x2b1439886dc871b 0x1c341d3c51f0212 0x1bdc225cbc710aa)) (q (w 0xe3421d88d71176 0xa4c484859915ae 0x1bdc1d0890b039a 0x2bfc21d88d7114a) (w 0x1ae426988bb116e 0x202c28f870c8527 0xdac225438d856e 0x22ec37b868d071a)))) (q (q (q (w 0x24121c6c43b11ae 0x16b6265844b9612 0x29b4398874b0e19 0xbac1dd82b310aa) (w 0x2edc37b85ad06d6 0x16b63198c1e85d7 0x235c14982eb0719 0x22ec45b8aff0876)) (q (w 0x1a74757429389a6 0x17541c2881d1926 0x2c64323864b1406 0x166433988a50dee) (w 0xd8c572888885d7 0x2fb42d68a450cda 0x229416683bb0552 0x166417583910c0e))) (q (q (w 0xaa648b86f71212 0xbae37b82b316b1 0x1b74482852b1755 0x21521c6c917114a) (w 0x245c339838d05d6 0x242c6108b7485d7 0x27ac1b0834f049a 0x245c45282eb0e62)) (q (w 0x22ec14982a90856 0x134c57f843b11ae 0x19dc225424d916e 0xef4344891706d6) (w 0xc9415785a519c6 0x10ec46b86f7049a 0xefa126c4d315fe 0xa4e37b8325055e))))) (q (q (q (q (w 0x191c32684651d5d 0x2d142e885010a1a 0x1bdc00d85990d42 0xa4c154c70d114a) (w 0x2bfc269824d122a 0x9362698e7b1322 0x7d2149cb8d11ad 0x8541db804f04ca)) (q (w 0xadc16b8197021e 0x245469786ed11ae 0xabc19286f706c6 0x1a22087c0e30b4a) (w 0x1ce448e89050cee 0xc9437b85a50efa 0x43e37b810f0526 0x43e087817f1111))) (q (q (w 0xaa20faca550499 0x7d448a824d021e 0x43e26b898d09a6 0x147c4cb86511451) (w 0x26f42d28c7283eb 0xedc1b581f509e2 0x99618e86f7045e 0x243c36e84ed1175)) (q (w 0x28a43f6836b0e76 0x5fc44484fb17d6 0x42413289150d1a 0x147c18e86f7114a) (w 0x3a72132c4cf120e 0x1a3427d8a2906d6 0x2e34444801b122a 0x19e41608bc31502)))) (q (q (q (w 0x241c28f826511ae 0xc7437b8c41099e 0x7342c04265931a 0x18d41c883b68527) (w 0x99448b867319d6 0xc7437b84d3114a 0x135c126810f130a 0x1eea087caff12c6)) (q (w 0x29fc12e424d856e 0xde412a85f903a6 0x976087893a84ab 0xb9a132c0dd1965) (w 0xaa65b7899311f6 0xbae0ba847102e5 0x35d2184c3091309 0x454216438d8576))) (q (q (w 0x44c21641158232 0x13c02682fc8233 0xefe5c08984877b 0xdea21dcbc31309) (w 0x2ba45f6444b8f22 0x34ac44e44ed82fe 0x16b627b8d8a8a57 0x1852225c72d0895)) (q (w 0x120a30ac6f70dca 0x6fc2c385431536 0x18d63778c9c8907 0x311a31ec7f91bd5) (w 0xa6a323c1ed15c2 0x4b400c429b8f1a 0x2a3c1e4869d05ee 0x89411185430cea)))))) (q (q (q (q (q (w 0x24521e4c0d30906 0x34c4c2864b86ae 0x234482467789a6 0x132c06986770d3b) (w 0x19de52584d709a6 0x134c5258a8111ce 0x19de33b89868e1b 0x311c50e83c9084d)) (q (w 0x150c30a8a99083e 0x1b94377800d0b0e 0xfda1e4c31318a2 0x183c1358ac10c8e) (w 0x132c26983c903d6 0x203401841eb8626 0x7ac189800d0b0e 0x150c045870d0cee))) (q (q (w 0xc63718a4b0b0e 0x19b440d84c70535 0x396c36482ff0117 0x1cbc0f283170cea) (w 0x22c17e41eb8b2a 0x79418b867505fe 0x1a7437f408b8b2a 0x12cc11f8eac8537)) (q (w 0x1bfc14d818f05be 0x3433a83ad099e 0x107c39781e5062e 0x206c33686651746) (w 0x7ac045826b1532 0x132c2ca803109a6 0x86c02689d4831f 0x794006818f1a86)))) (q (q (q (w 0x2a6440d866d194e 0x134c0f5808b04d6 0x329c08883170b2a 0x9ac54c881b0cda) (w 0x22c2ca831703d6 0x222c556418f89a6 0x133c37f808d10d6 0xac170815311ce)) (q (w 0x59c1148ac9005a 0x9c41d6811302de 0xdac39781e5001a 0x22c263811101fe) (w 0x19d42ca831709a6 0xac6a182fa8057 0x16540f28317001a 0x34e44b3839d00b2))) (q (q (w 0x134c045818f13b6 0xae2ca831703ca 0x10b2045ca3f0985 0x1d24088c8c7144a) (w 0x165434286ff055a 0x5be37287da82cf 0x28c2015c02b1495 0x270a0c7c28b105e)) (q (w 0x27641f941eb8686 0x1a3c28c895e8453 0xa6e1ad876c84d7 0x27dc4e381170859) (w 0x2b4a08bc2c1061a 0xe2c573885d0ae2 0xc344a486e519d6 0xd7407342fb8582))))) (q (q (q (q (w 0x1fb439d801f024a 0x14dc3f0895313b2 0xf2612e88ee875b 0x192a1fbc0d90859) (w 0x239c263c9850d3a 0x292c18683130632 0x1c4c4f9457189a6 0x185645389f28c1f)) (q (w 0x24222b8c4cb0ae1 0x35429046478062 0x55c4638087085a 0x1542290c18702ba) (w 0x257441c8b870fe6 0xfc29084f114a2 0x36c07280df14c6 0x252a290c7a70b7e))) (q (q (w 0x1e544b4884506f6 0x16fc34683430442 0x14841b0834f0a3e 0x147c3468343141a) (w 0x61c42186e5122e 0xd3c1b188551112 0x24542df883106c2 0x243447b8905006a)) (q (w 0x131c323819f11ce 0x2bfc525800d023a 0x88616684cb0ae2 0x28d2263c4d710d1) (w 0x88426345218712 0x8860158a5709a6 0x2c741b589ff1451 0x6a4216851f0d1a)))) (q (q (q (w 0x2f0c55082e101da 0x134c00d82c113ee 0x239c08b8b24898f 0x45e269801b098e) (w 0x3032263c1ed0a41 0x239a08bc985022e 0xb042698c0b1646 0x45c5eb8a4305f6)) (q (w 0xc42b88221130a 0x133c4088a4b0056 0x132c34e89148057 0x310418c858d098a) (w 0x29642698a4b0056 0x292c2628c410626 0x302a018c02b0b1a 0x96c28541178582))) (q (q (w 0xc437b89868443 0x1bac48a42fb8056 0xbea015c02b0062 0x45a018c02b06ae) (w 0xd744448a4b061a 0xc44c2802b05f6 0x163437a402b89a6 0xb141a040318cea)) (q (w 0x37ac6ef8e46822f 0x76e28c81da85f7 0x85218cc31d05cd 0x2a0a10ac1e1052a) (w 0xd062df87f112b6 0x261418cc0f90631 0x354c73482f08aa3 0x15c615b81090f12))))))))) (q (q (q (q (q (q (q (q (w 0xb3401a83571485 0x2bda323c989023a 0xdc40e84677836a 0x74664d89f30eda) (w 0x326c0218b3b0e41 0x1cec0948d73003e 0x1f844a987ed0f16 0x1a76084834b03a2)) (q (w 0x1a741b883271bbd 0x254c094801f1ae6 0x1fb43f0878b0e76 0x4241a58c9b03a2) (w 0x1a76269890c864f 0xac0fb835b064e 0xc8461f8aff0aca 0x261471d8a43130a))) (q (q (w 0x293c2ca89890c8e 0x2632193ca4f02de 0xd846cf464789ae 0x326c1b08af88d93) (w 0x13ac211812c8deb 0x1bbc64e808c825b 0xc7453a46f78cea 0xfb45ed470d8dde)) (q (w 0x1cbe1208c1e8e2b 0x187a3a4ccc91309 0xe7c0bb478d92d6 0x23ac59647bb813e) (w 0x3a607481370f76 0x1eee1a5835b03a1 0x20641ae81f90249 0x1e2c39d876112a6)))) (q (q (q (w 0x1eec3f687e10fce 0x7e60848c9b00d2 0x1cec1ad87ed03a1 0x7461a581f90252) (w 0x7d2007c00f085d 0x1d2c0ca41f586e6 0x29ac60c8888832b 0x239c4b78914885f)) (q (w 0x1ba600a86e88f77 0x1ba20fac10903e9 0x1fd432d46e98032 0x28140f745498a92) (w 0x79c21641ef8af6 0xc5470b80fb01da 0x1ffa10ac21515e2 0x8ac14a866d15da))) (q (q (w 0x271c18a8c85085a 0x5bc10a81b301f2 0x19d418e80310b2a 0xb0c6f481ee8063) (w 0xed4642823f0cda 0xac17486750632 0x21620b7c00d063a 0x1a1410641ef9586)) (q (w 0x261210ac9850892 0x54007422b81f2 0x146427a8c64801f 0xc660a48124862b) (w 0xc8433b457b8e62 0x241232dc595130a 0x134c265891512de 0x293c37186470056))))) (q (q (q (q (w 0x19d41908c3f0f5a 0xe6c00d4677930a 0xeb4353854a8737 0x3bb403181fb0fde) (w 0xdac28b87d91996 0x26845ef89090a7e 0x293c3ae8cf70bfe 0x4241cd87bb122a)) (q (w 0x134c26588bb120a 0x191c371802b1936 0x262457f86770b1a 0x74445d439b821e) (w 0x33ac2698989121a 0x424371839b130a 0x746527802b0c8e 0x2c8c0fc88ad0319))) (q (q (w 0x243408489850512 0xcd4142890e83f3 0x29ac48681091936 0x206439889550c32) (w 0xa1639d87ed0e6e 0x239c14286dd121d 0x1a0c34388bb03f2 0xe6c0e885930b0e)) (q (w 0x74601586470dc6 0x22ec4738a37121d 0x1b8c2c986830d0e 0x5ba0fcc6470736) (w 0x239c444817f01f2 0x1f845f584d3130a 0x2c241b581f90e96 0x1b8c0e8851f12de)))) (q (q (q (w 0x3e601586470212 0x10ba018c0311309 0x1a3437f803109a6 0xc9c32d86b90a3e) (w 0x19d407c859513c6 0x186429889850c8e 0x258c371839b0d4a 0x3e65dd85368063)) (q (w 0x1acc2be85011d5d 0x1a5c269801b05ee 0x258c3718327149e 0x290c52786d90c8e) (w 0x7e437b401b8062 0x147c0fa89890dda 0x258c0848a430036 0x1b8c323811d0056))) (q (q (w 0x3144386401b8062 0x261418e86ed0dde 0x26220b7c01b09e2 0x1f8430f41d19b0e) (w 0x7444c48a9117fa 0x5bc4b181090a3e 0xe6c37186470056 0x74670f8a4e82df)) (q (w 0x6c2788a4302de 0xd44b1401b8062 0x191c08e801b059a 0x5be3bc87be8063) (w 0x7e6280850d0dd1 0x5be072806702dd 0xa163ee84330c55 0xadc3c586f505e1)))))) (q (q (q (q (q (w 0xe6e08788e685ef 0x228a1d6c3630035 0x1f94733442f8be6 0x1daa286ccdb0867) (w 0xd3c311862b04a2 0x16fc3c3881906c2 0x5fc0b388548a7f 0xeb44448a5f0fb6)) (q (w 0x147c35c86190062 0x1d2c3f0896f11ce 0x16540158963064e 0x13c432384d3120e) (w 0x133c4838327032a 0x134c323802b0b2a 0x13dc534416792c6 0x1e243ee88a10e72))) (q (q (w 0xbdc17887f70f06 0x326c0b784d9038e 0x39ec0cf8109056e 0x59c45d8361069e) (w 0xac00d85bf121a 0x59e4b184d30c8e 0x2b0470b846b0259 0x120c11282cb0446)) (q (w 0x6c16680310012 0x134c2c38cef0022 0x19d42a189630972 0x2d6a096c02b05d2) (w 0x1ce45368855030e 0x71402982f10f12 0x1cbc1ab88e7025a 0x33bc0048aed0906)))) (q (q (q (w 0x241c1d68c4f1112 0xba433a81f7099e 0xc400d82b7059a 0x191c4b181090972) (w 0x161c2a186190056 0x4b60b384d31212 0x34ac29d83611b41 0x2c241bc83770fc2)) (q (w 0x31a4193874b0a3e 0x4b445d84cf120e 0x326c48689090b0e 0x258c08484d30036) (w 0x24540b3802b0c8e 0x2452096c4d30062 0x43a018c4d30062 0x25bc26988e7025a))) (q (q (w 0xac323803112c6 0xc652784d31cf6 0x30fc19483271cf5 0xc435c810f1222) (w 0xb342698963025a 0xba4323811d0036 0xc844c2401b8056 0x18ac21a8d828057)) (q (w 0x3b4c64b40318c4a 0x68c568412d86e6 0x2ada0b3c2830b86 0xdb4429416f839a) (w 0x68e18e8984832b 0x188c31585f1051d 0x8960dc82de838f 0xa0e161838315c9))))) (q (q (q (q (w 0x1dea147ce270189 0x140435d41a5834a 0x147c08487ce8597 0xc76443898485ef) (w 0x136a190c52d1ba9 0x14b446943278a0e 0x252c45186c08653 0x10a40f68e6e8707)) (q (w 0x152a0f6c67f07e2 0x29c21d6c5c31c72 0x13cc53944838bd6 0x141e36a898489b3) (w 0x15f60bd814f02f1 0x31f2162c2c51309 0xe7436845878dc2 0x6b60d689848b1b))) (q (q (w 0x261216fc2df1309 0xb844c242e385c6 0xc36186898485c3 0x2612172c2e51309) (w 0xb3407e42e785ce 0x3d607a898481fb 0x2612076c0ed1309 0x3ec4c240f181e2)) (q (w 0xb7616e898481f7 0x261218dc31b1309 0x83c4c241b38366 0xc2e1858984841f) (w 0x2612160c2c11309 0xb6c4c242d985b2 0xb0e161898485b7 0x26120dac1b51309)))) (q (q (q (w 0x6f44c241b98372 0xcc61668330837b 0xcaa196c2cd0659 0xb340df432b859a) (w 0x70e16681c2837f 0x26122c9ca771309 0x28ac4c24595952a 0x131626289848c3f)) (q (w 0x2612311c9491309 0x2bcc4c2465b9622 0x19de49089848ceb 0x2612341cb5d1309) (w 0x2df44c246818d02 0x1a1e5da89848d0b 0x261235dcb711309 0x2c744c246d59816))) (q (q (w 0x1bd664189848ddb 0x261237bc2cd193d 0x34544c246ff995e 0x83610689848e1b) (w 0x2612397c9cb1309 0x357c4c2475d99d6 0x1dee6a789848ef3 0x26122acc5591309)) (q (w 0x2cb44c247ad99da 0x1f3e6a489848f77 0x26123ecc9b31309 0x11244c247db98e6) (w 0x1f961668dd68893 0x26123facdef1309 0xb3401a43dd87ba 0xf3e16683ce806b))))))) (q (q (q (q (q (q (w 0x261212fc25f1309 0x226c4c247ff917a 0x1f363e689849017 0x2321cbc3971309) (w 0xb343e2408d859a 0x203616689e08f8b 0x261240dc9831309 0x27744c240f381e6)) (q (w 0x20be4658984903b 0x11a429c9c91309 0x27e44c24047859a 0x217645c898490b3) (w 0x2612069c0d31309 0xf44c244af895e 0xcfe19f8984807b 0x286a435cc3b1309))) (q (q (w 0xa7c4c242cd859a 0x114e2298984853f 0x2612443caf71309 0x21cc4c24117822e) (w 0x8be117898490e7 0x2612154c2a91309 0x18d44c240e981d2 0x89611289848c6b)) (q (w 0x4f2141c2831309 0x143c374413d801a 0x34a42b0488b8a06 0x22960728ac69137) (w 0x19ec36b83fd0da5 0x22b60e688e287fb 0x108245bce150c59 0x5d43ef809b026e)))) (q (q (q (w 0x385446f832902f2 0x26e006867d073a 0x157a210c2c305c9 0x1204718455f8cea) (w 0x1a45fa467588ee 0x14118885b1d76 0x230c296844f0272 0x7a40f1817902e6)) (q (w 0x250448988e3167a 0x7144598ea71ad2 0x5ce0bf805700a6 0x120433a8bbd10b5) (w 0x250245cc17f1166 0x147c4e948bb8722 0x5fc45c81730a2e 0x14e027805700a6))) (q (q (w 0x19c42de84ad0d69 0x151c2a08545102e 0x40c38287470356 0x65c17280db024a) (w 0x1cec480892f03fe 0xa241ae893f0ec2 0xb9407d890280af 0x7fc0cb8173822e)) (q (w 0x9b445480570852 0xb0434b825b04a6 0xd241aa893f06fe 0xa241ac835d074a) (w 0xe7435c89371276 0x1e9447888e30cfa 0xa6a02bc7610e76 0x110c3ef429b8696))))) (q (q (q (q (w 0x20b476844ad89d2 0xd640a48cdb1556 0x8a2338c4f909ea 0x1e6c3cf89530e6a) (w 0x146c6958b8e8453 0x1cec41689750fda 0x22f63fc83590e62 0x24ea465c0dd0b61)) (q (w 0xbd43b648d39752 0x22fc1d283490d6a 0x14dc27888d30512 0x2fac49f869706b2) (w 0x22f440c87ed1282 0x8a41f987370e76 0x8a64658901126e 0x14ec69584f51351))) (q (q (w 0xdc402b87ed0a6e 0xa241d28349141a 0xe8448089370c32 0x13c4469405786b2) (w 0x15c5f58537127e 0x1dfc35640578452 0x24fc36d8ba91762 0x130a17ac8b306ba)) (q (w 0x25d44a98ac5153a 0x8d611c82349167 0x8e636683af0dad 0x3945318d2b0f79) (w 0x174c2cd855a875f 0x6d42b143d787ae 0x9dc70345d38b46 0x118627a8460917b)))) (q (q (q (w 0x381438f87c50aed 0x166c26a800d061e 0x15de15783d90b3a 0x1bdc1e6848716fd) (w 0xf6400684a5001e 0x2a5c66d43cd8b36 0x247c42d88c310ee 0x1294251800e91a7)) (q (w 0x109c0398e2a91bf 0x23ae1d882fe884f 0x2a92477c5171641 0xc1a317c6d10c5e) (w 0x1b46208804f009a 0x158a331c0590cc5 0x20a47dc5d50372 0x4246b48d6b0faa))) (q (q (w 0x20e4ba89530a3e 0x14b43eac65f1771 0xf3625183cc9243 0x1a344cc848312bd) (w 0x1bf470288ea8907 0x191432f866d18c2 0x3bd2322c55b0c92 0x1eec28785031c92)) (q (w 0x4fc28a48eb8cca 0x8c43dd83d7068a 0x156463a865d0cbe 0x23ec266800d1642) (w 0x4fe37383d90b36 0xd1616e8633076d 0x156660e86050fa9 0xfe2302c6630da1)))))) (q (q (q (q (q (w 0x37f430245598ab2 0x396447d800d0cc7 0x166c505866d07b2 0x25bc6f389408da3) (w 0x25244bf88f09293 0x133448f800d1293 0x238c1ec859b11f6 0x264426484d31232)) (q (w 0x260e03987ac92cf 0x1cc44a088ef1ad1 0x91a1d3c6dd074e 0x15406080c5030e) (w 0x216c159806f0822 0x260c46181cd074e 0x133448f8991001a 0x396447d84c91232))) (q (q (w 0x24bc2cd83d90ac6 0x134c471800911b6 0x109c317801480ab 0x25bc4a08887065e) (w 0x238c4b380551312 0x3400880090da2 0x133448f899109aa 0x396426484d31232)) (q (w 0x19941ec85631c9a 0x240a02ac59b1416 0x19b40b943a7822e 0x166c50584d300aa) (w 0x21cc571809280ab 0x1cec36e88c28127 0x14ec47887ed1306 0x1b3c4a0851f12de)))) (q (q (q (w 0x3447183a712ce 0x199426489191cb2 0x158c31f863108ee 0x134c48f899110b6) (w 0x121c2068093099a 0x282c33580550926 0x5ce1ec859b11f6 0x336c11880db0841)) (q (w 0x4a407f830703d2 0x1cec4ba894b06d6 0x147c29d87ed0fc2 0x1b3a317c99100d2) (w 0x18bc46146d1872a 0x1b444a083a7103a 0x18fc42d809302e6 0x121c20686430c62))) (q (q (w 0x19ac02a84770926 0x282c2b186650cda 0x133448f800d1cb2 0x23ec26484d31232) (w 0x23c202ac3d90b36 0x13ec46940938d0a 0x247c06d822b112e 0x225c1ae809282e7)) (q (w 0x5cc67980938a06 0x12342438bd111be 0x133426a84770926 0x5ce02a81b509a6) (w 0xe9e346851f12bd 0xe9c4a08a111035 0x18be48c87e312b6 0x3643dd827f1b99))))) (q (q (q (q (w 0x147c4a08dfd1c2a 0x24c28a862f0a6e 0x247c27884a70966 0x13242698919099a) (w 0x240a049c2c10d4a 0x196c30282dd0a6a 0x25046fe8e150cfa 0x246400685370a3e)) (q (w 0xf642cd88fb0992 0x134c48f82c1037a 0x1294317427f899a 0x37f433e86051206) (w 0xb0413f83a71282 0xf5c2ad85bd0126 0x6f4264891902e6 0xf642cd88fb00aa))) (q (q (w 0x1334269891f001a 0x1294331890284ff 0x225c1158cf30cc2 0x133448f827f09f6) (w 0x156c2de80930582 0x6f4269817307ae 0xf642cd88fb00aa 0xa743244093801a)) (q (w 0x12bc18487791362 0x54a13fc2c101a6 0x2ec06a88970172 0x10440a082f500fe) (w 0x1914324855918c2 0x166c26a83d9001a 0x262432f84c9099a 0x354205cc4d31206)))) (q (q (q (w 0x8c405dc14101aa 0x35632f826318c2 0x181c4e281f10175 0x35432686fd0d8e) (w 0x181448180ed0172 0x23ec26684d309aa 0x34c0de86a507b2 0x155413f86650582)) (q (w 0x6d40b980930cbe 0x37f4006859b00aa 0xf642cd88fb001a 0x2e64a489908127) (w 0x9bc23a83ef03e5 0x1fd463c80a90c82 0x156c1eb844f0fbe 0x1eec303870b0172))) (q (q (w 0x23ec02a81b5001a 0x25bc4a083d90b36 0x132448c809311c6 0x134c266891f1322) (w 0x197c4758d288177 0x23ec006822b0176 0x25bc4a083d90b36 0x132448c809311c6)) (q (w 0x134c4c884cd123e 0x3561ae88968177 0x33ca05dc4d30176 0x1984369855b068a) (w 0x4fc59086e70cbe 0x1a9428b851f1282 0x24c47180550172 0x24641ec859b11f6)))))))) (q (q (q (q (q (q (w 0x134c266891f0992 0x1cec77340b9801a 0x22c3f683e5027f 0x166c27d81538a6e) (w 0x4fa0b9c9190212 0x240c00787d307de 0x126c25283d7097e 0x13c46798d291872)) (q (w 0x225c115810902a6 0x23c405c81bd02e6 0x238c1ec859b0176 0x132448c80550126) (w 0x134c4c884cd123e 0x1cec3f68a608173 0x2e4249885b14da 0x42402a81b51186))) (q (q (w 0x132448c809311c6 0x264426684d3123e 0x33cc115889680ab 0x237c02a84f109f6) (w 0x247c05c848d090e 0x283202ac4cd09a6 0xd6411487f91b92 0x1e944ba8aeb147a)) (q (w 0x147c29b87ed0fc2 0x144444b8dd31282 0x199446186b509e2 0x24fc2e8855b0ba6) (w 0x26442cd83d900aa 0x2464266891f126e 0x28f202ac4c909a6 0x225c3328aeb06aa)))) (q (q (q (w 0xf642e885110ab6 0x24e02a84d30b36 0x2c8436784e91c89 0x250205cc3850dce) (w 0xd5c47880b9074e 0x158c33285bd0baa 0x3472c8e4d1416 0x133448f859b07b2)) (q (w 0x24fc27884c91232 0x2e602a84d30126 0x254c4e786bd1c45 0x96c285876b037e) (w 0xd3c1b082af0fc2 0x120c29b8a291332 0x65c49b89010c32 0x11545e8851f0d1a))) (q (q (w 0x8fc24140bb8fbe 0x140c2878bd10176 0x250428f8363112e 0xd8c44b413f89e2) (w 0x5ce49f850302a7 0x1f7a0f8c153127d 0x5cc0f8850f0ade 0x247c4c8859b027e)) (q (w 0x1542648919099a 0x2e42698093127e 0x4fe1ab89888173 0x134c049893f0172) (w 0xf5c46f409380aa 0x24c1ec8cf31a52 0x26241ab80548173 0x1744782855a82e7))))) (q (q (q (q (w 0x166c1ec8173127e 0xeda0b9c09309a6 0x3af20f8ce05061e 0x7c44718109056e) (w 0x16141e68cf301b6 0x132448c8991001a 0x1542698093032e 0xabc0db83d90b3a)) (q (w 0x2d2c65e41f182e6 0x7ce18781f71206 0x242131c2af0769 0x4e40ac8d5107ae) (w 0x18dc43084108123 0x24411880a504de 0x5fc2c58263040e 0x7cc4718b0906d6))) (q (q (w 0x225c5cb89031696 0x7c4373894106c6 0x7dc2ce81b7055e 0x133448f8991001a) (w 0x24fc02a84c91232 0x166c04981730d42 0x562048c4d307b2 0x18145e8817f0276)) (q (w 0xe2c1d582ec814b 0x3572052c32d014a 0xe2447182b71a0a 0x294474413b86d6) (w 0x8fc0238b971206 0x17542ad866d0cbe 0x6fc105892f0276 0x230c37b8cf301b6)))) (q (q (q (w 0x166c04984d50122 0x1540cb817307b2 0x1a8449f815309a6 0x134c02a809302e6) (w 0x1cec35e83ca814b 0x13cc27b87d30f7a 0x2c844a080bb143e 0x31dc20883e5183a)) (q (w 0x128c1eb8455090e 0x34a405c86610936 0xe40dd802f19e6 0x230c0528009003a) (w 0x5cc350893f0122 0x166c1ec800d032e 0x247c49b89011322 0x13242698919099a))) (q (q (w 0xeda01cc09300aa 0x18c43198605065a 0x2fca048c6e70d9e 0x181423b84931e1a) (w 0x54a052c29311c6 0xe1404840b981d6 0x2941498ea88123 0x240c04889410a3e)) (q (w 0x246405c815301ee 0x3446180db125e 0x1324266891f1322 0x374449f88db1cb2) (w 0x158c2ea866d0cca 0x166c01c8a0b1a52 0x15426a809307b2 0x24fc02a813f09a6)))))) (q (q (q (q (q (w 0xf6401c84d31ba2 0x1c7c5cb86c48123 0x3814187857705fe 0x396402a84d3001a) (w 0x24c5058d290cda 0xf6401c85630baa 0x29604882af0b36 0x85c09281c51dc9)) (q (w 0x225c5cb80f71696 0x238c08482b706c6 0x26440b982af014a 0x24fc264891900aa) (w 0x34a406d84d31ba2 0xf642cd80391416 0xe604881f70126 0x1564a989751359))) (q (q (w 0x29344688afb1281 0x36409b80a111c6 0x247c5078543125e 0x1444207840d1232) (w 0x1324284888b0a1e 0x10b40758b97027a 0x2b403b806f104a 0xe449d83d9001a)) (q (w 0x15f2048c4d510ee 0x29944a08391089e 0x133448c891f0902 0x240c053804d0992) (w 0x24ec06d80eb01ee 0x17c26a88770072 0x24e20f809110b6 0x12044a0851f1931)))) (q (q (q (w 0x247c2f5836b0722 0x24ec266847502f2 0x2b653e892e814b 0x1b74471838903da) (w 0x120429d87ed0e76 0x113c237891f1282 0xa2c05285170a4e 0x29c1f7804d1696)) (q (w 0x107c49d80110012 0x236c14580ac814b 0x120403d802f1186 0x238a056c0391276) (w 0x2b448180d9191a 0x120429d87ed0e76 0x113c48f8941015b 0xe449d85170a4e))) (q (q (w 0x216c02f84d510ee 0x2e62648919083e 0x24ec4a0851f0159 0x246442d805f0072) (w 0x2b626a88770992 0x5dc50784730fa9 0x240c03f81370b46 0x107c01c84d507b2)) (q (w 0x2cc04b8a788177 0x25e43b873b0e56 0x18ac27885bd1135 0x25c3f6881f1cce) (w 0x1ec01788c30516 0x2b41c88c4d0176 0x2e4266891f0902 0xe449d83d9014a))))) (q (q (q (q (w 0x216c02f84d510ee 0x24c26489190122 0x11440ae4093881a 0x34a420788df0ab6) (w 0x24c44583d919e6 0x28844068a0a812f 0x144207803907b2 0x2e5c07b890300e6)) (q (w 0x25c11580931116 0x103c3f28a0e80a3 0x1cc11583d900a2 0x2e5c04b80f71206) (w 0x14601c80931116 0x25041018ca31159 0x120439b8a650e0e 0x1334497891f19b6))) (q (q (w 0xa2c028866d0a86 0x240c5a5804d009e 0x246404b80db01ee 0x24c44584c9172e) (w 0xe449d809110b6 0x14602f84d510ee 0x238c08481cd17c9 0x2d2c58783310606)) (q (w 0x1bc0268073009e 0x21dc478805f0022 0x23c4288857e809b 0x3dc0268902809f) (w 0x24640278b971a52 0xe426a83d90992 0x150c497866d0cbe 0x143c2888a0e809b)))) (q (q (w 0x6fc0fb8b4b172e 0x282c2ad802f048a 0xe41ec804d081e 0x13e2aa86ba809b) (w 0x63407f81370e91 0xa240278563032e 0x1444507820f1186 0xf645cb82c50a1e)) (w 0x135443b80391276 0x13411588f100be 0x91881e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15717659148632993046855689),(2,7564070381717485133959),(3,1805979735667294212),(6,163),(7,981900731069595794),(9,123615026459538941398024208),(10,119860593524871),(12,119860593524883),(13,2040039),(15,153933305790469),(18,10773132750418941878293),(21,136901614182452),(24,61146779985817524549330004855967055916),(25,990879889489084549),(26,9335092916379678318617),(27,1148555358832615535),(28,16175112393),(30,59243416400315122732539956),(32,103374078441400680801665031),(33,20771337609743961784390301034488209425),(35,92370050850869),(36,520008283728189314039484319294952101789772),(38,74961850330221856561373237),(39,5030624434503614394919702525804596),(40,74961850330222406518677641),(41,4605441480162244052341001209025724244504010777),(42,15237582622516214161430),(43,479170746917141249701928611658759242227737),(56,5172608729973948614067075218030724),(60,623994324093810188260768194756),(64,76171182117838041391014084),(65,1022576859423557065249462099972),(69,3579091739247999762454),(70,1139537709519003701),(71,72845898136035275568423069),(72,74961850330221856561455241),(76,1216014784571498502),(77,42374172997506639345862977524197367940),(85,4989982851225372839189438702731408),(97,7674638256168252833927),(101,10330518992783858008070),(102,126033542186047456325828627),(105,127008962437172),(106,136349911851073),(107,8523265057949247488166),(108,12282208403),(115,19949194611137382822494212),(116,631416521395998294261552521268),(118,10000425012),(120,84122639835188),(121,990907379897016372),(122,86321663090740),(124,4685968444013859799102),(125,10000310324),(126,5756068780064155664437),(128,76473708756679523212951744),(130,373829008393183239),(133,1720444882952609847),(134,3800421137435417001991),(135,16711688304),(136,990879889489010822),(138,118209782145156),(139,11007057972),(140,100615448477828),(150,2576145825245948874594892160344089),(154,155039394127890),(160,5030646706240392600735480630411414),(169,136349911851061),(175,614061784984505345747435421721),(177,1004423673719980172),(178,7674638251220450508936),(179,34156213151735781605679149),(183,89464680079549716725309476),(184,67405289009711401925705864),(193,140204713058461),(196,1843400),(197,16711975012),(198,1771072098453726347272),(199,34156139261143708042731537),(200,560806444472314431148010424366628035960861),(201,15975119085003753037832),(202,14352044306644888641580),(209,136902151184436),(210,30528992813381748808384517),(211,10773132750418941878276),(212,2080894),(213,10773348927599370608644),(214,95119098552372),(217,92919806599220),(218,125905424130100),(220,125905692565556),(222,125905155432500),(224,1026915284316102788),(225,1026915284114505781),(227,61150653938432733937399144193888419856),(232,139104932823166),(235,262460819745340580137078677510),(236,1468229558850871302),(237,1540284404982276118),(245,11602029745596728857628841806401344117648094756905),(247,8855337954478413062225),(250,38386973855493774786355225),(252,16980353230),(262,140754468184116),(263,801733652337729588),(264,900803498021822473),(266,139104932306996),(271,122113314269304002955452469),(272,33854018585804027585839148),(274,1031425481684394036),(275,77077913376038257987870882),(276,8052730660229118212312928069328921),(277,10537312308),(278,3579082725450198794288),(279,76473450290564718335901748),(280,102266259734690),(282,1603336999258169389),(284,77078245480485829779923105),(285,195719848542253),(286,2576135922632181341784726577864759),(289,626470506219255790949660500104),(291,130302598029444),(294,31133566345106709893292054),(298,1052357243690982082456530075695),(300,1711436585126035507),(302,16107708528),(303,76473007604735745788543028),(304,77380587498735597457260704),(306,144295842390971137499199812168315419279364),(307,38388006967749042118574128),(309,4612172460519632625751),(310,1261055727171215367),(321,1126006022265348148),(322,7464808181607925262507409217552425),(327,35561068079107432087209217391078809742),(333,1842040974185340974),(335,1031425481684066356),(339,549703714644382321117173522574),(340,631425893449098647704700092468),(341,1085469776657268881),(352,12282388532),(353,12550823988),(354,12013690932),(357,17181941979),(358,702645114753835061),(364,101716839407668),(365,98417364869172),(366,101715899752500),(367,101167016476724),(368,101167016345652),(369,828760198978109492),(370,97867541938228),(371,101166076821556),(373,932349587209011350),(375,15237402456538739040278),(379,38387453493360439627014169),(380,115465624213973144219402310),(381,1000352269977598010409148129324),(382,855785096552431766),(386,2892073),(388,106115288719412),(389,101717107875892),(390,136901614297140),(392,1144037465621446861),(394,436899197472710678),(396,1261059024900792342),(397,106115288604724),(398,101167016222772),(399,101715093651496),(400,77078245480468785201938582),(401,141295700901952),(403,614085967448978313798688637076),(404,9408771827179080302737),(405,9150449853405433364533),(406,9150418326557834805301),(408,9150449853404493840437),(410,170428262178838),(413,7748667836847487804650263450927150),(414,631405037375556232685008658455),(415,70126147164336837134172212),(416,15385147569556373078084),(417,38387896287284599256899625),(435,633901772789642017668414570641),(436,37480611379034499618013212),(447,38085074311363111413989420),(448,1126006022265561242),(449,63473212974266446517258737537123893292),(450,1148524020670759074),(454,15385134050510213914643),(455,63477573991950504935607605853692813374),(458,1148522920622260386),(459,9408979025199075967028),(461,136902620348480),(467,4686036004055785635927),(470,111234309995293603084910637),(471,3925075450783760369066426662858031348259635206),(478,855785096552194183),(479,77077913330981370321977396),(482,628946386297930151885490462885),(483,1878056574447427625),(484,16107044928),(487,5132036482521614609736888149540917),(488,1540300897656692758),(489,178125984538628),(494,8560320698774203703348),(495,125908712800453),(496,8560320695473521459333),(497,1026932878649892996),(501,767560909431251635498962485270),(505,983009019209995691254937231378),(506,1720444885033271343),(507,100615851131012),(508,1035945575865442438),(510,5172628539734992374234409397125310),(513,76473745681695617339662520),(514,1540282755446136851),(522,77380587539282838315892845),(523,139103120875677),(524,168797668150216573936684183442075429158916),(525,3800452665380647936007),(526,15053020595190753755202),(528,102815344263220),(530,77077913371520365246292130),(531,4706034073672857895523257934823556),(532,1040435979809603719),(533,109961632784437),(534,9798992004),(535,21103786620225480697436294949592555564),(537,1265573624208392209),(539,114860939934234693262360653),(541,106115154288692),(547,8117351107838344331409),(548,139100570230836),(549,32038895686787773938122796),(551,140204377366732),(553,609124836751513567388557918260),(559,13209454080476299665487),(560,2150175606465101724096830399414301),(561,38387896273771052065546287),(563,62569032400989367489888392),(578,76473450466214450725929105),(584,72845344589573134576918664),(586,33249260523574189116170278),(587,62870636581019528467644549),(588,1071984270166769830),(592,11363649242107861958661),(598,1117015317967151310),(599,8449478085502699847732),(600,135802438246557),(610,1153058409375260724),(611,1040437629144195207),(616,4462645154196358473610754666889352),(620,563003285842878534),(626,1878030185027371028),(627,126035128804232467466305562),(629,631423777792034362898391646343),(630,72845898068465885713244308),(631,945889557857517472536567668761),(642,139104060399773),(643,1121500773102043188),(646,34155733486817281222803473),(649,9335083938325132976273),(653,1585336894333083677),(656,869295895434543239),(661,58488547095799759462933123253595029532),(663,1148557007093506231),(666,1031445274436993171),(668,1661881595122647120),(671,1000349550337257283003001471029),(674,15436906723),(676,36876222449883555029352498),(680,1121502421094473780),(687,70126147029240944149037108),(692,7261734054629727131314445433454662),(693,13208377720165357707305),(694,463918594066161671),(696,8681183309035657821827841908973593),(697,1661854653530554376),(698,1855551772463710237),(701,1855534175713697814),(702,8191210138977971642510),(703,138555108630581),(704,3468379729264097042452),(705,8377207150223629689048501349703702),(707,1148554810352066750),(709,8892235973166716035207),(710,1153061708849963191),(713,101167352021044),(714,136901479923764),(726,2576175538225075449395465035399212),(727,626473528865958842727098843298),(728,423386195406520339),(729,210015244607582),(730,623994324093810174514053849224),(731,1139543209829220509),(732,9445755388970327679133),(733,13023761630398553096200),(739,309519165997544756919495245870),(742,15053101672080754704428),(743,13429788191944442740780),(745,8707894637619649519668),(749,14020097521898996146268),(752,37480722248663321169739820),(754,1080994217999302828),(755,1135039063399170220),(756,138554371768461),(763,4685936913318104653886),(765,71115989949248703876587916558055432221),(766,106115154387079),(770,4990047229548098434626918186107015),(772,10920936384940078211079),(775,58488567395543243858346433611403673604),(777,131957436235919),(778,479164098140114835557433659434000065962004),(779,76171440408285519812329668),(781,38387195238940657437827097),(782,2292174757820739162940198124306436),(783,101167351889972),(784,1835104),(785,1148524020133707828),(790,67102135271651103778979985),(794,9335174032859749425204),(798,122113314269300151913193513),(803,2039832),(805,138551887405109),(809,1376296),(817,40878466904458022376432185834015572103),(824,172881056634404904272801227465333502320657),(826,614071458125209349542170599505),(827,77380587620358628872486964),(832,7932969250889076490292),(833,9076667383459068690484),(834,106115154214964),(835,1153027619761291316),(842,32039854985043497856811012),(846,2039915),(849,2398261396959851085841),(853,51510140682738183651647873692257722390),(854,139104865722574),(855,58488323989294119294436829104760209412),(861,74960485122526220853084212),(862,391842307055493139),(863,225),(864,7748194943147316844747545991725110),(865,950363987329343654),(868,309517049676330112222436433966),(869,307041169708493862060008423452),(873,1153061708313116862),(874,101167016419380),(878,10330568524684251570193),(881,2039904),(884,14631420108),(886,1121500773101920308),(888,5172640921854877449831331848855574),(890,1121502422033801268),(892,633899656173319997991035486383),(895,77077913128302342915104820),(898,1751936540138848260),(899,3481897),(900,1769950938648330244),(901,17114554525),(902,66498668616648500001685556),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,1148544912465666193),(907,15385147574504980783196),(908,226505905651804),(909,3449175),(910,3547445),(912,19948751844240868136501252),(913,107604728577300715888910341),(914,3252489),(915,3318031),(916,3481873),(918,1769972931565568044),(919,896305396288897076),(922,3449113),(924,3514649),(925,3547417),(926,3219739),(927,1274554979637575684),(929,3318043),(930,3547421),(933,1022608598670229528097451335705),(935,3350821),(936,1819512527936405533),(937,1445703312832929799),(938,9335174030110970650808),(941,6863013048720970498183),(942,1148554809747972148),(944,3547433),(945,14352044320389790793794),(946,14794766178158820032578),(947,15385071001762416197637),(948,14942340130748496445506),(949,1819512527466643500),(950,1842030525603495980),(951,124826092304153396034289690),(952,1010196854899879905402200621122),(954,224305472905220),(957,990907379896852532),(959,9445881516149313994914),(960,1860016886029533206),(962,3137847),(965,3547447),(966,2576145827663911225812140891185174),(967,37480611406059395917119516),(972,1771072099553237975057),(978,3547457),(979,3252549),(981,3252551),(982,69218419633342799179481140),(984,1400689311288639550),(985,3318087),(986,3318109),(987,8781650092566125265071),(988,1878068121400131634),(989,9408623198495906701364),(990,14610298737421724516418),(991,11363649242107862130708),(992,1544801748974714930),(993,3800421130838347161625),(994,5756068781163868618805),(995,1135030266232430748),(996,13577312605488041173069),(998,6789203543979815608372),(999,125906363686964),(1000,3514711),(1002,1148548762098712766),(1003,107605761626495690282967060),(1004,135802035273780),(1005,9335174025162362724404),(1006,13134568224770857803817),(1007,136354073264332),(1010,626467786025566774629265080373),(1012,3514721),(1013,7637857366808617689224),(1016,3416421),(1017,3449189),(1020,1441221704109383721),(1022,3449191),(1023,5071211536631588105248280392540212),(1027,307042076661112988414421516332),(1029,9408979013652660330548),(1031,8377244302933689243461209767206937),(1032,16711942240),(1035,34156213174254881468710950),(1036,3481969),(1037,9408965501757622247476),(1040,15237452008780970213426),(1041,38388006882169101574660118),(1042,1117003217700716560),(1043,138001058529332),(1044,77075810226508334890238102),(1045,8276163990502839726534314276036674),(1046,1265581320789745743),(1047,1121502422369468468),(1048,34156139337704901708029969),(1050,1148555359906676919),(1051,140754468831389),(1056,38388006967750141026107440),(1057,77378373727311666691178641),(1063,88514981232656),(1064,13209454080476500992079),(1065,12349235252),(1068,1148524020133584948),(1070,9408979012556504358964),(1071,4169459609949992255536),(1073,1445725305884565583),(1074,1540300898059345987),(1075,1819512527131099165),(1077,8892375604550803234868),(1078,2031841),(1079,2031712),(1081,990907380232396852),(1082,2251609936497299083896645445173292),(1084,616566985904869154411413684248),(1085,1040442027123286151),(1086,13023910245339240800273),(1087,168797668150216573936684183444274720972806),(1088,3456759802611396243640586916833859183545827332),(1089,900819986870902807),(1090,1148557009174118593),(1091,1044961019980709940),(1093,14832746653),(1094,93095737710014636380037156),(1095,1022594089789506730268404990039),(1098,12349366324),(1100,1585329197751574557),(1102,307041169708493860410606764060),(1103,76473782543651415709163668),(1104,15385147566807594008612),(1105,2576128490155799620174094440783916),(1106,28317776302989068642130713966038496449290116964370),(1107,123622995624126564679229460),(1108,1261030437598470149),(1109,1261037035473543173),(1111,13208377720165559361615),(1112,1012738318503066872746860396548),(1113,1022608598670229526448183894038),(1114,10920688686960707051525),(1115,614085361620820267453744554116),(1116,5030515474016651504607258814980177),(1117,136352395419774),(1118,13577312601638340780073),(1119,1010265461698437987236542169117),(1120,14093884491596093415511),(1122,34154552665510234036535304),(1123,990879889489010821),(1124,1261037034399662085),(1125,423386195674996755),(1126,178125984538633),(1127,32644797613767974040444964),(1128,314470925933356879279032705049),(1130,122113314206249757130022941),(1132,53171412006152339592386521244270780445),(1133,127008962584740),(1135,14161658060),(1138,262470492037476332793661661230),(1140,869299194036617373),(1145,1157562001888608320),(1146,1031448572972048548),(1148,479170744036687511012086748975743252226077),(1151,122106193763037307189338165),(1153,136349240836228),(1159,1153031468723142672),(1166,10330568524685056909337),(1168,1148548762098589886),(1169,140754468946077),(1171,15089733919008555704326),(1173,9408979020803647176866),(1178,3468379737509561810964),(1180,9076870068535266394247),(1185,140754603188444),(1186,12618036870511105556559),(1187,9335178537559155810357),(1189,1720444885033271358),(1190,34156213174253781957345348),(1191,8449545644995675234440),(1192,3468379737509561810952),(1193,3383639),(1194,3383607),(1195,1139547610493157502),(1196,2287643992258225815572),(1197,3416445),(1198,37783433354953239219109968),(1199,4612235516962065334364),(1200,4612235513113774637133),(1201,2039894),(1202,136349911359541),(1204,15385071001762416369684),(1205,13023973324872827199510),(1206,12655038443398636167190),(1207,38388006895679900658098201),(1208,1396149973036736534),(1209,1153061709319864540),(1210,3383679),(1211,38388006967746293205270608),(1212,981885336094474395),(1213,1148557009912430812),(1214,13577312604388260651025),(1215,106115691282594),(1216,1612349146651205702),(1217,69218419633342799179472948),(1219,16711680064),(1220,1572928),(1221,153),(1222,16711352344),(1223,9445633791779986137104),(1224,24),(1225,140204712886465),(1226,1031448572636569773),(1227,3579091739247999860758),(1228,4686022494356415168604),(1229,38387896287281850679541840),(1230,32644797613767974040477737),(1231,1148519072331514006),(1233,1148519072331612310),(1234,8707894651363880632489),(1235,3579091739247999860806),(1237,4169401061503622692881),(1238,115465033918161135642271766),(1239,1724948480633724969),(1242,70126147164360480325681288),(1243,1540298698364862486),(1244,3579082725447514112020),(1245,572019282264440880),(1247,140754468831411),(1248,226505905651792),(1249,262470492037476332793191841836),(1254,1085487370991116421),(1255,12618036868861837647879),(1256,2150190453584585897409895756611588),(1259,3416373),(1260,1540282755445891091),(1263,120959433859220),(1266,14093884498193834295375),(1267,1441187619047596049),(1268,1032519373351505834276999733268),(1269,3383655),(1270,1720444883154198590),(1271,950360688727212182),(1272,13245334269153927553118),(1273,1010265462141191375150966825026),(1274,67798660490777699302040510613112242205),(1277,15237582613719651172374),(1278,72845197092194933510815880),(1280,4612235513113841639501),(1283,14499438108649850052614),(1284,3925084980185476490402000250748499459504652292),(1285,1044961022799585444),(1286,1783483730447679532),(1287,76171182117838041390874820),(1289,3449129),(1290,3023145),(1291,1661854653530554404),(1292,1062275868309898563590751469634),(1295,12618144956902162448454),(1296,9335097462319832735945),(1297,3813849425608848524208861547838532794844389398),(1298,120957017759891),(1299,13134545706772720951337),(1300,4686022487209388245054),(1302,3579091732646768853012),(1303,28412966863738020437475350),(1304,10920981420936351916049),(1305,10920927384338698674214),(1307,34155733495824480477560849),(1308,1950094376940412945),(1309,314470321470415540720478142508),(1310,141304224686144),(1312,120407261946004),(1313,16913473660),(1314,1148555905367113890),(1315,1153027619828400285),(1316,28412966809694825110355993),(1317,16711598134),(1319,17047691390),(1320,14020088513050473963612),(1321,3579091736498750930966),(1325,11437445226701668032534),(1326,13577366650332836921392),(1327,1585329197751713809),(1329,1787965337157812228),(1330,38386973832971925674164232),(1331,13209309965288424874031),(1333,1080989268317282413),(1334,1261030437330010129),(1335,7748194942241286616875219410231340),(1337,436899747497435206),(1341,6936898554770341732061924385153049),(1346,4169459615997507649616),(1347,4169450602750603296816),(1348,89464680070542517336350758),(1349,1337624621243465764),(1350,869296994543485073),(1351,1126035161940942995),(1352,15237582613718174720022),(1353,900799097895395409),(1359,2287643984011888607240),(1361,103371275027230123304206358),(1363,1261038134985170951),(1364,869299194036617361),(1366,2398355979149095649300),(1367,9445881522749135790263),(1368,1148557009375518882),(1369,1720444884026638387),(1370,9187564042126802657476),(1372,1612349146651058246),(1373,7674638264415596716168),(1374,14093884496544566927454),(1375,30527332525343722908581896),(1378,15237433991081509568534),(1379,3456759802610970293228846808983953707041439748),(1380,609126650177158998776142250116),(1381,123314603042287727034376258),(1382,940937797626638517488289628182),(1383,32039854985043497856811029),(1386,2029367048981818032136),(1388,9445881522749001294017),(1389,547227834528895546174341185669),(1390,9445602264932588716177),(1391,828762948495548566),(1393,121509860581509),(1394,1126004372998078621),(1395,9408708773487305965734),(1398,9076843046387410083975),(1399,32644723813277031559536645),(1402,77380661420849018577494191),(1406,10920981420936486133777),(1407,16712073328),(1408,10537312390),(1409,9445818439364708155549),(1410,4685968442362645954608),(1411,1612349146651205670),(1412,38388006895679900456771609),(1413,13577375657532561612848),(1414,9408965512751395758175),(1417,8117310574342186369157),(1418,1116971876787560489),(1419,8781650092015966797969),(1421,1080973871395774505),(1423,1720444885033402430),(1425,109961632784449),(1426,138551888150593),(1429,77380661402821424854696098),(1431,1031448572972048517),(1432,3023129),(1434,1117003218305556617),(1435,2555863418060591637314467015344172),(1436,210562987049052),(1438,106115690905654),(1440,1080994217999442092),(1441,1080994217999040589),(1443,9445872497402972569762),(1444,2031831),(1445,9150490364358582894632),(1446,1153061709319962830),(1447,2031702),(1448,14942159953224739758086),(1449,13208440776058035019846),(1450,62871559003799854209179781),(1451,9408979023552426025150),(1455,1585329197751697485),(1456,10330397380201561661460),(1457,13134644792563942072388),(1458,140204713058509),(1459,1153027619291398207),(1460,74961075566961964667256977),(1461,16644644950),(1462,1720444882952527919),(1463,140204713017537),(1465,1153061705292841117),(1466,1148550409084076192),(1467,37480832969660160073408558),(1468,1540278906014343187),(1469,342311506240749574),(1473,11252991316006586122306),(1474,140203907358865),(1475,178126320082948),(1476,1639378441399312433),(1477,1603340847884836932),(1480,9408924972110560370878),(1481,19949194611138482535448580),(1483,1031445274437066899),(1484,5172638446277990141194655717916862),(1485,10920927381589449711621),(1486,1265537886321950728),(1487,1771072098453726330888),(1488,14094897809208564785231),(1490,1720444884026376251),(1491,77078356160951919358443682),(1492,140204713058524),(1494,16644644960),(1496,140204713058477),(1497,1153027619828457648),(1499,16175145191),(1503,238045945315336),(1507,1153054008711561361),(1509,77078171576397250046582941),(1512,1117025213370474697),(1514,4686035998008270356542),(1522,1771072099553237975048),(1523,77078245480477032680317118),(1524,1585335794821341201),(1525,1585335794821480477),(1526,1085473625552068770),(1529,3579091732646768836616),(1531,49872359509706200636923921),(1533,609136625549358428175966994566),(1534,38386973832963681350451225),(1535,31132238211059700178690070),(1536,633902378359595187678180262094),(1537,1720444885033402462),(1538,8117490718327281189009),(1540,9445881521099734130863),(1542,86),(1545,11437445232199360462895),(1547,77077913394053208803508400),(1548,4612235516962065334301),(1549,1153060609002799277),(1550,1035950524204638342),(1555,1603411766250586180),(1557,13577312604388260847633),(1558,4169450602750603173905),(1559,14093884491596093440062),(1560,202866405638224),(1561,9408924951217289052320),(1562,4538335942979625869334),(1563,62870636653085369849487496),(1564,120960977502356),(1569,9445854497302611009720),(1574,140204712665245),(1577,14093884491595489370191),(1578,33249260510085932839911446),(1579,38387896287284599861264464),(1580,1153061705292906653),(1581,1148557009912316094),(1582,7121298998648018059409),(1583,1148555360644874433),(1585,1603340847884836900),(1587,436899747497435158),(1588,563003285842878486),(1589,12617964804669589348377),(1595,9076883578784056991945),(1596,9408884439714182586569),(1599,139105000063133),(1600,614084153469894516006146162833),(1603,1441187619047546897),(1604,14093884498192558989367),(1607,138554573168781),(1611,93696436884977388666396697),(1612,4685968444013859700798),(1613,67),(1617,1148518522240155798),(1618,9335174032860353724600),(1621,1148557008100139191),(1624,1144046262788145329),(1625,2150175607069896720337864199553028),(1626,8523251547150365376678),(1627,9408911461862038323398),(1628,269899643983874462136911577092),(1629,9408924972109151125670),(1634,4686036005155297280092),(1637,15237433991081979469849),(1643,107599010140683813456879657),(1645,1261030437329993745),(1647,1026932878649892999),(1648,9408961009155191931064),(1651,115457101809203891151839319),(1652,14093884498193632993367),(1657,1031445275041407124),(1658,1337599329254555670),(1660,1040432131183337622),(1662,131957302001805),(1664,138003474841748),(1670,1126004372998119581),(1671,193528073035870),(1675,1396163716931960851),(1681,1720444884026613847),(1683,2576128491667288936085707345477676),(1684,124809335308436),(1685,193520556818509),(1686,136905304703000),(1688,1010265461440143036158426333250),(1689,12876304794493026664514),(1691,262463237744553761983627837444),(1694,8892402627796626940069),(1695,14093884489946423287870),(1701,119687567288493311217205314),(1702,77078245444448234050519202),(1704,124807321968794),(1705,11437373172956055117849),(1709,32040297760945562395926534),(1713,235846922059796),(1716,15237433991081509568537),(1717,103367843486942513972305945),(1720,13577366650333441073200),(1726,1842030526073315374),(1727,119688342114800850189107244),(1728,402911936794586905668454704529741002719236),(1729,279808000370424893023302664236),(1731,38387453493357689371549721),(1734,12987079838376689066064),(1735,279807395833728110513388732462),(1736,11953832471272177737749),(1739,846844682422672907173628289049),(1741,15089828501747556081668),(1742,119988322751631005075972102),(1745,14093884498193834369118),(1747,14905541226988472623148),(1750,1612345298024652847),(1756,14462814842529937571886),(1757,115461750888668850079776862),(1759,17614360255194815450199064448174727207),(1761,115461676867485035196833886),(1762,1657386792527716423),(1764,210015244501051),(1767,14610330271413866733609),(1769,140204713058533),(1772,98530332310453589293457414),(1773,10920936388789107236900),(1774,13577312604387119996969),(1775,14905446628856175190060),(1779,140200551743650),(1781,1819512527936462894),(1782,1603338098971279396),(1785,1153061707239112815),(1787,1261021641035620359),(1790,105015642783906),(1794,869299743725289634),(1802,136351724003460),(1807,140204713124060),(1808,12655038453846748413990),(1814,1261055728110739476),(1817,9445872502353861918882),(1818,3023169),(1819,9408979025202901713068),(1823,31133418946813199999688726),(1824,4169428084752130891798),(1825,13208377720165357772847),(1828,1148555360443424943),(1829,1130507972356915350),(1833,5172633493308612027649046307143830),(1834,1062975419631083653),(1842,421971072473048146018337963683278921867286),(1843,1585329197751697425),(1844,38085775481295995492802599),(1846,262474421489161483201370275844),(1849,13577312605487772336145),(1850,1441214007528112145),(1853,16711745632),(1854,172881056005580874663032708443925809012742),(1855,38387453479834795660140561),(1856,1932095923027591238),(1859,77380587624830883626475607),(1860,4169459609949992132625),(1864,6088146206586530070661),(1865,1121524412534521910),(1866,9408979014204631015586),(1867,9445881522749001294014),(1871,1085494517682479270),(1875,15237582624166085640230),(1884,8892267488468502978696),(1885,74961518311336082767323284),(1887,626473226191728011716364353693),(1888,2150098842092411620113823582699524),(1889,7342227527531808079880),(1891,1585320401457242129),(1893,262463238002839705312464781316),(1894,15348082927576656674823),(1895,140202699489480),(1900,144296839149656700434263349706304727998468),(1903,418872699906048006),(1904,38387564236863727164506116),(1913,1022421581367271574),(1918,15034032224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240c084866311c5 0x65c0dc802f031a 0x230c02782890ac6 0x283c30b866d041e) (w 0xf64006850f0a22 0x135443b80391276 0x132448c88f100be 0x1034207804d0456)) (q (w 0x57c5a5404f8122 0xf7403781970b7a 0x34a419f8a0b0ab6 0x103c48f8091009e) (w 0x24ec1ec800d099a 0x13411584d510ee 0x5fc028404d8072 0x22ec0ba404d809a))) (q (q (w 0x219a027c5170a3e 0x6745cf805184ee 0x11e427a87130ed2 0x2fcc29b88bf139e) (w 0x7dc03f8181009e 0x1cc44a989371202 0x24bc39d87ed1132 0x4ac1b1893f006a)) (q (w 0x13e43b80e300be 0x221474a861302f5 0x297c53285171282 0x34402788250902) (w 0xb3407e87c50192 0x1cec3f6800d005a 0x4ac1b1893f006a 0x13444b80e300be)))) (q (q (q (w 0x135443b80391276 0x10b42788534805b 0x2094039807b1cce 0x13e01c893b0ca6) (w 0x147c4a08e9516ad 0x1f9429b865f0a2e 0x1294679840f09e2 0x7dc1ec800d0016)) (q (w 0x201c315400b809e 0x297c14584f50a3a 0x216a03fc4811cce 0xd7c005807f166a) (w 0x24042a3802d009e 0x1fb444c87371032 0x4ac1b1893f0e76 0x13444b80e300be))) (q (q (w 0x135443b80391276 0xb61aa88f08017 0x2e02688970016 0x1ec0da81171695) (w 0x51c733404f9186 0x16ec733407f816a 0x2462408149028a 0x1cdc0a587290169)) (q (w 0x1204048812b0a1a 0x226450440918512 0x3843af81070fd2 0x65c4628205031a) (w 0x21dc49b8901022e 0x24e06488f10512 0x216c03b806f1206 0x17c478804f0122))))) (q (q (q (q (w 0x135443b804d112e 0x13e00580391276 0x65c47181050081 0x13c00581170d0a) (w 0x1cdc383873112a6 0x10626a887704da 0x216c240828b00fd 0x1ca4020842d00ee)) (q (w 0x282401f826d0e6e 0x17c49b89011132 0x36c00580391276 0x13444b80e101ba) (w 0x2502020c4d510ee 0x1a14471407f99ce 0x1fb439d81290212 0x21dc02f80db0082))) (q (q (w 0x106027800b09aa 0x93c15e82810ed9 0x2a7c1788be5083a 0x24608481cd1c82) (w 0x19ec576840117f5 0x150c2c4874b1282 0x42418a8091125e 0x7dc49b890111c6)) (q (w 0x1fb444c873112aa 0x17c020812b0e76 0x13444b84d510ee 0x240a020c0391276) (w 0xc2414f83bd10a6 0x3402084af0582 0x157a020c04f0016 0x6d418d890301da)))) (q (q (q (w 0x194c2d1898300f6 0x34005804f0082 0x482005cb6b07b2 0x10608481cd173a) (w 0x136257830905f9 0x1a02005c00b1759 0x22a4357404f822a 0x232c39887e1139e)) (q (w 0x240428f888f1c42 0x7144a08bad126e 0x225c461804d1052 0x34c112892f0876) (w 0xb0414f804f1232 0x21dc00587ad095e 0x3401c893b09aa 0x136160829f1c2a))) (q (q (w 0x2264027c0dd1411 0x1cc43f08e2d1152 0xa0403380408123 0x1e5c396870916a2) (w 0xaf46d6837d0f22 0xbcc1788d170cae 0x734048895513d6 0x25e724888a8083)) (q (w 0x19b433787bb0ffe 0x1f6417081b90cd2 0x102052c22b05ce 0x202020c56d11a2) (w 0x20649785430b12 0x2b64c98c790d59 0x250444b874b0121 0x26d450780ad0892)))))) (q (q (q (q (q (w 0x214c481803f07e2 0xf642a1858907ba 0x238c49b88771202 0x1eb446184d5009a) (w 0xe449d800b001a 0x23440528940815b 0x1eb446180ad125e 0x134471800b001a)) (q (w 0xe449d84d510ee 0x2940208896814b 0x24ec08480ad125e 0x24dc43b89010072) (w 0x135402688e30742 0x2c00687ad1186 0xb82026cbad16d6 0x23e2052c66f0956))) (q (q (w 0x1464056c7a30fda 0x24d444b87390e76 0x33cc06d822b024a 0x24040848e41014a) (w 0x23c401c893b126e 0x247c2648919009a 0x2ce26a8877099a 0x225c05ac35d127d)) (q (w 0x33cc380822b0d66 0x2b244f7865d0cfa 0x24bc05988e30582 0x2402c83f100b6) (w 0x23c401c800d0022 0x1661f284cd009a 0x34a425283ff067d 0x3402c872f0e1a)))) (q (q (q (w 0x40405a405987b2 0x24202dc8f10aae 0xad408481cd0f02 0x16c2c982df11c6) (w 0x24ec48f89371202 0x24644c89f480b7 0x168c497805b1185 0x246402680390b12)) (q (w 0x135443b84cd0992 0x240c01f822b112e 0xf643bd8cf301da 0x7fc1a48ed880b7) (w 0x1cec3b08359024a 0x23143158067103e 0x221c08081970b7a 0x2404144835d127e))) (q (q (w 0x36c478893b126e 0x16d2059c22b112e 0xf642e9825f088a 0x13ac65b40b98072) (w 0x238c5fe89410cf6 0x236c06989b505b6 0xa24059892f0a86 0x104423b80b91186)) (q (w 0x33cc076890300b6 0x24ec1ec80a50ef6 0x2c26a88770072 0x133448f804d11e2) (w 0x16602c84c91232 0x65c15a8cf502dd 0x4240e682e705c2 0x156c0fc807880b7))))) (q (q (q (q (w 0x25042a1858918f2 0x238c02d8bfd125e 0xa2402c83d90c3e 0xe449d804d11e2) (w 0x135443b84cd123e 0x1365b580590966 0x174c12f844d0b69 0x16402688c30b46)) (q (w 0x136005803907b2 0x19b402cc4b305c9 0x216a02dc1b511ea 0x104423b8489031e) (w 0xc24471407987de 0x1a439d80930dba 0x122429e885b0fda 0x230c278804d08ee))) (q (q (w 0x247c26a887700b6 0x29601c893b099a 0x2a1c03180670c39 0x30418482710126) (w 0x20c43e1885b11c6 0xfb42368a73125e 0x324052841107ca 0x225c1238079067e)) (q (w 0x132435685111232 0x6f40dc85550bce 0xf640068059032e 0x21dc48080391276) (w 0x134005893709aa 0x230c266891f09e2 0x16622685bd00b6 0x18e33682d91415)))) (q (q (q (w 0x238c1848d4d0e01 0xf94234846b0f86 0x14f443e885a80f3 0x1e420884770912) (w 0x247c27886ad0d62 0x184c05e40939276 0xe141d983b10dae 0x1fa052c6fb0e06)) (q (w 0x12b404a80a51802 0x28c442d84891116 0x1fb43f0876112ea 0x13c423b84430a7a) (w 0x24fc49d891f125e 0x25644580d480ff 0x2543e383ef07ed 0x1f0c471830911e2))) (q (q (w 0x24fc03f841107ca 0x24bc26489190126 0x150c0cb81bd0372 0x156c2b1865f0cca) (w 0xf64006806300b2 0x2c26a88770072 0x16c46184cd009a 0x147c2f68cc480b3)) (q (w 0x206c6cb88e280c7 0x1f843c58953094e 0x1fe27885370fda 0x2a4369807908e9) (w 0x145c6f387bb0c22 0x1eda03cc91f00fe 0x14b423a407f8a2e 0x1d84518885b0146))))))) (q (q (q (q (q (q (w 0x184403f85370fda 0x250403c8a4507fe 0x24ec278891f00c6 0x10203cc93f0f8e) (w 0x238c19781090742 0x21dc46189371202 0xc241ae88f08083 0x1e444588970082)) (q (w 0x230c006893f0816 0x6e40cb892f00b6 0x247c26a88770aa6 0x246401c893b099a) (w 0x1642c4804d0992 0x2504253885c80f3 0x283203fc91f0a3e 0xd241ac87611bb6))) (q (q (w 0x1fc29b82290fda 0x10418488f10512 0x246403c8511112e 0x24ec0cb85530992) (w 0x24dc26a88770072 0x133448f84f1009a 0x1624497805b1186 0xc2435d407980b2)) (q (w 0x1354026805b00f2 0x1b7442d407f8966 0x323c39c899508ce 0xbc42b087890bce) (w 0x143c17282b50cda 0x25041158c4d1116 0x73408488d1112e 0x1fc471832f0082)))) (q (q (q (w 0x21dc01c893b07b2 0x247c026800b09aa 0x24bc02d88c3099a 0x2dac03c80590b12) (w 0x23c418d804080b3 0x1cec3d187ed11f2 0x38b472083150e72 0x24dc48088e30212)) (q (w 0x2c2c59b405b90ee 0xd2408085bd0c4a 0xd741d28359127e 0x1cdc39c88190f46) (w 0x23c41448531126e 0xd246c040799276 0xa243af83590356 0x1fc3f4809080ff))) (q (q (w 0x40c1f987110e9a 0x1e44548125114e 0xc2c18488c311e2 0xfc497805b05d2) (w 0xb7444b890311b6 0x36c11580fb01da 0x13449b89010a8e 0x132448c84d510ee)) (q (w 0x16e01c893b00b2 0x40c6cd83f313e9 0x49203fc8991152 0x9b444c807f009e) (w 0x11dc302404f9152 0x6f42ab8ddd1206 0xdac08082e50b7a 0x20641ae83a5127e))))) (q (q (q (q (w 0xf643f687e70f4a 0x129433786610a62 0xa2402c805b19e6 0x24ec026830911e2) (w 0x1e4027407f8072 0x104174830900fe 0x24dc26a88771202 0x1642648919009a)) (q (w 0x230c01c893b125e 0x71470a81408083 0x65c0de81ff009f 0xa241d2836b05ca) (w 0x1c1c46188f1065e 0x1e639c87a30e6e 0x80415e8d9d1b9d 0x65c1788d1703fe))) (q (q (w 0xb942b68109039a 0x1c1c03c830911c6 0x2404398873712aa 0x230c4978877126e) (w 0x1b5c30887ba80f3 0x28bc044851711be 0x39c0c382bf02ba 0x7c4a0885b070a)) (q (w 0x73436e81b9024a 0x238c172810911a2 0x199c33089010612 0x9b444b849b0cde) (w 0x24628b88b680ff 0xe940ff836b009d 0x12fc3e987a50ec2 0xcbc536885b0122)))) (q (q (q (w 0x1e403f88f10512 0x104330849b112e 0x1342648919125e 0x230c00684d510ee) (w 0x6e40cb80391276 0x33cc33782e5037a 0x1d6a027c05900b6 0x3fc6fe830715ca)) (q (w 0x6f40dc8903009e 0xcbc252866705ca 0x19bc44b807900fe 0x230c49780410cc2) (w 0x132448c805b19e6 0xe449d887700b2 0x10626a804d001a 0x10444da846511bd))) (q (q (w 0x162419f83f11272 0x129433083d9001a 0x1040da88f4809b 0x16c6798d29009a) (w 0x2eb402c800b07b2 0x229c13689268083 0x2841538674809b 0x14f428b885b02fe)) (q (w 0x216a027c5371cce 0x5dc07f80a114da 0x5fc1c8844f02ea 0x14643b7812f00b3) (w 0x13420e849d0d1e 0x16e22a89371202 0x1f542358465129d 0x283c1c8844f00f3)))))) (q (q (q (q (q (w 0xf6402d88c30b46 0x1f843f6873b0082 0x24fc2648919009e 0x135443b800b175a) (w 0x16e00680391276 0xf642d18079141d 0x119c42d40798072 0x54454382710516)) (q (w 0x113c03c88c300b2 0x16c23e85c50722 0x143c02787ed0e76 0xd8c47888971116) (w 0x135443b800d06ae 0x2eb401c893b0016 0x13e2788041127e 0x2504040806316d5))) (q (q (w 0x24ec1ec84f1009e 0x13e49f8bad0072 0x1664af8651134d 0x238c00e8a8f00e1) (w 0x24044db8c6b1b36 0x1a2c33d83e50a86 0x44444b405b8ca2 0xd8c038c85b109e)) (q (w 0x16c4a987e11cce 0x14c43458b990742 0x54a02dc93b127e 0x2caa03cc18109a2) (w 0x1e438183fd0c1a 0x20f43f48e6710b6 0x10746f3805b0d52 0x19ec02c85170a3a)))) (q (q (q (w 0x240413583a71282 0x24fc49d8531126e 0x57202cc3e510ee 0x379c0b18b9902fe) (w 0x1344f9405b8a62 0x1f4c4a9873b0fc2 0x126c02d8941143e 0xf8467988c30cce)) (q (w 0x225c5cb842d01ee 0xf941f8805909f6 0x26d422884450b7a 0x91420f84310846) (w 0x162446d8a0f0ab6 0x24041ec800d0a86 0xe449d800b126e 0x132448c8041127e))) (q (q (w 0x135443b8bad009e 0xd8445e8d3680b3 0x1cec40c826d069e 0x27cc56587ed0fce) (w 0x1c1c304405b8d7a 0x1e602687130e6e 0xd8c518835700e1 0x1e44f987ed0ec2)) (q (w 0x24dc4808009003a 0x24bc01c893b1186 0x21dc5d686bd00b2 0x132448c893f09aa) (w 0x328a038c041009e 0x1c742168053111a 0x1f844718b9711e2 0x250444b83570fda))))) (q (q (q (q (w 0xd8c29b80ff0212 0x13cc28c8c6900c6 0x246443b8bad127e 0x10426a804f0992) (w 0x16449780391276 0x22ac02d405380e2 0x2dc153405b809a 0x145c5cb8b6909a2)) (q (w 0x23c442d884f08ee 0x28c429e8537112e 0x1c1c3f6836306ae 0x3402d87370e76) (w 0x24fc00589371202 0x2eb402784c91232 0x230c02084d510ee 0x16449780391276))) (q (q (w 0x9dc3b6405b80a6 0x1c1c102834f06c2 0x134389873700ce 0x2ae425e40798d7a) (w 0x17bc1f3895313d6 0x10743f0807f8a3a 0x10b401f807913e6 0x13ec27b8897172e)) (q (w 0x2404038805300b6 0x21dc5d6893f126e 0x135402784c91232 0xe449d88c30082) (w 0x2d82029c059125e 0x13dc2e28a8705aa 0x4c202dcacb083a 0xd8c4ec83370e7e)))) (q (q (q (w 0x1274279851909ce 0x9b4026807f00b6 0x1f8c3f0873b12a6 0x26a02dc19d0fda) (w 0x213c44b88e3118e 0x24dc1ab83630ae2 0x399c28b885b1282 0x24ec49780630a6e)) (q (w 0x195429984be80e3 0x1db203cc56b117a 0x20640388079069e 0x1cdc39c895313d6) (w 0x27cc0268d9b0e62 0x14c0cc819d00b6 0x10449b89011186 0x2eb401c893b127e))) (q (q (w 0x16449784d510ee 0x14e02784c91232 0x16e42b886b90df5 0x2564092836b0e72) (w 0x10b42fe88e30212 0x225c4788b9701ee 0x14c449b836306ae 0x2eb4020893f0072)) (q (w 0x132448c84d510ee 0xf6469480db00a6 0x14c0cb88f5009e 0x11141fc894e80b7) (w 0x168c01c85b5083e 0x395470a8ef280e3 0xe241878071134a 0x164264800b07b2)))))))) (q (q (q (q (q (q (q (w 0xd5c478407180a6 0x24fc020807100f3 0x1c42fe807880e3 0x14e020893f00a6) (w 0x1ce43f4801f0c1d 0xb5c12988a480e3 0x1e243be897105e2 0x1af41a7836100e2)) (q (w 0x1392038c109056e 0xbc4679878301b6 0x1c408681d50936 0x14c47182b70212) (w 0x240401c893b00b6 0x2eb4020893f126e 0x16449784d510ee 0x13e02784c91232))) (q (q (w 0x28b2029c0e51269 0x14c1f2894f08ee 0x1045d680e50016 0x38ca029c4d510ee) (w 0x2b7c2fe899f0e02 0x3fc08488e303c6 0x21dc01c800d00a6 0x240c5d6853109aa)) (q (w 0x740278511172e 0xe6472586b280a7 0xe400687011c66 0x13c2888bad0a62) (w 0x28845e5405983c6 0x1a5c6518ebf0cda 0x238c0f1830f00b2 0x21dc00680ff0212)))) (q (q (q (w 0x168c027851109aa 0x1fb4687894e80b3 0x7c49a873b07ca 0x394005805300b2) (w 0x2eb426a88770082 0x13c2888b971206 0x37244a04053803a 0x23c44ba878f1326)) (q (w 0x231439882770502 0x19c0ce88c9173e 0x50c28880531186 0x24ec07286a5126e) (w 0x21dc02780410072 0x1db445f405389aa 0xd7c1a682770fda 0x6744548b9f0e76))) (q (q (w 0x24dc48088c300ce 0x250202cc87701ca 0x2af4478805b9326 0xf9425e865106aa) (w 0x14ec2788477129e 0x254c4ba87ed0a6e 0x2eb400587310e76 0xd449780391276)) (q (w 0x135443b804f0082 0xab41c48aa880e3 0x216c1aa88f1061e 0x247409588e300ca) (w 0x225c02c80e500e2 0x1045d6887700a6 0x14e26a80391276 0x256439889550d55))))) (q (q (q (q (w 0x16615b81091c5a 0x24dc1d08cab11c6 0x1cec05640719282 0xb203cce2d0e72) (w 0x21dc02080e500e2 0x14c28f851709aa 0x216a016c04f175a 0x10fc13884890162)) (q (w 0x14f42d1821b084e 0x11f446180990dd2 0x7140e687270862 0xdc41788ddf11ca) (w 0xcac15b810912b2 0x24041ec800d11c6 0x400e800b126e 0x146428e8035125e))) (q (q (w 0x145c20b8511172e 0x1cdc394873112aa 0x23c41a9873b0fda 0x25040168897189a) (w 0x2eb402780530a3e 0x21dc07280391276 0x33ca000c04109aa 0x15f4040cca30cde)) (q (w 0xe7475f861303d2 0xe40068e15106a 0x14445cb89030d2e 0x47164091809e) (w 0xb444b809111c6 0x14c28b851f1282 0x740278bad006a 0x10426a887701ca)))) (q (q (q (w 0x1e4471400196d6 0x1a5c442883511e2 0x11ac045851f1282 0x38c49b890107ca) (w 0x17ac0288624805b 0x22643b48807162e 0x1cec40c87ed06be 0x1434092885b0e6e)) (q (w 0x24042a3894f1186 0x38c352800b126e 0x144444b8315005a 0x24bc72084f10d5a) (w 0x13c2648919006a 0x135443b8041175a 0x26b2016c0391276 0x26e2028c51f0bda))) (q (q (w 0x225c071802d08ee 0x1045d684f10a22 0xb626a8877009e 0x25d44a9851f1359) (w 0x3134038889680a7 0x132448c804f0082 0x1c64a084d510ee 0x127c06687430265)) (q (w 0x1e41b688811bbe 0x255472082b712b2 0xd4c398895303b6 0xcc203cc1250e66) (w 0x33cc69486c3165e 0xe7441a80f704d2 0xf640068e151d7e 0x3fc016804109aa)))))) (q (q (q (q (q (w 0x225c049c04f0d2e 0x23c403c88e31282 0xd449780ff00e2 0x42648919009e) (w 0x21dc49b8041175a 0xe449d890109aa 0x10403888f106aa 0x1cc44a9897500a2)) (q (w 0xe449d8bad024a 0x132448c8035125e 0x135443b804f0082 0x348c44e405181fe) (w 0x1f843e88d2b1096 0x17b402a84bf132e 0x109a038ce410a3e 0xf6400685a3165e))) (q (q (w 0x18941a985ce812b 0x230c02682891012 0x11dc28986e9012a 0x34ac52f853b10b6) (w 0x2eb435289010a8e 0x132448c80391276 0x135443b804f0082 0x25640987e10e62)) (q (w 0xfc388835305f5 0x1e6c04988e30236 0x23c425280df0002 0x126c0388941189a) (w 0x3fc01680db19e6 0x132448c8035125e 0x240449b8bad0d4a 0x38c44b80391276)))) (q (q (q (w 0x10426a887700a2 0x304c6f54099809e 0x1c4404988e3056e 0x25544a984c107d2) (w 0x23c406f80010132 0x126c0388941189a 0x3fc01680db19e6 0x132448c8035125e)) (q (w 0x240449b8bad0d4a 0x38c44b80391276 0x10426a887700a2 0x12243744051809e) (w 0x216c2ee8c808127 0xe9473a894704e2 0x10447880391276 0x2660278511172e))) (q (q (w 0x1847338cb90c4d 0x25442d8481051a 0x1b5c72985eb02fa 0x37c6798d290cc2) (w 0x3904092812901b6 0x2eb4000890107b2 0xd449780391276 0x1cc402884c91232)) (q (w 0x10447888130fc2 0x14445cb84d510ee 0x105c34b809906d6 0x37aa04ac79b009e) (w 0x1c444718ebf0496 0x25408381030212 0x24dc480800d0d2e 0x23c426489190002))))) (q (q (q (q (w 0x144426a88770082 0x18b442d4095809e 0x38cc52f88e30446 0x2504380851f0c36) (w 0x2eb4298800d012a 0xd449780391276 0x21dc02084c91232 0x23c43f0805109aa)) (q (w 0x23c44b2804f0a22 0x366c09240958082 0x250428f8099917e 0x38c48e88e31956) (w 0x13c02089371202 0x246426a88770002 0xe449d8bad0992 0x28e04a87e10e62))) (q (q (w 0x231c216809d1171 0x144c0c384dd0dd2 0x14ec42d84790d96 0x250428f853714be) (w 0x225c2888b97189a 0x24043f080950146 0x2eb4352800b126e 0x246402780391276)) (q (w 0x3afa04ac0510992 0x5e447186e90152 0x4242ee841702fe 0x1546dd868b06d6) (w 0x147c2f68abd1a7e 0x24ec2888c4d1282 0x11040a640a392ea 0x20643de862709f2)))) (q (q (q (w 0x1f9c5b689450e8a 0x2b2c32881350fda 0x348c55e88bf0676 0x32ac4a0851f0bda) (w 0x298c47187970e82 0x4246cd8711000e 0x24dc48081070206 0x17b402a40078742)) (q (w 0xb402d80a58a3e 0x28c44b80e3000e 0x24ec5d68001001a 0x10401a892f0072) (w 0x246426a8877009e 0x25d44a980510992 0x9a40404007812a 0x20d40488ebf01ee))) (q (q (w 0x1a5c0168051001a 0xd5444b80a51282 0x13c01a892f012a 0x132448c800711e2) (w 0x135443b8041175a 0x2b1a016c0391276 0x304c1b680df06a6 0x16e15b807912e2)) (q (w 0x240402d802d11c5 0x24ec5d68001126e 0x13c01a892f0072 0x2544aa84c91232) (w 0x21dc020800711e2 0x53c4b2402d89aa 0x81c47a405b91e2 0x19bc65183010662))))))) (q (q (q (q (q (q (w 0x13541ec8cf31a52 0xc0203cc39d0cfa 0x11ac4bc894f0662 0x1ab4280851108ca) (w 0x394c0bd805b00f2 0x19f441a839d0c26 0xd400580390d2e 0x1c028804f0082)) (q (w 0x2464016810911c6 0x14626a88770992 0x87c6918a190f45 0x250428f805b8bda) (w 0x40c6cd871100a2 0x1c478802d020e 0x24dc480809512ea 0xe449d8bad0002))) (q (q (w 0x132448c8035125e 0x135443b804f0082 0x113c2ee8946800f 0x13c020869711e2) (w 0x23c402d8941000e 0x25d401c893b126e 0x44ec87110e26 0x24bc4a989cf1202)) (q (w 0x145c0278041006a 0x2eb42648919000e 0x25ca016c4d510ee 0x14bc29481f9079e) (w 0xdea028cc4d0dbe 0x193c34981091b5a 0x17b455e8d3f00aa 0x145c49d89191282)))) (q (q (q (w 0x1561d0897513d6 0x1cec48e805111c5 0x313444b88bf0fda 0x298c3c9802d00aa) (w 0x254c4e789d90e26 0x2eb400089371202 0xd449780391276 0x135443b804f0082)) (q (w 0x1c28b84c91232 0x225c0718098805b 0x24dc4808c4d00a3 0x1cc4000804f0082) (w 0xe449d802d0fc2 0x135443b84c91232 0x1565d680070a2e 0x15c44b8513089d))) (q (q (w 0x23c428b8a5f10b6 0x227426e86e880af 0x16e35281430a26 0x230c4a7846900a2) (w 0x24dc480805500ae 0x13c02080010016 0x34ac29b87310f36 0x11e423b8a5f10b6)) (q (w 0x21dc01687e10a76 0x145c264891909aa 0x2eb401c893b000e 0x237c07e8cf28003) (w 0x11a4008800900b6 0x2627884d5183a 0x11c58587010829 0x2fc13880ff1172))))) (q (q (q (q (w 0x5f45b480710142 0x225c24e8b9700b6 0x230c02688bf1596 0x25041888009129e) (w 0x216c23b84790002 0x34ac52f853b09e2 0x1cc43f088130a6e 0x24bc0038517005a)) (q (w 0x1a942648919006a 0x1045d68531009e 0x240443b89370016 0xe426a83d91276) (w 0x1e0dc82e48003 0x75a004c50f1809 0x29c02e400b8096 0xb634d82828023))) (q (q (w 0x1a2c3278c270d69 0x10627a8a72806b 0x8c2e087130ee9 0x2d4a011c54d0a96) (w 0x2d04359404793e2 0x1c4431e40518d62 0x1f3c32940559156 0x1d84304805480af)) (q (w 0x141a02dc7a50e76 0x2b2a03cc6ed0232 0x2e9c15440819afa 0x25610e86528123) (w 0x7ba04cc1b50ca5 0x30dc3dd40a39526 0xeda053ceb90dfe 0x2a61c2823115ea)))) (q (q (q (w 0x194a056c0011225 0x27f432940b18432 0x2de1998ba48167 0x194a05cc7b112e1) (w 0x6400740bb8b4e 0x6633e858c801f 0x1205ec1810b15 0x2254117400582fa)) (q (w 0x3360c388428193 0x1f32068c2c108a5 0x17e423140d386ae 0x3ae1e0869481cf) (w 0x44207ec3c1159d 0x21456d410582fa 0x4460bf82a6821b 0xff200bc01701d1))) (q (q (w 0x225404840e98036 0x2ae1c980aa8123 0xa1208ac4f304d5 0x169432941198b82) (w 0x48615086528237 0x194a097c2a30ca5 0x6bc3294133854a 0x4de0d68652826b)) (q (w 0x194a09dc2950ca5 0xabc329413d855a 0x5062d08652827f 0x194a0a2c5910ca5) (w 0xc5c32941478b2e 0x52e19286528293 0x194a0a6c30f0ca5 0xac4329414f8636)))))) (q (q (q (q (q (w 0x54e14c865282a3 0x194a0acc2970ca5 0x1d4329407d80fa 0x1b6036865280eb) (w 0x194a039c0730ca5 0xc2c329415f8366 0x5ce0ee865282df 0x194a0bac1df0ca5)) (q (w 0x79c329417783c2 0x5ee0f2865282f3 0x194a0c7c1b10ca5 0x81c329407b80f6) (w 0x6ae10486528333 0x194a0d6c1e30ca5 0x84c329402b8056 0x6c610d8652835f))) (q (q (w 0xcba0d9c1f70381 0x7dc2d541b583ee 0x6e60fb85a8836f 0xcb20ddc1f70661) (w 0x16cc1c141bd83ee 0x7062578682837f 0xbf20eac13f0361 0x77e0bd81dd829a)) (q (w 0x1520f0c67319c1 0x1563ce873304da 0xb5a0f1cd2b1cd9 0x8607281270042) (w 0x38120eac14d03a9 0x5340588cb5026a 0x7960d6842c826b 0x3a61cf860d01d1)))) (q (q (q (w 0x21c20f3c14f076d 0x8c20f4c01b09ae 0xbe20f6c13302a6 0x2b9a0f7c84b1002) (w 0xb9a0f8c17b029a 0x19b41c741f38456 0x3fc17e830306d6 0x254c33f817b0b06)) (q (w 0xaec16b41f792ea 0x5e424c420781be 0xb1c09a420987e2 0x48409d81c30462) (w 0x51c0bd81b10162 0x3c40af82e68163 0x4d61448bfe81e3 0x79204ac1330129))) (q (q (w 0x4ce4d1899f0592 0x70e0bd81450361 0x9dc6b882571465 0x82e3968db883cb) (w 0x12fa107c88b0209 0x3292109c4c108b6 0x46c0f042178236 0x86628f89ce83c3)) (q (w 0x1cc05d81ad03a9 0x2ec2ff820883ab 0x21c09782488177 0x63c2ae421b831e) (w 0x4dc2c9418f8bbe 0x1384410421d82de 0x22404e86e88447 0x1ba204ec0c3018a))))) (q (q (q (q (w 0x4ec3dd40c38142 0xe440bf83b50242 0x8be1468e72844b 0x86a11fc1c5035d) (w 0x4dc04a421b8bbe 0x8fe0cb823e812b 0x10b2112c14f0449 0x31a123c07300f6)) (q (w 0x21e0be8087025e 0x5140a981770361 0x27c0ac826e825f 0x27e3068177073e) (w 0xb920a9c1851809 0x2d7a07ac0f51626 0x1a7c1c0417789ee 0x59405f8a8d02da))) (q (q (w 0x356c45840bf82fe 0x59623c847d1596 0xbcc17882bd0415 0x61628e8ec682db) (w 0x1b603680750859 0x305a03ac0ef02a5 0x30c06240ef828a 0x30e0a8817d0922)) (q (w 0x18a2062c48b0dd1 0x54e4888b1b0146 0x8ba105c25b0895 0x117a117ce751c6a) (w 0x1fb4401884d1742 0x2094061885a8493 0x1e9410f40c397a2 0x227427f82490f6a)))) (q (q (q (w 0x95e2658b48843f 0xc0212fc1410d11 0x346fe8231058e 0x3bcc17e818f02e6) (w 0xc4c1c386f882e7 0x19a434d85df0462 0x3437786b30d6e 0x3a9c00581ee831f)) (q (w 0x98e00685b68017 0x1a4c2e1824f0015 0x217c64c87e10fd2 0x17b429d899b150a) (w 0x300c217894a8017 0x93e3f0897506c2 0x270a134c17f118d 0x954433426b88fa))) (q (q (w 0x1cc439b895513d6 0xd845064255856e 0x34118426f869e 0x9fe006897e8463) (w 0x2caa141c00d0729 0x345464285801a 0xa4e0068484851b 0xefa14ac00d0849)) (q (w 0x345f64297801a 0xa760068c328533 0x1bfa150c00d18b9 0x3438642a3801a) (w 0xa9e0068dfc854b 0x16ba154c00d0f75 0x3474a42ad801a 0xac60068b46855f))))))))) (q (q (q (q (q (q (q (q (w 0x98215ac00d088d 0x341b34261801a 0xaf600683968577 0x332113c00d044d) (w 0x3425740cd801a 0x34600680d0857f 0x2c0a155c00d0555 0x3427642c7801a)) (q (w 0x4460068110859b 0x70216bc00d1561 0x3449541c1801a 0x2a600680a885b3) (w 0x1dfa053c00d014d 0x3411242db801a 0x2c600680b0844b 0x2fa0f6c00d03d9))) (q (q (w 0x9fc1dc400d801a 0xb7651385e0817f 0x291c0bf8121017d 0x5ce1538172817f) (w 0x22f413b81c90ae5 0x52c372825e8393 0x95c29884da84bf 0x4245b3882285db)) (q (w 0x13cc27b81ea85eb 0x24720f5c68d0a3e 0x1c8c6cd425584aa 0x223c39887ef024a) (w 0x107412a88e3029a 0x38c27c84f50ed2 0x246428f89371202 0x253212ac54104ae)))) (q (q (q (w 0x2274365843d0872 0x7141c481dc85f3 0xf4458388e301fe 0x1ee438d87fd056e) (w 0x13844608845108e 0x24644a085ed0d22 0xbe20eec54104ae 0x247c49b890104aa)) (q (w 0x9562a085ed0d7e 0x7bc32887d11289 0xbee28f83e7008e 0x247c17d81dd04a9) (w 0x95c48c89410d7e 0x1efa0eec0011252 0x1cc44eb89751566 0x16c43de83f30e66))) (q (q (w 0x147c17c80e309f2 0xae42b5878e84ab 0x1ee43fe8819075a 0x211442388490fe2) (w 0x1a4427084f51182 0x150417d81dd04aa 0x448f85ed1252 0x24fc04686bf125e)) (q (w 0x250443b89371202 0x77647882571232 0x1fc41c687230e25 0x21141f48acb0e76) (w 0x11c2a08c57109a 0x24dc480892f157a 0x2504279851f0d1a 0x9562df82571232))))) (q (q (q (q (w 0x2c43f08a5f1049 0x428f814d03ee 0x7de12b89191282 0x5fc42d813d05e9) (w 0x7dc471824f14be 0x225c000892904aa 0x13cc27b84fb0df6 0x24dc48085310a3e)) (q (w 0x250435282571232 0x1a9402741f79276 0x10e421a894c849f 0x354c3c28b1e84ab) (w 0x2d2c16480d685eb 0x5340bd80b100f6 0x23c40fb8bac81af 0x21dc49d891303ba))) (q (q (w 0xd840f58bac83ef 0x24644a085bf069e 0xc06480893704ae 0x1fc44b48d910fb9) (w 0x300c38788450f52 0x104c2f985250686 0x16fc1a783610602 0x1a340fb824f1252)) (q (w 0x21dc49b891303ba 0x95c48c89411276 0x7de69984fc83bb 0x7da127c43d04a9) (w 0xbe20fbc4df0a3e 0x299c0eb425586aa 0x1ee43fe82b9160e 0x211442383e90f4a)))) (q (q (q (w 0x13844608047109a 0x7dc09682550d22 0x17b42a0824f02ce 0x7bc3288e80825b) (w 0xf9c2928047808e 0xe34011820482cf 0x21140e787610fe2 0x1a444608495109a)) (q (w 0x4b412a8289033e 0x4494854102ce 0x23449785ed1226 0x246449b8901127e) (w 0xd5c4a0887704ae 0x8ea0e7c93b03ba 0x42445180a50fde 0x223c38c41d78a82))) (q (q (w 0x30bc0eb88e3029a 0xbec49b89010a3e 0x2ce447886bf123e 0x75e35f891f0a3e) (w 0xdec13b82530929 0x147c2f68c2f016e 0x2e2410240b791a2 0x81c6318d8d0046)) (q (w 0x1c743f887e90c12 0x2134422884b0ec2 0x20140eb819f016e 0x24043b287630f2a) (w 0x24a417d8541126e 0x1afc48f89130002 0x1f22011c2571232 0x266205bc47d0a72)))))) (q (q (q (q (q (w 0x147c49d85ed0d22 0x2dc01186bf123e 0x244c28f80011252 0x73c43b86bf123e) (w 0x24fc046892f0bda 0x250449d82571232 0x75e28f8bac8047 0x24dc480876911fe)) (q (w 0x2504000892902ce 0x2eb20b3c2571232 0x449481d7016e 0x24bc4a085ed02ce) (w 0x244c12b8919011a 0x8c49d893f039e 0x16f42668100816f 0xb3c44b8c630a22))) (q (q (w 0x24a42a087b906aa 0x211448987f10002 0x2dc348849d1182 0x23449780230742) (w 0x24644a0893b127e 0x17d417a402384ae 0xd3c2928d271146 0x1d2c5d640b786c2)) (q (w 0x238a0b3c2571232 0x59e43b816701ae 0xd8405b89e5037d 0xf4c3d3826e816f) (w 0x1f5c3ee81e501ca 0x206405b88e301ae 0x1d8438e89750fe6 0x20fc41988391076)))) (q (q (q (w 0x13c49485bf14a2 0x246443b89371202 0x250434686a504ae 0x24bc011893b039e) (w 0x13c0b38940816f 0x35e0a380230d4a 0x39432a8ecd14c5 0x1f5c2a582071b9e)) (q (w 0xd3c06b819f0232 0x24dc480804f1252 0x1a9412b891910ee 0x20fc38e895b125e) (w 0x206441c87f31066 0x2dc2e286a91076 0x1a3449d88f11226 0x2de0e780231282))) (q (q (w 0x1e4439e83630261 0xfd419c810906f6 0x1dbc1e889d91296 0x1a34419895312ea) (w 0x95c48c849d0a46 0x252c1fa844a81af 0x294208cc52312ea 0x1a94027892901ae)) (q (w 0x21dc05b89130d1a 0x24ec4a08023039e 0x35e01480ea816f 0x25dc5b18c631402) (w 0x13c49485bf0a82 0x149434686a5126e 0x20e44ba87f31b46 0x59e12b89191066))))) (q (q (q (q (w 0x6fe2ed804f1251 0x2dc48986a502ce 0x24ec4a081cf0046 0x21144ad81be82cf) (w 0x2dc48981671182 0x1a940e782571232 0xd5c49d89410046 0xadc73240238046)) (q (w 0x1f4456640b78212 0x59e3c1878912b6 0x356c29f804b05e1 0xadc27b85330ed2) (w 0x1b5c2f587c8837f 0x1aa4014868b01d6 0x256c1a088a11032 0xd8405b87830f0e))) (q (q (w 0x16fc08486b9037e 0x6fe28e85190a2e 0x354c129834f06f9 0x1da43ca853f05e2) (w 0xadc27b85330eca 0x73e28e85190212 0x73c1b08167016d 0x1ae449b8901037e)) (q (w 0x238c084892f0cf6 0x95c48c83910b7e 0x12c56a416791e2 0x412022cd5b008a) (w 0x1c5444587df000a 0x1e243f48e6710b6 0x1ae449b8361016e 0x2464471870b1276)))) (q (q (q (w 0x59c49d404b84ae 0x13cc15b804482cf 0x39a4665404589ee 0x1120dfc8131ad2) (w 0x6fc08485bf1b8a 0x95c48c86b911c6 0x39a46a94045926e 0x292426187d30f16)) (q (w 0x42435c8937008a 0x12c12b891911c6 0x24a41b1889702ce 0x24fc497893b009e) (w 0x244c011887710de 0x95c48c892f011a 0x1c5443d820e808b 0x91c058404b90b6))) (q (q (w 0x2c60f882c9029a 0xd8c418804b112d 0x24a42df80b1033e 0x23c40118877009e) (w 0x24bc046893f1226 0x24ec12b8919008a 0x38c02c404590de 0x24dc49f8c4d112e)) (q (w 0x95c48c88f10d72 0x4246b185708097 0x10742f7894c80b3 0x37c4938edf1596) (w 0x13cc27b856d00b2 0x24a45d685410b7e 0x24ec49b8901009e 0x11402586a50d72))))))) (q (q (q (q (q (q (w 0x8c48982571232 0x23340d2405990ee 0x352c39287a700d6 0x10c43f587de80d7) (w 0x17c42d813d00d6 0x1ce43f481271cce 0x23c449b89010ae2 0x95c48c8109056e)) (q (w 0x2b2c29f80b680d7 0x39406f89270e22 0x24dc480851900d6 0x15b4084824d0a82) (w 0x24a412b891906c2 0x23c40bf86a5009e 0x1c82035c363112e 0x101452f87830ece))) (q (q (w 0x1f443f480b7024e 0x16fc08485710e72 0x120461a895c8163 0x49e61a895e816f) (w 0x2e1c347849d0a91 0x1dcc05b81c71596 0x3944938a070f5e 0x1c2c03581bf0162)) (q (w 0xadc35c89371202 0x42412685410b7e 0x13c49483610ada 0x12c1b188970d4a) (w 0x24ec5d682571232 0x21dc0118913008a 0xc8c4a1405980b2 0x2d8a035c6b9127e)))) (q (q (q (w 0x1ccc3f8876701d6 0x1b22058c5bf024a 0x15042df894d0be2 0x1d9c39988c8816f) (w 0x2dc07e80eb119a 0x14cc6a587a70b7e 0x24a449b89010a3a 0x24ec48c86a5009e)) (q (w 0x13c403584f709e6 0x21dc0118913008a 0x390405840eb84ae 0x246427b84f3126e) (w 0xd3c6c1416784ae 0x39406f8e6d18aa 0x150449b890102ce 0x24641b084f709e6))) (q (q (w 0x3dc4ef416784ae 0x534099833d07b6 0x20540f240f781fe 0x1fc4e187f10eb2) (w 0x3dc66b87ef069e 0x24dc480836102ce 0x13c49484f111e2 0x13cc12b89190d4a)) (q (w 0x3ac27d889709ee 0x238c278806b1276 0x8c489804500b2 0x13e4898bad10ee) (w 0x24fc035852f0d59 0x24dc058406b91e2 0x95c48c851d0a32 0x11f44dc40b19276))))) (q (q (q (q (w 0x216a058c93b0162 0xfc240842d04d2 0x352c07e8a63016e 0x147428c89371202) (w 0x39449d82571232 0xb5445040eb81be 0x4ce2df81770fc6 0xca403b80850019)) (q (w 0x3aa006c09b0912 0x225c06c80b10266 0x24ec000892906c6 0x5fc1c5800c810b) (w 0x4cc07e80b6801b 0x3442d84811372 0x24dc48080851116 0x225c28e85170aca))) (q (q (w 0x95c48c851906c6 0x3649d80011252 0x394c3fd868b0e2d 0x159407f84bb0ad2) (w 0x3428b85410cfa 0xe2c1b1889702fe 0x238c035804f11e2 0x24a4011804500b2)) (q (w 0x246443b89130002 0x49a006c93b04ae 0x246400089290b7e 0x52022c93b04ae) (w 0x216c0828329000a 0xe2c07b819f1062 0x3fc00089290b7e 0x246438588f102fe)))) (q (q (q (w 0x12044ae401584ae 0xca4190885b0d16 0x225c0bf80151116 0xe2c02280ff06c6) (w 0x1ac2df867d11e2 0x3449d80011252 0x8c02c88e3009e 0x244c5d6891310ee)) (q (w 0x270c1198284801b 0x14c428b851d01d2 0x2342bf40158cf6 0x95c48c800d008b) (w 0x30ac06f8720809f 0x205409280210252 0x1fdc3f8873b0e3a 0xadc21e84391716))) (q (q (w 0x1f040ed4059849a 0x16444e84e309c2 0xd542a0856d056e 0xdc404040598212) (w 0x2efa035c9591372 0x14f461687ed0e42 0x249c20e8acb0b82 0x319c03580e501be)) (q (w 0x4494824d00b2 0x24dc480856d05da 0x424027892f1c82 0x21dc49d800d11c6) (w 0x341ab82571232 0x2464022892e809f 0x37aa022c00d04ae 0x1ce44f587a314ce)))))) (q (q (q (q (q (w 0x2a8a02cc1250e62 0x10b440083db0fa2 0x39b401f85111302 0x38c06f8927112e) (w 0x1da402c80db01ca 0x246449b8901083a 0x166000892904ae 0x16423e8c310f91)) (q (w 0x146441a85eb04aa 0x150449b89010a2e 0x24fc34b8a8f1252 0x159448980010a8a) (w 0x246449d8e410cfa 0xb44092405984ae 0x1f4c3e5873b0f72 0x227427184e103b6))) (q (q (w 0x1ae1aa8e410a82 0x39b439d871d0041 0x196424e849f0fda 0x1ac04589970a6e) (w 0x2764615872080d7 0x20645448129003e 0xfa439d876112a6 0x1fb43f087e70ace)) (q (w 0x11f46958a8514a6 0x240402c806b0b82 0x24ec12b8919126e 0x16648980011252) (w 0x204c39187c91965 0x1fec4f5873b0fe2 0x20d42b485eb1006 0x3fc2a085170976)))) (q (q (q (w 0x1ae1ce8103020e 0x2702040c3551139 0x3b0203fc07f08f2 0x1ee44f58a670e46) (w 0x1e9439d83530fe2 0x15043f687e30fc2 0x55403b8170810b 0x140448b01085a)) (q (w 0x5f41948e530fbe 0x14ec52f847710b6 0xb4c6f640059276 0x225c04280048113) (w 0x137427184e109ea 0x24dc48084f10102 0x24fc34b80011252 0x1fc081810701fe))) (q (q (w 0x95c48c893b0aca 0x299c3918eca800b 0x1e9439d87f113d6 0x14dc3f687e30fc2) (w 0x150449b8901000a 0x40c08380011252 0x2a12002c2571232 0x170423e844f006e)) (q (w 0xe7403580050862 0x24fc34b8a8f00b2 0x95c48c89371202 0x1514494893b0cfa) (w 0xd5c2b289130002 0x8c43b804f008a 0x2aa000c86f001a 0xacc14c813905d6))))) (q (q (q (q (w 0x20a002c17f0712 0x1cc44a089d70942 0xd8c716804b0e66 0x246447182b701c6) (w 0x20b44e1400d84ae 0x494634896106c2 0xde428f868d0212 0x273a011cb0906ee)) (q (w 0x2b1c38887890fa2 0x39406f83610ed6 0xddc1bc851f056e 0x1b9c4a080231612) (w 0x95c48c89371202 0x24a4497887711c6 0x4131893f0072 0xe445848940806f))) (q (q (w 0x24fc01b83bb06d6 0x3444b826302fe 0x95c48c80391252 0x4fc489887711c6) (w 0x24a2006c00111e2 0x401c800d049a 0x21dc47181091226 0x2eb449782571232)) (q (w 0xdac584400d9226 0x24fc5ba83bb1282 0x124c5b4403782fe 0x24dc4808022808b) (w 0x246400080391252 0x8e471887704ae 0x1c446fb8a410185 0x1dac01180db01be)))) (q (q (q (w 0x1cc43bb802106c2 0x2c241bc83770e96 0x4fc01b86e71282 0x42415b89371202) (w 0x225c0bf8001176e 0x23449f88e306c6 0x8e12b891910ee 0x29b442d82b30769)) (q (w 0x2c243a5836b0e62 0x6f416386e71282 0xd8c44b817f0046 0x2edc43b88e30212) (w 0x2464046893f0002 0x23c40068bad04ae 0x4fc5d9400d9226 0x24fa011c8f1029a))) (q (q (w 0x225c01186f306c6 0x23a400688f10002 0x40a6813f0712 0x25a2011c00d11e2) (w 0x11fc13a834d16ee 0x336c5f98b9f0e66 0x3a1c071819f00d2 0x186449f8bc710b6)) (q (w 0x95c48c83890002 0xd8c49f8a3d10ee 0x8c00688f10002 0x116022885a806f) (w 0x1a400280ff0319 0xacc14c885b0962 0xe241dd838904e2 0xe4494819f10ee)))))))) (q (q (q (w 0x270a025c00102fe 0x20b41a782750232 0x1a466d8b9f0e62 0x46412486c0809f) (w 0x8043ab876112ea 0x13c072834f13a2 0x67c03486bd12c2 0x13e34683610a3e)) (q (w 0x216c24982b316d1 0x12c3738941009e 0x225c13180d9127e 0x240401c8929006e) (w 0x23c40008877126e 0x24bc00682e91226 0x8e01182571232 0x77c0e1807b1c29))) (w 0xde1c4813f029a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136355549216821),(1,15717659148632993046855689),(2,74357830106238567524311190),(3,1031422182813761588),(4,923325895078477969),(5,21103786607845174016140741836808831016),(6,1116992773347082293),(7,119860929085644),(8,7637843850511506276487),(9,123615026459538941398024208),(10,191585237966984945194384048190387371709755341108887598),(11,77077212075463598836686900),(12,140754602909879),(13,2040039),(15,153933305790469),(16,93097618525725993520513029),(17,9150620972043626610741),(18,10773132750418941878293),(21,136901613223976),(22,1139516821147459636),(24,61146779985817524549330004855967055916),(25,990879889489084549),(26,13135221312141459759172),(27,74962293187192564630347816),(28,16175112393),(30,59243416400315122732539956),(32,436899197473046557),(33,20771337609743961784390301034488209425),(34,74962293052070829497663504),(35,38387564200851427920896070),(36,520008283728189314039484319294952101789772),(38,123622995624126565484666905),(40,9445872513900076630188),(41,15237582622516415488022),(42,69122431909304874053482025743905136658),(43,125906362728488),(45,589390163151688957842891360368228628111378),(49,38388006967746292936835159),(54,80274080735272),(56,172884047721946165269810483394343495499798),(57,110510113611816),(58,990904628500701329),(60,1121500773101895732),(62,110510650499112),(63,4169428084752600719439),(67,7674624743720103247912),(68,107598198429882130033434645),(69,3579091739247999762454),(70,1139537709519003701),(71,72845898136035275568423069),(72,631425893670459576589214711860),(73,981899631423725713),(74,72846340749789057327202344),(75,9408965512753476657309),(76,125905154768936),(78,539804727765020336780639010951),(79,1148544910317723688),(81,1080973871396167761),(82,124826276857168573766492182),(83,631422265490741918531276832820),(84,633902378359595161836703908012),(86,2031845),(89,72845197092194933309243432),(90,138555108630557),(92,38387896201690914952224790),(93,9408924972109150609448),(94,1085478024068079751),(95,1153027619828244520),(97,74962293128645767057440784),(98,1085487370991141009),(100,9335137974922450968628),(101,10330518992783858008070),(102,9445602261634724896913),(104,9076667379610039926836),(105,828760198239723585),(106,136349911851073),(107,3911115110478942609445),(108,12282208403),(115,4686022490508392587311),(116,77077876478042664596930735),(118,10000425012),(119,77077913394052657503928360),(120,828746453001601064),(121,990907379897016372),(122,8117369121137342062644),(124,4685968444013859799102),(125,10000310324),(126,3911115110478942609429),(128,76473708756679523212951744),(133,1720444882952609847),(134,66800272769640569601327237),(135,16711688304),(136,8191223660772439761038),(138,563009333559517271),(139,11007057972),(140,68623971457932995414067006956781355052),(141,136905372803112),(144,106114751766568),(150,95044010363630346407306365909178695497725887019024409),(151,8892371076208741384232),(154,34155954726160522683949078),(155,95118829191208),(157,106114751782952),(158,106114751537192),(159,132504104607784),(160,136904835899432),(162,132506789404712),(163,128108608430120),(164,136901614297128),(165,136902151184424),(167,106115287646248),(168,132503030603816),(169,111230030742500362351812649),(172,97318524297256),(175,90718635196456),(177,1004423673719980172),(178,3813581254192924811505372718707514312801435652),(182,6287858970060813398005301656207382),(183,101717106917416),(185,5132058766349347999551104346144808),(186,96218475716648),(187,1585335795895246925),(188,127004801294376),(189,127005875298344),(193,140204713058461),(194,1585320400987480081),(196,1843400),(197,16711975012),(199,76473745677185419836924087),(200,560806444472314431148010424366628035960861),(201,15975119085003753037832),(202,14352044306644888641580),(204,101716034101288),(209,136902151184436),(211,10773132750418941878276),(212,2080894),(213,91820295004200),(214,100616522227752),(215,6789194543930004275240),(216,8560118009300832550952),(217,1026915284114505769),(218,9150449853405433364521),(219,8855486620552901754921),(220,9150666052579048063017),(221,9150449853403419287593),(224,9076829514694921470004),(228,4169428075403597389832),(232,139104932823166),(234,8892235973168259457064),(235,1117003217030078551),(236,1468229558850871302),(237,1540284404982276118),(240,1148554810351878184),(241,58488182004999253497139698105057427460),(243,9445602264932789157928),(244,16710942744),(245,11602063196714526653570982657240880483337656172585),(246,132503634845736),(247,15790984946377372188742),(249,101166076895284),(250,38386973855493774786355225),(252,16980353230),(260,8781695141206379520040),(261,33551602492314600683782188),(262,140754468184116),(264,900803498021822473),(265,1540278906820091926),(266,139104932306996),(267,9335174032860353331240),(268,103367843513969610435272711),(269,9335083920729994043432),(270,100616924201000),(271,11602052046341595020413236849569178392793551642652),(272,33854018585804027585839148),(273,1860040528415645746),(274,1148524018388074536),(275,9408924972660920164535),(276,8052730660229118212312928069328921),(277,10537312308),(278,3579082725450198794288),(279,4169459609948045950993),(280,12483674284),(282,1603336999258169389),(284,77078245480485829779923105),(286,2576135922632181341784726577864759),(287,6789194527429007564837),(289,626470506219255790949660500104),(291,110510717607976),(299,215),(300,1711436585126035507),(302,16107708528),(303,9408961009154386305064),(304,9445872497404247736480),(305,139104395731101),(306,144295842390971137499199812168315419279364),(307,38388006967749042118574128),(308,990898031430869125),(309,18777495616067495222860172621615841324),(310,1261055727171215367),(319,12953575596),(321,140200551833772),(326,106115355779217),(327,35561068079107432087209217391078809742),(329,9335137996364068692113),(330,9408924972109419585729),(331,9408924967160811806772),(332,132504104681649),(333,1842040974185340974),(334,1148550409084141728),(335,1031425481684066356),(336,869299194170900625),(337,9408924942419383951412),(338,8117513258868224868404),(339,12819292332),(340,1148513574035103796),(341,132503634845841),(342,76473819441645366543835308),(343,1148557008569901247),(344,1153060607593136300),(346,990887586070429841),(349,77380587498735597859897489),(350,1148557009911996468),(351,1031430430359216180),(352,12282388532),(353,12550823988),(354,12013690932),(357,17181941979),(358,8892321541560777023636),(363,140204713058535),(364,1148557009375445212),(365,1153061708514320556),(366,484582695740388723586099905649049239650345),(367,101167016476724),(368,101167016345652),(369,828760198978109492),(370,97867541938228),(371,101166076821556),(374,136352864862305),(375,15237402456538739040278),(379,38387453493360439627014169),(381,38387564200851428122222671),(382,855785096552431766),(386,2892073),(388,106115288719412),(390,136901614297140),(394,436899197472710678),(396,1261059024900792342),(398,101167016222772),(399,101715093651496),(401,141295700901952),(403,614085967448978313798688637076),(404,9408771827179080302737),(410,170428262178838),(416,15385147569556373078084),(417,38387896287284599256899625),(436,37480611379034499618013212),(447,38085074311363111413989420),(461,136902620348480),(471,3925075450783760369066426662858031348259635206),(482,628946386297930151885490462885),(483,1878056574447427625),(484,16107044928),(488,1540300897656692758),(495,125908712800453),(497,1026932878649892996),(501,767560909431251635498962485270),(505,983009019209995691254937231378),(506,1720444885033271343),(508,1035945575865442438),(513,76473745681695617339662520),(523,139103120875677),(524,168797668150216573936684183442075429158916),(525,3800452665380647936007),(526,15053020595190753755202),(528,102815344263220),(532,1040435979809603719),(533,109961632784437),(534,9798992004),(537,1265573624208392209),(539,114860939934234693262360653),(541,106115154288692),(548,139100570230836),(551,140204377366732),(560,2150175606465101724096830399414301),(584,72845344589573134576918664),(587,62870636581019528467644549),(610,1153058409375260724),(611,1040437629144195207),(620,563003285842878534),(631,945889557857517472536567668761),(642,139104060399773),(653,1585336894333083677),(656,869295895434543239),(661,58488547095799759462933123253595029532),(674,15436906723),(680,1121502421094473780),(694,463918594066161671),(698,1855551772463710237),(701,1855534175713697814),(703,138555108630581),(704,3468379729264097042452),(707,1148554810352066750),(713,101167352021044),(714,136901479923764),(726,2576175538225075449395465035399212),(728,423386195406520339),(739,309519165997544756919495245870),(742,15053101672080754704428),(749,14020097521898996146268),(754,1080994217999302828),(756,138554371768461),(763,4685936913318104653886),(765,71115989949248703876587916558055432221),(770,4990047229548098434626918186107015),(778,479164098140114835557433659434000065962004),(781,38387195238940657437827097),(783,101167351889972),(784,1835104),(785,1148524020133707828),(794,9335174032859749425204),(803,2039832),(805,138551887405109),(824,172881056634404904272801227465333502320657),(827,77380587620358628872486964),(834,106115154214964),(835,1153027619761291316),(846,2039915),(849,2398261396959851085841),(855,58488323989294119294436829104760209412),(862,391842307055493139),(863,225),(873,1153061708313116862),(874,101167016419380),(878,10330568524684251570193),(881,2039904),(884,14631420108),(886,1121500773101920308),(888,5172640921854877449831331848855574),(890,1121502422033801268),(898,1751936540138848260),(899,3481897),(901,17114554525),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,1148544912465666193),(908,226505905651804),(909,3449175),(910,3547445),(922,3449113),(924,3514649),(925,3547417),(929,3318043),(935,3350821),(936,1819512527936405533),(937,1445703312832929799),(938,9335174030110970650808),(942,1148554809747972148),(948,14942340130748496445506),(949,1819512527466643500),(950,1842030525603495980),(951,124826092304153396034289690),(952,1010196854899879905402200621122),(965,3547447),(966,2576145827663911225812140891185174),(972,1771072099553237975057),(979,3252549),(981,3252551),(985,3318087),(990,14610298737421724516418),(993,3800421130838347161625),(1000,3514711),(1005,9335174025162362724404),(1007,136354073264332),(1012,3514721),(1016,3416421),(1020,1441221704109383721),(1022,3449191),(1029,9408979013652660330548),(1031,8377244302933689243461209767206937),(1032,16711942240),(1035,34156213174254881468710950),(1036,3481969),(1041,38388006882169101574660118),(1042,1117003217700716560),(1043,138001058529332),(1045,8276163990502839726534314276036674),(1046,1265581320789745743),(1047,1121502422369468468),(1051,140754468831389),(1056,38388006967750141026107440),(1063,88514981232656),(1064,13209454080476500992079),(1065,12349235252),(1068,1148524020133584948),(1070,9408979012556504358964),(1071,4169459609949992255536),(1073,1445725305884565583),(1074,1540300898059345987),(1075,1819512527131099165),(1077,8892375604550803234868),(1078,2031841),(1079,2031712),(1081,990907380232396852),(1082,2251609936497299083896645445173292),(1084,616566985904869154411413684248),(1085,1040442027123286151),(1087,168797668150216573936684183444274720972806),(1089,900819986870902807),(1091,1044961019980709940),(1093,14832746653),(1095,1022594089789506730268404990039),(1100,1585329197751574557),(1102,307041169708493860410606764060),(1103,76473782543651415709163668),(1104,15385147566807594008612),(1108,1261030437598470149),(1111,13208377720165559361615),(1113,1022608598670229526448183894038),(1114,10920688686960707051525),(1119,1010265461698437987236542169117),(1120,14093884491596093415511),(1122,34154552665510234036535304),(1123,990879889489010821),(1125,423386195674996755),(1126,178125984538633),(1127,32644797613767974040444964),(1128,314470925933356879279032705049),(1130,122113314206249757130022941),(1132,53171412006152339592386521244270780445),(1145,1157562001888608320),(1151,122106193763037307189338165),(1159,1153031468723142672),(1166,10330568524685056909337),(1168,1148548762098589886),(1169,140754468946077),(1171,15089733919008555704326),(1185,140754603188444),(1189,1720444885033271358),(1192,3468379737509561810952),(1193,3383639),(1194,3383607),(1195,1139547610493157502),(1197,3416445),(1199,4612235516962065334364),(1200,4612235513113774637133),(1201,2039894),(1205,13023973324872827199510),(1206,12655038443398636167190),(1207,38388006895679900658098201),(1210,3383679),(1213,1148557009912430812),(1214,13577312604388260651025),(1219,16711680064),(1220,1572928),(1221,153),(1222,16711352344),(1223,9445633791779986137104),(1224,24),(1225,140204712886465),(1228,4686022494356415168604),(1229,38387896287281850679541840),(1230,32644797613767974040477737),(1235,3579091739247999860806),(1237,4169401061503622692881),(1239,1724948480633724969),(1244,3579082725447514112020),(1245,572019282264440880),(1247,140754468831411),(1249,262470492037476332793191841836),(1254,1085487370991116421),(1260,1540282755445891091),(1267,1441187619047596049),(1268,1032519373351505834276999733268),(1269,3383655),(1270,1720444883154198590),(1273,1010265462141191375150966825026),(1274,67798660490777699302040510613112242205),(1277,15237582613719651172374),(1284,3925084980185476490402000250748499459504652292),(1286,1783483730447679532),(1289,3449129),(1290,3023145),(1291,1661854653530554404),(1297,3813849425608848524208861547838532794844389398),(1298,120957017759891),(1299,13134545706772720951337),(1300,4686022487209388245054),(1307,34155733495824480477560849),(1308,1950094376940412945),(1309,314470321470415540720478142508),(1312,120407261946004),(1313,16913473660),(1317,16711598134),(1319,17047691390),(1321,3579091736498750930966),(1325,11437445226701668032534),(1326,13577366650332836921392),(1327,1585329197751713809),(1329,1787965337157812228),(1333,1080989268317282413),(1334,1261030437330010129),(1335,7748194942241286616875219410231340),(1341,6936898554770341732061924385153049),(1347,4169450602750603296816),(1349,1337624621243465764),(1351,1126035161940942995),(1352,15237582613718174720022),(1359,2287643984011888607240),(1363,1261038134985170951),(1366,2398355979149095649300),(1367,9445881522749135790263),(1370,9187564042126802657476),(1373,7674638264415596716168),(1374,14093884496544566927454),(1375,30527332525343722908581896),(1378,15237433991081509568534),(1381,123314603042287727034376258),(1388,9445881522749001294017),(1390,9445602264932588716177),(1393,121509860581509),(1399,32644723813277031559536645),(1406,10920981420936486133777),(1407,16712073328),(1410,4685968442362645954608),(1411,1612349146651205670),(1412,38388006895679900456771609),(1413,13577375657532561612848),(1414,9408965512751395758175),(1418,1116971876787560489),(1425,109961632784449),(1426,138551888150593),(1432,3023129),(1438,106115690905654),(1441,1080994217999040589),(1446,1153061709319962830),(1447,2031702),(1448,14942159953224739758086),(1450,62871559003799854209179781),(1457,13134644792563942072388),(1458,140204713058509),(1460,74961075566961964667256977),(1463,140204713017537),(1465,1153061705292841117),(1468,1540278906014343187),(1469,342311506240749574),(1473,11252991316006586122306),(1474,140203907358865),(1475,178126320082948),(1480,9408924972110560370878),(1481,19949194611138482535448580),(1485,10920927381589449711621),(1486,1265537886321950728),(1492,140204713058524),(1494,16644644960),(1496,140204713058477),(1499,16175145191),(1512,1117025213370474697),(1514,4686035998008270356542),(1522,1771072099553237975048),(1523,77078245480477032680317118),(1524,1585335794821341201),(1525,1585335794821480477),(1529,3579091732646768836616),(1531,49872359509706200636923921),(1534,38386973832963681350451225),(1535,31132238211059700178690070),(1540,9445881521099734130863),(1542,86),(1548,4612235516962065334301),(1549,1153060609002799277),(1550,1035950524204638342),(1557,13577312604388260847633),(1558,4169450602750603173905),(1564,120960977502356),(1569,9445854497302611009720),(1574,140204712665245),(1577,14093884491595489370191),(1579,38387896287284599861264464),(1580,1153061705292906653),(1581,1148557009912316094),(1583,1148555360644874433),(1585,1603340847884836900),(1588,563003285842878486),(1595,9076883578784056991945),(1596,9408884439714182586569),(1599,139105000063133),(1603,1441187619047546897),(1604,14093884498192558989367),(1611,93696436884977388666396697),(1613,67),(1617,1148518522240155798),(1624,1144046262788145329),(1626,8523251547150365376678),(1629,9408924972109151125670),(1637,15237433991081979469849),(1645,1261030437329993745),(1647,1026932878649892999),(1652,14093884498193632993367),(1660,1040432131183337622),(1662,131957302001805),(1664,138003474841748),(1670,1126004372998119581),(1675,1396163716931960851),(1681,1720444884026613847),(1684,124809335308436),(1685,193520556818509),(1686,136905304703000),(1688,1010265461440143036158426333250),(1694,8892402627796626940069),(1704,124807321968794),(1709,32040297760945562395926534),(1716,15237433991081509568537),(1717,103367843486942513972305945),(1720,13577366650333441073200),(1726,1842030526073315374),(1727,119688342114800850189107244),(1731,38387453493357689371549721),(1735,279807395833728110513388732462),(1741,15089828501747556081668),(1747,14905541226988472623148),(1750,1612345298024652847),(1759,17614360255194815450199064448174727207),(1761,115461676867485035196833886),(1769,140204713058533),(1772,98530332310453589293457414),(1782,1603338098971279396),(1785,1153061707239112815),(1802,136351724003460),(1807,140204713124060),(1814,1261055728110739476),(1818,3023169),(1819,9408979025202901713068),(1823,31133418946813199999688726),(1824,4169428084752130891798),(1825,13208377720165357772847),(1843,1585329197751697425),(1846,262474421489161483201370275844),(1853,16711745632),(1854,172881056005580874663032708443925809012742),(1855,38387453479834795660140561),(1860,4169459609949992132625),(1864,6088146206586530070661),(1865,1121524412534521910),(1867,9445881522749001294014),(1871,1085494517682479270),(1885,74961518311336082767323284),(1889,7342227527531808079880),(1895,140202699489480),(1904,38387564236863727164506116),(1918,15034032224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x385463b8ae30065 0xa6400281391aa2 0x5fc33f83890776 0x25d408c80488067) (w 0xd3c1b0865912a6 0x1a466d8abf0e62 0x12628f868d12c2 0x18043018ebb0461)) (q (w 0x2f4409c85e90c92 0x2edc520815702ba 0xd84110404b8072 0x2f544cc8455069e) (w 0x36c02584f11116 0xba430c89370092 0x24a401b817f0aca 0x147c1b188970072))) (q (q (w 0x24fc11389410d1a 0x95c48c8877011a 0x340118913176e 0x364022800111e2) (w 0x344898363112e 0x8c046893f0002 0x3b0a022c2571232 0x35442bc80ff00d2)) (q (w 0x18e4002885b0272 0xcc02282b30532 0xd8c44b867f0712 0x2edc11389410a3e) (w 0x246443b808d127e 0x34011803704ae 0x2eb400088f11226 0x1b6c55740059226)))) (q (q (q (w 0x8e1c98d0c801b 0xce5b2844f05b1 0xde44b83550009 0x14440eb82d91281) (w 0xd5c28b8919127e 0x95c0008913006e 0x17342a54045800a 0x348c16785f91afa)) (q (w 0x1fb429b889d0446 0x1cc439d87f112ea 0x4ac23d847f0e66 0x1261a9854117e6) (w 0x216c027c15116d1 0x18645f9804908ee 0x244c01c8929008a 0x24dc0a180d90002))) (q (q (w 0x186c47180371202 0x246449f808d125e 0x12643b800504ae 0x13744f68e7d0185) (w 0x8646958537113a 0x20b44a989750fda 0x24dc48087310e76 0x17e473f40598286)) (q (w 0x298c3888a0d1b4e 0x124c027406580ca 0x494083806510b6 0x244c000804900b2) (w 0xd1c1a980450b62 0xdc480893701b2 0x234497861b11c6 0x1412b8919127e))))) (q (q (q (q (w 0x370c011404990ee 0x231c5b48e150556 0x216c426849302fa 0x6ec0cf86a300b6) (w 0x186c47180d90092 0x14441d089371202 0xe4494892f006e 0x142d880011226)) (q (w 0x246449f808d10ee 0x2502011c04504ae 0x144400080231752 0x244c5d68037127e) (w 0x34c2011c00506ae 0x254c3f6892703b6 0x1cc439d882d07d2 0x42024c12912a2))) (q (q (w 0x5ac520401187de 0x1f7c20b83fb00ba 0x10b470a81ad0022 0x4606c83d507b6) (w 0xebc5c380890445 0x1fc43f4853b0a6e 0x1e6c3ce87a310c6 0x1ebc083854101be)) (q (w 0x192027c0e51b36 0x12dc25180c300c2 0x24dc480805f0022 0x9e442d40118a22) (w 0x369c12583a5056a 0x13c5318711141a 0xd1c0088049020e 0x11449b890106a6)))) (q (q (q (w 0x24a406f80e501b6 0x144400089130072 0x186c47180370046 0x95c48c808d125e) (w 0x4643b80051282 0x8646958b7b144d 0x16c3e987ed0fee 0x44024c0df033e)) (q (w 0x24dc480808d125e 0x8c01c8929008a 0x24644a080011226 0x15fc002887704ae) (w 0x464898bad000a 0xdc00085110065 0x1354002857f0022 0x48411840019226))) (q (q (w 0xa542278b90800b 0x1a9c0f540118722 0xce28882b48047 0x6c0f4810911b9) (w 0x2944418868806f 0x223c0968718808b 0xd54473404f80fe 0x42158a4280b3)) (q (w 0x235c398891c80b7 0x263a022c869008a 0xc4c44787e114be 0x2444022851f0dde) (w 0x222402c801b1216 0x241c48b800112c6 0x135c000404580b6 0x7e2022c04500b3)))))) (q (q (q (q (q (w 0xe744a1805d9d2e 0x74c3b4886680c3 0x25543f682f11132 0x1cc439d83151c82) (w 0x19615b891d0212 0x2224032806111ad 0x2434485891110d2 0x1b64339801b11ee)) (q (w 0x1640008963008a 0x2022c05b120e 0x294398405989a6 0x164022405b824a) (w 0x366c53189f4808b 0x16644c81070206 0x1c44033819d1189 0x16c2d8810711fe))) (q (q (w 0x133c00040618a3e 0x2fa022c04500cb 0x24c447686ef0296 0x28c4cd406b8036) (w 0x98435981870d16 0x245428f85110dde 0x2fa03dc963120e 0x1ac0a5807b11e6)) (q (w 0x134c000804511ce 0xaec42a406b8002 0xdc05c8a3706d6 0x5fc130831311ba) (w 0x313434589330a3e 0x7a428886ef1246 0x11400d891b1262 0xde000806b12c6)))) (q (q (q (w 0x241c48b88d111ad 0x63c0db868880f7 0x313432e807b0626 0x6c28886ef1246) (w 0x1ac4b18045122a 0x135c43480370002 0x426988e70002 0x134c48540378792)) (q (w 0x5ca03dc01b00d7 0x87c24e807101fe 0x1f8410d85371a56 0x50c744888f10aa) (w 0x186c46b851f0bda 0x13a038c90d11ee 0x504038404f8a3e 0x19e40a4804f1212))) (q (q (w 0x186c46b88f7121a 0x245a027c07b120e 0x11402785111c3e 0x245401b800112c6) (w 0x13e4c8800109a6 0x2c2c5bd835305b9 0x11f41ba836f04da 0x1cc43f7881301be)) (q (w 0x29402d885f160a 0x74414485ed0a3e 0x230202dc07b0a22 0x249c0c98acb109a) (w 0x217c0838061023e 0x186144851f0bda 0xf0c43287d103dd 0xa2428f89bb00c2))))) (q (q (q (q (w 0x144403d805b03a2 0x13c0008963008a 0xde0008a43006e 0x264401b88110001) (w 0x13e2958536806f 0x133c000803715fd 0x1b9405f40378002 0x1864b1800080b7)) (q (w 0x10b4038c1ad0a41 0x1b4086408181b2 0x242a036c13d04d2 0x39b2041c0010036) (w 0x4246b5802103b6 0x8628f89d9056e 0x235c06c806d0101 0x10dc52f88550042))) (q (q (w 0x1c744ad871b0fd2 0x2114423884b0e76 0x33a40a5890d109a 0x17b4346851f11ce) (w 0x1140008083120e 0x4269803700c2 0x52c02d89168043 0x4022802111ce)) (q (w 0xda010c00109a6 0x134c488802106ae 0xa345b940218002 0x296c3c3881902a6) (w 0xc4c2f588d70212 0xe4434f8c590da6 0x245c28b8c5f0dca 0xd5c473405b8a3e)))) (q (q (q (w 0x18a02dc05b00db 0x22d473640238046 0x9dc39b85b10e0e 0x270c6df804d124e) (w 0x1361f383e9083a 0x1714543827116e5 0xee2031c4f708fa 0x235c59e817f0626)) (q (w 0x18c0268c690212 0x243401189170dca 0xf9c1b0834f11ee 0x28c0e4404d80b6) (w 0x18c06689c30422 0x1fc01189170dca 0x23dc486811d09b2 0x1343e188d70626))) (q (q (w 0x1b402d834f06c2 0xdc02280010106 0x4269802100c2 0x457f80011022) (w 0x8600084cf1322 0x1a22011c67304bd 0x2b1201bc6790292 0x147c4a9805314f6)) (q (w 0x18640878988808b 0x2042026c0010042 0x1e2c3e8884d09de 0x1340008c970f12) (w 0x293c000405b80c2 0xd540c1888880c7 0x8403184d31486 0x16e02d8001009a))))))) (q (q (q (q (q (q (w 0x16e02d83570099 0x19402d8a4b0001 0x8408d803700b7 0x1bac52140378002) (w 0xd5c0008021006e 0x1ec0004037809a 0x1ba41ef8ab480c7 0x4375883680cb)) (q (w 0x242444480210ba2 0x152036c00109a6 0x12428886bd13d2 0x134c0368889033e) (w 0x18c00080210dd6 0xdc02683550a3e 0x41ab8a4300c2 0xf1c47e4049809a))) (q (q (w 0x23dc43280390f96 0x15434e804880ab 0x40108061006e 0xdc3718000806f) (w 0x192a01bc001149e 0x642c386e916ca 0x1b84269804d073a 0x84000805b006e)) (q (w 0x662018c428003 0x12000c0011321 0x182c49040058276 0x123c049402198f2) (w 0x1260ac8aba806f 0x1c2c0be8033006e 0x2d54216403380fa 0x1360c082b3017a)))) (q (q (q (w 0x2d54216806f0139 0x1ba202ac037051a 0x13202dc0210e16 0x13dc3b8404d8926) (w 0x1dbc4ec813080c3 0x254c28c849d0d1e 0x1b60818a6280c7 0x20652080090dd1)) (q (w 0x2a1c1ac834908c1 0x1ce427c85fa8107 0x2160848e2d1372 0x24dc11480410f79) (w 0x2b2020c51f1202 0xac3aa40899486 0x15a046c0010282 0x13c43ed40578002))) (q (q (w 0x235c30d82f711ce 0x244448589070bda 0x134c02b80010036 0x258c4c88141011a) (w 0x15e04480ad099e 0x242c483861b11ad 0x13140d18989011b 0xe437585990032)) (q (w 0x6600084cf0036 0x24e30d88d10791 0x243403f888f0321 0x2624444891111ee) (w 0xc3431a844909a6 0x24c28f8a4b0cf2 0x9b4357407f8002 0x1cc43f088cb1152))))) (q (q (q (q (w 0x2434224888f1112 0x167c186891111ee 0x151c049807f1d26 0x6c03580010a3e) (w 0x26e145879880ff 0x64267807f1021 0x2b44b1899100ae 0x374c48b40198112)) (q (w 0x5044ab40578072 0x25ea03fc0010056 0x3a5c76781f90bba 0x19cc09a836b18b6) (w 0xabc02e409d8db2 0x1b6404e88e71326 0x134c48b89110ce6 0x15e03f80570212))) (q (q (w 0x134c48b82bd11ad 0x15c035405d8002 0x264400c801b00ba 0x6605689630112) (w 0xa3a02bc98b10ed 0x2841948111002e 0x1c2c04080370a5a 0x41c8822b030e)) (q (w 0xb1407682e2802f 0x40a781f280bb 0x206336886a80ff 0x376202ec00100b9) (w 0x127c68b8b790426 0x42464d87ab14c6 0x9b413286148113 0x2765f588991152)))) (q (q (q (w 0x204000822b000d 0x1e00080ad0b32 0xb6c604866500c9 0x1b8438580070552) (w 0x2b2003c001015a 0x191c056406592c6 0x50404c88868103 0x28600080ad0056)) (q (w 0x133c051c4d30119 0x194056801b1322 0x1a940038b248157 0xe448b86730032) (w 0xc2003c0ad0156 0x1f84409853706b6 0x171c14481cd1ad2 0x424720813506e2))) (q (q (w 0x2ae14d80608063 0x2ac543829b1595 0x4d463483710b8e 0x1f0c14483e70696) (w 0x134c488890d120e 0x2b464d8019099e 0x1944c881090142 0x2b400d806b000e)) (q (w 0x28652580ac800f 0xe41cd4007800e 0xe600380ad0c32 0x2224022851f0ae9) (w 0x239c0118551122e 0x20408480070032 0x2b4269809900ca 0x6c269890b0002)))))) (q (q (q (q (q (w 0x134c0564023815a 0x1b9404d890e8133 0x26447389170346 0x2b40e683c90126) (w 0x1940408109000e 0x1e00080230072 0x6c00380991215 0x26473d4007815a)) (q (w 0x1e0508007015a 0x8e000822b0c3d 0x10b201cc6a5164a 0xe2032c1130dda) (w 0x1c056830d0132 0x70200cc0010032 0x6447382bf00ca 0xb0414f86790132))) (q (q (w 0x400380ad061a 0x66000802c800f 0xb6000817d014d 0x2bf201cc4330db9) (w 0x10b2032ce67060a 0xb7a03bc06f00ee 0x417140818002 0x26600082e08127)) (q (w 0xc2204dc0010345 0x417240a18002 0x2b600082e6814f 0x3b2058c0010455) (w 0x407d40b78002 0x2f600082c48173 0xb02061c001034d 0x416140cd8002)))) (q (q (q (w 0x38e000859281bf 0x187a072c0010b29 0x431140eb8002 0x3de000867681db) (w 0x1a1207dc001104d 0x434341058002 0x4460008368821b 0x2e4a089c001052d)) (q (w 0x436a41198002 0x49e00086ec823f 0x1bd2095c0010639 0x4151412d8002) (w 0x4ce00082a48263 0x1d7209ac0010419 0x415441418002 0x52e000880a8293))) (q (q (w 0x8520a6c0010579 0x407941518002 0x54e000882e81e7 0x21620aac00110a5) (w 0x442e41578002 0xe000800282b3 0x34201ec0010079 0x450440d18002)) (q (w 0x59e000855082bb 0x21ca08bc001022d 0x4064416b8002 0x5c6000843a8193) (w 0xc320b9c0010891 0x431a41838002 0x6360008420830f 0xc7a015c0010055))))) (q (q (q (q (w 0x4048418f8002 0x53e000814e8123 0x57a03cc00100f1 0x40b7415f8002) (w 0x4de000813682df 0x79a078c00101e1 0x411241918002 0x676000821c8327)) (q (w 0x9204ac0010129 0x407a40258002 0x3d606f82308003 0x67e14082770ed5) (w 0x68e0348b9d19b5 0x4ae0aa812b0859 0x2de05b80b90859 0x24e05c815f0125))) (q (q (w 0xa9c17e81ad0255 0x6960b780cd033a 0x14ec1d280af0251 0x2a444b5879b0e62) (w 0x9fc1da40af86e6 0x8c409d81a782fe 0x1bcc2f2413b81be 0x6ee00386b30d6a)) (q (w 0x6ba059c14f0165 0x4860a78121026e 0x6be09f86f30321 0x10b40dec15f0159) (w 0x1cc0ba80b2837f 0x1bec09f81a68167 0x6f205fc0bf026e 0x1fa0bac42d0172)))) (q (q (q (w 0x6fa05fc14f017e 0x5540ba41a782aa 0x17644df808082ab 0x1bcc0d7827f026e) (w 0x2cc1184081829e 0x47c0d3813701be 0x2ce0a780b100fe 0x21da0bac0071251)) (q (w 0x3d408f418f831e 0x2560a2812f012a 0x34ac1e884591705 0x25ac4b6853b0522) (w 0xdcc057823704a2 0x24dc4788bfd1b0e 0x15c0848c9b0a3e 0x6b40aa40af981a))) (q (q (w 0x38540d240f582de 0x238c0b780cd0126 0x24bc1538cb4825f 0x2be057812e828b) (w 0xd7444b816f0045 0x2622011c8f111c6 0x3034174801b0146 0x21e2097c0af1322)) (q (w 0x34b4015811b09ae 0x262433c80a28237 0x6c0158a43042e 0xa9c17f40a3981a) (w 0x33433c80f5033a 0xac05188e1034b 0x28e057812f0236 0xac08f80cd11ad)))))))) (q (q (q (q (q (q (q (w 0x261c2698b2309a6 0x28e09780a3015e 0x7d43988319112d 0x23c449f8a9102e6) (w 0x147c1748109036a 0xfcc3de40af823a 0x2c12027cd2b009e 0x10242f58243162a)) (q (w 0x1ba45e88d011a7a 0x17641e2850518fe 0x216a08dc5110d72 0x12f424b87d31472) (w 0x104437483e508da 0x31fc5e885d70c82 0x5ac6808c390936 0x46c0d9803b005e))) (q (q (w 0x1c28881350a3e 0x6cc11981108237 0x3340538143126e 0x4644a8412f800e) (w 0x104403486a307ca 0x30e40be8bd110b6 0x7401d8001005e 0x46c1ba836f025e)) (q (w 0x147c20d85651202 0x29c0cb85110286 0x340463f4001819a 0x1444000863b080e) (w 0x90c42d4001826a 0x28a437484090ce2 0x1ad434586991a02 0x147c35c85d9078a)))) (q (q (q (w 0x269a08dc901126e 0x10441f2804109f2 0x30e424d8bd10bee 0x6cc01d802f02d6) (w 0x1c2b2851f0236 0x1062038d00805f 0x10435a863b0d65 0xd246bf402f805e)) (q (w 0xbc278804181f2 0x24dc1ac851f0452 0xdd41b78a0c805f 0x29c1ac802f01f3) (w 0x147c00088970452 0x2c12000c0cd126e 0xd2451d8a0d04e6 0x10428f84f909ea))) (q (q (w 0xd6407c83590a3e 0x405888970452 0x649b89010a3e 0x30e42eb8c77001d) (w 0xec0b58c7f1a52 0x163c33f81b3055a 0x1c06680a70a22 0x31dc19386e8801f)) (q (w 0x141463f86650cce 0x19fc288800f0bb2 0x1fa44f6804e801f 0x1e8c43189750e6a) (w 0x28343fc879b0f3e 0xd6428f88cb0692 0x147c114835901f2 0x24ba017c9371202))))) (q (q (q (q (w 0x47425c8001001e 0x303401788970162 0x12e449f88e309b6 0x23c449d8c0d023a) (w 0x28c6068057015e 0x1954065854e8003 0x65c53184bd00ce 0x9b44ec853b08ae)) (q (w 0x1fa44e180a7141a 0x1a9c39d87f10e36 0x211c42584f30696 0x252c5ea884d108a) (w 0x1a341ad851f12c2 0x14dc03187e0801f 0xee28f8a3b0b5a 0x9b4529801d00d9))) (q (q (w 0x20b422e8459085a 0xec4978a6f0852 0xd6c4b0890119d2 0xd744b788e3019a) (w 0x1c346851f1252 0x10b443d892e8077 0x11ec00e885110b6 0x14dc29d871100c2)) (q (w 0x1ff43f4826d13b2 0x211c425873b0e36 0x1d0c06c803b109a 0xdbc6d38a0d0eda) (w 0x24dc480800f06d6 0x25bc47180cd06b6 0x24a41ae88970162 0xfd2007c0070a3e)))) (q (q (q (w 0x3c489401d935e 0x23c4606851f003a 0x600080a31322 0xba4046400f8c8e) (w 0x60c075401d981a 0x306c0d980e48077 0x235c01d80b90966 0x245448880070dd6)) (q (w 0x28c00784d3003a 0x764c480010036 0x2c8a020c96f11ad 0x1040668183023e) (w 0x4606800f09a6 0x60008987003a 0x78a007c081127d 0x232c18a858101c2))) (q (q (w 0x1143e187e10212 0x24dc44b892f039a 0x42428f893f04c6 0x216a00ec98b10ee) (w 0x1cc436e893f0526 0x42400e858f1166 0x764c588770a3e 0x24fc37980c90219)) (q (w 0x3c00e88e30142 0x244c606800104ba 0xccc1b28874801f 0x25845ea89990116) (w 0x1a3428f84fb062a 0x225c05984da803b 0x24dc494801d1276 0x12e464d80570212)))))) (q (q (q (q (q (w 0x40078c0d1316 0x7540aa4041800e 0x136c0a7825d11c6 0x44c584b90082) (w 0x8f44af4041981a 0x1a3428f896118d2 0x114398404f9936 0x12c42d892f0dba)) (q (w 0x42451282cd009a 0x13a022c0b102fe 0x114278888b08aa 0x225c28f88230d4a) (w 0x42449b8929003a 0x24ec26d80071936 0x44c584b900ae 0x106020800f181a))) (q (q (w 0x2f5419983650415 0x5c444b84fb1332 0x1a34020893711c6 0x41d0851f001e) (w 0x4dc056400f981a 0x4087800e8083 0x2ff43c68d868003 0x4606851f0212)) (q (w 0x23c44c8800f86e6 0xac41258750808b 0x146c29b876909e2 0x223c17d847d0fc2) (w 0x6740b7851f0016 0x240449b8897028a 0x24fc09a80f5033a 0x430c870102de)))) (q (q (q (w 0x23c40ba80cd0d72 0x2e606804511c6 0x24fc09a802f112d 0x1c04478800b00ae) (w 0x303435c80010c32 0x1d426a83e28017 0x19bc278885b01e6 0x34c2ed8a5f01e2)) (q (w 0x212c44b895b0fd2 0x23c4644835d108a 0x147c43b8175031e 0x25bc478402f800e) (w 0x2c0008c0d005e 0x11608f8896805f 0x8e005802f0045 0x270c2f984791081))) (q (q (w 0x258408a835b0696 0x240449b88f10512 0x8c0ba85bf0686 0x1a340008c0d0a3e) (w 0x3c4c3400b8016 0x62a007c00b1322 0x69446b4023800e 0x2c007802b09a6)) (q (w 0x1e41b58b04805f 0xec48580b90bda 0x134c473828911ae 0x303428f800f005e) (w 0x2e005801b0002 0x37b2007c4d3036d 0x211c3fe8b07047e 0x17b428f8035157a))))) (q (q (q (q (w 0x48a017c0a50fde 0x4f401780fd119a 0x297c3de885b0f4e 0x1f8403984f109f2) (w 0x29448982f70e62 0x55428f85ed05f6 0x42418a89371202 0xbe0a78173112e)) (q (w 0x107c34d84f10375 0x17ac658800505ee 0x1cc10481b10242 0x5e40a786b9028e) (w 0x1864017892f1226 0x238a002c14f02aa 0x24fc0aa800500e2 0x4606887702ea))) (q (q (w 0x16005814f1316 0x290c37784d3121d 0x147c05287e114be 0x1ac4c88109029e) (w 0x674068402f8036 0x3dc26988d701ea 0x1c0a78a430dde 0x18646068005005e)) (q (w 0x2bba002c00b0002 0x19546c787b3033e 0xde40e581d91dc2 0x35ac25f810b18a6) (w 0x25d44fd80531ad2 0x424468851f12a6 0x7c357402f9936 0xbc39887e1154e)))) (q (q (q (w 0x42428f88cb062a 0x290402a402f9936 0x2c42888019144a 0x60449b802f112e) (w 0x147c0848a3710b6 0x14000893f09b6 0x262c43b84b902ea 0x104200ccc0d0016)) (q (w 0x216c23b806f096a 0xf943f08a5f0a76 0x1594023888f0372 0xbe00386190a3e) (w 0x244a01ac0a1098d 0x4ac01a892f005e 0x238c06680a1020a 0x460681750032))) (q (q (w 0x61a00cc0050016 0x290c37780f7001e 0x1400c801b0136 0x1c00580010c32) (w 0x7405f8896800b 0x1a9435c89371252 0x303400280570212 0x66003800b1936)) (q (w 0x63409c8e910365 0x225c05883bb051a 0x216c00e884f15ba 0x28dc1b58175126e) (w 0x42464d80191612 0x1ae437d83a10a3e 0x1402b86190d4a 0x1c60680010016))))))) (q (q (q (q (q (q (w 0x5c460c88968033 0x640ba85bf11c6 0x2c0008c0d0a3e 0x4a00cc0050d1a) (w 0x20cc240882b046e 0x39c0528c5704ce 0x1a3428f88931122 0x4ea009c5bf1936)) (q (w 0x4c0b3811f026e 0x147c01185bf1832 0x2644084801b0d1a 0xa82009c3a10136) (w 0x215c448811f01be 0x2c2451b801d06d6 0x4c4688925125a 0x6c28f8c9b0212))) (q (q (w 0x4e003809b1322 0x222200ec1711495 0x16fc60c801d09a6 0x4c346851f0046) (w 0x460680050032 0x21b4000c6210016 0x2e1ae8044800b 0x600084cf0009)) (q (w 0x60c06681270255 0x1c3c3a380c2800b 0x666ad82ee8027 0x2ea200ec007113d) (w 0x1b6c5d882db03f2 0xbe00089410047 0x44420c82331685 0x49400f81db1c86)))) (q (q (q (w 0x1cec4a989eb066a 0x30ac40f88130f16 0x31fc42d85bd185a 0x150444b80b10066) (w 0x39044a08697126e 0xbc49d856d0212 0x238c5a7893f02ea 0x40038c9b00ae)) (q (w 0x2d4423e80848067 0x57201ac8d511b2 0x7c022c89901ba 0x1e8c39a87e9024a) (w 0xcc18a80350f3e 0x24dc64d8e410ada 0x24fc017893b0212 0x2eb45a7805711c6))) (q (q (w 0x1c0be814a805f 0xbe01789128067 0x2282023c37113cd 0x11fc3f189b9004a) (w 0x1843a385c917d2 0xd6c14d81951386 0x11ec71f402586e2 0x42402180250a3a)) (q (w 0x21c0248148804b 0x216c412817d006e 0x31a41a5870b004a 0x5d464d84cd123e) (w 0x4244a08937005e 0x45a788e300ae 0xbe489802f01aa 0x2dc21680fb151d))))) (q (q (q (q (w 0x4dc07140498cfa 0x1240d682ff0506 0x19f40b780cd0126 0x151401789410093) (w 0xbe00380010aca 0x32ec74f888b0265 0x12c0cc80a68097 0x2ec05880bd094a)) (q (w 0x7b42f480ee809b 0xf6c4e6818d007a 0x134123842d02be 0xf600380b10176) (w 0xdc04f80870291 0x6ac025404d80fa 0x2ec12384a500ba 0x1c2c16b803d012a))) (q (q (w 0x24bc011893f01aa 0xf60008941005e 0xf402b811d05d9 0x297c40787e0807b) (w 0x10c41ea80151a52 0xdc4010805b1116 0xd2c634804306d6 0x24dc1d0893f0e06)) (q (w 0x42429889410cf6 0x5600080b11276 0x3a411885e300b5 0x56c0b1813902c2) (w 0x7463f851119fa 0x13442d80150d2e 0x25041d0870b0162 0x2d3c02b803d0a62)))) (q (q (q (w 0x24bc0a38c9b11c6 0x560008007005e 0x760848ccb0af5 0x1e2c39d89531445) (w 0x10e08487ed0fc2 0x1db2025c75310fd 0xdb402188bf06b2 0x21200ec01d06e2)) (q (w 0x14cc28e88d90096 0x42418a84f9003a 0x10c1b88cca803b 0x10a025c5370fc2) (w 0x13629e822d04f6 0x23643cd87530031 0x42418a804d08fa 0x1d4200cc04b0a3a))) (q (q (w 0xdc402188990ed2 0x74025851d0032 0x225c18a80b50d4a 0xbc49b8913002a) (w 0x15c01e893b0212 0x2eb464d88e3169e 0xe7465a40159226 0x2504497803d82f6)) (q (w 0xbc00a80cd02de 0xbe26b80158002 0xac0f080411c6d 0x263400a4041800e) (w 0x8c404b84b6809b 0x26409b866f01be 0x19cc01580fb015a 0xbe017804c809f)))))) (q (q (q (q (q (w 0x1360008a4f0029 0x1b644a184b30081 0x5402684d3122a 0x2466f804e8083) (w 0x2c401584d302aa 0x222442a800702fa 0x4541a5835d004a 0x243464d84cb120a)) (q (w 0x6c485890914d6 0x784269802f11ae 0x10400a802b009a 0x542698e7b000e) (w 0x9600081a88013 0x5400d85450092 0x2502004c0070012 0x35c63140158002))) (q (q (w 0xbe2df8b63115e 0x1061b2825907d5 0x4fc37383910321 0x5400483c911e2) (w 0x2d3407b8ad8809b 0x53c00a8323127e 0x4003800911e2 0x23c40c98014809f)) (q (w 0xc09140538012 0x2a1c382873b04fa 0x2b2c01f80db0fda 0x1d3c0aa80ad13e6) (w 0x65c06180130e8e 0x22841a883650052 0x16fc08a84fb0682 0x6041c883b48007)))) (q (q (q (w 0x54733885b027a 0x13ec00488f1029e 0x4c00187e28027 0x4240278053112e) (w 0x244c0a784c91232 0x24a402b88f111c6 0x240268619126e 0x2a2009c0071936)) (q (w 0x47c03f8669026e 0x4c4374029829e 0x5bc066803c8027 0xf42a28048807b) (w 0x4e00380150026 0x24473801589a6 0x400a89168013 0x264c2598090807b))) (q (q (w 0x2400986730056 0x37c014403f800e 0x1b94339802b023e 0x4a014c0130012) (w 0x2422024c009021e 0x243a026c007002a 0x13ec00187e31cce 0x243448a88890212)) (q (w 0x235c4348907120a 0x326c37280151316 0x4c01580090996 0x13401e8029007e) (w 0x33c21640038092 0x3b40ab812d02a6 0xc0098009019a 0xe00984cf007a))))) (q (q (q (q (w 0x7341798dad02d9 0x262004c0030002 0x1dc0164013817a 0xa1c3cc40158926) (w 0x17c01640298006 0x42436e812910b6 0x6144e1402b8006 0xd2c5f4804706b6)) (q (w 0x1ce43d1810918d2 0x2da201ec73b0fda 0xf442d81310026 0x2c43858bd10056) (w 0x134c011893f126e 0x6d4011893f01aa 0x134c64d811d0742 0xc4c88025181a))) (q (q (w 0x1b745c2885a8027 0x264401284d311e2 0x172c4ce402b8006 0x24bc2a08009046a) (w 0x27ac011893f0022 0x1ccc39887f112aa 0x42400988f10056 0x24a449b8991181a)) (q (w 0x1c001802509a6 0x24ea004c4d311c6 0x3bf4004801189a6 0xf54246808e8013) (w 0x8402d81491116 0xe74066858f19f2 0x134c006893e8027 0x24ec0a6893c801b)))) (q (q (q (w 0x1504545400d801a 0x9c0e2892f03fa 0x46465180130342 0x9b45368cdb01fe) (w 0x50c4808929019a 0x36400a885b00d2 0x4e003800309a6 0xdfc0cb825303f9)) (q (w 0x321c1ad834b014e 0x1cdc39c87070f46 0x216c03482870026 0xba405880d9002a) (w 0x24dc4c88c0d019a 0xc012800d09a6 0x3426980d50002 0xe74002400d804a))) (q (q (w 0x240068010800b 0x44c0b4829c801b 0x134c47880a101da 0x94004800d0792) (w 0xb424880c48013 0x2a7a006c17d0262 0x30340848be50746 0x1c2c00640118006)) (q (w 0x8c008805f164a 0x4240e6802910aa 0x26441cd8c0d11ae 0x2444012891300f6) (w 0x244c00280030012 0x1334002c0250012 0x240c480048013 0x189471a88d8800b))))))))) (q (q (q (q (q (q (w 0x10c6c785eb1132 0xdac1b8836d0dae 0xa2449780190cf6 0x145c08483151252) (w 0x303449b804b0a3a 0x1ef2004c003000e 0x25544a988990112 0xdc4033879b0086)) (q (w 0x15b45ff8be5006a 0x12c28e8009039a 0x5cc44b801d062a 0x24dc0da893f0d2e) (w 0x47464d82890742 0x134c0018c0d0212 0x145c6f988168013 0x2ffc018854106d6))) (q (q (w 0x4241a58289039a 0x3600185bf181a 0x1ba430580fb0d99 0x2a008c67b089e) (w 0x4428783270cde 0x2c4385800d125e 0x6d4381835d112e 0x326c1d086191252)) (q (w 0x31a435284b9023a 0xc6068109000a 0x9ac543400b800e 0x24269800a801b) (w 0x264c88005004a 0x222428b801d0095 0x42448a81510de2 0x242c4868909181a)))) (q (q (q (w 0x2e00380030036 0x233c055819b0019 0xdb40058a6b18d2 0x242c7208bff06e2) (w 0x242448689130036 0x326c14486190012 0x30340848005004a 0x2600380031322)) (q (w 0x238a006c4d3127d 0x4677e800909a6 0x4e1178b0d1355 0x2ab200ac33306fd) (w 0x9b444b8059008a 0x1cd43f480331736 0x1e7c3d1885b1426 0x1414483a50026))) (q (q (w 0x240449489370d2e 0x2fda009c0070006 0x31fc053885b0b7a 0xc34b80b10066) (w 0xd640e480148033 0x247c42d80690902 0x40018897126e 0x30745f383f8802b)) (q (w 0x1dc01b86050822 0x2a3c25184a9002a 0x15942a281b902b2 0xba434b84b90c32) (w 0x247c00c839d0cfa 0x1c00180cd029a 0x3843f4815c802b 0x80c0d184f90ebe))))) (q (q (q (q (w 0x41c65181c500ca 0x1414480ff0206 0x760018069019a 0x94c1998d8f0105) (w 0x28dc01485190a3a 0x141448481003a 0x2854312401d8006 0x16f412d825303fe)) (q (w 0x29c080837f032e 0xe8430c833306b2 0x7e400080030512 0x2dc00e885b0e2a) (w 0x225c00a892f0852 0x24041ce80130032 0x53448f89371252 0x4417480cd0cfa))) (q (q (w 0x140128c0d001a 0x235a006c0071322 0x244c48a800b029a 0x1400688f7120e) (w 0x592005c0251322 0x9b452e8177005e 0x1cd440c87e91736 0x254c4f587f11426)) (q (w 0x1e743cf87a10f46 0x16fc60681150f36 0x35c2006c003000a 0x65c12d8253142e) (w 0xccc1ad80a706fe 0x225c058800d074a 0x24dc494890106ba 0xba4002800b0512)))) (q (q (q (w 0x40018991019a 0x3bf400884d3000e 0x241c00488d6801b 0x2c8c058803b001a) (w 0x1afc005800d1226 0x1b4c1d480f68013 0x31c23884730472 0x216c01b80770182)) (q (w 0x90427881170072 0x2d340288cfd048a 0xb2c5b789930d2e 0x247c4898323127e) (w 0x303447888e31282 0x15c00480050c32 0x2e0008003000e 0x2840d481570255))) (q (q (w 0x2c006c0cd11e2 0x25f2005c0010012 0x4600186dd1662 0x23c425c8017112d) (w 0x47448989410012 0x24a42df801110b6 0x1c002805711c6 0x7ec52e40118002)) (q (w 0x1c4c45088191596 0x27406e87e30fce 0x4a4136801f024a 0xc2df811509f6) (w 0x256c4aa80408027 0x13ec00987330e62 0x238c2df81090022 0x303448f89371252)))))) (q (w 0x15c00480051936 0x3400380010016 0x244c26680010012 0x2600489888003) (w 0x1430c800f0281 0x1c00080090036 0x250006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h36 h44 h52 h58 h59 h64 h79 h106 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3791,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1013 u28 28) u52 52),(R u108 Z1853 108),Z2838⟩,⟨⟨Z189,Z3944,Z189,Z189⟩,Z1195,Z2031,(R u121 Z3041 121)⟩,⟨⟨Z515,(R Z4097 u60 60),Z515,Z515⟩,Z1390,(R u106 Z2361 106),Z3315⟩,⟨(R u79 Z811 79),Z1580,Z2645,Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z2875⟩,⟨⟨(R u79 Z335 79),Z3992,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1219,(R u57 Z2083 57),(R u121 Z3150 121)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4139,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1435,Z2390,Z3351⟩,⟨Z899,Z1606,Z2688,Z3617⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u37 Z1915 37),Z2900⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,(R u121 Z1265 121),(R (R Z2194 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z669 u69 69),(R Z4166 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1490 85),(R u57 Z2490 57),Z3446⟩,⟨Z932,(R u37 (R u1 Z1666 1) 37),Z2765,Z3668⟩⟩,⟨⟨⟨Z146,Z3922,Z146,Z146⟩,(R u85 Z1157 85),(R u101 Z1985 101),(R u121 Z2937 121)⟩,⟨⟨Z470,Z4061,Z470,Z470⟩,(R (R Z1337 u94 94) u122 122),(R u37 Z2281 37),Z3295⟩,⟨(R u79 Z753 79),(R u30 Z1518 30),(R Z2592 u122 122),Z3515⟩,⟨Z969,(R u106 Z1758 106),Z2798,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,(R u108 Z1859 108),Z2842⟩,⟨⟨Z288,(R Z3949 u36 36),Z288,Z288⟩,Z1200,Z2044,(R Z3100 u122 122)⟩,⟨⟨Z522,(R Z4106 u36 36),Z522,Z522⟩,Z1421,(R u106 Z2368 106),Z3319⟩,⟨Z819,(R u79 Z1585 79),Z2676,Z3578⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1065 85),(R u101 Z1895 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u79 Z346 79),Z4002,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1223,(R u108 (R u106 Z2145 106) 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4145 u60 60),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1441,(R u79 Z2424 79),Z3395⟩,⟨Z906,Z1638,Z2695,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1128 u94 94),(R u101 Z1937 101),Z2908⟩,⟨⟨Z406,Z4035,Z406,Z406⟩,(R u121 Z1277 121),(R u108 (R u106 Z2251 106) 108),Z3246⟩,⟨(R u30 Z690 30),(R u30 Z1503 30),(R (R Z2562 u52 52) u58 58),Z3489⟩,⟨Z943,(R u101 (R u65 Z1692 65) 101),Z2770,Z3716⟩⟩,⟨⟨⟨Z158,(R Z3928 u36 36),Z158,Z158⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨Z491,Z4069,Z491,Z491⟩,Z1341,(R u101 Z2304 101),Z3300⟩,⟨(R u79 Z757 79),(R u30 Z1525 30),(R (R Z2615 u52 52) u59 59),Z3522⟩,⟨Z979,Z1785,Z2804,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1030,Z1867,Z2852⟩,⟨⟨(R Z296 u69 69),Z3954,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1205,Z2053,(R u57 Z3117 57)⟩,⟨⟨(R u79 Z544 79),(R Z4110 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1426,(R u106 Z2374 106),Z3325⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1589 79),Z2680,Z3608⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1905,Z2888⟩,⟨⟨(R Z377 u16 16),(R Z4011 u60 60),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1227,(R u108 (R u106 Z2154 106) 108),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4152,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1446,Z2435,Z3432⟩,⟨Z922,Z1650,(R u37 (R u21 Z2719 21) 37),Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3902,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z437 65),(R Z4047 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u30 Z1294 30),(R u108 (R u106 Z2262 106) 108),Z3260⟩,⟨Z706,(R u30 Z1510 30),(R (R Z2567 u52 52) u58 58),Z3500⟩,⟨Z953,Z1712,Z2790,Z3722⟩⟩,⟨⟨⟨Z175,Z3933,Z175,Z175⟩,Z1182,(R u101 Z1999 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z499,(R Z4076 u60 60),Z499,Z499⟩,(R (R Z1365 u28 28) u59 59),Z2329,Z3304⟩,⟨(R u79 Z765 79),Z1558,Z2627,Z3545⟩,⟨Z985,Z1801,Z2813,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,(R u37 Z1879 37),Z2859⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3960,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1215,Z2063,(R u121 Z3137 121)⟩,⟨⟨Z558,(R Z4130 u60 60),Z558,Z558⟩,Z1430,Z2383,Z3333⟩,⟨Z894,(R u79 Z1596 79),Z2684,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u37 Z1910 37),Z2894⟩,⟨⟨Z391,Z4019,Z391,Z391⟩,(R u57 Z1242 57),Z2170,Z3211⟩,⟨⟨(R u79 Z647 79),(R Z4157 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u21 Z1461 21),(R (R Z2459 u16 16) u64 64),Z3437⟩,⟨Z927,(R Z1655 u94 94),(R u101 (R u85 Z2745 85) 101),Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3914,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1143 21),(R u37 Z1961 37),(R u57 Z2928 57)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,Z1316,(R u108 Z2266 108),Z3291⟩,⟨(R Z721 u94 94),(R u30 Z1514 30),Z2586,Z3509⟩,⟨Z959,(R u106 Z1752 106),Z2794,Z3742⟩⟩,⟨⟨⟨Z181,Z3938,Z181,Z181⟩,Z1190,Z2019,(R u121 Z3029 121)⟩,⟨⟨(R u106 Z504 106),(R Z4080 u36 36),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1373,Z2344,Z3309⟩,⟨(R u79 Z775 79),Z1571,Z2641,Z3564⟩,⟨Z995,Z1817,Z2824,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1014 u28 28) u52 52),Z1854,Z2839⟩,⟨⟨Z247,Z3945,Z247,Z247⟩,Z1197,(R Z2033 u36 36),(R u108 Z3095 108)⟩,⟨⟨Z516,(R Z4098 u60 60),Z516,Z516⟩,Z1391,(R u106 Z2362 106),Z3316⟩,⟨(R u79 Z813 79),(R u79 Z1582 79),Z2646,Z3574⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u101 Z1891 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z336,(R Z3993 u36 36),Z336,Z336⟩,Z1220,(R u121 (R u106 Z2096 106) 121),Z3155⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4140,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1436,Z2394,Z3352⟩,⟨Z901,(R u30 Z1608 30),Z2689,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u101 Z1933 101),Z2901⟩,⟨⟨Z403,(R Z4031 u60 60),Z403,Z403⟩,(R u121 Z1268 121),(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z671,Z4167,Z671,Z671⟩,(R u85 Z1493 85),(R u121 Z2516 121),Z3447⟩,⟨Z934,(R u37 (R u1 Z1672 1) 37),Z2766,Z3670⟩⟩,⟨⟨⟨Z149,Z3923,Z149,Z149⟩,(R u85 Z1159 85),(R u101 Z1986 101),(R u121 Z2938 121)⟩,⟨⟨Z471,(R Z4062 u60 60),Z471,Z471⟩,(R Z1338 u122 122),(R u37 Z2284 37),Z3296⟩,⟨(R u79 Z754 79),(R u30 Z1519 30),(R Z2593 u122 122),Z3517⟩,⟨Z970,Z1761,Z2799,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,(R u108 Z1861 108),Z2849⟩,⟨⟨Z290,Z3951,Z290,Z290⟩,Z1201,Z2047,Z3105⟩,⟨⟨Z528,(R Z4107 u36 36),Z528,Z528⟩,Z1422,Z2371,Z3321⟩,⟨(R u21 (R u1 Z836 1) 21),Z1586,Z2677,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4004,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1224,(R u108 (R u106 Z2147 106) 108),Z3187⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4147,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1443,(R u79 Z2427 79),Z3399⟩,⟨Z908,Z1639,Z2696,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R u101 Z1938 101),Z2910⟩,⟨⟨(R u1 Z408 1),(R Z4038 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1282,(R u108 (R u106 Z2252 106) 108),Z3252⟩,⟨(R u30 Z691 30),(R u30 Z1504 30),(R (R Z2563 u52 52) u58 58),Z3491⟩,⟨Z944,(R u101 (R u65 Z1698 65) 101),Z2771,Z3718⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3930,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨(R u106 Z492 106),Z4070,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1358,(R u101 Z2310 101),Z3301⟩,⟨(R u79 Z759 79),Z1553,(R (R Z2616 u52 52) u59 59),Z3524⟩,⟨Z980,(R Z1788 u36 36),Z2806,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1036,(R u37 Z1873 37),Z2855⟩,⟨⟨(R Z297 u69 69),Z3955,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1206,Z2056,(R u57 Z3118 57)⟩,⟨⟨(R u79 Z550 79),(R (R Z4111 u36 36) u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1427,Z2375,Z3327⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1591 79),Z2681,Z3609⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,(R u37 Z1906 37),Z2889⟩,⟨⟨(R Z378 u16 16),(R Z4012 u60 60),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1228,(R u108 (R u106 Z2156 106) 108),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4153,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u30 (R u21 Z1449 21) 30),Z2437,Z3433⟩,⟨Z923,Z1651,(R u37 (R u21 Z2720 21) 37),Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3903,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),Z1957,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z441 65),Z4049,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1296,(R u108 (R u106 Z2263 106) 108),Z3261⟩,⟨(R Z718 u94 94),(R u30 Z1511 30),Z2571,Z3501⟩,⟨Z954,(R (R Z1734 u36 36) u42 42),Z2791,Z3724⟩⟩,⟨⟨⟨Z177,Z3934,Z177,Z177⟩,Z1187,(R u101 Z2000 101),(R u121 Z3026 121)⟩,⟨⟨(R u106 Z501 106),Z4077,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1366 u28 28) u59 59),Z2332,Z3305⟩,⟨(R u79 Z771 79),Z1560,Z2630,Z3546⟩,⟨Z986,Z1808,Z2814,Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1040,(R u37 Z1882 37),Z2862⟩,⟨⟨(R u79 Z331 79),Z3982,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1216,Z2064,(R u121 Z3138 121)⟩,⟨⟨Z562,Z4134,Z562,Z562⟩,Z1431,Z2385,Z3337⟩,⟨Z896,Z1597,Z2685,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u30 (R u21 Z1081 21) 30),(R u37 Z1911 37),Z2896⟩,⟨⟨Z396,(R Z4022 u36 36),Z396,Z396⟩,(R u57 Z1245 57),Z2188,Z3231⟩,⟨⟨(R u79 Z648 79),(R Z4162 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u21 Z1462 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3439⟩,⟨Z928,(R Z1656 u94 94),(R u101 (R u85 Z2746 85) 101),Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3915 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,Z1322,(R u108 Z2274 108),Z3292⟩,⟨(R Z722 u94 94),(R u30 Z1515 30),(R Z2588 u122 122),Z3510⟩,⟨Z962,(R u106 Z1753 106),Z2795,Z3746⟩⟩,⟨⟨⟨Z183,Z3939,Z183,Z183⟩,Z1191,Z2020,(R u121 Z3036 121)⟩,⟨⟨(R u106 Z505 106),Z4086,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1375,Z2345,Z3311⟩,⟨(R u79 Z776 79),(R Z1574 u15 15),Z2642,Z3568⟩,⟨Z1001,(R u108 Z1846 108),Z2829,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1015 u28 28) u52 52),(R u108 Z1855 108),Z2840⟩,⟨⟨Z284,Z3946,Z284,Z284⟩,Z1198,(R Z2034 u36 36),(R u108 Z3097 108)⟩,⟨⟨Z520,(R Z4104 u36 36),Z520,Z520⟩,Z1392,Z2365,Z3317⟩,⟨Z814,Z1583,Z2674,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R u101 Z1892 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u79 Z343 79),(R Z3994 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1221,(R u121 (R u106 Z2100 106) 121),Z3158⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4141,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1438,Z2399,Z3353⟩,⟨Z903,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2691,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u101 Z1934 101),Z2906⟩,⟨⟨Z404,Z4033,Z404,Z404⟩,(R u121 Z1271 121),(R u108 Z2201 108),(R Z3237 u59 59)⟩,⟨(R u30 Z688 30),(R Z1496 u94 94),Z2537,Z3458⟩,⟨Z936,(R u37 (R u1 Z1677 1) 37),Z2767,Z3689⟩⟩,⟨⟨⟨Z152,Z3924,Z152,Z152⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨⟨Z473,Z4064,Z473,Z473⟩,(R (R Z1339 u94 94) u122 122),(R u37 Z2296 37),Z3297⟩,⟨(R u79 Z755 79),(R u30 Z1520 30),Z2594,Z3519⟩,⟨Z971,Z1765,Z2802,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1026,(R u108 Z1862 108),Z2850⟩,⟨⟨Z291,Z3952,Z291,Z291⟩,Z1202,Z2049,(R u57 Z3106 57)⟩,⟨⟨Z532,(R Z4108 u36 36),Z532,Z532⟩,Z1424,(R u106 Z2372 106),Z3322⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1587 79),Z2678,Z3598⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R u101 Z1898 101),Z2886⟩,⟨⟨Z353,Z4008,Z353,Z353⟩,Z1225,(R u106 Z2150 106),Z3198⟩,⟨⟨(R u108 Z610 108),Z4148,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1444,(R u79 Z2428 79),Z3403⟩,⟨Z920,Z1641,(R u37 (R u21 Z2710 21) 37),Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u101 Z1939 101),Z2911⟩,⟨⟨Z429,Z4040,Z429,Z429⟩,Z1288,(R u108 (R u106 Z2260 106) 108),Z3258⟩,⟨(R Z693 u16 16),(R u30 Z1506 30),(R (R Z2565 u52 52) u58 58),Z3495⟩,⟨Z945,(R u101 (R u65 Z1703 65) 101),Z2777,Z3719⟩⟩,⟨⟨⟨Z173,Z3931,Z173,Z173⟩,(R u85 Z1171 85),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z495 106),Z4072,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2317 101),Z3302⟩,⟨(R u79 Z761 79),Z1554,(R (R Z2618 u52 52) u59 59),Z3525⟩,⟨Z982,Z1797,Z2811,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R u37 Z1874 37),Z2856⟩,⟨⟨(R Z298 u69 69),Z3957,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,Z2058,(R u57 Z3124 57)⟩,⟨⟨Z554,(R Z4112 u36 36),Z554,Z554⟩,Z1428,Z2379,Z3328⟩,⟨(R u85 (R u65 Z875 65) 85),Z1592,Z2682,Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R u37 Z1907 37),Z2892⟩,⟨⟨(R Z379 u16 16),Z4017,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1235,(R u108 (R u106 Z2158 106) 108),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4154,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u30 (R u21 Z1452 21) 30),(R (R Z2456 u44 44) u64 64),Z3434⟩,⟨Z924,(R Z1653 u94 94),(R u101 (R u85 Z2736 85) 101),Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3906 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1141 21),Z1958,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u30 Z1305 30),(R u108 (R u106 Z2264 106) 108),Z3262⟩,⟨Z719,(R u30 Z1512 30),Z2574,Z3505⟩,⟨Z956,(R u106 Z1749 106),Z2792,Z3733⟩⟩,⟨⟨⟨Z179,Z3936,Z179,Z179⟩,Z1188,Z2009,(R u121 Z3027 121)⟩,⟨⟨Z502,Z4078,Z502,Z502⟩,Z1369,Z2333,Z3306⟩,⟨(R u79 Z773 79),Z1562,Z2636,Z3551⟩,⟨Z988,Z1811,Z2815,Z3780⟩⟩⟩,⟨⟨⟨⟨Z35,Z3831,Z35,Z35⟩,Z1041,(R u37 (R Z1888 u5 5) 37),Z2863⟩,⟨⟨Z333,Z3984,Z333,Z333⟩,Z1217,(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,Z1433,Z2387,Z3339⟩,⟨Z897,(R u79 Z1598 79),Z2686,Z3615⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,(R u30 (R u21 Z1085 21) 30),(R u37 Z1913 37),Z2898⟩,⟨⟨Z400,Z4024,Z400,Z400⟩,(R u57 Z1248 57),(R (R Z2191 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z650,Z4163,Z650,Z650⟩,(R u21 Z1467 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3443⟩,⟨Z929,Z1657,Z2753,Z3665⟩⟩,⟨⟨⟨Z139,Z3916,Z139,Z139⟩,Z1154,(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨⟨Z460,Z4058,Z460,Z460⟩,Z1328,Z2276,Z3293⟩,⟨(R Z723 u94 94),(R u30 Z1516 30),(R Z2589 u122 122),Z3512⟩,⟨Z967,Z1754,Z2796,Z3747⟩⟩,⟨⟨⟨Z186,Z3942,Z186,Z186⟩,Z1192,Z2025,(R u121 Z3038 121)⟩,⟨⟨Z506,Z4087,Z506,Z506⟩,Z1388,(R Z2350 u42 42),Z3313⟩,⟨(R u79 Z805 79),(R Z1577 u15 15),Z2643,Z3569⟩,⟨(R Z1010 u28 28),Z1848,Z2832,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1017,(R u108 Z1858 108),Z2841⟩,⟨⟨Z287,Z3948,Z287,Z287⟩,Z1199,Z2043,(R u108 Z3098 108)⟩,⟨⟨Z521,(R Z4105 u36 36),Z521,Z521⟩,Z1393,(R u106 Z2367 106),Z3318⟩,⟨Z817,Z1584,Z2675,Z3577⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R u101 Z1894 101),(R Z2883 u64 64)⟩,⟨⟨(R u79 Z344 79),Z4000,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1222,(R u108 (R u106 Z2144 106) 108),(R u30 Z3178 30)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4142,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1440,(R u79 Z2417 79),Z3388⟩,⟨Z904,Z1637,Z2692,Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),(R u101 Z1936 101),Z2907⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,(R u121 Z1274 121),(R u108 Z2205 108),Z3245⟩,⟨Z689,(R u30 Z1501 30),Z2541,Z3488⟩,⟨Z941,(R u37 (R u1 Z1678 1) 37),Z2768,Z3691⟩⟩,⟨⟨⟨Z155,Z3925,Z155,Z155⟩,(R u85 Z1167 85),(R u101 Z1988 101),(R u121 Z2940 121)⟩,⟨⟨(R Z484 u42 42),(R Z4067 u36 36),(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1340 u94 94) u122 122),Z2299,Z3299⟩,⟨(R u79 Z756 79),(R u30 Z1524 30),Z2613,Z3521⟩,⟨Z972,Z1782,Z2803,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1029,(R u108 Z1864 108),Z2851⟩,⟨⟨Z293,Z3953,Z293,Z293⟩,Z1203,Z2050,(R u57 Z3111 57)⟩,⟨⟨Z541,(R Z4109 u36 36),Z541,Z541⟩,Z1425,(R u106 Z2373 106),Z3323⟩,⟨(R u85 (R u65 Z862 65) 85),Z1588,Z2679,Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),Z2887⟩,⟨⟨Z372,Z4010,Z372,Z372⟩,Z1226,(R u106 Z2152 106),(R Z3205 u122 122)⟩,⟨⟨Z618,(R Z4151 u60 60),Z618,Z618⟩,Z1445,Z2429,Z3417⟩,⟨Z921,Z1642,(R u37 (R u21 Z2716 21) 37),Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z434 65),Z4041,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u30 Z1293 30),(R u108 (R u106 Z2261 106) 108),Z3259⟩,⟨Z698,(R u30 Z1507 30),(R Z2566 u58 58),Z3496⟩,⟨Z946,(R u101 (R u65 Z1704 65) 101),Z2778,Z3721⟩⟩,⟨⟨⟨Z174,Z3932,Z174,Z174⟩,Z1180,(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z498 106),Z4075,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1364 u28 28) u59 59),Z2325,Z3303⟩,⟨(R u79 Z762 79),Z1557,Z2626,Z3540⟩,⟨Z983,Z1798,Z2812,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u37 Z1875 37),Z2858⟩,⟨⟨Z300,(R Z3958 u60 60),Z300,Z300⟩,Z1214,Z2062,(R u121 Z3132 121)⟩,⟨⟨(R u79 Z555 79),(R Z4113 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1429,Z2382,Z3331⟩,⟨Z883,(R u79 Z1595 79),Z2683,Z3611⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u30 (R u21 Z1078 21) 30),(R u37 Z1908 37),Z2893⟩,⟨⟨Z382,Z4018,Z382,Z382⟩,(R u57 Z1239 57),(R (R u106 Z2168 106) u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u79 Z645 79),(R Z4156 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u30 (R u21 Z1455 21) 30),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3436⟩,⟨Z925,(R Z1654 u94 94),(R u101 (R u85 Z2742 85) 101),Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3911,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z447 65),(R Z4053 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1312 u28 28) u58 58),(R u108 (R u106 Z2265 106) 108),Z3263⟩,⟨(R Z720 u94 94),(R u30 Z1513 30),Z2580,Z3508⟩,⟨Z957,Z1750,Z2793,Z3735⟩⟩,⟨⟨⟨Z180,(R Z3937 u60 60),Z180,Z180⟩,Z1189,Z2011,(R u121 Z3028 121)⟩,⟨⟨(R u106 Z503 106),(R Z4079 u36 36),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1372,Z2343,Z3308⟩,⟨(R u79 Z774 79),Z1566,Z2639,Z3563⟩,⟨Z989,Z1813,Z2823,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R u101 Z1889 101),Z2869⟩,⟨⟨(R u79 Z334 79),Z3986,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1218,(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨⟨Z567,(R Z4138 u60 60),Z567,Z567⟩,Z1434,Z2388,Z3341⟩,⟨Z898,(R u79 Z1599 79),Z2687,Z3616⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,(R u85 Z1103 85),(R u37 Z1914 37),Z2899⟩,⟨⟨Z401,Z4026,Z401,Z401⟩,(R u57 Z1251 57),(R (R Z2193 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z660 79),(R Z4165 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u85 Z1488 85),Z2488,Z3445⟩,⟨Z930,(R Z1658 u94 94),Z2764,Z3666⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R u85 Z1156 85),(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨⟨Z462,Z4059,Z462,Z462⟩,(R (R Z1336 u94 94) u122 122),(R u37 Z2278 37),Z3294⟩,⟨(R u79 Z751 79),(R u30 Z1517 30),(R Z2591 u122 122),Z3514⟩,⟨Z968,(R u106 Z1755 106),Z2797,Z3756⟩⟩,⟨⟨⟨Z188,Z3943,Z188,Z188⟩,Z1193,Z2026,(R u121 Z3040 121)⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,Z1389,(R Z2354 u42 42),Z3314⟩,⟨(R u79 Z806 79),(R Z1579 u15 15),Z2644,Z3570⟩,⟨(R (R Z1011 u28 28) u52 52),(R u108 Z1852 108),Z2837,Z3789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
