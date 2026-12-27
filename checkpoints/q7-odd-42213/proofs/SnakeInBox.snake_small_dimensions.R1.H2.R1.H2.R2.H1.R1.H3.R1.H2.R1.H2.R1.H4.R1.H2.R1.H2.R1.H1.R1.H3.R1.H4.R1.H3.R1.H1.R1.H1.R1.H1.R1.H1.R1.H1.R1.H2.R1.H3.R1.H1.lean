import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2496129 : Store4 := (node (node (node (node (node (lf 155653) (lf 499757) (lf 9445818464106941382832) (lf 155653)) (node (lf 1677893651) (lf 181425459019852) (lf 3211591) (lf 1677893651)) (node (lf 8117414157133615939724) (lf 52232641372183) (lf 1884262) (lf 8117414157133615939724)) (node (lf 4228259887) (lf 8302034753247350751392) (lf 4228259887) (lf 4228259887))) (node (node (lf 2617434119) (lf 4228358193) (lf 69827243532351) (lf 2617434119)) (node (lf 30238247673875) (lf 1695823) (lf 3244383) (lf 30238247673875)) (node (lf 30239724216359) (lf 123159866572952) (lf 139651399532616) (lf 30239724216359)) (node (lf 26941189333009) (lf 61029808136231) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 79791760533807327459983364) (lf 47834058006599) (lf 3162371) (lf 79791760533807327459983364)) (node (lf 118209782145159) (lf 53331750412305) (lf 3342715) (lf 118209782145159)) (node (lf 1384489) (lf 123709890977949) (lf 1384489) (lf 1384489)) (node (lf 417811) (lf 7584194605) (lf 417811) (lf 417811))) (node (node (lf 95118293082253) (lf 1646665) (lf 3293463) (lf 95118293082253)) (node (lf 7969822190145161576584) (lf 132506252353741) (lf 131951596797976) (lf 7969822190145161576584)) (node (lf 1532077) (lf 12913288357382577635406) (lf 1532077) (lf 1532077)) (node (lf 104465954168982) (lf 132507192058031) (lf 104465954168982) (lf 104465954168982)))) (node (node (node (lf 1409359877) (lf 1564735) (lf 1007667) (lf 1409359877)) (node (lf 172051) (lf 14631420108) (lf 3162443) (lf 172051)) (node (lf 123705863938193) (lf 122609976533143) (lf 123156577386536) (lf 123705863938193)) (node (lf 7449468967) (lf 9445746396616225063072) (lf 7449468967) (lf 7449468967))) (node (node (lf 11208351879) (lf 4161241136) (lf 69827176415294) (lf 11208351879)) (node (lf 47832447000599) (lf 6375989319) (lf 3178861) (lf 47832447000599)) (node (lf 56627600613383) (lf 6376087635) (lf 139652339056726) (lf 56627600613383)) (node (lf 3288703017) (lf 60480052314150) (lf 3288703017) (lf 3288703017))) (node (node (lf 110512261111943) (lf 56629748359175) (lf 3252619) (lf 110512261111943)) (node (lf 13745371906056) (lf 62128917192781) (lf 109960827043856) (lf 13745371906056)) (node (lf 26391030841352) (lf 15101304989) (lf 26391030841352) (lf 26391030841352)) (node (lf 4093943829) (lf 15906480301) (lf 4093943829) (lf 4093943829))) (node (node (lf 6493974569610265067656) (lf 40136872591368) (lf 3227943) (lf 6493974569610265067656)) (node (lf 102814874558611) (lf 132506252353681) (lf 100066027552796) (lf 102814874558611)) (node (lf 4094042157) (lf 140202833862871) (lf 4094042157) (lf 4094042157)) (node (lf 12416630952) (lf 140203773452463) (lf 12416630952) (lf 12416630952)))) (node (node (node (lf 4630814725) (lf 8523341879) (lf 67076786634802) (lf 4630814725)) (node (lf 204821) (lf 6241755205) (lf 3293515) (lf 204821)) (node (lf 1351717) (lf 118761685827734) (lf 123157516910646) (lf 1351717)) (node (lf 12819243183) (lf 6644342821) (lf 12819243183) (lf 12819243183))) (node (node (lf 22541666164743) (lf 5167980613) (lf 140754603065534) (lf 22541666164743)) (node (lf 10256777027746147745798) (lf 16040730831) (lf 3342701) (lf 10256777027746147745798)) (node (lf 10847144907794660253702) (lf 1810525) (lf 131956831289446) (lf 10847144907794660253702)) (node (lf 7583703081) (lf 127558852591782) (lf 7583703081) (lf 7583703081))) (node (node (lf 110511187370117) (lf 12027736546106405347334) (lf 3326211) (lf 110511187370117)) (node (lf 101715094462613) (lf 123709085573321) (lf 139647641436176) (lf 101715094462613)) (node (lf 8560081976655523119240) (lf 69825498701915) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4026826772) (lf 62129856897071) (lf 4026826772) (lf 4026826772))) (node (node (lf 1543675923) (lf 114912455614601) (lf 3244331) (lf 1543675923)) (node (lf 119859250946194) (lf 679955) (lf 126454307012636) (lf 119859250946194)) (node (lf 7315234853) (lf 1144037465621479630) (lf 7315234853) (lf 7315234853)) (node (lf 4228341787) (lf 62129789829168) (lf 4228341787) (lf 4228341787)))) (node (node (node (lf 1105927) (lf 11732696719070832541742) (lf 17248919741) (lf 1105927)) (node (lf 172037) (lf 15906513101) (lf 3277149) (lf 172037)) (node (lf 368677) (lf 119311441666201) (lf 117661166649416) (lf 368677)) (node (lf 16040583343) (lf 7248314404) (lf 16040583343) (lf 16040583343))) (node (node (lf 40133852209157) (lf 5167947781) (lf 17249067233) (lf 40133852209157)) (node (lf 100615582834823) (lf 16040714383) (lf 3252619) (lf 100615582834823)) (node (lf 127005875314855) (lf 6510321693) (lf 127005875314855) (lf 127005875314855)) (node (lf 132503030833321) (lf 128108608430249) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 110512261243017) (lf 118210990497927) (lf 3293449) (lf 110512261243017)) (node (lf 6789122479188201341064) (lf 132505178595473) (lf 100065759117336) (lf 6789122479188201341064)) (node (lf 385069) (lf 69825364451415) (lf 385069) (lf 385069)) (node (lf 30239925518358) (lf 69826438291503) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 10403094675) (lf 8560262142083443753096) (lf 3211569) (lf 10403094675)) (node (lf 88521223397525) (lf 6174687252) (lf 1490998) (lf 88521223397525)) (node (lf 15906349229) (lf 6510329948) (lf 15906349229) (lf 15906349229)) (node (lf 12819325083) (lf 132507057856721) (lf 12819325083) (lf 12819325083))))) (node (node (node (node (lf 141838207991812) (lf 499741) (lf 9445818463007429755056) (lf 141838207991812)) (node (lf 1677893651) (lf 1695949) (lf 3227975) (lf 1677893651)) (node (lf 8117414157133615890572) (lf 51682885648454) (lf 1966192) (lf 8117414157133615890572)) (node (lf 7449485359) (lf 9445746397716005191840) (lf 7449485359) (lf 7449485359))) (node (node (lf 4764917767) (lf 4161241136) (lf 69826438225983) (lf 4764917767)) (node (lf 47830433718291) (lf 5436465223) (lf 3293535) (lf 47830433718291)) (node (lf 56628003282983) (lf 1794139) (lf 123159664394326) (lf 56628003282983)) (node (lf 62125695688745) (lf 60480052543558) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 79791760605864921497911300) (lf 56630151028807) (lf 3187075) (lf 79791760605864921497911300)) (node (lf 819738705199775878) (lf 62127843434513) (lf 83572547584016) (lf 819738705199775878)) (node (lf 26940786663461) (lf 14832853149) (lf 26940786663461) (lf 26940786663461)) (node (lf 3959873587) (lf 1639371844329504812) (lf 3959873587) (lf 3959873587))) (node (node (lf 112710479126669) (lf 44535120453701) (lf 3244315) (lf 112710479126669)) (node (lf 7969822190145161560200) (lf 123709085556881) (lf 139648178307096) (lf 7969822190145161560200)) (node (lf 12483674284) (lf 123710025195735) (lf 12483674284) (lf 12483674284)) (node (lf 101167352037526) (lf 140203907735759) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 2483101701) (lf 4228341815) (lf 811091) (lf 2483101701)) (node (lf 1946361877) (lf 1679437) (lf 3195211) (lf 1946361877)) (node (lf 123705863905425) (lf 122060287959238) (lf 131952670539816) (lf 123705863905425)) (node (lf 4228243471) (lf 843875) (lf 4228243471) (lf 4228243471))) (node (node (lf 13355901063) (lf 507952) (lf 69826371108926) (lf 13355901063)) (node (lf 47832446984211) (lf 7449731143) (lf 3244397) (lf 47832446984211)) (node (lf 56628540203047) (lf 8255168603) (lf 126458870415456) (lf 56628540203047)) (node (lf 26941055115281) (lf 130857454854342) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 84122371432581) (lf 56630687948871) (lf 3260675) (lf 84122371432581)) (node (lf 1677901832) (lf 62128917192777) (lf 117657408552976) (lf 1677901832)) (node (lf 26391030824968) (lf 14832738461) (lf 26391030824968) (lf 26391030824968)) (node (lf 4026941476) (lf 131957301805228) (lf 4026941476) (lf 4026941476))) (node (node (lf 7674566190327676371080) (lf 43985364631560) (lf 3309863) (lf 7674566190327676371080)) (node (lf 120407060603027) (lf 8855378520966094717072) (lf 109961632350236) (lf 120407060603027)) (node (lf 7315267629) (lf 140202833862863) (lf 7315267629) (lf 7315267629)) (node (lf 12416630936) (lf 1080995317645164718) (lf 12416630936) (lf 12416630936)))) (node (node (node (lf 9463472261) (lf 8523341871) (lf 8523833435) (lf 9463472261)) (node (lf 1946329093) (lf 7315497029) (lf 3342667) (lf 1946329093)) (node (lf 3020234789) (lf 122060220711062) (lf 126456051843126) (lf 3020234789)) (node (lf 11879702671) (lf 7248560196) (lf 11879702671) (lf 11879702671))) (node (node (lf 40133852209159) (lf 598085) (lf 140754602934462) (lf 40133852209159)) (node (lf 10256777044238822162438) (lf 14966972615) (lf 3285391) (lf 10256777044238822162438)) (node (lf 10847144912193109417990) (lf 6510321755) (lf 139653412798566) (lf 10847144912193109417990)) (node (lf 62125695639569) (lf 1071984270166769830) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 110512261111941) (lf 12027736550504854511622) (lf 3350935) (lf 110512261111941)) (node (lf 119307280507029) (lf 114912858284177) (lf 85772107743256) (lf 119307280507029)) (node (lf 8560118005452542083208) (lf 53332690001999) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1499191) (lf 69826572574799) (lf 1499191) (lf 1499191))) (node (node (lf 5570224147) (lf 8560226109437932765320) (lf 3260715) (lf 5570224147)) (node (lf 1286173) (lf 6241804309) (lf 131951865233436) (lf 1286173)) (node (lf 7315365933) (lf 1843297) (lf 7315365933) (lf 7315365933)) (node (lf 8254906427) (lf 62129789599792) (lf 8254906427) (lf 8254906427)))) (node (node (node (lf 1543577607) (lf 140200551866551) (lf 140753327849660) (lf 1543577607)) (node (lf 86321931657363) (lf 13758931085) (lf 3293533) (lf 86321931657363)) (node (lf 303109) (lf 123709622395033) (lf 123158724870216) (lf 303109)) (node (lf 16040452239) (lf 1892455) (lf 16040452239) (lf 16040452239))) (node (node (lf 40133852274697) (lf 565253) (lf 141304358904033) (lf 40133852274697)) (node (lf 118207768879239) (lf 1712209) (lf 3187075) (lf 118207768879239)) (node (lf 127005875364007) (lf 6241755165) (lf 127005875364007) (lf 127005875364007)) (node (lf 132503030800529) (lf 132506789159081) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 7379454313395251101828) (lf 127008023109831) (lf 3244301) (lf 7379454313395251101828)) (node (lf 7969714099905612644488) (lf 123709085556937) (lf 109961363914776) (lf 7969714099905612644488)) (node (lf 483375) (lf 69825364418639) (lf 483375) (lf 483375)) (node (lf 34088551759894) (lf 13503521126143398363182) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 10403111059) (lf 647245) (lf 3277119) (lf 10403111059)) (node (lf 103914654638235) (lf 5503483924) (lf 1638472) (lf 103914654638235)) (node (lf 15906218125) (lf 6510329936) (lf 15906218125) (lf 15906218125)) (node (lf 1548349) (lf 9445818464107210014928) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1106053) (lf 12685107357) (lf 1007715) (lf 1106053)) (node (lf 1946329107) (lf 1794253) (lf 3293511) (lf 1946329107)) (node (lf 88521223381137) (lf 51682885648406) (lf 2080894) (lf 88521223381137)) (node (lf 4228243495) (lf 9445746397716005126304) (lf 4228243495) (lf 4228243495))) (node (node (lf 4765048839) (lf 4161241136) (lf 69827176546398) (lf 4765048839)) (node (lf 30238247673863) (lf 6376005711) (lf 3318163) (lf 30238247673863)) (node (lf 30239321546759) (lf 6376104027) (lf 126458199326806) (lf 30239321546759)) (node (lf 3288719377) (lf 60480052543526) (lf 3288719377) (lf 3288719377))) (node (node (lf 84122371432583) (lf 56630687899719) (lf 3195139) (lf 84122371432583)) (node (lf 1253401) (lf 53331750395977) (lf 85771570872336) (lf 1253401)) (node (lf 26391030841380) (lf 15101305037) (lf 26391030841380) (lf 26391030841380)) (node (lf 3691405331) (lf 16175177933) (lf 3691405331) (lf 3691405331))) (node (node (lf 113261375774854) (lf 44535120437257) (lf 3326235) (lf 113261375774854)) (node (lf 1270064576834273307) (lf 132506252353737) (lf 1277980) (lf 1270064576834273307)) (node (lf 1417261) (lf 140202833862875) (lf 1417261) (lf 1417261)) (node (lf 104465886920854) (lf 140203907735727) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 4630585349) (lf 8523341883) (lf 811059) (lf 4630585349)) (node (lf 1677893637) (lf 5436448837) (lf 3244363) (lf 1677893637)) (node (lf 88521156264080) (lf 999917878962077846) (lf 109963377180726) (lf 88521156264080)) (node (lf 7449600047) (lf 7315677253) (lf 7449600047) (lf 7449600047))) (node (node (lf 13356032135) (lf 491568) (lf 141304358756543) (lf 13356032135)) (node (lf 47832446984199) (lf 7449862223) (lf 3260781) (lf 47832446984199)) (node (lf 56628540137479) (lf 14967070875) (lf 131956428636256) (lf 56628540137479)) (node (lf 7583703085) (lf 130857454854310) (lf 7583703085) (lf 7583703085))) (node (node (lf 92918464454789) (lf 56630687883271) (lf 3293443) (lf 92918464454789)) (node (lf 1677885448) (lf 53331750363153) (lf 123154966773776) (lf 1677885448)) (node (lf 128105521225897) (lf 1826911) (lf 128105521225897) (lf 128105521225897)) (node (lf 4026941460) (lf 1957999) (lf 4026941460) (lf 4026941460))) (node (node (lf 7674638247921714299016) (lf 43985364615176) (lf 3326247) (lf 7674638247921714299016)) (node (lf 120409073885339) (lf 712787) (lf 117658213859356) (lf 120409073885339)) (node (lf 4094009381) (lf 140202699612375) (lf 4094009381) (lf 4094009381)) (node (lf 4228358203) (lf 1974385) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 13221666949) (lf 69823216705591) (lf 8523833403) (lf 13221666949)) (node (lf 1946329093) (lf 7315628109) (lf 3178845) (lf 1946329093)) (node (lf 2751766533) (lf 123709622509769) (lf 131953610063926) (lf 2751766533)) (node (lf 11745419407) (lf 7248560164) (lf 11745419407) (lf 11745419407))) (node (node (lf 40134925950983) (lf 4899512325) (lf 140203706269886) (lf 40134925950983)) (node (lf 100615582834835) (lf 16040714439) (lf 3309935) (lf 100615582834835)) (node (lf 127005338443943) (lf 6241869853) (lf 139654083887216) (lf 127005338443943)) (node (lf 7583703057) (lf 132506789404873) (lf 7583703057) (lf 7583703057))) (node (node (lf 92919001391241) (lf 118211393167559) (lf 3178761) (lf 92919001391241)) (node (lf 88520954912905) (lf 132506252353743) (lf 1245208) (lf 88520954912905)) (node (lf 8560118009301034123400) (lf 69825498701911) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 34088551858214) (lf 69826572574767) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 3025491222364862709779) (lf 8560262138234951729288) (lf 3309867) (lf 3025491222364862709779)) (node (lf 51131384569883) (lf 6241689621) (lf 139648446742556) (lf 51131384569883)) (node (lf 11879686309) (lf 53332690051153) (lf 11879686309) (lf 11879686309)) (node (lf 12819341499) (lf 62129655382064) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 2617319431) (lf 140200551833775) (lf 2089087) (lf 2617319431)) (node (lf 86321931657349) (lf 15906480269) (lf 3342685) (lf 86321931657349)) (node (lf 95119098552453) (lf 123159866687688) (lf 126457259802696) (lf 95119098552453)) (node (lf 1450033) (lf 61029808365639) (lf 1450033) (lf 1450033))) (node (node (lf 40134926082057) (lf 13691822212) (lf 17248952545) (lf 40134926082057)) (node (lf 118209782161559) (lf 53331750412361) (lf 3219847) (lf 118209782161559)) (node (lf 127005875298439) (lf 12839366271999406604316) (lf 127005875298439) (lf 127005875298439)) (node (lf 450611) (lf 1941613) (lf 450611) (lf 450611))) (node (node (lf 9887797121270329483268) (lf 963883583378350214) (lf 3211543) (lf 9887797121270329483268)) (node (lf 7969822190145161576596) (lf 132505178579145) (lf 117657945423896) (lf 7969822190145161576596)) (node (lf 163831125229612) (lf 12913153249393756520526) (lf 163831125229612) (lf 163831125229612)) (node (lf 855785096552431766) (lf 140203907735783) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 84672462880915) (lf 745549) (lf 3326271) (lf 84672462880915)) (node (lf 8117288054694580748428) (lf 6174572564) (lf 1753174) (lf 8117288054694580748428)) (node (lf 1433647) (lf 6510313552) (lf 1433647) (lf 1433647)) (node (lf 499771) (lf 9445818464107210014896) (lf 499771) (lf 499771))))) (node (node (node (node (lf 9798992004) (lf 12684992669) (lf 1007699) (lf 9798992004)) (node (lf 1946329107) (lf 1794255) (lf 3342663) (lf 1946329107)) (node (lf 123705863938201) (lf 47834259308566) (lf 109962437656616) (lf 123705863938201)) (node (lf 3154436111) (lf 9445746397715736690848) (lf 3154436111) (lf 3154436111))) (node (node (lf 13355786375) (lf 507964) (lf 69827176546366) (lf 13355786375)) (node (lf 47830433718279) (lf 7449747535) (lf 3342687) (lf 47830433718279)) (node (lf 56628540153895) (lf 8255152219) (lf 131955757547606) (lf 56628540153895)) (node (lf 7583703087) (lf 56631426072614) (lf 7583703087) (lf 7583703087))) (node (node (lf 110511187370119) (lf 47833655336967) (lf 3227907) (lf 110511187370119)) (node (lf 1677901844) (lf 62127843418185) (lf 1179664) (lf 1677901844)) (node (lf 22542538801160) (lf 123709890863261) (lf 22542538801160) (lf 22542538801160)) (node (lf 3422855189) (lf 16175177901) (lf 3422855189) (lf 3422855189))) (node (node (lf 1187857) (lf 43985364631620) (lf 3211559) (lf 1187857)) (node (lf 1270064576834265106) (lf 123709085524113) (lf 92369446043676) (lf 1270064576834265106)) (node (lf 3288703013) (lf 123710025162959) (lf 3288703013) (lf 3288703013)) (node (lf 101717107875993) (lf 140203773452495) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 4630683653) (lf 4228309039) (lf 679987) (lf 4630683653)) (node (lf 1677893637) (lf 6241787981) (lf 3260747) (lf 1677893637)) (node (lf 123156108116112) (lf 122060287959190) (lf 117659958689846) (lf 123156108116112)) (node (lf 4058562945784431820814) (lf 7315677221) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 1122313) (lf 1613893) (lf 140754603065566) (lf 1122313)) (node (lf 10256632912558071889926) (lf 14966989007) (lf 3309933) (lf 10256632912558071889926)) (node (lf 10846928735012546469894) (lf 122060556427418) (lf 139653010145376) (lf 10846928735012546469894)) (node (lf 3288670225) (lf 1071984270166769830) (lf 3288670225) (lf 3288670225))) (node (node (lf 110510650499205) (lf 12027664488512367419398) (lf 3318163) (lf 110510650499205)) (node (lf 88520954929301) (lf 62128917192721) (lf 131951059927056) (lf 88520954929301)) (node (lf 6789194545579406164104) (lf 53332690034775) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 3355738132) (lf 69826572574823) (lf 3355738132) (lf 3355738132))) (node (node (lf 7674638256168252833928) (lf 114912455614661) (lf 3195179) (lf 7674638256168252833928)) (node (lf 102265051635858) (lf 745555) (lf 123155772080156) (lf 102265051635858)) (node (lf 3020201997) (lf 140202699579599) (lf 3020201997) (lf 3020201997)) (node (lf 8254890043) (lf 62129789829200) (lf 8254890043) (lf 8254890043)))) (node (node (node (lf 7231862348606289805445) (lf 69823216672815) (lf 1702429936633724986) (lf 7231862348606289805445)) (node (lf 237589) (lf 14027432133) (lf 3244381) (lf 237589)) (node (lf 335909) (lf 123709622509721) (lf 139650191573046) (lf 335909)) (node (lf 16040452263) (lf 6577225764) (lf 16040452263) (lf 16040452263))) (node (node (lf 22541666164741) (lf 630853) (lf 17249067249) (lf 22541666164741)) (node (lf 118207768879251) (lf 16040845519) (lf 3342703) (lf 118207768879251)) (node (lf 100616656707719) (lf 6510321741) (lf 100616656707719) (lf 100616656707719)) (node (lf 91882494582086001678942224) (lf 132506789404841) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 110511187435657) (lf 127008023060679) (lf 3211529) (lf 110511187435657)) (node (lf 101715631349909) (lf 123709085573265) (lf 92369177608216) (lf 101715631349909)) (node (lf 8560118009301034107016) (lf 69825498701903) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 34088551858198) (lf 69826438291535) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 10134659219) (lf 8560262142083443769480) (lf 3326251) (lf 10134659219)) (node (lf 270231922305826828) (lf 6174687300) (lf 1376296) (lf 270231922305826828)) (node (lf 15906218149) (lf 53332622934096) (lf 15906218149) (lf 15906218149)) (node (lf 12685107355) (lf 132507192107217) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 4764803079) (lf 105015844192430) (lf 69827243663423) (lf 4764803079)) (node (lf 1237015) (lf 8707854109071898083468) (lf 3211615) (lf 1237015)) (node (lf 1368103) (lf 119311374549144) (lf 131954818023496) (lf 1368103)) (node (lf 3288719401) (lf 56631493189671) (lf 3288719401) (lf 3288719401))) (node (node (lf 79790579942186610048679940) (lf 1630279) (lf 141304291786976) (lf 79790579942186610048679940)) (node (lf 118209782145171) (lf 62127843434569) (lf 3309947) (lf 118209782145171)) (node (lf 1035923583082487942) (lf 15101305051) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 483379) (lf 7584194637) (lf 483379) (lf 483379))) (node (node (lf 86321394720901) (lf 1035941177416278150) (lf 3277079) (lf 86321394720901)) (node (lf 7969822186296669536392) (lf 114912724066449) (lf 123155503644696) (lf 7969822186296669536392)) (node (lf 1433773) (lf 12913288357932669026382) (lf 1433773) (lf 1433773)) (node (lf 104465954168998) (lf 132507192058063) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 1220629) (lf 745551) (lf 3350935) (lf 1220629)) (node (lf 8117414157133615939732) (lf 1761367) (lf 1835104) (lf 8117414157133615939732)) (node (lf 3288719399) (lf 9445746397716005191888) (lf 3288719399) (lf 3288719399)) (node (lf 4094124061) (lf 9445818464107209818288) (lf 4094124061) (lf 4094124061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1229bc091018d 0x101c214430585da 0x14ee04881cc8a73 0xdbc185453d837a) (w 0x10c40cb81e48a7f 0x8141038163043a 0x1e407741978836 0x7dc078407981f2)) (q (w 0x75a07cc0fd0206 0xbb417c40fd837a 0xd9c12a830c8a83 0x15161c583a28a87) (w 0x12b22a3c4bd0915 0x10c2256c4990966 0x102c1cb454987ba 0x153612b83108a97))) (q (q (w 0x7522a7c2110851 0xe220c3c18b030e 0x6f40e7418b85ca 0x113e22784608aa3) (w 0xa0423a84a50921 0xf940b1446182ba 0x155612c80068aa7 0x11de0ae845308ed)) (q (w 0xe5a2abc13703b9 0x8241154559881a 0x139c0f384e88ab7 0x9d414b82768abb) (w 0x157e1e2841a852f 0x86c0b145618696 0x159608384fe8ac7 0xbea2b3c3bd0835)))) (q (q (q (w 0x104c214456985da 0x15b61a2837e8ad7 0x103c17d456f85c2 0x11d623a815c8ae3) (w 0xcba2b9c13903c5 0x2dc00340eb81d6 0x1a2bac4fd0176 0x36a05ac0b9016a)) (q (w 0x8440ea457780ae 0x15ee08b81ca8af3 0x111a2bec09d01c5 0xc238857f8972) (w 0xc2bf848c8b03 0x6f40e5457f8502 0x16161aa83028b07 0x7522c3c2110455))) (q (q (w 0x6f40ea4589881a 0x81410381628b17 0x6560ca8064840b 0x11422c6c117072d) (w 0x102c1c9445188a6 0x8cc133445385ee 0x164608b81448b1f 0xbe22c9c2110b15)) (q (w 0xdea2cac339012e 0x8cc17e45978596 0x166e165837c8b33 0x8b22cec1bd03b1) (w 0xb3c1bd459f833a 0x168e11982f68b43 0x111e22484470005 0x332224c23309d5))))) (q (q (q (q (w 0xd3418745a5807a 0x16a604f80c68b4f 0x8aa2d5c2330a19 0x2442a845ad833a) (w 0x16062c0815c8b5f 0xa02238c47102b9 0x27c187448d891a 0x16ce01780cc8b63)) (q (w 0x73a2c8c1b10b21 0x102421445b58122 0xa2dcc5790b6f 0x332220c4430882) (w 0xce41bc44438122 0x16f605280ca8b77 0x8b22dfc117028d 0x23406645c18362))) (q (q (w 0x171604080c68b87 0x7322dfc03d0b7d 0x8cc2c645c7812e 0xa042a3849e8b93) (w 0x38a2e5c3610a8f 0x27c18345cd80b2 0x17460d7822c8b9f 0x15ea2e9c0bd061d)) (q (w 0xbb418345d5837a 0x73c20683948baf 0x100414c83fc8bb3 0x176e1e7842487fb) (w 0xc422eec3630615 0xe2c1d245df817e 0xf5c1ec84608bc3 0x179620283a28bc7)))) (q (q (q (w 0x179e1a282db0711 0xe1e16a8367070d 0xa7a2bec0510af9 0x914183429f845e) (w 0x114622880028bd3 0x6ce29a81b309a1 0xc3a2b1c21d0ac5 0x6bc26745eb86d2)) (q (w 0x158c0f044cf8362 0x17be1c583a68bdb 0x150a014c0290329 0x11340014195862a) (w 0x11162228002889b 0x572001c44b0005 0x11cc0ae444b88de 0x11be244828082bb))) (q (q (w 0xa02239c48b0501 0x12441404489891e 0xa0624982808917 0x105a247c4c1082d) (w 0x12ec2374417897e 0x111625e844488df 0x11ca225c4bd0895 0x12e42344473897a)) (q (w 0x120e25c848288d3 0x572001c4b30005 0x12cc244415d8966 0x116625284588913) (w 0x126a242c4a50909 0x12942514491894a 0x1136252844c8927 0x11f2245c4a50915)))))) (q (q (q (q (q (w 0x11fc232447d88fe 0x11b623f846c88cb 0xe6223fc1170bb1 0x15640e5449b822e) (w 0x6fc2c044a3822e 0x80c11644a58382 0x12e60de81cc8967 0x87a25dc09705f5)) (q (w 0x87e21784330332 0x8aa25ec2330a41 0xb541bf44bf836a 0xbc4177857e85ab) (w 0x150e165826c8983 0xc4a164c2c906f9 0x15c40e64559869a 0x48c09485808bb3))) (q (q (w 0x17ce05084468be3 0x10422b5c3510ad5 0xc22f45f5883e 0x75a2fcc0b30bef) (w 0x17f605085fb838a 0xde22ffc33305ed 0x159a300c33306a2 0xcdc16446038662)) (q (w 0x14fe12a853e8593 0x1ba302c40903a9 0x17c027828905a6 0x17ce05285f2809f) (w 0x109a078c0f10201 0x10aa080c1810306 0xf0a303c1810306 0x402254c46f0952)))) (q (q (q (w 0x18160c0817f0c0a 0xf0a304c2570615 0x10dc217460b82d6 0x183e1ee842e8c1b) (w 0x18460c0817f03b5 0x1782309c023074d 0x170a30ac18302fe 0xe2c1ca4037806e)) (q (w 0xbf411b84c08c2f 0xab41d1461985f2 0x84309461b8552 0x18761c583928c27) (w 0x187e14882950731 0x182e30584770961 0x188610684150851 0x184a311c2950725))) (q (q (w 0xe3c20846258716 0x189e20a8426871f 0xeb2314c3e3085d 0x11d21dac3b507ba) (w 0x8aa315c19f0352 0x4ec1d6462d8426 0x11ec10c462f87c2 0x964060831088f7)) (q (w 0x18c62b1843284b3 0xe5a319c62108c1 0x95c13b46358716 0xd5c1a8848a8c6f) (w 0xd5c1a8848c8c73 0xd8619283608c77 0xc4a2ffc2ef0bfd 0x954144463d847e))))) (q (q (q (q (w 0x190612b830c8c7f 0x8f614b823d04e9 0x10cc217819907d5 0x191603181028c87) (w 0xaf413382a906f5 0x192630a822a8c8f 0x93a30dc61b06f5 0x4ac0ea464b804a)) (q (w 0x4b40ec464d841e 0x11c422685f3025b 0xa8c1d1464f88ea 0x186e30d82a7854e) (w 0x2ba328c36d0615 0xdea329c00308be 0x8441134655859a 0x19661f584308caf))) (q (q (w 0xd9c32dc02704bd 0xc4232ec30f0622 0xb3c1be465f817a 0x198e1e7842a8cc3) (w 0x199604d809d000d 0xe5a333c1710951 0xca417c46698466 0x6bc1154329864a)) (q (w 0x40c00980da8cd7 0xacc1884013813a 0x84421342b3861e 0xc2c015830e8cdb) (w 0xece1e683b28057 0x8440eb466f8856 0x80c0e64671837a 0x19d616d83808ce7)))) (q (q (q (w 0xcba0c8c19107fd 0x84411243ff86c6 0x19e60d883f28cef 0x79233dc25f0615) (w 0xb9413c467d8412 0x1a0610182268cff 0x382341c13902a5 0x6c41144685808e)) (q (w 0x52c0e4822c8d0f 0x1a2e21d860e8d13 0x7820fac1f50835 0xc642a6468d8412) (w 0xc6c02c80e08d1f 0x1a4e10485ac8d23 0x17aa314c36b0c51 0x5c41e145eb862e))) (q (q (w 0xa5419282808d2b 0xe9c0c4812e8d2f 0x26422846998746 0xcfc1ff469b8112) (w 0x1a762b1843087ff 0xc72252c4a50399 0x1a7e06c80dd00ae 0x6f40e080110ca5)) (q (w 0x1a8617a81cd03a2 0xc3605e83170619 0x2b40ec8025060d 0x1a9624584168d47) (w 0x62a353c2bb06f5 0x7ec2b3418b8636 0xa740bd83ca8d53 0x173618d85cc853b))))))) (q (q (q (q (q (q (w 0x37406c80590639 0x1aae02c80da863b 0x1a9a157c2af0711 0x7ec30146a7869a) (w 0x1ab605b854c8c07 0x100a357c3c70835 0x1522201c3c505c2 0xc643564549886e)) (q (w 0x9d400a823c8d5b 0x8f608b8550802b 0x1ac619983370501 0x126a2c6c38b0b19) (w 0x1ace25185a30c06 0x106c14ec29d0205 0x1ade08d81ce8d6b 0x1ae60948031028d))) (q (q (w 0xe9235dc439085d 0x16260c181810b12 0xd7a1d4c0210751 0xe4a24fc473093e) (w 0xe5e20583970d2a 0xc4a157c2af0705 0x6241f9469586d2 0xdac1c246bd82fe)) (q (w 0x8405846bf85a2 0x1772360c1d703aa 0xd6421245dd84ae 0x121c12846c38826) (w 0xd641ad8460890f 0x14ee0df853a8d8b 0x1b1e1bd828f06f1 0x1b26226846b0261)))) (q (q (q (w 0x16341ca82930785 0x1152149c1170716 0x115602184418882 0x1b2e2388469025d) (w 0x1a92366c2cb07e5 0x1a962088619064e 0xfee1e282dd07f5 0xd2c367c3430511)) (q (w 0x1b4e08b81ce8da3 0x5e60bd81790205 0x8cc17d81c90731 0x1b5e08c81ca8dab) (w 0x12322bbc3190aed 0x10d236cc353069e 0x80c2e346db8ac6 0x1b76118857e8b8f))) (q (q (w 0x94236fc1170295 0x78a370c48d0906 0x1dc07146e3817a 0x49c2c5407781c2) (w 0x1b96093814881c7 0x382243c451090d 0x72417e40e1817a 0x1ba602c80d88dcf)) (q (w 0x1bae0fe820108ed 0x15c13b46ed8d62 0x6fc0e085f084ef 0x19ee015867a8ddf) (w 0x163213bc31904ed 0x27c0f246f18466 0x110402046f38412 0xc4432d80da8083))))) (q (q (q (q (w 0x196e016825e8883 0x176237ac3550b2d 0x8cc17d46f78122 0x1bee01c85f28df3) (w 0x1bf604882330bb1 0x17ba37fc1c10bf1 0x111a094c129049a 0x1a1a092c471024a)) (q (w 0x29c22847018412 0x6b411247038146 0xfcc0b583ee8e0b 0x1c2619b837c8e0f) (w 0x1c2e0fe81a708c1 0x119a072c1f101c9 0xa3c1fa41f18896 0x7c60f881308e1b))) (q (q (w 0x1c3e109820d08e9 0xa022ebc6250bad 0xc5c2e947118556 0x1c5620283a48e27) (w 0x162a38bc3cf0bb6 0xe9238cc2250286 0x1b0238dc185031a 0x8cc2a545f78bee)) (q (w 0x171c20785948a97 0x1c7e18c86aa8e3b 0xfca390c099088d 0x10ca391c2ad054a) (w 0x188c17b47258872 0x9342eb4623846e 0x122424c833c8baf 0xca424e833c8913)))) (q (q (q (w 0xa4418383030e06 0x126617682f905f6 0x1232393c27f0679 0x1b1c1bc82a30666) (w 0x1ca6176837b0606 0xa04395c23705ed 0x4ca396c4510d62 0x4ce0a3814b02fe)) (q (w 0x126424a82a908dd 0xbec1488329067a 0x1ac2237c2ed05f2 0xbe41a980c70e06) (w 0xc4064449585da 0x51a018c70308a2 0x1b6419e4499804a 0x1cc600680cc8e5f))) (q (q (w 0x125617682fb092a 0xa4a399c1b507e9 0xa4e08b81d10402 0xa4c10085f10b21) (w 0x104408b81d1037e 0x9fc19384870716 0x80c0e84293867a 0xa441498735822e)) (q (w 0x12c424e80a705f2 0xc1405183030062 0xdc17682fb0466 0x80c23740318122) (w 0x244018811703a2 0xa8c1bd4031806e 0x1c0c39bc6b10527 0xbec18183050476)))))) (q (q (q (q (q (w 0x1ce6176809105f2 0xc439c80910929 0x80408c81d08063 0x10ac19387108233) (w 0x1c0c226870f0852 0xa44048823b0232 0x13da388c0a70146 0x10f40c540318062)) (q (w 0x9441ce84108e73 0x9fe13f83270d86 0xe7611a82410afd 0x15fa361c2930dc1) (w 0x25604a83350676 0x4ca2bfc10b098d 0xaac1f7413388ce 0x684238473b8546))) (q (q (w 0x44c10081d08343 0x26404486528e7b 0x104c15584888e7f 0x1b4a3a0c4290856) (w 0x8c32946d38382 0x1d0e18282ed0606 0xbdc24d86030945 0x73c0e087428937)) (q (w 0xbb417d81170476 0x41c0c546038062 0x6860d581a08317 0x6ae28d834909d5) (w 0x6840bf8041028d 0x1c9a0d0c44708e2 0x264329472784f6 0x5123a1c0710046)))) (q (q (q (w 0x1d0a0d0c5f10342 0xbb418186030062 0x48423845f1860a 0x7bc2474603828a) (w 0xd2427241ef864e 0x26408a85508e8b 0x7f431586028e8f 0x180e0de81cb0402)) (q (w 0x1d1c2268447022e 0x1042056c0ab015a 0xc120f9c1d503e6 0x14b2056c5f1015a) (w 0xe722f8c439086e 0x1c9a118c231048e 0x80c25783530922 0x74430f83c30952))) (q (q (w 0xbe423f83290e7a 0x62a1cec11705da 0x13fc272818b8692 0x7c24c474989f6) (w 0x8cc3a484d48933 0x17c424d8503012e 0x183c280474985da 0x111c094874b886e)) (q (w 0x10dc24d82370db2 0x1d24281834d05da 0x51a094c0890132 0x4a41ce41478036) (w 0x12f2094c031015a 0x126e21e849b0316 0x12641838021028d 0xd4c1a7872d028f))))) (q (q (q (q (w 0x14d427a849b0a5e 0x264044812909c6 0xbb408b839d012e 0x1caa094c0ad0062) (w 0x22422882810c3e 0x45c1ce81470132 0xbb4094835906b6 0xa543864129815a)) (q (w 0xe7639183250912 0x114224cc3490705 0x73c11d86970382 0x45c17c82fb08fe) (w 0xaa432983068937 0x73c24d823b0382 0x126e08b82ed05f6 0x10441e081bf0341))) (q (q (w 0xa041c586170656 0x194c18382a9090e 0x22404c8233046e 0x45c0a3849b0d36) (w 0xc9439741a185da 0x12740d082f70c3e 0x264044869b088e 0x45c0a3849b012e)) (q (w 0x2b401882ed0252 0x1d60558074815b 0x22422684470c05 0x1d1c35181170aa2) (w 0x2b617680ad037a 0x117c15480af060d 0xbb434d80030502 0x252094c0890132)))) (q (q (q (w 0xfa435d4087810e 0x51e05585fa812b 0x7ca0d0c00904d9 0x83c23a41f38386) (w 0x21e04382fa8783 0x126224dc3cf0cf1 0x50405644998636 0x2b401884d6815b)) (q (w 0x135e04882f8897b 0x99a2fdc1bd0d45 0x1a6a301c2a9054a 0xeec33f46178bf6) (w 0x9f41af465380b2 0xfdc35a427b84f6 0x9f61c2841b0d76 0xfdc069857307d5))) (q (q (w 0xe141c1841b0562 0xfae04884d481a7 0x15021fbc2ed0c2d 0x7c183461787d6) (w 0x20c38180cb08a2 0xa34140467985da 0xbdc007837d0cf2 0x1aaa146c54105da)) (q (w 0xe7c098467f8636 0x75c0ec820f0d47 0x80423a46ab8602 0x24426f46d983fa) (w 0xd4c1a7828c8e1b 0x194e18d8652851b 0x134a395c09109c1 0xa02396c091012e)))))))) (q (q (q (q (q (q (q (w 0x8dc1a7835307ee 0x13e417682f905ee 0x10e408384988e5f 0x14aa24cc5090a0e) (w 0x27c33f852d0c1e 0xab418385450e93 0x1d362f8834d0552 0x1aac1c58749060d)) (q (w 0x1d3424f832b0822 0x11c2355c34d0be2 0x6b41c6813103e6 0x1c8c1f78545034e) (w 0xa9615482a5055a 0x69c2c5818907e1 0x7f41008471041e 0x10441c683910396))) (q (q (w 0x6f4152849f0656 0xab42a28130854b 0x127c0ad81f30552 0x11ac208832b082e) (w 0x146c0d5827c82b7 0x7ec15285f10d56 0x12640ad83910396 0x1fc1a680ad0b46)) (q (w 0x129c13d844701e6 0x17ec226846b07ee 0xbe404482f7001e 0x13e40de856505da) (w 0x13920adc6170e5e 0xbb417c815b012e 0x6ae2b284e482b7 0x140a0adc15b0a09)))) (q (q (q (w 0xf341d441f38e96 0x10dc126842f060e 0x8dc094850303e6 0x15041a781d3069a) (w 0x9ee14682ed05ee 0xa962728105098d 0x5540ba856303bd 0x16409c83b90d06)) (q (w 0x168c2eb84fb0a02 0x74c09481e705da 0x13dc2a0828d069e 0x185c13d82c9015a) (w 0x158c10286ae82eb 0x1cb4386872b0692 0x17c4219821d05f2 0x12fc261427b85da))) (q (q (w 0x244102827d0212 0x10e42198209043a 0x1fc396870d0692 0x106a13dc27b0a82) (w 0x8141e385610d9e 0x14b4277856307c6 0x9f2146c21d0be2 0x13943a2827d840a)) (q (w 0x10e4219821d0356 0x42c25f84c48657 0xcac27f434f820e 0x9ec2a0807f012e) (w 0x14140ad834d02ea 0x5d6047867882b7 0x34c13dc43904f9 0x10cc10e86bb040a))))) (q (q (q (q (w 0x155a069c1e70872 0x39403a40b98172 0xbec0088447028e 0x17ec0de83f7039e) (w 0x1352072c46505da 0x11ba0a3c3eb092a 0x13fa13ec2fb0e62 0x175c0f94147828e)) (q (w 0x7b40c682188657 0x6d425f822d07e6 0x414263832b0433 0x89c0b2870a871b) (w 0xea610485630456 0x13ea0efc13903be 0xc1c133809f0dd2 0x79c0ef8501049a))) (q (q (w 0xbb41c684f70656 0xbd423e8375015a 0x39403f869b09f2 0xd4c3588337091a) (w 0x56c0a38339064a 0x56c19c84e5069a 0x7340fe86a4882f 0x8ec1c584470382)) (q (w 0x39427c446585f6 0xd4c3588337091a 0x11be0ad83250672 0x86424ac46503e5) (w 0xbb4082838d098e 0x39420b847d06ea 0xd4c3588337091a 0x51c0ad83250672)))) (q (q (q (w 0x1194280438d869a 0xbb420b849503be 0xcdc24684f703ce 0x2b40ad8353064a) (w 0x12661a6814708de 0x140434f824d0b9d 0xcac10c81df098e 0x13dc0f3838d0932)) (q (w 0x11f41ba82ed05fe 0xcdc24680e508de 0xc9419c83530d62 0x2b41a6814702b6) (w 0x2e41d4849483bf 0x13dc0f380070032 0xbb40ef809b013a 0x1234056846f082e))) (q (q (w 0x56c1928353066e 0xce4272834d028e 0xbea00cc4ff02b6 0xd7c14884a70d36) (w 0x125a0a3c325093e 0x51c393849d01ca 0x39617685fb064a 0xbb426a809104f9)) (q (w 0x12ca0a3c01906e6 0x129402e81df834a 0x118c07380f702de 0x744008844708b6) (w 0x29c05182030a76 0xbec24f82a9060e 0xdcc19282ed09aa 0x51c19d80970032)))))) (q (q (q (q (q (w 0xdcc0d5405d82b6 0x9ec04a8512814f 0xbec133807f048a 0xc6c15d850d0b56) (w 0xbb421c8383070a 0x1740538331069a 0x13da073c15b0032 0xd3405680e701a6)) (q (w 0x6402e80a70662 0x13da053c4e502b6 0x12fc0f940e7815a 0xab421983a30412) (w 0x127c2bf84390552 0x171c2068373069a 0xcec02e8019064a 0x16aa07bc15b014e))) (q (q (w 0x51e21c83830636 0xe8c04f85730a01 0x127c15482ad060e 0x1034073814703ce) (w 0xcec07b84bb0b8e 0xd34176805d014e 0xdcc0ad83250662 0x1a8c208405d8032)) (q (w 0xdcc072815a814f 0x104200cc05d0032 0x1d4228848f0722 0xbec00881ff01ea) (w 0x6404b8551039a 0xbb402e85fb037a 0x66282815b064a 0x5d4381873105f5)))) (q (q (q (w 0x1194370405d85da 0x1ac434d856904c6 0xc0c1bd87290546 0xde419b833305da) (w 0xc1417683030046 0x2a418240758032 0xad421740a989aa 0x3d61e3819681cb)) (q (w 0x11441c881ef0821 0xbec0e781cd0d6e 0x3d621b80f481ef 0x13ea0a3c6150451) (w 0x8c4043415b8b46 0x21e19a82ed0482 0xc720b7c07509fd 0x3dc17c41758cca))) (q (q (w 0x7ce10086d683df 0xc0c01180910e7d 0x6418282ed03ff 0x11d40ef80428433) (w 0x1114226811908ae 0x6fc0e880cd0022 0x21e2e38203010e 0x47c09c83a50a01)) (q (w 0x158c34e81e5079a 0xf441f841df881a 0x121c2268475034e 0x594281873b0476) (w 0x7bc0df81df078e 0x65c11983bd05f6 0x27c25e843909ca 0xcc417d83030046))))) (q (q (q (q (w 0xc1405182ed05f2 0x5bc10c84d509f2 0x135405180870032 0x2b410c82f905f6) (w 0xc1417683030046 0x21e00c80a90032 0x10e41a48179032d 0x2a606287428147)) (q (w 0x3fc35a81f90a91 0x162a07fc20502c6 0x5e609884750416 0x3fc20d83c70d69) (w 0x7cc0bc817d040a 0xd2421c81bd0a02 0x119c22684fb048a 0x2240118099088a))) (q (q (w 0x27c05684f70cfe 0xc0c05481ab00fe 0x64182816f05da 0x13940438075012e) (w 0x194c2244075812e 0x13a4346834f09e6 0x8bc04f80ad0aba 0x2a608382ed05f6)) (q (w 0x2a407fc2030d41 0x8c06280ad09ee 0x2a617682fb05f2 0x179c0bcc3650511) (w 0x10e418d86bf0706 0xd9404d80f082fb 0x34c051820702f6 0x10e40f0821b032e)))) (q (q (q (w 0x5f428681e70bda 0x27c17682f90662 0xbe4198817d09d6 0xbb417d823305da) (w 0x79c2b9851c8147 0x5f4246850d0496 0x7441188011088e 0x171c10183350382)) (q (w 0x27c05480e70146 0x6418283030046 0xa44198816f010e 0xbb403a82fb05f2) (w 0x6f405580f6810f 0x8c03a82f9010e 0x6417683050606 0x1d619c84f48033))) (q (q (w 0x1761bc805d0d61 0x8aa00cc0190a09 0x28e1078087834e 0x7642108217014d) (w 0x2413440a783ae 0x1b72054c23505f6 0xb1c0d040d3846a 0x8e412883db05f6)) (q (w 0x11cc2228485096e 0x4c4233846b08da 0x104c15583a10312 0x153c055842b0b72) (w 0xc0c01180ad0422 0x39e00c830505da 0x13ea078c3d5084d 0x6c13440f78b9a))))))) (q (q (q (q (q (q (w 0x188a0b7c247060e 0x104c244417d8716 0x1720cbc24b0bb6 0x17617683030526) (w 0xedc0ce839d0a05 0x187c0888153029e 0x9b401785010272 0x4a439f828f0bd2)) (q (w 0xbb40b782fb012e 0x79c00c835906aa 0xfac17d4129818a 0x4a427c414f85da) (w 0x4a617682f7029e 0x25c0d581e701ed 0xd5417682fb00fe 0xd5427f80190252))) (q (q (w 0x13dc27c814f0032 0x40411240f7815a 0x6fc08c870f0d8a 0x122410185c70812) (w 0xd5417a82910916 0x4a600c835b06b2 0x17340ad40f781ee 0x150403f80970356)) (q (w 0x641aa82ed01ee 0x641aa84ff03ce 0x3dc30b414f89f2 0x3de05684f7029e) (w 0xbea0a7c7430605 0x3dc176830503fe 0x8c228873682b7 0xbec18180890132)))) (q (q (q (w 0x5be07b82ed060a 0x122c05781c104fd 0x1c3c125844f090a 0x4e434882010a3a) (w 0x8240ee81ab0d42 0xa4407f87410466 0x27c0f380c506e6 0xc1417683030046)) (q (w 0x2be0ad80f70032 0x9420d0c71109a9 0x68400c41df8e4e 0x3dc18282ed0606) (w 0x2be05781a182b6 0x10aa0f7c23302b5 0x1a820ffc70f0bc6 0xa4424581ff0402))) (q (q (w 0x159405c817483ff 0xccc27787410412 0x7fa05cc1e705fe 0x14aa0bac0230496) (w 0x8240ee813906f6 0x1b8415182ab0856 0x188407f80b902ea 0x27c0f380c50522)) (q (w 0xc1418181ef0046 0x56c07b801905da 0x1c4426f40b9815e 0x5d60ba86c283ff) (w 0x18840ff833300ba 0xbb418180230522 0x2bc05c8233060a 0x17600c80f702b6))))) (q (q (q (q (w 0x1c6c09784690919 0x198c38b838b066a 0xee4289824b032e 0xc0c11f802304ea) (w 0xc6c3298515060a 0x6405682ed06e6 0x56c148822f01ee 0x1740f7850d00b2)) (q (w 0xa443108174815f 0xc0c05cc0230666 0x7bc0578511060a 0x3dc00c82ed018a) (w 0x1760d0805d02b6 0x135c07b814f0609 0x17602e82ed05f2 0x77a057c73f05f5))) (q (q (w 0x1c3c0cb84850922 0x1a8439c82010a16 0x3fc3a084e7020e 0xc400c80af0522) (w 0xbb41818023097a 0xcc41b980f7060a 0x17405681ef0a0e 0x2bc39f82f8815f)) (q (w 0xbb418180230062 0x2be07b805d060a 0x640b782330171 0x3dc18283030062) (w 0x17417680af0a12 0x2bc2848379015a 0xc607b80ad00ba 0x112c34b86d50dad)))) (q (q (q (w 0x119c2368185042a 0xc0405381d903ae 0x1761ad81bd05da 0x34c140828f04cd) (w 0xc1c05480ab08a2 0xbb42fd80ad00ba 0x641ad83590062 0x10441cf825080bb)) (q (w 0x75c2358421090a 0xd6c18080a703b2 0x2a6302822a814f 0x5f409840af8422) (w 0x12242228467015e 0x171c2c982fb0132 0xd6c1ac8129037a 0x17405383070156))) (q (q (w 0x2b400c81bd0bf6 0x641aa803105da 0xa0202ec03101ce 0x641ac835b046e) (w 0x17417c83f705ee 0xc4073803105da 0xc614884888033 0xe2202ec3e10759)) (q (w 0x1792053c43d05d2 0xd1c14440ab879e 0x62421340ad8682 0x2e635e86c8815f) (w 0x1aea073c1990409 0x741d340f787ce 0x6741f940ff84d2 0x53e1c882fa8253)))))) (q (q (q (q (q (w 0xfca0adc23f0765 0xc417c416f859e 0x694115403185f6 0x5f610583c082eb) (w 0x171a0cbc00b03a1 0xb1c2444199837a 0x69610880e28343 0x77e21882b70865)) (q (w 0x1a720f7c0ed065d 0x7fe102820707ca 0x56a10cc1c1039d 0xfa4102415b823e) (w 0xdea112c2070d3a 0x113436c42298582 0x77e0ef86588463 0x8140b183c90835))) (q (q (w 0x69e0d386d88473 0x17720a4c0350291 0x10e43144241862a 0x91e21e8402848b) (w 0x182a0c5c43d0315 0x10dc0ff416b82d6 0x92e095858883ff 0x332126c2330d65)) (q (w 0x5cc1f842518076 0x98e08a81ce82e7 0x13aa025c04b01b5 0x56c2154275812e) (w 0x56e1aa85850b72 0x9ee11386f3018d 0x4640e8811b0949 0x10f421b852e8237)))) (q (q (q (w 0x89c0d3822a83a3 0x3c213ec70f034f 0x57423d40f18426 0x9fe0d6870e82bb) (w 0x9ea0b5c16b0729 0x1b6408d427b8406 0x89c13f822c8237 0x9fc0ac86d884ff)) (q (w 0x6fc0e6415984fa 0xd5429c815a84fb 0x4ce222813282b7 0x8b4113820d0c55) (w 0xa3e0ff856084ff 0xa4e10b81210b15 0x7660de812703b1 0x8aa07bc36b01ed))) (q (q (w 0x5f2151c213033e 0x6b61168227035a 0xaae212818d07b5 0x6b624586d90359) (w 0x33213dc08b04f5 0x67433b4197832e 0xeb4016825c855b 0x2f4347402d8756)) (q (w 0xda418a830a84bb 0xb0605e85ea856f 0x190a090c1210249 0x3ec07741258872) (w 0x5a0fbc07b03ee 0x5840bd817700f2 0xf2c1378271000e 0x7dc20d830b0056))))) (q (q (q (q (w 0x1ccc293401780f6 0x5e00b830e80f3 0x3ec20d83bd00f2 0x6415d8285065e) (w 0xdfc173810d05ca 0xffa03cc33f0706 0xdfc1728285002e 0x13b200bc33f0706)) (q (w 0x6d400c81070966 0xe0c03c80170a4e 0xcfc1bf82e50032 0x1e400b84ca80f3) (w 0x6419f837f05ce 0x1e6015825e802f 0x14140bbc67109f1 0x183c187809f017a))) (q (q (w 0xe0c08582eb0cf6 0xa1419f828706fe 0x80c2ec410b802e 0x13b4119817b812e) (w 0xe0c083810b0a32 0x42e00b8019067e 0x146401dc03b0885 0x58a137c4cb09ba)) (q (w 0xac061825f0c5e 0xf1c1fc830f0616 0xffc07680fb0836 0x3ac1bf8383050e) (w 0x64137402b867e 0x5c1c1810d0056 0xcfc1bf82e90216 0x30e00c84fc8057)))) (q (q (q (w 0x3bc20d81610795 0xffc187807b03ee 0xac17581090186 0xdfc1428287002e) (w 0x1bfa00bc33f0706 0x73400d8039037a 0x1872015c0c7019a 0xd8c00b407b8466)) (q (w 0xd5c1e9842a81d7 0x32c00480c681df 0x42e1b4872481f7 0x32c00e801f074d) (w 0x2fc03e410d8c4a 0x7de308822a80fb 0x32c0e1801d0b01 0x7dc0eb81db01f6))) (q (q (w 0x15bc14440fb8bfa 0x102c37c41c381d6 0x151c1ae41db8b92 0x97e1b486ba83ef) (w 0x90e153824304cd 0x19d2137c00f0ddd 0x2642fb4271868e 0x7a2153c1bd0112)) (q (w 0x1c82173c0dd0e3e 0xbc417c42e98112 0xbb604885a485d7 0xe8a10ac2150c4d) (w 0xe4a180c3a50c96 0x23c22643038ace 0x10e400b40838106 0xe2c38d8146802f))))))))) (q (q (q (q (q (q (q (q (w 0xe2c38d8648828f 0xb5c1718288860b 0xc6e2a582f6860f 0x32a0a2c1b10289) (w 0xc3a065c0330042 0xcc2de431d86c6 0x7ec20583028657 0x682181c6f705f6)) (q (w 0x27406d41a1857e 0x66e0cd8064866b 0xfba19cc03904d9 0x1e4328433b8596) (w 0x66e15c819a80f3 0x4b215cc3190ba5 0xda4092412d8c26 0xf8c1b7860c824b))) (q (q (w 0xaae15584288683 0x99c136801f04a5 0xd5c15e837684a7 0x2fe05f81e2869f) (w 0x8aa013c0270621 0x84407d865702d2 0xd4e2a986da81f7 0x16021aac2110cd5)) (q (w 0xd661c58615021a 0x170c046800b0aa1 0xd7e119845286b7 0x5a1b1c2f10df1) (w 0xd2c11c401786ca 0xc6e119831a8473 0x70a040c0810431 0xacc22041c3887a)))) (q (q (q (w 0xb9e18c82e68433 0x192181c0910605 0x196037806b0326 0x1c22035c58d0a55) (w 0xd9c1c0406f858a 0x24437c419385ae 0xcd6028833485af 0x34a1b2c3190c81)) (q (w 0xbf417c82ef05e2 0x2ec18c868485f3 0xdde2d385ba86d7 0x3ec052835b0461) (w 0x8442fe85870c0a 0xa5426040a58cae 0x3ee11982fd0df2 0xc321c0c2bd06f9))) (q (q (w 0x42a186c25b06ce 0xda4345438d8ab6 0x12e04e804a872b 0x190a1cec63d0b1d) (w 0x130417d439f850e 0xea615483a28743 0xeae19f83450511 0x15b21d6c0a10c9d)) (q (w 0x1c642c143b3887a 0x2ae05585da8783 0x63a1cfc36d073d 0x61c1ec812b0496) (w 0xd6c2f9412b842e 0x63e302818e8497 0x18c2187c36d061d 0x6429443c986d2))))) (q (q (q (q (w 0xf4600c84ec8797 0x148a1e9c31d0511 0x7f429d43db8032 0xa8c36c827e87c3) (w 0xf8e31c815884ff 0x1462171c2e30711 0x32c09943e98032 0xf7c12d83ae8197)) (q (w 0xebe01082a68267 0x8443388593039e 0xebc0ea43df837a 0xc4a0eac1bd03ae) (w 0x3e20ebc671013e 0x42417140f98696 0x7de20981f685c7 0xd2e1f3836f085d))) (q (q (w 0xebe11381fd03e1 0x5e216dc2db0511 0x5e61718383055e 0x39618580e50cf5) (w 0xb8a093c1270289 0xda43214145868e 0x66c03442af8a7e 0x102c0a785b480d3)) (q (w 0x31a0a7c091081a 0x10a0cdc0cd0df6 0xb841d942e388b2 0x64421843478512) (w 0xdb403c419187ca 0x4041f94079850e 0x22c08c428787aa 0x8ec2b886b68707)))) (q (q (q (w 0xbec20785b48477 0x1e2006c00d0016 0x117c05843b3862e 0x23413140038006) (w 0x10e418a82ae811b 0x98e16882da8163 0x1132157c3150c6d 0x18fa0a4c1210292)) (q (w 0x10ba168c33f068a 0x198427f42db86da 0xc6405d80da867f 0x6342c540bb808e) (w 0x68c1f981898312 0x68e26082d6831b 0xdfa1eac01f08a1 0x9436543e784c6))) (q (q (w 0x9f60fe827c804b 0x7521fbc1670b05 0x1af438a43f98122 0xc02143c3cf050e) (w 0x109c22584050902 0x5fc38a44038c4e 0x8407e41018202 0x64410240218b16)) (q (w 0xa2416e83c50ac2 0x21e109808682ff 0xfa0d0c2cb0341 0x123422b86030caa) (w 0xfe04482e9088a 0xfa07dc64701f5 0xefc2ff80fb0122 0x42c073841a807f)))))) (q (q (q (q (q (w 0x39e1a4843904be 0xb2c133801f007d 0x3ee04c823a807f 0x12a211dc6e70635) (w 0x102e17d831b85de 0xbdc20883270951 0x5c420581c70636 0x10e400b83e682e3)) (q (w 0x157a00bc31506d2 0x52423a41c7868a 0xbde01081f08293 0x162a090c1fd0241) (w 0x9fa057c217015e 0xf5213fc037089a 0xc6e13682670012 0x10a193c6b904fd))) (q (q (w 0x13da000c0b30002 0x1554188404382ae 0x54e0a984f682af 0xc46218869307f9) (w 0x128a0f6c1ed0c4d 0x8cc0ed82f30476 0x6a423b423b849a 0x1bac113822d041a)) (q (w 0x60425241a98546 0x8b400d82270706 0x22c10180cd018e 0x93600c84ca841b) (w 0x191a0e3c43d038d 0xdec1f185cb0466 0xcdc179c0190596 0x3e2199c59b0666)))) (q (q (q (w 0x8417c40f9850a 0xeec27b41d583aa 0x89c0e482fa850b 0x12bc0be8399072e) (w 0x1bc323848b0952 0x6f40f982330bfe 0xe0e1198302868b 0x41402543978692)) (q (w 0xe661b786088097 0x5e21ddc43b0791 0x26435b41798212 0x4060c181008793) (w 0xa9a006c08f0019 0xe2c086408f8122 0x60e0dc84f6821b 0x13da08ec11d09ed))) (q (q (w 0xee427b41b9876e 0x6ee0dd84f6854f 0x13da0a6c14d09ed 0x16427b405580aa) (w 0x13602684f680b3 0x13da024c04909ed 0x4d427b41e783ce 0x4e609c84f6826b)) (q (w 0x13da029c05309ed 0x55427b4137826e 0x5460a884f682ab 0x16a09fc141027d) (w 0x5040f4405b8282 0x7a605085c48283 0x10a1d8c1390761 0xaba06ac0d501ae))))) (q (q (q (q (w 0x79c37140d785ca 0x80c0cb820c85cb 0x4dc003408b8116 0x83621b828e832f) (w 0x4f40b180e9000d 0x3040ee40e98276 0x80438240c1826e 0x7c01180c8826f)) (q (w 0x78410e813e803f 0x11c00386ad017e 0x2f406f805100b2 0x2fe09c82e48047) (w 0x9e4014829b00d9 0xa0c14281bb02aa 0x197a014c10f05be 0x3c2a8406d8aaa))) (q (q (w 0xc44144400f8022 0x183c1ee836d0193 0x9bc39a410f8696 0x14ac035857b0bc2) (w 0x18c414681650406 0x82429580e30a22 0xb6c219860f079a 0x1ae1ed83ed06da)) (q (w 0x144209dc0970e69 0x158410681fb0baa 0x1ac144813b09de 0x43a035c3db0682) (w 0xa34219410f8372 0x834144836d05b6 0x4f6277834107da 0xdb41a181ef043d)))) (q (q (q (w 0xf0c03d851a827f 0x64417484ab05ba 0x15840fd82050972 0x4fc144828b078a) (w 0x14440de812d03e6 0xd041f684ef027a 0x1ac087852b0716 0x51c012413d87b6)) (q (w 0xfec1e685e10a8a 0xd641114147850a 0x10cc15c820909be 0x146c0a3828906da) (w 0x8cc0e081bf0232 0x3ec0bd85c7012e 0x4f410181990a22 0x1ac087852b0682))) (q (q (w 0x90c333409787b6 0x43e1c5807b0c6a 0x1760dc813500b9 0x4d626c85ab0605) (w 0x151411f85a90d29 0x147426d8091027b 0x1b920a3c25f079a 0xd9c16a4155835e)) (q (w 0x96c18b830a82cb 0xa640fa419186ce 0x3ac1bf8289043e 0xeac08583170e26) (w 0x1a20eec3690696 0xada002c005009a 0x13ba026c01705a2 0x82425980c10cca))))))) (q (q (q (q (q (q (w 0x79c26684bf036a 0x3ec01f826c80d3 0x14542d582cb0c3a 0xfe28985110a1a) (w 0x3060f1811d032d 0x10b4189823f0bdd 0x2f417281e1023e 0xfe01f850103ce)) (q (w 0x30a08ec68d0d01 0x11340d3403f807e 0x165c19482f2832f 0x13ec048806f0a06) (w 0xfc0f7c4ff09aa 0xa241508360807f 0x69c11c837d0926 0x140c27282cb0b2e))) (q (q (w 0x5841cf82ff083a 0x57c0ef82090e3a 0x79c05e85ed09f6 0xc4a0fac03f09f2) (w 0xa241b7842f056a 0x82434084ef0472 0x17b40af816103be 0x7d428881e7017a)) (q (w 0x7bc061803f073e 0x6b41c5861a807f 0xb2c2cb837d064a 0x140c0de864d00de) (w 0xc6a0afc4fb0a02 0xfa0b0c08905ea 0xeb201fc4ff02be 0xf841ad85370402)))) (q (q (q (w 0x147426d864d0a7a 0x17f40cb415f837a 0x11841548544832f 0xf341f78707052a) (w 0x824105820f086a 0x43a0d6c325069a 0xfb428985ab0bfe 0xde432d8558821f)) (q (w 0x7ec20d833105ca 0xf1c0f08209044e 0x10dc0f380bd0bda 0x1bc08741df8682) (w 0x5c20efc1df0a1a 0x1ec11986690c36 0x149428c806f0716 0xfc00c83ed03be))) (q (q (w 0x77e1f6834482e3 0x5c60b8803f09f6 0xa2c087820d09c9 0x143410684ea821f) (w 0xd0403c8289021e 0x57a03cc01909fa 0xfc38e807903be 0xeb203cc1710642)) (q (w 0x10dc04b410f8232 0x79c05e868c812f 0x1e404b415f844e 0x10e4072403f807e) (w 0x6427e8369062e 0x79c0704079807e 0x13a41a4813481c3 0x10e408582090d02))))) (q (q (q (q (w 0xd24158838481cb 0xda421c812504be 0x39c1de807a824b 0x4f4269407b807e) (w 0x8241e682270406 0x1ec396810b04be 0x1ee280803f00f2 0x4d621c834902f1)) (q (w 0x93409a808b07a1 0x1ec18f84dd0076 0xee03c803f0032 0x13ac26481090249) (w 0x82428f8681097e 0xec00c85190216 0x20c0cd403b807e 0x83c195817d08e2))) (q (q (w 0xc5c1d9834680f3 0xda4072807b848a 0x39c34084d28107 0xeec08583c70412) (w 0x1ea084c2c10dfa 0xf14144407b86d2 0x134c12280e7027e 0x20c0cc853d00f6)) (q (w 0xfc01d843b0212 0x70c18b814680f7 0xec1b4807b048a 0x1ee00c84fd007e) (w 0xd041e383ab0835 0x7e41ff40838876 0x20c1f2828902c6 0x42c12f8341038e)))) (q (q (q (w 0x7ec01d803f0107 0x154201dc0c300f6 0x3c2a1800b0012 0x1dc1b580068013) (w 0x5fa005c3190afa 0xfe21b8341027e 0x1b604d809d00d9 0x139418c81e70046)) (q (w 0x1a203bc03b0e3a 0x4742774069820a 0x2f403b852d00d2 0x16407081e70046) (w 0x18fa034c03b0632 0x30400a809b0052 0x1a4142818301aa 0x38401185ed061e))) (q (q (w 0x16427c81e7017a 0x55a00ac03b0632 0x33c011c09b013a 0x6b41bd40298632) (w 0xa94034c33f059e 0xa406f809f01fa 0x140c00580f30632 0x344011400b8a02)) (q (w 0x1a426340298632 0xf34094800480d3 0xc2403284350576 0x53413b400584aa) (w 0x1944144804f05a6 0x16402f80f9000a 0x1a405b80bb0632 0x27c2ba80fd0412)))))) (q (q (q (q (q (w 0x74c17f802905ce 0xec00a80590016 0x1a425f40058a06 0x140828503054a) (w 0x16280801501e6 0x14014c19909c9 0xfa002c4ff002a 0x5401d802903a6)) (q (w 0xc140ae4005800a 0x12fc17181a6802b 0x464006801b002a 0x140c1f08537019a) (w 0xa628084d507d6 0xa2027c1b502dd 0x1401d8261083a 0xdb41e386308053))) (q (q (w 0xd0436882890836 0x17e10681ff086e 0x3b41a9406589b2 0xa2407a836d065e) (w 0xbac10683410662 0x3400d85f909f2 0x24429b80cd013e 0x1c7427282ff00ca)) (q (w 0xa60028029012e 0x4b430d86b10c31 0x14c2032c1bd0716 0x46423880650146) (w 0x6c05085f308a2 0xd6c1f080cd018e 0x134a032c4d50122 0x1940cc81d3007e)))) (q (q (q (w 0x6740be822a807f 0x6c0508043089a 0x31c08c8111005e 0x2441ad85af019a) (w 0x7ac0328285007e 0x31a01fc03b03a6 0xfc27f40438496 0xec02680050052)) (q (w 0x93c34c40058186 0x167a014c38b021a 0x17fc2e5403b83f6 0x13ec2cb82330c06) (w 0xd1428f403f8592 0xbbc0d0403f807e 0x1361ce86f905fa 0x13e417f841d007d))) (q (q (w 0x135201fc0c309fe 0x19601f8005017e 0x17e417882d709f5 0x6c00681d305fe) (w 0x19404880cd018e 0x77201fc0c3007e 0x1426a80658872 0x8cc0264069807e)) (q (w 0xf8403c80fd013e 0x154429e816d0332 0xda407284fb0122 0xd24181404d818a) (w 0x664119843909e6 0x1a4026851f0a2a 0xfba026c0c3007e 0xef4191835f0342))))) (q (q (q (q (w 0x134c11c80e70512 0x2540bd821b079a 0x10e4085825f01ee 0x13841b480650466) (w 0x1a61b4871309b6 0x10e407b83ab0705 0xfc026800500d2 0x27405a406989f6)) (q (w 0x79c08381e3053a 0xc0c11284dd0836 0x10e41e880f70756 0x1a428c823302f6) (w 0xfc00c804d0272 0xa5c144403f800a 0x16418c86510732 0x1354026c257054e))) (q (q (w 0x1de021847080d3 0x54c08f858b041e 0x15440b681110b66 0xa9c1f084f90a7a) (w 0x1340f580690122 0xfc12b82a70762 0x32201fc0c3000a 0xf741a0843705b6)) (q (w 0x13601f80050372 0x6ec20082d90059 0x10bc1a686550996 0x642918519086e) (w 0xfc00281b907ba 0x4e41da402d809a 0x162c08f83b480d3 0x152410480690a1e)))) (q (q (q (w 0xfc01680050032 0xb84144402d809a 0xb41ca80c2809b 0x2e2002c005007e) (w 0x1402004c0090596 0x52016c4fb0de2 0x1704115820103fa 0x1404002841d0362)) (q (w 0x17cc26a40158a06 0x45401784710016 0x49c372820b0226 0x139432680e303b2) (w 0x74c0a081bd0a02 0x140d880150332 0x1cf405184708017 0xf8429b80370be6))) (q (q (w 0x2c01640158122 0x13fc28180c3000a 0xb604482ea8017 0x2c00281b10719) (w 0xda43898514807f 0x1a42d881d880d3 0x147a034c369062e 0x1cac27080b10b4a)) (q (w 0x2c002803f00d2 0x6c41c6800a807f 0x30c002803f0a62 0xf3436684fe8017) (w 0x6c43438209086a 0x40c03f81da807f 0x1b4412d831280d3 0x131c152806100d2)))))))) (q (q (q (q (q (q (q (w 0x1b6c10484e5097e 0x2c36683cd086a 0x7ec00281b1017a 0x13e401f84ff0406) (w 0x2f41b284fb000a 0x191201fc00b09f2 0x165c27f4061820a 0x1a412e84fa80d3)) (q (w 0xfc1a684f90016 0x7cc0448120807f 0x8f42ea80fb0b22 0xfe01f8005037a) (w 0x4640ae81850b21 0x13541f5822b07c2 0x1401f81b1083a 0x1400a84d480d3))) (q (q (w 0x562818069007e 0x6c434386a907e1 0x42c1d583cd0412 0x2c21c80f704be) (w 0x147a01fc005002a 0xeac270801705da 0x5401f80f700ca 0x6427e800b000a)) (q (w 0x71417884108017 0x5e04486d2802b 0x13f427c805f09c9 0x6400584b3007f) (w 0x6c00b800280bf 0xe3a386e503b2 0x1400185490a01 0xbfc02f82090016)))) (q (q (q (w 0x24439e80768007 0x83c10580050006 0xe11580c300be 0x1aa01ac03501a5) (w 0xfc005405f886e 0x5aa01fc71d0032 0x128c20681bf046e 0x17a032c1170af6)) (q (w 0xfe0058005007e 0x175411e822107f1 0x1401f80190006 0x1940fd8082807f) (w 0x14005819f07da 0x6427e803f0006 0x193408780c68007 0xd6c25c81fd037a))) (q (q (w 0xfe2f9859c800b 0x6c401e86890b49 0x196199850280bf 0xf8a034c71d09e9) (w 0x1baa035c33b052a 0x1c3c113822b0202 0x103c339407b8232 0x19427d40838b2a)) (q (w 0x341ab81a280cb 0x9941d040958066 0x2c61bd82bd012f 0x94a05ac0030a09) (w 0xa040b0807b0466 0x1ee1be806f0c02 0xbfc31d86390906 0x36205bc35700de))))) (q (q (q (q (w 0x75205cc1e7017a 0x2e427c40bb8422 0x15426340c1854a 0x166403f80bb0182) (w 0xd5c16680f305fe 0x2d426a80b706ea 0x1c3c303822a816f 0x3fa060c48b0c66)) (q (w 0x102420682ab0492 0x1a6c17a81670396 0x3041008119045a 0x122c25a828106f2) (w 0x1bc300837b057a 0x1941f680b70183 0x1bc04a40b7816a 0x2560588091019a))) (q (q (w 0x33401c8033016a 0x13ec05b809100de 0x1a600180688163 0xd441ab848b00f5) (w 0x1ee037863b0906 0xa9403f80550171 0x166427484d3098a 0xd5c17f80bb0e3a)) (q (w 0xbfc03d82cd06ea 0x1a406080b100d2 0x156058806507da 0x25403a838105f1) (w 0x33401c803300de 0x2c400180550122 0x13ac13a808280ab 0x111202ac0b100aa)))) (q (q (q (w 0xfe422e82fd001e 0xb40de80210d82 0x12141c88252801f 0x1c42358411039e) (w 0xf3c004813100e6 0x1af40de8415042a 0x19605481f08013 0x16da034c2cb0935)) (q (w 0x108c027406f8cfa 0x8ea027c5a10cd6 0x1541b98003087e 0x5e00b804080e3) (w 0x7400b808104fd 0x6c42c8804f0296 0x1c428f80fb022e 0x1ac200bc055016a))) (q (q (w 0x7606083570352 0xd4416281a90501 0x99c01a826a8083 0xd341a880410c7a) (w 0xb41a780c1017a 0x5c1f68055003a 0x135200bc4f9016a 0x13ec02a801705da)) (q (w 0x2240898148802f 0x1a1c25c85830416 0x6341de841b03f6 0x14d416581b107ea) (w 0xdcc21f83310e8e 0xf7c0a1822a805b 0xbfc01682110b26 0x2d2016c2ed0006)))))) (q (q (q (q (q (w 0x15401683ed003a 0xd3c05d401d802e 0x7417f82ed016a 0x8f200ec01700aa) (w 0x148417f821107f2 0x84118402d8006 0xd614982110782 0x15400b801d0059)) (q (w 0x760828576802f 0x63a016c2350671 0x10610b81870d7a 0x13e18a819507a5) (w 0x6f404280930bed 0x17f41f0864e80e3 0xbb42904075837a 0x20e38081e480f7))) (q (q (w 0x1a042c4130915 0xc9a024c0530092 0x7c401f40538102 0x624020403f88e2) (w 0xcac01f4041837a 0x89c0b381810416 0xfe1ad822d0b06 0x9aa049c16902e5)) (q (w 0x94a00fc033003e 0xf8c1ab84850522 0x166c37a859702b2 0x2a628180958596) (w 0x98400c80550a51 0x165a054c0a90163 0x140c1e7859b00d6 0x1ae27f80a90162)))) (q (q (q (w 0x25427140a985da 0x1a405484e109be 0x138403584df09c6 0x25a034c00b0152) (w 0x1e2035c2bf058e 0xfc0cb81fd0402 0x17e201fc32b06b6 0x244016801f06c6)) (q (w 0xcc01c806a803f 0x24406380cd003e 0x28401a401f807e 0x17c00f402d8ce2) (w 0x10c09785e0803f 0xcc0f6847108d2 0xfe1e780cd0056 0xafc16381f70cc5))) (q (q (w 0x10e143821301e2 0x2440158093007d 0xae1e783730086 0x33401980390949) (w 0x7c0158068807f 0xe8c01283a4803f 0xbb400f8504804b 0x1be2005c0190016)) (q (w 0x12b41e1401f880e 0xbf41c98295067a 0x1be4119814f05de 0x1a404583730232) (w 0xeba005c0910016 0x84409b80210146 0x1352015c1bd0af2 0x29427c400b8016))))) (q (q (q (q (w 0x17e00185168087 0x13fa021c0430169 0x1a627e826100aa 0x4cc1d5843d0705) (w 0x140400581b90272 0x13b2035c04300d2 0x1ac13d843d072e 0x2c03485010272)) (q (w 0xc29940438086 0x10e00c804280d3 0x16fc01e80370195 0xb201bc1170102) (w 0x10c01b81bd011a 0x984001807a805b 0x14ba016c043005a 0x7f403b40378006))) (q (q (w 0x4ac2a884b902da 0x17d4115403d837a 0x11e40db838b0bc2 0x18b2021c44b0d96) (w 0x1cc021406b8202 0xfc2fc81fd0382 0x464063803d04a2 0x1ac06680390066)) (q (w 0x244016800b07da 0x2442d28019016a 0x840fe80648017 0x2c26a402d8b26) (w 0x8041fb86768017 0xe600d80cc8067 0x31a01ec38f039d 0x33400080398072)))) (q (q (q (w 0xbdc2c94001818e 0x53c208403f8422 0x12fc0e08073083e 0x113c22c80010166) (w 0x212021c039018e 0xfcc1df803d0586 0x6d40e0807307e2 0x113c22c80010166)) (q (w 0xfc0218039018e 0x6048827d08ea 0x2d201ec27d00ed 0x21c05a40018002) (w 0x8a2000c00b0002 0x10e36c84610c72 0x8bc13986a70625 0x27c2fc807305f6))) (q (q (w 0x31c01c802f001a 0x95c0dc8091019a 0x140c28084fd09f6 0x16cc157400d814a) (w 0xa9c048824104c6 0x19628f85270a5a 0xb6108802d044d 0xc5406b85df0091)) (q (w 0x95c0dc84f909fe 0xb427e806509f6 0x4005800d0a02 0xb60018534801b) (w 0x7a4107817508a9 0x244066803d0072 0xec402f403986b6 0xc29082570072))))))) (q (q (q (q (q (q (w 0x14a201cc0690372 0x3401680390006 0x19ba000c0010016 0x164c0eb811f069a) (w 0x64000400d8422 0x404881188003 0x6c369827e8003 0x404880c7019a)) (q (w 0x2440024001816a 0xe2c30d8028800b 0x11d4238848508d2 0x244182827d0232) (w 0x400582ff000a 0x45c02940058186 0x2d400280010037 0x10ac20283a8800b))) (q (q (w 0xa6108866d0806 0x9434c83d7049d 0x112c2338475090a 0xd7424184a0804b) (w 0x104c1d182a90602 0x84c213842b080a 0xd7429c402d87b2 0xf5c24982fb05de)) (q (w 0x1d401484750022 0xb410880330b5e 0x92008c3e10122 0x441c5810d0232) (w 0x64016809107c2 0x6c0058001000a 0x1092000c0b50002 0x161ec81230e2a)))) (q (q (q (w 0xa22005c0030a41 0xd241028165038e 0x32008c43d01d6 0xa200dc2a704ae) (w 0x426a40258066 0x22404c80348003 0x16406b4029847a 0x44274402d8372)) (q (w 0x1434119817b00ba 0x405f802d062e 0x31403886728023 0x84401081bd0002) (w 0x91c0fd82ac805b 0x96c18e8289038e 0x44338800d013e 0x3600081b9062e))) (q (q (w 0xa240e3803b048d 0x340e880eb0322 0x140c00081b9062e 0x3627f850109fa) (w 0x140427c80bf0001 0x2d4006802b0186 0x2ba008c019001b 0x23c13e803f003e)) (q (w 0x844019815b0042 0xc0dc83e90796 0x118200fc39b0022 0x3bc00483370082) (w 0x64293800f0596 0x19c42bc80210ad6 0xfa41e582110066 0xc00080c5003e))))) (q (q (q (q (w 0x261cd8011037a 0xf7c08885ad02a1 0x8442bc815b023e 0x2402c82a70796) (w 0xe6c0088001018a 0x152004c1bd0006 0xe6c00880090036 0x97427c4009816a)) (q (w 0x4400480c300aa 0x12e2004c0010736 0xf5c1fc800f0dda 0x4062812b004a) (w 0xbfc0de805504c2 0x2428080c30422 0xc2008c0b509f2 0x54209800f0e4e))) (q (q (w 0x46c226849105e2 0x841fc838b0792 0x6f4108802d0256 0x440068001018a) (w 0x3627c80c305fe 0x3ac1c3804d0711 0x3405a400f83a2 0xc6405e8376801b)) (q (w 0x1394061800d0002 0x16403680de8023 0x5605e81e70632 0x54008811d0355) (w 0x79c18c805901c2 0x30c000800d017a 0x5602a80c28023 0x3405e80090cb9)))) (q (q (q (w 0x13fa004c0c30002 0x57c0064019862e 0x13fa00dc0c30002 0x6a00fc011002a) (w 0x2407081ab0406 0x30c000800d003e 0x5400c8011002a 0x2606180010022)) (q (w 0x2427481a509e1 0x8c06f400d8e3a 0x3400481410002 0x2d2006c54d016a) (w 0x34008c09f02ee 0x13e41aa84c6801b 0x400680570012 0x17c0aa84d0802b))) (q (q (w 0x1c35680150a66 0xbc02b8051008e 0x240018001001a 0x14440148036801b) (w 0x5c004800d002b 0x5600a8008801b 0x3400cc319002d 0x10a006c001002a)) (q (w 0x131c2e886c70402 0xa9200ac0090546 0x36c00a80670e3a 0xcb403e800700a2) (w 0xd341b886210646 0x2f400185d30566 0x5600682590002 0x139200dc0230001)))))) (q (q (q (q (w 0x2f400a801b0e3a 0x13fc00b800d0002 0x64000400d816a 0x372006c4ff001a) (w 0xc5c00481410022 0x46000800d020e 0x1bac25883c308fd 0x1cf428080050156)) (q (w 0x161a6828b0012 0x1bc08f83a70a01 0x8fc00281cd081a 0x1c1a685df0d5a) (w 0x13c023833504e2 0xc5c00880bd01b6 0x16000800d020e 0xc5c0c980610511))) (q (q (w 0x16a00ac001020e 0xd240098015004e 0x52c0c584ce8027 0x5e00480010392) (w 0x5c0c584cf0459 0xc5c06d802f003a 0x405e8009020e 0x16002800d0022)) (q (w 0xc7400481fb0025 0x41c18b80bd01b6 0x6bc36f40138002 0x3a404140178012) (w 0x1c103850300fa 0x8640228015014e 0xd2400b84c70096 0xbc18e80050026)))) (w 0xc5c00880bd01b6 0x24000800d020e 0xb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,152),(1,255),(2,118208037290111),(4,40),(5,13422805064),(6,1835223),(7,596755109130446903552408272992),(8,118209715085460),(10,557139516642248721731094216849),(14,64987179102553213584441489),(37,7969700589106730508421),(86,123709890871453),(97,214),(157,335901),(160,12416630825),(162,9445746394416463192209),(217,9372026932528314458153),(237,4899282964),(268,569517707998534876020811677844),(300,972895730502393991),(335,8707854109071897624645),(387,123709689569425),(390,8523409190181364228249),(398,1013430327178879126),(437,7933005276386017091719),(744,4026867729),(751,972895730301067411),(879,3221561352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2496129,get4 s2496129 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2496129 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0x36c01786df0011 0x40838317017a 0xd2400780150366 0xdcc001800903f6) (w 0x41c18b80bd063a 0x1744268400f8002 0x3c0018009003a 0x440028001017a)) (q (w 0x106414f4013801a 0x51411f801504d2 0xa242ef80ad00c6 0x864022830d000e) (w 0x174426883070096 0x2400780130016 0x36c017831d0006 0x41c18b8011017a))) (q (q (w 0xe0028001001a 0x241b582590281 0x40038107062e 0x1fc0ed84fa800b) (w 0x27400680050012 0x600080030136 0x4272813b0011 0x186)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h16 h28 h32 h33 h44 h52 h58 h59 h62 h64 h79 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u50 := (R (R (R Z3973 u15 15) u79 79) u114 114)
  have good : Claims4 f s2496129 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u32 (R u26 Z1511 26) 32),Z2910,(R u1 Z5 1)⟩,⟨(R u26 Z462 26),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3644,(R u26 Z462 26)⟩,⟨Z721,Z2188,(R (R Z3974 u15 15) u79 79),Z721⟩,⟨(R u21 Z1131 21),Z2483,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1608 32),Z3227,(R u1 Z102 1)⟩,⟨Z515,Z1958,Z3753,Z515⟩,⟨Z941,(R (R Z2275 u106 106) u124 124),Z4113,Z941⟩,⟨Z1188,Z2613,Z1188,Z1188⟩⟩,⟨⟨Z163,Z1770,Z3317,Z163⟩,⟨Z558,Z2020,Z3872,Z558⟩,⟨Z989,Z2359,Z989,Z989⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u50 Z2766 50),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z287,Z1818,Z3428,Z287⟩,⟨Z616,Z2051,Z3936,Z616⟩,⟨(R u85 Z1062 85),(R Z2408 u15 15),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R Z1390 u89 89) u123 123),Z2839,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1553,(R u57 Z2925 57),(R u1 Z37 1)⟩,⟨(R u42 (R u26 Z469 26) 42),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3661,(R u42 (R u26 Z469 26) 42)⟩,⟨Z818,Z2214,Z4025,Z818⟩,⟨(R u21 Z1142 21),Z2487,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z126 65)⟩,⟨Z522,(R u37 Z1969 37),Z3810,Z522⟩,⟨Z946,(R u37 Z2287 37),Z4132,Z946⟩,⟨(R u32 Z1193 32),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨Z177,Z1775,Z3322,Z177⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2025,Z3906,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u126 Z2371 126),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u26 Z1305 26),(R u126 Z2799 126),(R u26 Z1305 26),(R u26 Z1305 26)⟩⟩,⟨⟨Z400,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3501,Z400⟩,⟨Z650,Z2057,Z3945,Z650⟩,⟨(R u21 Z1078 21),Z2414,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z2850,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1560 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z45 1)⟩,⟨(R u42 (R u26 Z475 26) 42),(R u37 Z1910 37),Z3668,(R u42 (R u26 Z475 26) 42)⟩,⟨Z883,(R (R Z2220 u105 105) u123 123),Z4056,Z883⟩,⟨(R u85 Z1157 85),(R u50 Z2551 50),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z149,(R u42 Z1723 42),(R (R Z3259 u123 123) u125 125),Z149⟩,⟨(R Z534 u15 15),(R u101 Z1987 101),Z3817,(R Z534 u15 15)⟩,⟨(R Z959 u17 17),Z2329,Z4150,(R Z959 u17 17)⟩,⟨(R u32 Z1200 32),(R (R Z2644 u113 113) u123 123),(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨Z182,(R Z1788 u33 33),Z3327,Z182⟩,⟨Z594,Z2042,Z3917,Z594⟩,⟨Z1038,Z2385,Z1038,Z1038⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2813,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z408 1),Z1851,Z3521,(R u1 Z408 1)⟩,⟨(R (R Z670 u69 69) u79 79),(R u57 (R u42 Z2074 42) 57),Z3954,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1083 21),(R Z2432 u79 79),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u21 Z1461 21),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨Z88,(R Z1579 u15 15),(R u126 Z3199 126),Z88⟩,⟨(R u42 (R u26 Z479 26) 42),(R u101 Z1934 101),Z3746,(R u42 (R u26 Z479 26) 42)⟩,⟨(R u50 (R u26 Z901 26) 50),Z2258,Z4104,(R u50 (R u26 Z901 26) 50)⟩,⟨(R u85 Z1170 85),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z156,(R u42 Z1730 42),(R u126 Z3293 126),Z156⟩,⟨Z546,(R u101 Z2000 101),Z3854,Z546⟩,⟨Z971,(R u42 Z2342 42),Z971,Z971⟩,⟨Z1221,Z2683,Z1221,Z1221⟩⟩,⟨⟨Z187,Z1800,Z3357,Z187⟩,⟨Z612,Z2047,Z3924,Z612⟩,⟨(R u21 Z1044 21),Z2394,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2824,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z437 65),Z1870,Z3546,(R u65 Z437 65)⟩,⟨Z698,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R Z3965 u15 15) u79 79),Z698⟩,⟨(R u85 Z1111 85),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u85 Z1487 85),Z2897,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u32 (R u26 Z1512 26) 32),Z2911,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u42 Z463 42),(R u101 Z1889 101),Z3645,(R u42 Z463 42)⟩,⟨Z723,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3977 u15 15) u79 79),Z723⟩,⟨(R u21 Z1133 21),Z2484,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z3231,(R u1 Z103 1)⟩,⟨Z516,(R u37 Z1959 37),Z3755,Z516⟩,⟨Z943,Z2276,Z4124,Z943⟩,⟨Z1189,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1189,Z1189⟩⟩,⟨⟨Z164,Z1771,Z3318,Z164⟩,⟨(R Z559 u79 79),Z2021,Z3895,(R Z559 u79 79)⟩,⟨Z990,(R u126 Z2365 126),Z990,Z990⟩,⟨(R u57 Z1248 57),(R (R Z2777 u53 53) u62 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z288,Z1819,Z3445,Z288⟩,⟨Z617,Z2052,Z3939,Z617⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2409,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1391 u89 89) u123 123),Z2840,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1554 32),(R u57 Z2926 57),(R u1 Z38 1)⟩,⟨(R u26 Z471 26),Z1905,Z3663,(R u26 Z471 26)⟩,⟨Z821,(R (R Z2217 u105 105) u123 123),Z4030,Z821⟩,⟨(R u21 Z1143 21),(R u57 (R u50 Z2490 50) 57),(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z129 65)⟩,⟨Z528,(R u37 Z1970 37),Z3813,Z528⟩,⟨Z954,(R u37 Z2290 37),Z4134,Z954⟩,⟨Z1194,(R (R Z2641 u113 113) u123 123),Z1194,Z1194⟩⟩,⟨⟨Z178,Z1782,Z3323,Z178⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z2028,Z3908,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u126 Z2375 126),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R Z2802 u114 114) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z401,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3505,Z401⟩,⟨Z651,Z2060,Z3949,Z651⟩,⟨(R u21 Z1080 21),Z2416,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z2855 u117 117),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1562 32),(R u57 Z3117 57),(R u65 Z62 65)⟩,⟨(R u26 Z476 26),(R u37 Z1911 37),Z3670,(R u26 Z476 26)⟩,⟨(R u26 Z894 26),(R (R Z2222 u105 105) u123 123),Z4058,(R u26 Z894 26)⟩,⟨(R u85 Z1158 85),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨Z150,(R u50 (R u42 Z1726 42) 50),(R (R Z3260 u123 123) u125 125),Z150⟩,⟨(R Z538 u15 15),(R u101 Z1995 101),Z3823,(R Z538 u15 15)⟩,⟨(R Z962 u17 17),(R u42 Z2330 42),Z4153,(R Z962 u17 17)⟩,⟨Z1201,(R Z2645 u123 123),Z1201,Z1201⟩⟩,⟨⟨Z183,(R Z1791 u33 33),Z3328,Z183⟩,⟨Z595,Z2044,Z3918,Z595⟩,⟨Z1039,Z2387,Z1039,Z1039⟩,⟨Z1341,Z2814,Z1341,Z1341⟩⟩,⟨⟨(R u1 Z421 1),Z1867,Z3522,(R u1 Z421 1)⟩,⟨Z671,(R u42 Z2124 42),Z3957,Z671⟩,⟨(R u21 Z1085 21),Z2435,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u21 Z1462 21),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1592,(R u126 (R Z3208 u125 125) 126),(R u1 Z90 1)⟩,⟨Z486,(R u101 Z1938 101),Z3747,Z486⟩,⟨(R u50 (R u26 Z903 26) 50),Z2267,Z4105,(R u50 (R u26 Z903 26) 50)⟩,⟨(R u85 Z1171 85),Z2594,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z159,(R u50 (R u42 Z1732 42) 50),Z3298,Z159⟩,⟨Z547,Z2011,Z3866,Z547⟩,⟨Z980,(R u42 Z2347 42),Z980,Z980⟩,⟨Z1227,Z2692,Z1227,Z1227⟩⟩,⟨⟨Z190,Z1808,Z3375,Z190⟩,⟨Z613,Z2048,Z3928,Z613⟩,⟨(R u21 Z1050 21),Z2399,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2829 u53 53),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1873 37),Z3610,(R u65 Z443 65)⟩,⟨Z700,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R Z3969 u15 15) u79 79),Z700⟩,⟨(R u85 Z1112 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1500,Z2906,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z1536 126),(R u57 Z2923 57),(R u65 Z19 65)⟩,⟨(R u26 Z465 26),(R u101 Z1891 101),Z3649,(R u26 Z465 26)⟩,⟨Z814,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3980 u15 15) u79 79),Z814⟩,⟨(R u21 Z1140 21),Z2485,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z104 1)⟩,⟨Z520,(R u37 Z1960 37),Z3756,Z520⟩,⟨Z944,(R u37 Z2278 37),Z4126,Z944⟩,⟨(R u32 Z1190 32),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z172,Z1773,Z3319,Z172⟩,⟨Z565,Z2022,Z3896,Z565⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u126 Z2369 126),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1251 57),(R u126 Z2793 126),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1831,Z3449,(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z642 u5 5) u15 15),Z2054,(R (R Z3940 u15 15) u79 79),(R (R Z642 u5 5) u15 15)⟩,⟨Z1076,Z2411,Z1076,Z1076⟩,⟨(R (R Z1393 u89 89) u123 123),Z2841,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1557 32),(R u57 Z2927 57),(R u1 Z39 1)⟩,⟨(R u26 Z473 26),(R u37 Z1906 37),Z3665,(R u26 Z473 26)⟩,⟨(R (R Z824 u79 79) u96 96),(R Z2218 u105 105),Z4053,(R (R Z824 u79 79) u96 96)⟩,⟨(R u21 Z1144 21),(R u50 Z2547 50),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z3247,(R u65 Z130 65)⟩,⟨Z532,(R u37 Z1972 37),Z3814,Z532⟩,⟨Z956,(R u101 Z2317 101),Z4137,Z956⟩,⟨(R u32 Z1197 32),(R (R Z2642 u113 113) u123 123),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨Z179,Z1785,Z3325,Z179⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z2029,Z3909,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1033,Z2382,Z1033,Z1033⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2806,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z402,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3506,Z402⟩,⟨Z654,(R u57 (R u42 Z2067 42) 57),Z3951,Z654⟩,⟨(R u21 Z1081 21),Z2420,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u21 Z1449 21),Z2859,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1566,(R u57 Z3118 57),(R u65 Z70 65)⟩,⟨(R u42 Z477 42),(R u37 Z1913 37),Z3742,(R u42 Z477 42)⟩,⟨(R u26 Z897 26),Z2254,Z4061,(R u26 Z897 26)⟩,⟨(R u85 Z1167 85),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z151,(R u42 Z1727 42),(R (R Z3263 u123 123) u125 125),Z151⟩,⟨Z541,(R u101 Z1996 101),Z3824,Z541⟩,⟨Z969,(R u42 Z2336 42),Z4164,Z969⟩,⟨(R u32 Z1202 32),Z2679,(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨Z184,Z1796,Z3351,Z184⟩,⟨Z602,Z2045,(R (R Z3919 u15 15) u79 79),Z602⟩,⟨Z1040,Z2388,Z1040,Z1040⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2815,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z429 u137 137),Z1868,Z3524,(R Z429 u137 137)⟩,⟨Z681,(R u42 Z2135 42),Z3960,Z681⟩,⟨(R u85 Z1103 85),Z2437,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u85 Z1475 85),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1597,Z3211,(R u1 Z91 1)⟩,⟨Z496,(R u101 Z1941 101),Z3749,Z496⟩,⟨Z921,(R (R Z2270 u106 106) u124 124),Z4107,Z921⟩,⟨Z1182,Z2606,Z1182,Z1182⟩⟩,⟨⟨Z161,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u126 Z3304 126),Z161⟩,⟨Z548,Z2016,Z3868,Z548⟩,⟨Z982,(R Z2353 u62 62),Z982,Z982⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2753,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1813 u97 97),Z3424,(R Z270 u5 5)⟩,⟨Z614,Z2049,Z3930,Z614⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2404 u15 15),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1388 u89 89),Z2837,(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u37 Z1875 37),Z3612,(R (R Z455 u89 89) u105 105)⟩,⟨Z719,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R Z3971 u15 15) u79 79),Z719⟩,⟨Z1129,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z1129,Z1129⟩,⟨(R u32 (R u26 Z1501 26) 32),Z2907,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u126 Z1546 126),(R u57 Z2924 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u42 Z466 42),(R u101 Z1895 101),Z3651,(R u42 Z466 42)⟩,⟨Z816,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4022,Z816⟩,⟨(R u21 Z1141 21),Z2486,(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z118 65)⟩,⟨Z521,(R u37 Z1961 37),Z3757,Z521⟩,⟨Z945,(R u37 Z2284 37),Z4129,Z945⟩,⟨(R u32 Z1191 32),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨Z176,Z1774,Z3321,Z176⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z2023,(R (R Z3897 u15 15) u79 79),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2370,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u26 Z1296 26),(R u126 Z2794 126),(R u26 Z1296 26),(R u26 Z1296 26)⟩⟩,⟨⟨Z353,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3500,Z353⟩,⟨(R (R Z644 u5 5) u15 15),Z2055,Z3943,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1077 21),Z2413,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1428,Z2849,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1558 32),(R u57 Z2928 57),(R u1 Z44 1)⟩,⟨(R u42 Z474 42),(R u37 Z1907 37),Z3666,(R u42 Z474 42)⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z2219 u105 105) u123 123),Z4055,(R (R Z827 u79 79) u96 96)⟩,⟨(R Z1154 u151 151),(R u50 Z2548 50),(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨Z141,Z1712,(R (R Z3258 u123 123) u125 125),Z141⟩,⟨(R Z533 u15 15),(R u101 Z1986 101),Z3816,(R Z533 u15 15)⟩,⟨(R Z957 u17 17),(R (R Z2325 u105 105) u125 125),Z4140,(R Z957 u17 17)⟩,⟨(R u32 Z1199 32),(R Z2643 u113 113),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨Z180,(R Z1787 u33 33),Z3326,Z180⟩,⟨Z592,Z2031,Z3914,Z592⟩,⟨Z1036,Z2383,Z1036,Z1036⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2811,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z405,Z1845,Z3519,Z405⟩,⟨(R (R Z665 u69 69) u79 79),(R u57 (R u42 Z2070 42) 57),Z3952,(R (R Z665 u69 69) u79 79)⟩,⟨(R u21 Z1082 21),Z2425,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u21 Z1456 21),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨Z87,Z1571,(R (R Z3129 u53 53) u62 62),Z87⟩,⟨(R u42 (R u26 Z478 26) 42),(R u101 Z1932 101),Z3745,(R u42 (R u26 Z478 26) 42)⟩,⟨(R u50 (R u26 Z898 26) 50),Z2256,Z4064,(R u50 (R u26 Z898 26) 50)⟩,⟨(R u85 Z1168 85),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z155,(R u50 (R u42 Z1729 42) 50),(R u126 Z3292 126),Z155⟩,⟨Z542,(R u101 Z1998 101),Z3825,Z542⟩,⟨Z970,(R u42 Z2340 42),Z970,Z970⟩,⟨Z1205,Z2680,Z1205,Z1205⟩⟩,⟨⟨Z185,Z1799,Z3352,Z185⟩,⟨Z603,Z2046,Z3922,Z603⟩,⟨Z1041,Z2390,Z1041,Z1041⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2823,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z434 65),Z1869,Z3525,(R u65 Z434 65)⟩,⟨(R (R Z692 u16 16) u142 142),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R Z3963 u15 15) u79 79),(R (R Z692 u16 16) u142 142)⟩,⟨(R u85 Z1109 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u85 Z1481 85),Z2888,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1600 u79 79) u96 96),Z3226,(R u1 Z92 1)⟩,⟨Z512,Z1957,Z3752,Z512⟩,⟨Z936,(R (R Z2273 u106 106) u124 124),Z4110,Z936⟩,⟨(R u32 Z1187 32),Z2610,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z162,Z1765,(R (R Z3315 u96 96) u124 124),Z162⟩,⟨Z554,Z2017,Z3871,Z554⟩,⟨(R Z985 u81 81),(R u126 Z2358 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u50 Z2765 50),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z284,(R Z1814 u97 97),Z3427,Z284⟩,⟨Z615,Z2050,Z3931,Z615⟩,⟨(R u85 Z1060 85),(R Z2406 u15 15),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1389 u89 89) u123 123),Z2838,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z459,(R u37 Z1879 37),Z3613,Z459⟩,⟨Z720,Z2170,(R (R Z3972 u15 15) u79 79),Z720⟩,⟨(R u21 Z1130 21),Z2482,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u26 Z1506 26),Z2909,(R u26 Z1506 26),(R u26 Z1506 26)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
