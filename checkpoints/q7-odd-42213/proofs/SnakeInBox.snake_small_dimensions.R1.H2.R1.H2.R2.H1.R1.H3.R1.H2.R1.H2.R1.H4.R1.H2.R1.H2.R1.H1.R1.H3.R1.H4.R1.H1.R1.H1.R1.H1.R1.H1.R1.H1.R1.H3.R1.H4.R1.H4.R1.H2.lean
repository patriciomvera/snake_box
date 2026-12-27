import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2752633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 57349) (lf 57349)) (lf 6509830169) (lf 56629748359175) (lf 53332690051153)) (node (node (lf 40134926016521) (lf 15771828248) (lf 40134926016521) (lf 40134926016521)) (lf 468400752277372936) (lf 7315497029) (lf 66527500755045)) (node (node (lf 46730922074131) (lf 136351522422836) (lf 46730922074131) (lf 46730922074131)) (lf 3288703017) (lf 14698569875) (lf 1958097)) (node (node (lf 84122774184073) (lf 17047576702) (lf 84122774184073) (lf 84122774184073)) (lf 4094124085) (lf 6376104027) (lf 8188166236))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 127008023044231) (lf 1859683)) (node (node (lf 92919001391241) (lf 15771861020) (lf 92919001391241) (lf 92919001391241)) (lf 483373) (lf 6375989319) (lf 15638257865)) (node (node (lf 83418980840616371454885892) (lf 1597547) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 417811) (lf 9003002018649834406036) (lf 2023669)) (node (lf 102814874558611) (lf 103915929829532) (lf 53332555816989) (lf 2040033))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 468418346611146760) (lf 125909316706469)) (node (node (lf 113811198713999) (lf 15302156388) (lf 113811198713999) (lf 113811198713999)) (lf 3288703013) (lf 53331750395977) (lf 1925227)) (node (node (lf 117110136283269) (lf 123159530176596) (lf 117110136283269) (lf 117110136283269)) (lf 6936804533563976614036) (lf 9076798002144061571270) (lf 16712114405)) (node (lf 121508719730843) (lf 1728707) (lf 123709890863261) (lf 3277077))) (node (node (node (lf 10134610055) (lf 136349106503696) (lf 10134610055) (lf 10134610055)) (lf 6912532487) (lf 12175328519692063703106) (lf 495453140528414758)) (node (node (lf 1543675923) (lf 125355600674856) (lf 1543675923) (lf 1543675923)) (lf 3288719375) (lf 15101206729) (lf 1957999)) (node (node (lf 5838659591) (lf 15033262176) (lf 5838659591) (lf 5838659591)) (lf 136351858458776) (lf 123709622493385) (lf 16712016057)) (node (lf 270365) (lf 112713432342661) (lf 69825364451415) (lf 3178801)))) (node (node (node (node (lf 286727) (lf 3342667) (lf 286727) (lf 286727)) (lf 123705863938193) (lf 56630687883271) (lf 53332622934096)) (node (node (lf 84122371432583) (lf 10940022812) (lf 84122371432583) (lf 84122371432583)) (lf 92919941079177) (lf 14832771277) (lf 66527500754985)) (node (node (lf 15944596496389) (lf 14227767363) (lf 15944596496389) (lf 15944596496389)) (lf 11215841098488869093392) (lf 50583239802948) (lf 1941681)) (node (lf 119307280507017) (lf 499765) (lf 14967087323) (lf 7248511036))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (lf 55528894308389) (lf 1646665) (lf 8634112179769926238370)) (node (node (lf 1155085) (lf 12080930868) (lf 1155085) (lf 1155085)) (lf 876603) (lf 14966989007) (lf 128108608430249)) (node (node (lf 99516339626131) (lf 17046683715) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 1761367) (lf 2007219)) (node (lf 119857237680274) (lf 4094042145) (lf 6510321749) (lf 3195139))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 114912455614601) (lf 9003074085041039229092)) (node (node (lf 44533509398543) (lf 1925283) (lf 44533509398543) (lf 44533509398543)) (lf 7315234853) (lf 12396644407632502292496) (lf 1007723)) (node (node (lf 1677910035) (lf 15772319828) (lf 1677910035) (lf 1677910035)) (lf 9002857884217955877012) (lf 9076798002144061472918) (lf 16443547829)) (node (lf 8117288054694580748428) (lf 55530505183301) (lf 1008927827197264028) (lf 3178789))) (node (node (node (lf 13355901063) (lf 10939990040) (lf 13355901063) (lf 13355901063)) (lf 127004935774343) (lf 1925325) (lf 131407277777095)) (node (node (lf 3422740499) (lf 136350717116456) (lf 3422740499) (lf 3422740499)) (lf 11879702695) (lf 1728595) (lf 13503584176538449985582)) (node (node (lf 118207768879239) (lf 126459138850916) (lf 118207768879239) (lf 118207768879239)) (lf 8254890043) (lf 119311307448473) (lf 1040507)) (node (lf 6509830169) (lf 125908377247941) (lf 6376054863) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3260753) (lf 1106053) (lf 1106053)) (lf 303139) (lf 118211393167559) (lf 53332622835744)) (node (node (lf 110511187370119) (lf 13087506460) (lf 110511187370119) (lf 110511187370119)) (lf 101716168319113) (lf 13758931085) (lf 57731139051561)) (node (node (lf 46730922074117) (lf 15033172035) (lf 46730922074117) (lf 46730922074117)) (lf 11879686289) (lf 50583239688212) (lf 1071986469257216176)) (node (lf 6789122479188201341064) (lf 4094074925) (lf 16846151899) (lf 8523825246))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 44535120453641) (lf 55531981545509)) (node (node (lf 112710479093893) (lf 13422362659) (lf 112710479093893) (lf 112710479093893)) (lf 1532077) (lf 13893165199) (lf 136904835899593)) (node (node (lf 99516339658901) (lf 123158724870216) (lf 99516339658901) (lf 99516339658901)) (lf 32988906012692) (lf 47834259308566) (lf 2023603)) (node (lf 51131384569877) (lf 4026925088) (lf 6241820749) (lf 3293443))) (node (node (node (lf 4764803079) (lf 109960827043856) (lf 4764803079) (lf 4764803079)) (lf 8412526040113556504708) (lf 8560226109437932765320) (lf 9003074085041038983332)) (node (node (lf 97317584773257) (lf 17046986878) (lf 97317584773257) (lf 97317584773257)) (lf 12684992677) (lf 123709085573265) (lf 2056427)) (node (node (lf 5838675991) (lf 125358687682646) (lf 5838675991) (lf 5838675991)) (lf 3355754518) (lf 136903762043093) (lf 16712130775)) (node (lf 2214813719) (lf 55531042086981) (lf 69825498701915) (lf 3326245))) (node (node (node (lf 22541666164743) (lf 13087473688) (lf 22541666164743) (lf 22541666164743)) (lf 1384489) (lf 1794243) (lf 131407143297191)) (node (node (lf 14161191059) (lf 109963242962996) (lf 14161191059) (lf 14161191059)) (lf 11745419407) (lf 6107619411) (lf 17114718415)) (node (node (lf 117657878806662) (lf 139653278580836) (lf 117657878806662) (lf 117657878806662)) (lf 12819325083) (lf 136903761928345) (lf 8523833403)) (node (lf 18143888220177) (lf 8412634141899923931268) (lf 140202833862875) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (lf 1351843) (lf 118210990497927) (lf 15101321377)) (node (node (lf 110510650499205) (lf 123155772080156) (lf 110510650499205) (lf 110510650499205)) (lf 8560118005452542083208) (lf 1695823) (lf 136904835916005)) (node (node (lf 46732801122309) (lf 15435874371) (lf 46732801122309) (lf 46732801122309)) (lf 434227) (lf 134705007206597) (lf 811091)) (node (lf 7969822190145161576584) (lf 103915996946589) (lf 9224371956933029675162) (lf 9408965512754617893054))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 468418346611163204) (lf 486445941139456036)) (node (node (lf 1140973575) (lf 14362001443) (lf 1140973575) (lf 1140973575)) (lf 1925295) (lf 8781650092566125265038) (lf 16712016041)) (node (node (lf 117110136316053) (lf 15772221512) (lf 117110136316053) (lf 117110136316053)) (lf 103915996995749) (lf 122610110881943) (lf 1859795)) (node (lf 103914654638235) (lf 680003) (lf 123709890977949) (lf 3326217))) (node (node (node (lf 9597689991) (lf 125353990062096) (lf 9597689991) (lf 9597689991)) (lf 2751782919) (lf 630851) (lf 61029808365639)) (node (node (lf 7674638256168252850316) (lf 109962437656616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906349229) (lf 114912724066449) (lf 13429720636300764741676)) (node (node (lf 188435) (lf 136353804124246) (lf 188435) (lf 188435)) (lf 136901614280857) (lf 123709622509721) (lf 2039929)) (node (lf 51679194202126) (lf 97926681079912863791333380) (lf 6510338135) (lf 3195179))) (node (node (node (lf 40133852209157) (lf 123155503644696) (lf 40133852209157) (lf 40133852209157)) (lf 57727649128487) (lf 5436448837) (lf 9076843046387410583718)) (node (node (lf 7748434236364146507923) (lf 125356405981236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 14698586323) (lf 140203773452463)) (node (node (lf 17593863946260) (lf 139653412798566) (lf 17593863946260) (lf 17593863946260)) (lf 1548349) (lf 9150562459341049888920) (lf 1144052309766652090)) (node (lf 53328528777233) (lf 47834058006599) (lf 140202699612375) (lf 3227975))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (lf 6509830161) (lf 56630687948871) (lf 53332690051105)) (node (node (lf 40134926082057) (lf 136349643374616) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277356552) (lf 7315628109) (lf 57731273498697)) (node (node (lf 29139004465171) (lf 139650057355316) (lf 29139004465171) (lf 29139004465171)) (lf 26941055115281) (lf 1744981) (lf 1958065)) (node (node (lf 101715094462613) (lf 139654620758136) (lf 101715094462613) (lf 101715094462613)) (lf 4094124061) (lf 6241869907) (lf 8188166204))) (node (node (node (lf 873787397950718084) (lf 3342691) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 7896134315035445444742) (lf 6913040483)) (node (node (lf 110511187435657) (lf 136349911810076) (lf 110511187435657) (lf 110511187435657)) (lf 876589) (lf 7449731143) (lf 15638257833)) (node (node (lf 86321931657363) (lf 1925315) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 9002984002601856041108) (lf 2056437)) (node (lf 120407060603027) (lf 12819316910) (lf 6241869909) (lf 17047683296))) (node (node (node (lf 13221666949) (lf 83572547584016) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 114912455614661) (lf 128108474179749)) (node (node (lf 113261375774854) (lf 15435874339) (lf 113261375774854) (lf 113261375774854)) (lf 4094042157) (lf 53331750395921) (lf 893035)) (node (node (lf 6641530511650192507012) (lf 125358553464916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9002857885867424759972) (lf 8191327264458147414166) (lf 16712114389)) (node (lf 121508719763613) (lf 1859779) (lf 121510330736797) (lf 3293461))) (node (node (node (lf 11208351879) (lf 139647641436176) (lf 11208351879) (lf 11208351879)) (lf 88859811084653856798556166) (lf 1695949) (lf 4058752127208773959718)) (node (node (lf 3422724115) (lf 126455112319016) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 123709085524113) (lf 69826438291535)) (node (node (lf 712727) (lf 15772418144) (lf 712727) (lf 712727)) (lf 136351858360472) (lf 136904298930389) (lf 16711884985)) (node (lf 6509830173) (lf 125908377215173) (lf 6376087639) (lf 3244337)))) (node (node (node (node (lf 548871) (lf 3178833) (lf 548871) (lf 548871)) (lf 123705863905425) (lf 98530627489893313900199942) (lf 436900847076114464)) (node (node (lf 92918464454791) (lf 92369446043676) (lf 92918464454791) (lf 92918464454791)) (lf 101716705222823) (lf 15906513101) (lf 57731273269289)) (node (node (lf 29139004497941) (lf 14228676692) (lf 29139004497941) (lf 29139004497941)) (lf 11879702697) (lf 50583239802900) (lf 15906513073)) (node (lf 101715094446217) (lf 4094009373) (lf 16846135515) (lf 2089087))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 44535120453701) (lf 1876069)) (node (node (lf 86321394720901) (lf 548899) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609442) (lf 16040730831) (lf 16712016101)) (node (node (lf 117108525670547) (lf 17047249022) (lf 117108525670547) (lf 117108525670547)) (lf 29140480991253) (lf 52232641372183) (lf 2056439)) (node (lf 119859250946194) (lf 491568) (lf 53332555767837) (lf 3227907))) (node (node (node (lf 1006706695) (lf 98965710602256) (lf 1006706695) (lf 1006706695)) (lf 8412526040113757855906) (lf 114912455598217) (lf 8707908163813707907236)) (node (node (lf 44533509398541) (lf 16643981347) (lf 44533509398541) (lf 44533509398541)) (lf 7315365933) (lf 123709085573321) (lf 1941739)) (node (node (lf 47830433718291) (lf 136353669906516) (lf 47830433718291) (lf 47830433718291)) (lf 9002857885867424645268) (lf 9076798001593970114710) (lf 16443416757)) (node (lf 8117414157133615939732) (lf 55531042054213) (lf 1008927826794610844) (lf 3195173))) (node (node (node (lf 13356032135) (lf 92369177608216) (lf 13356032135) (lf 13356032135)) (lf 783718705347707014) (lf 1695939) (lf 128108608413863)) (node (node (lf 10134659219) (lf 139649252048936) (lf 10134659219) (lf 10134659219)) (lf 11879702671) (lf 5839167571) (lf 17114718439)) (node (node (lf 83573018345606) (lf 15301697636) (lf 83573018345606) (lf 83573018345606)) (lf 549472143847866394) (lf 136903762026649) (lf 1007707)) (node (lf 270353) (lf 117111747289221) (lf 8523604055) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (lf 319523) (lf 127007486189767) (lf 53332488618016)) (node (node (lf 110512261111943) (lf 109961632350236) (lf 110512261111943) (lf 110512261111943)) (lf 6789194545579406164104) (lf 15906611405) (lf 66527500509225)) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (lf 11879653521) (lf 121510599237829) (lf 1007715)) (node (lf 7969714099905612644488) (lf 4094074909) (lf 14967070875) (lf 8523726942))) (node (node (node (lf 2508919334607006007301) (lf 3162479) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 88253503491431971867082756) (lf 57729796874309) (lf 59930430971973)) (node (node (lf 918828891648401540) (lf 13423108168) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925293) (lf 16040845519) (lf 136904835899561)) (node (node (lf 117108525703317) (lf 125357748158536) (lf 117108525703317) (lf 117108525703317)) (lf 29140413874196) (lf 51682885550102) (lf 2056419)) (node (lf 3394471143134332092428) (lf 1597507) (lf 6241820701) (lf 3326211))) (node (node (node (lf 2617434119) (lf 116557896908816) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 6493974569610265067656) (lf 98967321215016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611185293) (lf 14027448465) (lf 1941613)) (node (node (lf 1677910023) (lf 126458199326806) (lf 1677910023) (lf 1677910023)) (lf 311318) (lf 119311441764505) (lf 17114783975)) (node (lf 6375612443) (lf 46734412128261) (lf 6510338139) (lf 3211559))) (node (node (node (lf 40133852209159) (lf 109961363914776) (lf 40133852209159) (lf 40133852209159)) (lf 26940786663461) (lf 1925339) (lf 9076870068535266394310)) (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 5839151123) (lf 17114718383)) (node (node (lf 1253401) (lf 15435915366) (lf 1253401) (lf 1253401)) (lf 12550824091) (lf 9150593986187843240136) (lf 17114816731)) (node (lf 2214830105) (lf 8412670170696942895236) (lf 123710025162959) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 127007083520135) (lf 15101305041)) (node (node (lf 92919001325701) (lf 125354795368476) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123400) (lf 5436465223) (lf 128108608659657)) (node (node (lf 83417800140907063963435012) (lf 15436636262) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959857203) (lf 121510330671253) (lf 811059)) (node (lf 7969822190145161560200) (lf 103916332548268) (lf 1810525) (lf 2089209))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 360328107062231048) (lf 468429893160960036)) (node (node (lf 5301739535) (lf 14362632278) (lf 5301739535) (lf 5301739535)) (lf 1532067) (lf 1712209) (lf 15638012073)) (node (node (lf 99516339626117) (lf 136352864600136) (lf 99516339626117) (lf 99516339626117)) (lf 103916265447589) (lf 119311441649815) (lf 1859763)) (node (lf 121506840682651) (lf 811075) (lf 121510733455517) (lf 3211535))) (node (node (node (lf 10134560903) (lf 126453501706256) (lf 10134560903) (lf 10134560903)) (lf 6912548903) (lf 745549) (lf 56631493189671)) (node (node (lf 7674638256168252850312) (lf 116559507521576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 15101206733) (lf 15906676941)) (node (node (lf 5838659603) (lf 139652339056726) (lf 5838659603) (lf 5838659603)) (lf 136901614182553) (lf 136903762043081) (lf 16712130777)) (node (lf 51679194169358) (lf 97926681115943859833552900) (lf 69825498701903) (lf 3244331))) (node (node (node (lf 40134925950981) (lf 125354526933016) (lf 40134925950981) (lf 40134925950981)) (lf 26940786647049) (lf 6241787981) (lf 9076870068535266164902)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 14295916691) (lf 1958125)) (node (node (lf 13745371906056) (lf 16643981419) (lf 13745371906056) (lf 13745371906056)) (lf 4094124085) (lf 9150593986187843141784) (lf 8255283293)) (node (lf 6509830173) (lf 56630151028807) (lf 140202699579599) (lf 3293511))))) (node (node (node (node (node (lf 548869) (lf 3260747) (lf 548869) (lf 548869)) (lf 88521223381137) (lf 47834057990151) (lf 53332689952801)) (node (node (lf 79791760533807327459983364) (lf 139648178307096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318121824421) (lf 7315496973) (lf 57731273498665)) (node (node (lf 46731190509587) (lf 13422362691) (lf 46731190509587) (lf 46731190509587)) (lf 3288702993) (lf 51132995624981) (lf 16040730801)) (node (lf 101715631349911) (lf 4094074925) (lf 6376087635) (lf 8188035132))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 8486430125394151096454) (lf 106993846205060452603936802)) (node (node (lf 110512261177481) (lf 139648446742556) (lf 110512261177481) (lf 110512261177481)) (lf 483375) (lf 7449862223) (lf 136904835915977)) (node (node (lf 99516071190675) (lf 16643981379) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 9003002017000365523092) (lf 2007267)) (node (lf 120409073885339) (lf 17047216314) (lf 6241869853) (lf 3162371))) (node (node (node (lf 13221798021) (lf 85771570872336) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 119310502125765) (lf 130307497435301)) (node (node (lf 1187857) (lf 15436374118) (lf 1187857) (lf 1187857)) (lf 7315267629) (lf 53331750363153) (lf 909419)) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (lf 9002857885867424759956) (lf 9076798002144061571222) (lf 16712114357)) (node (lf 121508719730829) (lf 1613893) (lf 1008927827197329612) (lf 3326229))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 1679555) (lf 468430992672604198)) (node (node (lf 5570207763) (lf 11275165736) (lf 5570207763) (lf 5570207763)) (lf 3154436111) (lf 14027399313) (lf 69826438291503)) (node (node (lf 5838659591) (lf 136354475212896) (lf 5838659591) (lf 5838659591)) (lf 1531963) (lf 123709622493337) (lf 9187586568371679461560)) (node (lf 2214797329) (lf 117111478853765) (lf 8523604059) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (lf 88521156264080) (lf 98531217785703672605851654) (lf 53332622934048)) (node (node (lf 110510650499207) (lf 98966515908636) (lf 110510650499207) (lf 110510650499207)) (lf 101716168335497) (lf 14832738501) (lf 66527500738633)) (node (node (lf 46731190542357) (lf 14362001475) (lf 46731190542357) (lf 46731190542357)) (lf 11879702673) (lf 46734747664404) (lf 1908945)) (node (lf 119309428007061) (lf 499757) (lf 14832853147) (lf 69827176546398))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (lf 29140078338053) (lf 57729259987013) (lf 59930162520133)) (node (node (lf 95118293082253) (lf 1335363) (lf 95118293082253) (lf 95118293082253)) (lf 1433773) (lf 14966972615) (lf 15638241481)) (node (node (lf 117110136283283) (lf 116561655005256) (lf 117110136283283) (lf 117110136283283)) (lf 33538661720085) (lf 51682885648454) (lf 2023651)) (node (lf 1286173) (lf 491552) (lf 6510321741) (lf 3252619))) (node (node (node (lf 1543577607) (lf 9664225296) (lf 1543577607) (lf 1543577607)) (lf 8412490009117514285188) (lf 8560262142083443769540) (lf 9003056068993060733092)) (node (node (lf 44532435656713) (lf 16644333688) (lf 44532435656713) (lf 44532435656713)) (lf 11879686309) (lf 14027448521) (lf 1958123)) (node (node (lf 1677910023) (lf 139652204838996) (lf 1677910023) (lf 1677910023)) (lf 409638) (lf 123709622509781) (lf 17114800375)) (node (lf 8117414155484147122316) (lf 46734143692805) (lf 1826911) (lf 3227941))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 1035920284480454790) (lf 1794255) (lf 131407143526599)) (node (node (lf 10403094675) (lf 12080144436) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 6107603027) (lf 16040911055)) (node (node (lf 117657945956498) (lf 15772450916) (lf 117657945956498) (lf 117657945956498)) (lf 12685107355) (lf 123709622395033) (lf 1007675)) (node (lf 6509830161) (lf 125908377182341) (lf 8523604047) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (lf 417827) (lf 113812943986823) (lf 15101321437)) (node (node (lf 84122371432581) (lf 116558702215196) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123428) (lf 15906480269) (lf 13282128667113555558440)) (node (node (lf 46731190509573) (lf 15301640259) (lf 46731190509573) (lf 46731190509573)) (lf 797232803100295312) (lf 134705007239381) (lf 1007699)) (node (lf 7969822190145161576596) (lf 4094009373) (lf 14698569883) (lf 17114816735))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (lf 88255274378863047984037892) (lf 44535120437257) (lf 59930162274341)) (node (node (lf 918828892453707908) (lf 14227767331) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433763) (lf 14966972559) (lf 128108474212521)) (node (node (lf 99516071190661) (lf 126457259802696) (lf 99516071190661) (lf 99516071190661)) (lf 32988905898004) (lf 423386199232135190) (lf 2056403)) (node (lf 88521223397525) (lf 565315) (lf 105180088500219139439820828) (lf 3350935))) (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (lf 3154452519) (lf 8560262142083443769480) (lf 61029942616135)) (node (node (lf 7674566190327676371080) (lf 11274838056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218149) (lf 123709085556937) (lf 7315693645)) (node (node (lf 47830433718279) (lf 14362173526) (lf 47830433718279) (lf 47830433718279)) (lf 101716973658265) (lf 123709622509769) (lf 17114783959)) (node (lf 6375612439) (lf 55531042021381) (lf 53332690001999) (lf 3309863))) (node (node (node (lf 40134925950983) (lf 116558433779736) (lf 40134925950983) (lf 40134925950983)) (lf 22542605918217) (lf 1053962173398220994) (lf 9076870068535266394278)) (node (node (lf 12013723795) (lf 117659824472116) (lf 12013723795) (lf 12013723795)) (lf 16040452239) (lf 102157552558725185994768402) (lf 16040714415)) (node (node (lf 18143619768341) (lf 15772467302) (lf 18143619768341) (lf 18143619768341)) (lf 16845856923) (lf 8265118743802991411352) (lf 17114816699)) (node (lf 53328528777241) (lf 8412670172895966150788) (lf 140202833862871) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (lf 1466531) (lf 127008023109831) (lf 15101304993)) (node (node (lf 110511187370117) (lf 126454307012636) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034107016) (lf 6376005711) (lf 128108608659625)) (node (node (lf 83418980732527781374738436) (lf 876611) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 9003002018649834406084) (lf 679987)) (node (lf 1269787) (lf 103916332548252) (lf 53332555817045) (lf 17114800353))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 468414498119122952) (lf 486444291670442020)) (node (node (lf 9961593105863934074886) (lf 15033720928) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925307) (lf 53331750412361) (lf 136904835670185)) (node (node (lf 117108525670533) (lf 139651399532616) (lf 117108525670533) (lf 117108525670533)) (lf 101716973625493) (lf 122609976533143) (lf 1728691)) (node (lf 103914386186381) (lf 1614019) (lf 123709890928845) (lf 3178773))) (node (node (node (lf 11208302727) (lf 9664552976) (lf 11208302727) (lf 11208302727)) (lf 56627600613383) (lf 647235) (lf 61029808136231)) (node (node (lf 7674638256168252833928) (lf 117659019165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 123709085556881) (lf 15906676909)) (node (node (lf 5838659603) (lf 125359358771296) (lf 5838659603) (lf 5838659603)) (lf 101716906541208) (lf 119311441666201) (lf 16712130745)) (node (lf 1318945) (lf 117111747322053) (lf 6510338127) (lf 3309867))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 468400752277372964) (lf 7315529805) (lf 9076870067985174806694)) (node (node (lf 15944596496403) (lf 12080472116) (lf 15944596496403) (lf 15944596496403)) (lf 26941189333009) (lf 14698602707) (lf 16040960177)) (node (node (lf 17593863946248) (lf 16644923512) (lf 17593863946248) (lf 17593863946248)) (lf 4094124061) (lf 9150593986187708924056) (lf 8255152189)) (node (lf 2214797329) (lf 56630687899719) (lf 1144037465621479630) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3293515) (lf 155655) (lf 155655)) (lf 123705863938201) (lf 56630151012359) (lf 53332555735073)) (node (node (lf 79791760605864921497911300) (lf 10469269532) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716168335525) (lf 14027432133) (lf 66527500755017)) (node (node (lf 46732801122323) (lf 13423370312) (lf 46732801122323) (lf 46732801122323)) (lf 3288670225) (lf 51132995510293) (lf 1941713)) (node (lf 101715094462601) (lf 4094074909) (lf 6376087579) (lf 67077457805372))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 8486466157489704943750) (lf 15504023779)) (node (node (lf 110512261243017) (lf 11275624488) (lf 110512261243017) (lf 110512261243017)) (lf 876591) (lf 14027448519) (lf 136904835915945)) (node (node (lf 117108257235091) (lf 16644595832) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 9003002018649834291348) (lf 2007251)) (node (lf 102265051635858) (lf 17047216302) (lf 53332555767885) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 10939924496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 110514274869385) (lf 9003074085041039229124)) (node (node (lf 26939175854089) (lf 1335403) (lf 26939175854089) (lf 26939175854089)) (lf 4094009381) (lf 12396576851988690042896) (lf 876643)) (node (node (lf 1677910035) (lf 14227955796) (lf 1677910035) (lf 1677910035)) (lf 9002839869819446395028) (lf 9076770979996205891734) (lf 16443547861)) (node (lf 6936696433977169445004) (lf 46734412161093) (lf 1008927827197329564) (lf 3293467))) (node (node (node (lf 11208417415) (lf 10200834072) (lf 11208417415) (lf 11208417415)) (lf 127005338443943) (lf 1794253) (lf 495453140528185382)) (node (node (lf 1812127763) (lf 15771959336) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 15101206673) (lf 13503516619794991923246)) (node (node (lf 118207768879251) (lf 139653010145376) (lf 118207768879251) (lf 118207768879251)) (lf 4094124083) (lf 136903762026697) (lf 2056315)) (node (lf 270361) (lf 125907571875973) (lf 69825364418639) (lf 3326257)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244369) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123156108116112) (lf 98531217821735768159698950) (lf 436900847076114464)) (node (node (lf 92919001325703) (lf 10469531676) (lf 92919001325703) (lf 92919001325703)) (lf 101716705222821) (lf 15906480325) (lf 66527500738601)) (node (node (lf 29138736029701) (lf 14362894422) (lf 29138736029701) (lf 29138736029701)) (lf 11879686313) (lf 414377900465750036) (lf 1908913)) (node (lf 119309428007049) (lf 499741) (lf 14967070931) (lf 8523825262))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (lf 55528894341157) (lf 40136939708425) (lf 59930162520101)) (node (node (lf 112710479126669) (lf 1597603) (lf 112710479126669) (lf 112710479126669)) (lf 1417379) (lf 16040714439) (lf 15638241449)) (node (node (lf 86321931657349) (lf 117661166649416) (lf 86321931657349) (lf 86321931657349)) (lf 32988906012708) (lf 51682885648406) (lf 2023635)) (node (lf 51129505521685) (lf 393248) (lf 6510321693) (lf 3260675))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (lf 8412526037914533249156) (lf 7969930299079227113608) (lf 9003074083391570215076)) (node (node (lf 44533509398537) (lf 17046683683) (lf 44533509398537) (lf 44533509398537)) (lf 12685025453) (lf 15101206735) (lf 1925347)) (node (node (lf 204823) (lf 123159664394326) (lf 204823) (lf 204823)) (lf 409622) (lf 119311441764553) (lf 16712130791)) (node (lf 8117414157133615890572) (lf 55530236715013) (lf 53332690034775) (lf 3309861))) (node (node (node (lf 13745036271623) (lf 10201096216) (lf 13745036271623) (lf 13745036271623)) (lf 1035923583015338118) (lf 1925327) (lf 127008828350631)) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 5704933395) (lf 16040911023)) (node (node (lf 117657945956486) (lf 136354743648356) (lf 117657945956486) (lf 117657945956486)) (lf 16845873339) (lf 136904298930329) (lf 8523833435)) (node (lf 794657) (lf 7822338331541218279556) (lf 123710025195735) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1597573) (lf 1597573)) (lf 811043) (lf 127008023060679) (lf 123710025179297)) (node (node (lf 92918464454789) (lf 117658213859356) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 15638257893)) (node (node (lf 46732801187861) (lf 15302418532) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 119311307415701) (lf 1007667)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 16846119067) (lf 17114587327))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (lf 88255274414894044026257412) (lf 57729796874249) (lf 486445941139456068)) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (lf 1532079) (lf 16040714383) (lf 16712016073)) (node (node (lf 117108257235077) (lf 13422649416) (lf 117108257235077) (lf 117108257235077)) (lf 101716973740197) (lf 119311441748167) (lf 2056371)) (node (lf 88521223397517) (lf 581699) (lf 123709890978005) (lf 3178761))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (lf 56628003282983) (lf 8560262142083443753096) (lf 57731273252903)) (node (node (lf 7674638247921714299016) (lf 13087604776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992653) (lf 14027432137) (lf 7315693613)) (node (node (lf 5838675991) (lf 15772336214) (lf 5838675991) (lf 5838675991)) (lf 136901614280873) (lf 136904298930391) (lf 16577781975)) (node (lf 17593931055118) (lf 97926090784102505085681668) (lf 69825498701911) (lf 3162411))) (node (node (node (lf 22541666164741) (lf 117657945423896) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663433) (lf 1679437) (lf 8781695141208057757862)) (node (node (lf 14161240211) (lf 123157382692916) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715618958) (lf 14430150867) (lf 140203773452495)) (node (node (lf 144128933447761928) (lf 136354877866086) (lf 144128933447761928) (lf 144128933447761928)) (lf 9224227824150620029082) (lf 9150593986187843240088) (lf 16846119099)) (node (lf 2214830097) (lf 1630279) (lf 140202833862863) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 118211393151111) (lf 8302034753247350751392)) (node (node (lf 110512261111941) (lf 10469859356) (lf 110512261111941) (lf 110512261111941)) (lf 385069) (lf 7449747535) (lf 16712016103)) (node (node (lf 83418980840616371656237074) (lf 1925187) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 483379) (lf 8117540287063797563540) (lf 67076786634802)) (node (lf 10404369013426366930962) (lf 103916332482716) (lf 6510321755) (lf 2089185))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 468418346611163144) (lf 486445941139210276)) (node (node (lf 113809185431687) (lf 15301640227) (lf 113809185431687) (lf 113809185431687)) (lf 1053944579064430754) (lf 53331750412305) (lf 9150634525732254580904)) (node (node (lf 117110136348821) (lf 117661971955796) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 135804653068439) (lf 9224480056518695862450)) (node (lf 121506572230797) (lf 1630403) (lf 123709890928797) (lf 3227925))) (node (node (node (lf 13355786375) (lf 15771762704) (lf 13355786375) (lf 13355786375)) (lf 6912598055) (lf 745539) (lf 495453140528414790)) (node (node (lf 1204243) (lf 123156577386536) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 14027432081) (lf 1067481769849749676)) (node (node (lf 188423) (lf 126458870415456) (lf 188423) (lf 188423)) (lf 136351858458792) (lf 136903762043033) (lf 16712016089)) (node (lf 2214830105) (lf 125907840344261) (lf 8523620447) (lf 3326251))) (node (node (node (lf 40133852274697) (lf 10201423896) (lf 40133852274697) (lf 40133852274697)) (lf 468396903785332744) (lf 6241755205) (lf 1908841)) (node (node (lf 29138736029715) (lf 15772057652) (lf 29138736029715) (lf 29138736029715)) (lf 3288719377) (lf 14430134419) (lf 1958121)) (node (node (lf 17593863929864) (lf 17046683755) (lf 17593863929864) (lf 17593863929864)) (lf 499771) (lf 1794139) (lf 7315628093)) (node (lf 53328528744465) (lf 47833655336967) (lf 1843297) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14b24c2c1e10759 0x44c0bc498787fa 0xd04394834a9313 0x262e09d823d0683) (w 0x14ba4c6c7690f21 0x1c54284498f89d6 0x1c543c849918f02 0x265624880b29327)) (q (w 0x265e3a4874b07e9 0xcc24ccc5d90a65 0x15024cdc3190226 0xd424cec7550bf6) (w 0x14ca4cfc6650e36 0x177c4c649a187fa 0x124424681cc9347 0x192c3928650934b))) (q (q (w 0x1cc439d86748c97 0x269e0ab81788ca3 0x7240e7836d0355 0x26ae38b834e9353) (w 0x1c7429749ad8f22 0x10c0958022935f 0x147a4d8c51d0a42 0xd3a28fc5270e4e)) (q (w 0x26ce0b185278632 0x15124dac4eb0a15 0x4d401149b78eaa 0xa441a249b9824a) (w 0x58c29849bb8692 0x14ba4dfc4eb137b 0x270627581630bd6 0x150e2a1872f0a91)))) (q (q (q (w 0x148a2a4c5f30822 0x27160a089c387ca 0x26624e3c10b0661 0x188c32f499982a2) (w 0x15ac2b8892c9393 0x24ec2b4894a9397 0x159c43a49cb9396 0x272e4e5888310e6)) (q (w 0x20024e6c1390a41 0xd6447449cf9082 0x15a44a049d186aa 0x159449649d39262) (w 0x253a4e9c9d30ada 0x24ba4eac9310aba 0x27564ea85590ada 0x191a4ebc7190c75))) (q (q (w 0x105c2a349d98d6a 0x277638a878c93b7 0x14724efc23f0c99 0x15b44b349e187ba) (w 0xd6c48049e3927a 0x27324e8c9d111a6 0x25b415f49cd8e96 0x279610c8239047e)) (q (w 0xafa4f3c4190a85 0x17d44f349e984ca 0x27b6340895c93d7 0x27be44681391129) (w 0x147a4f8c7310689 0xc6419949f387ba 0x1d343a8895a93eb 0x236c09c88d293ef))))) (q (q (q (q (w 0x240c09c894c93f3 0x1f7440d880693f7 0xd124fec2ab08c2 0x280609689ff864a) (w 0x8a501c6bd0ec9 0x1ed43ef4a058832 0x1c9c2a347df8556 0x281e3a884190eca)) (q (w 0x18ea504c4f70a41 0xd5447a4a0b8e36 0x4cc4794a0d91ba 0x11d24f7c9ef0262) (w 0x1152507c5bb0b86 0x8a508c453090e 0x2562493c8cd124e 0x24ba509c55d0ae2))) (q (q (w 0x2856509893b0abe 0x147a50bc4190a8d 0x28661ee85c30256 0xa62502c3bf1409) (w 0x143250dc2190436 0x17bc4f34a1d89d6 0x28861038192943f 0x14323b7c76f0f21)) (q (w 0x1f741554a238e3a 0x2896134829a8fbb 0x123423a4a278d52 0x68c2cc4a298b12) (w 0x264c2974a2b8a02 0x5a40b38022945b 0x1074209892e945f 0x26c650789b09463)))) (q (q (q (w 0x1cfa507c79b12b5 0x170c4f94a338b16 0x28de36f8710946b 0x28e609b81270045) (w 0x283a51dc0a30325 0x115a51ec7850ed2 0x1c4251fc4bb00da 0x162c2e44a418da6)) (q (w 0x148c29089b107d6 0x148c51485209487 0x1e543bc4a299472 0x1e5615c82b70b22) (w 0x219451cc38f1309 0x21d427b89b1148b 0x28a42a249b18572 0x1da43c24a4789ee))) (q (q (w 0x60c5218a2e9493 0x1e6c442418389ee 0x290e18c834c945f 0x66a525c3891491) (w 0x20fc3eb4a4d825e 0x293e08e82ab0f7a 0x1cfa528c3e30c99 0x135c22b4a538eee)) (q (w 0x183252bc3dd14ab 0x273c41a4a5983de 0x296e37389cf88c2 0x21b252ec22104f9) (w 0x1e4252fc2531486 0x298e1a68a618e2e 0x10744d84a658bae 0x1e6c4428a6510ee)))))) (q (q (q (q (q (w 0x1d9452f835704d6 0x94c10d874f077e 0x1d0c281866b00d6 0x297e0f783ae9363) (w 0x1eaa533c0811085 0x3c3ed8a69907a 0x29b62cd852494d7 0x11840078a691005)) (q (w 0x21dc1298a6494d3 0x3e41ba877894df 0x29ba538c3250e7e 0xcba4d8c9b10aa2) (w 0x20f44014a6f8632 0x29d6389863894e7 0x14b24d8c9b1145d 0xf2c2844a778bae))) (q (q (w 0x29de2758a7694f3 0xfdc43a8a7b945e 0xde41a24a7d9362 0x2a0605780d494ff) (w 0x3e23d9c7b50f65 0x277c43d47b5864a 0xa724efc3c50796 0xd5c11f86490e12)) (q (w 0x1e6c52588849507 0x1442542c86d1497 0x1ddc5388a8781f6 0x220410d8239057e) (w 0x1dde192873f0b52 0xc8c39f836f0685 0xdbe14e830f057e 0x8a538c6d30f01)))) (q (q (q (w 0x14ec1b7823d0eee 0x21b41ab87650a6e 0x86c1df879b1496 0x21d42d4888100d6) (w 0xdbc036843a86df 0x1d14542436f87ee 0xdbc4ef8a848a6f 0xdbe43a85a90a6e)) (q (w 0x14de28487190c6d 0x1c443bbc76914e1 0x210c3cd8313110a 0x99c1b784bb098a) (w 0x19bc338866b0e9e 0x26c443a85a910ee 0x19be0f7861286df 0x1ac4efc21b04d5))) (q (q (w 0xdbe53e836f150b 0x142428583cd0235 0x1ef41a6871d0642 0xe3c15587d70f4e) (w 0x1e043c282cb06fe 0xb7452587690b52 0x94c3cd888506de 0x21d42d4887f10ce)) (q (w 0x4a44ff436f9362 0x27fe114827c90cf 0x21cc20b8a7b10ed 0x26c443a83f706de) (w 0x26c62e6898c86df 0x292e11486910c75 0xafa53dc71d0a11 0x55c2994a7d8eea))))) (q (q (q (q (w 0x5f2545c5d71513 0x2a3e0f48a8d82a2 0x5f2548c9a31299 0x12ec3094a93828a) (w 0x1eb43d5800e952b 0x1eb63a086468f57 0xccc54bc71d0a15 0x2a6e348843c9533)) (q (w 0xd4254ec5df0c19 0x1f40be4a9f8e2e 0x2a8e0a283529543 0x2a6a552c4fd14a5) (w 0xe243c24a9b8106 0x2aa63ef883a954f 0x29fa555c4810f01 0x13144254a7f81f6))) (q (q (w 0x2abe1928022955b 0x24ca558c267057d 0xaaa559c3d5079a 0x13143094a6b94d6) (w 0x44c38b8330956b 0x1cfa553caa70712 0x2a9a55bc775064e 0x1e6c4814ab98b52)) (q (w 0x1f6e3ed82aa9577 0x1e0255ec71b0699 0x1e0255fc50b0e2a 0x1c4c31b4ac18e2e) (w 0x2b161e585109587 0xafa401c80308c1 0x2aba563c399072e 0xd2e1a58345047a)))) (q (q (q (w 0x1e12557c4c510c5 0x2b2e2848ac98e2a 0xe8a566c3cb1535 0x288c1994acf8562) (w 0x2b4e168834495a3 0x212256ac0ab039d 0xd4a56bc08300fe 0x169c2844ad9829e)) (q (w 0x2b761298ad895b7 0x1e963d387a5001d 0x18323d3c1570a61 0x299455d4adf83ea) (w 0x29f63688a7c95c3 0xd32571c5cd0c19 0x8041d64a97952e 0x1e02573c37915cb))) (q (q (w 0x54c0be4a9f953e 0x297652e864c95d3 0xd42575c5670ec9 0x23aa576c5310e3a) (w 0xfb43264aef8f36 0x8c1238a3695e3 0x2bce38e8530946f 0xd141a08325146d)) (q (w 0x19143884a378e8a 0x2bde041817c95eb 0x2be63cd8a651299 0xdba57dc14f02f9) (w 0x1d04324436f95ba 0x2bfe087817e95fb 0x2c06114869104fd 0x1e12581c2531485))))))) (q (q (q (q (q (q (w 0x2c1e1988b058e2e 0x147a576c15715d9 0x175c4754b0987da 0x2b8447a4b0b91ba) (w 0xe3c5248aba95c3 0x25406a4b0d8b5e 0x15ac3a18764961f 0x2c4e2af87649623)) (q (w 0x26f258ac0a101b5 0x45c1984b1787ee 0x2c5e2758b169633 0x2c4258dc1e30c19) (w 0x13dc2a24b1d86b6 0xefc20e8a46963f 0xdd41b9873e948f 0x1e563ca873e86e7))) (q (q (w 0x256c590c5d914b1 0x2ac5874b238b52 0x2c9e1b6839a964b 0xec2594c0a70335) (w 0x60c3cc4b2b860e 0xae41778a471452 0x2c4427b835b04d6 0xefc3a7821b0e86)) (q (w 0x17fc338866b00d6 0x60e20e836f0abe 0x28a61ac87450ec9 0x16a4523c5df14b1) (w 0x157c5148903165b 0x268c4814b2f8f36 0x28a459788f30306 0xdbc335874f0abe)))) (q (q (q (w 0xd6457041839606 0x60c581836f04a6 0xfdc53b8aba95c3 0xdbc5708b1111e6) (w 0x60c47a874f0cd6 0x94c57c4b2f9606 0x2b845888183127e 0x2be61b7874f0cd6)) (q (w 0x9ac12182e9146d 0xd041a283250046 0x90e3a2821b0696 0x1c441a5c6d30f11) (w 0x2be42d482e906f2 0x11bc23184a70486 0x60c51485710846 0x2cbc1b7821b1372))) (q (q (w 0x1ac335867115c2 0x2c5251bc74f077e 0x16a451e4b158626 0x2cc62ec860c947b) (w 0x28f453b88a503f6 0x28dc56385a90f36 0x129c121837915f2 0x15c4211846f08c6)) (q (w 0x2b8459789b91452 0xfdc3a7821b0306 0x19c4335806b077e 0xac41d0418386de) (w 0x123c3244243873a 0x15bc514436f8c9a 0xe861e2851e873b 0x187a2b7c5bf1149))))) (q (q (q (q (w 0x1e844b3466b894e 0x148a51bc1831373 0x7cc1d84a3d89ee 0x1e6c51b4ae1871e) (w 0x2be62f58790946f 0x2cbe1c985b30f09 0x1d92575c74315d5 0x30a599c7430aa2)) (q (w 0x20c1404b3585e2 0x2ce635b8764966f 0x142a59dc5b31369 0x13842274b3d8b66) (w 0x189c33c4b3f8aaa 0x15025a0c74f0d32 0x17bc2a04b438be6 0x13fc2a34b4589fa))) (q (q (w 0xf2c4eb850c968f 0x152c30b85469693 0x20c03e88508c2f 0x203442087ec9697) (w 0x1b8c37289fc8fdb 0x2d3e38c8664969b 0x1d925a8c4e108ad 0x1740cc4b538d4a)) (q (w 0x66c01c834696ab 0x17ac4c64b57826a 0x293604e8a4c96b3 0x2d6e0cc80370329) (w 0x1a645aec7410ec9 0x2d3c2984b5f8e9e 0x2d862d98a48969f 0x24d258fc54d163d)))) (q (q (q (w 0x9aa5b1c6930d12 0x14c2135c2ef00ce 0x17c33c4b6587fa 0x2da609c852296cf) (w 0x2dae392873b0685 0x2db6392873b068d 0x2da25b7c7570cf9 0x3a5b8c74b09ee)) (q (w 0x1d4c33a47b38f66 0x2dd62f7854296e7 0x189c34b87570cf1 0x2de615b839e96ef) (w 0xd1a5bdc6230cc1 0x17d44db4ad395a6 0x2dfe3cf898296fb 0x3725c0c61d0335))) (q (q (w 0x188c3324b8389ce 0x9325c3c3fd170b 0x2e261a3852307c6 0x2e2e27086a108a9) (w 0x5b60b7801902d9 0x19ca0b7c1171679 0xec2914b8d8c4e 0x2e463b4878e971f)) (q (w 0x22725c5c41b1715 0xe3c4494b93871e 0x118453987ee972b 0x9325cbc3d914e7) (w 0x26525ccc03d05a6 0x18c59a4995807e 0x9ae10d826a966b 0x9b25ccc2191731)))))) (q (q (q (q (q (w 0x1b443bc426d8436 0x109e1df84268ef3 0x18a2212c3bf0849 0xefc21146298786) (w 0xfd61de83f48847 0xfba4cbc3bd132d 0xef41f843ef877a 0xfce1de83f287e3)) (q (w 0x9ba2a4c5550a91 0x1b2c36f426f8436 0x93610c824c8dbf 0x93a124c2190491) (w 0x864128424f8432 0x92e10c824a84a3 0x2dc2599c7511665 0x1b0c36c4b718aa6))) (q (q (w 0x98e10982628db3 0xf6a27ac3b909e9 0xed41ec43db876a 0x102e1db840a87b3) (w 0x1032207c3b7081d 0x844119440d876e 0x1ba636286e88467 0x1b9a1ebc3b507ad)) (q (w 0x1b1c31246e78d8a 0x8d610882348c4b 0x27aa11bc211046d 0x24c51349eb8aaa) (w 0x29463a38a50944f 0x2bc2592c2051649 0x1d2c5b44af18e8e 0x2e1e3418b8696d3)))) (q (q (q (w 0xd4a503c55b140d 0x16bc58d4b9b82c6 0x2d363628b4c973b 0x3a541c7451505) (w 0x1ea400747b18f62 0x3e3d7800e8f53 0xaaa3d7c7d70555 0x1ffc23042ab8fb2)) (q (w 0x1f6640084608faf 0x11823ffc80508c1 0x20242304801900e 0x13d640b84f488c3) (w 0x1892402c8230c49 0x20843124807903e 0x189640e86249013 0x20ca3fac83f0fe9))) (q (q (w 0x20fc3d74817907e 0x1f5e41f87d68f5f 0x1f2a312c83f0c49 0x21043d447cb9082) (w 0xaae42082aa8f53 0x201a3ecc8410fb1 0x20f43df48079082 0x1f3641e87cc8f7f)) (q (w 0x1fe23f7c83d0fdd 0x20f441347f9907a 0x204641c8810903b 0x1ffa007c839001d) (w 0x206c3e147ff9072 0x1f1e40d87c68f87 0x1fea3f8c81b0fe1 0x206c40947fb9036))))) (q (q (q (q (w 0x1ec640d87b09027 0x1f42400c81b1001 0x1fa43dc47d18fd2 0x1f163f487c48f73) (w 0x8a3f3c7e90fcd 0x11ac01147e99246 0xf061e0802288d7 0x8a1dec3bd0045)) (q (w 0xecc011481b9242 0xefe1df80228767 0x8a1e1c3c30045 0x11c4011446588ca) (w 0x207e46b802288e3 0x8a410c9170045 0x242c0114823920e 0x20ce4958022904f))) (q (q (w 0x8a41cc90f0045 0x21c4011483d9236 0x21064898022907f 0x8a438c8ef0045) (w 0x2244011484f909e 0x8601084748047 0x11d2448c8af08e9 0x7423a4017802e)) (q (w 0x11d64648890803b 0x18a23f4c8c90fd1 0x231c40d4629843e 0xece45683b29037) (w 0x20121e1c21f0785 0x85c4044805842e 0x189610b86249013 0x207a403c217100d)))) (q (q (q (w 0x2304410481f914e 0x208e45988229043 0x20ca413c8b7104d 0x22ec41c483391a2) (w 0x20f6462883c9073 0x210241fc869107d 0x22a44384841917a 0x211e423884e90e3)) (q (w 0x2a0a011c8890045 0x282c197484f8d66 0x2e2a457c2291123 0x1a3c49948d78122) (w 0xc6c53548ef8d26 0xf8c22b4907863a 0x243e270890b8d5a 0xd1c56980390499))) (q (q (w 0x7401089269227 0x115a48bc97d002e 0x246e35684e107ce 0xe7a490c163069d) (w 0xd1c32483230dba 0x8fc3a48b6d0682 0xb3412849238d5e 0x9a43548a270532)) (q (w 0x2b4c1cf83449257 0xcc23bac7370eea 0xc941a34a0b8632 0x4dc40f4a27847e) (w 0x1aec22a4a83824e 0xeb25cfc4e11717 0x12044fe4ba1870e 0x18e431d86c3058a)))))))) (q (q (q (q (q (q (q (w 0x13cc1ff87aa9747 0x2002299c52f0a66 0x24f25d2c5e90bc6 0x25c25d3c9710796) (w 0x1dd25d4c93d0d1a 0xe3c44647758e46 0x13ec1de4bab8712 0x2ebe28f89cd175b)) (q (w 0x2ec6478868d11f1 0x2ece37586a30ca1 0x26125dac3c50c6d 0x53c1a74bb7870e) (w 0x2eee1e285249773 0x2ef627784ed14d1 0x5fa5dfc10d0a21 0x88431d4bc1821a))) (q (q (w 0x142407d87190682 0x288c1984bc38a22 0x95c12e8a6a978b 0x2f1e0a487aa84af) (w 0xd4a3b7c5d10edd 0x5fa5e4c17b04ee 0x96c5bd4bcb8212 0x2f3e2e9860c979b)) (q (w 0x9f25e8c31f14d5 0x5e25e9c2130422 0xd3a5eac1490202 0x2f660a48bd78642) (w 0x14225edc0fb0a19 0x17443064bdd8b3a 0x2f3a5f0c59d17bf 0x51c0bc459d8b3a)))) (q (q (q (w 0x2f8e2fc8916828f 0x5e25f2c71d069d 0x3c3e04be7829e 0x2fae090815317d3) (w 0x2d25efc5a117bd 0x96c3324bed8922 0x1e4a5f8c62317df 0x5041d94bf38bbe)) (q (w 0x5144d64bf5825a 0x2fde2a085470b9a 0x26725fcc13f0a41 0x5042904bfb8822) (w 0x3f607e87b097fb 0xd325ffc0ab01b9 0x5142a24c018e2e 0x20c1e584409807))) (q (q (w 0x301e12c8350980b 0xd3c088825917a1 0x2f265ec8bc906a6 0x260400b801d1065) (w 0x2ac04c80dc97a3 0x302e2cd850a9813 0x1dc08883d50065 0x1c45744c0d8456)) (q (w 0x304631c8970981f 0x84410b8639117d 0x2f1e0a98bc69827 0x300a536c0fb14d9) (w 0x85445883510a9e 0x184a601c4f70426 0x1b243c14c158b52 0x1b243c04c178d86))))) (q (q (q (q (w 0x306e2a785209833 0xc7c38f4c1d827e 0x30863b68784983f 0x1d543cc4c238706) (w 0x27163a589c4984b 0x2fec2dd85c3122d 0x4fc27b854f0a42 0xb8c3c74c278e96)) (q (w 0xee41da85089853 0x30b617187929857 0x1674617c14d14d1 0x30ce03e8afa9863) (w 0x9fa61ac3630681 0x30de038817d00a6 0x131c406859d0fb1 0xb7c6008c289873))) (q (q (w 0x30f63d787e09877 0x202a61fc02f0c7d 0x310e2638c418fae 0x31163ab84170a81) (w 0xbc1eb87b30fe5 0x153c2a24c47876a 0x9dc1a84c4989ee 0xbc0bf4c4b82fa)) (q (w 0x313e0a78c4a989b 0x31461db83b51535 0x18e2629c08315f5 0x1c6c3324c558d8e) (w 0x316616f835298af 0x306262dc22b04fd 0x84413f4c198d86 0xb0c3c44c5d8426)))) (q (q (q (w 0x14da630c6d718bf 0x3082631c6d507a2 0x16744fe4c6586fe 0x30ac309849d1832) (w 0x1a843884c6798ca 0x1ba433188c30dd6 0x202c3fa88170816 0x1b4c04184c71162)) (q (w 0x85c4678c1318ba 0xbec63382130012 0x127425d8c6105f2 0x30c2004cc630c26) (w 0x5f462e8c0d0202 0x2403e80cb02fe 0x127460c8c2b18c6 0x2b0c3c040098c26))) (q (q (w 0x27f2065c6d508f2 0x204c2638c510ba6 0x32c24e8c190fba 0x131a331cc650c26) (w 0x18ec04183d70fda 0xc108821718ba 0x127463082fb0cc6 0xe0f486130196)) (q (w 0x482317c62f0e3d 0x30cc00147ed97d2 0xe0f485df0012 0x18323fac2211869) (w 0x1992001c00303d2 0xb7c5bd480b80aa 0x4440bf481785c6 0x188c31c4be980ee)))))) (q (q (q (q (q (w 0x14441e88bbc981b 0x197a609cc2b0a16 0x31762508c31894a 0x202a626c0771899) (w 0xbc31d480b80a6 0x1eac3f14c618456 0x31a6311863698cf 0x18fa61fc22b187d)) (q (w 0x1e32635c47f0906 0x1e42636c6c90d8a 0x141c6234c6f8ee2 0x31ce241863698e3) (w 0xc840418c710c75 0x312c0be81790e36 0x30de0a78c6b186e 0x1a84635c4170ce5))) (q (q (w 0x188c4054c718dd6 0x31de27b852498eb 0x10fa63cc4e508a1 0x1b5c31f4c7b8106) (w 0x184424f878c98fb 0x1b0c62a4c7f8bb6 0x1b5c161878298ab 0x2fae0708bea9903)) (q (w 0x3072641c17d02fe 0x32163a58c1d89ee 0x3144484888f120a 0x13dc09f8bba98a3) (w 0x221c31d874b190f 0x85e1088217116a 0x1e0a3bdc77b0c5d 0x7a464148879586)))) (q (q (q (w 0x16bc62882170652 0x8ac13d859b0b52 0x314607087ec9587 0x18fa641c0450779) (w 0x20c0bf4c898efe 0x32361bf83ac9917 0x30da647c4c50881 0x166c2d485af042e)) (q (w 0x1b5c53a8c80986f 0x2b0c0f48c369903 0x96c13f40038006 0x1fe4016840f1587) (w 0x5fc401805518a2 0x10f430384bd02fa 0xf1449980830882 0x4fc2908c770a9e))) (q (q (w 0x250c44d874b09ee 0x16a42d6859f0b5e 0x245445f896b0652 0x208261bc59b0006) (w 0x27142908419025a 0x324627b854f0a8e 0x20c07d8c1b1265 0x306e27b817d02f2)) (q (w 0xf6a649c0fb0691 0x20c260843d189a 0x31242a5893307ee 0x9fa626c94309ee) (w 0x325e12d8c95805a 0x1d5c03b896902fe 0x5140a48c4d0f62 0x31366078915117e))))) (q (q (q (q (w 0x5f419080770f61 0x1f743f98c4d1896 0x245445f896b0fbe 0xc7c6274c4b981e) (w 0xc0417d82011896 0x312c0a78bc89897 0xc0430686130b9a 0x22fc4b5820105f6)) (q (w 0xe0018c37122a 0x317a5e4c6d90f01 0x1bac3cc4c37858a 0x13dc2a789da9897) (w 0xe00183ae989b 0x22944a68c851279 0x317e07d8178989f 0x32663aa86eb0cf5))) (q (q (w 0x326e29080fb17cd 0x1fd264ec54f09ee 0x1fd60bf828301f6 0x327e27b813f0a49) (w 0x320a001c1e90005 0x17342a14c838432 0x1fd2651c1451943 0x200a3fac27102e6)) (q (w 0x1eac4074ca58ba6 0x1f460984c70202 0x30ba653cc2b00e2 0xde407087850ed6) (w 0x329c3fa817f02fa 0x30ac5f48c631832 0x11f429b47f5893a 0x1fd43064c2f88f2)))) (q (q (q (w 0x32823facbd30c26 0x14c5de4bd387ee 0xa0461585090d86 0x30bc25e853702fa) (w 0x8440bf81110882 0x84604183cb0506 0x18da29bc7670f31 0x1e3a650c6c30d8e)) (q (w 0x12342e447718ee2 0x8443fa4ca78a46 0x306c0a28c908423 0x841df47f58e96) (w 0x324610083ae9837 0x32a623c847d1321 0x16746078bd514d1 0x20bc36c4a6997d2))) (q (q (w 0x20ec3734cab9002 0x303c5ea8a6a995b 0xc0417d8c8d17d2 0x245445f896b14d7) (w 0x32c62ff87a2995f 0x1fd4657ccaf1285 0x23bc34489690eae 0x16a430647f58d1e)) (q (w 0xc3fa83ae9967 0x153c57185408feb 0x105c3ab8caf09ee 0x23bc347868912d2) (w 0xc3fa859b075e 0x316c3d4400383d2 0x103c33e87f704a6 0x1fd61fb86530dd6))))))) (q (q (q (q (q (q (w 0x168462dc76b0f09 0x31443d9837908c2 0x18ec110822b186a 0x13043fa89530c46) (w 0x10f422080550936 0x14841e2872f0e72 0xca4281874b0a3e 0x255448688b904e2)) (q (w 0x168607080fb0d1e 0x301425e84c114d1 0x2f7c23047f58d1e 0x29a60708c510f66) (w 0x18ec38985df0f21 0x126c2608a690456 0x256c21e844100aa 0x24fc28f85a1078a))) (q (q (w 0x5f40bf80fb0fea 0x5cc497857b0106 0x243445c83290bfe 0xc4a8868f12aa) (w 0x18845da85248b43 0xdfc3d747f58e72 0xf5c38987eb0f06 0x1dc13d863f0c72)) (q (w 0x2faa534c30105f6 0x29a40be817f187e 0x1a8437587110da6 0x255448688b90652) (w 0x139417c85030852 0x18ea534c30710aa 0x3846288c470456 0x188c0be817f1016)))) (q (q (q (w 0xf5c2518a72976b 0x9dc31d8b8516f6 0x188c5da807704f6 0x22e41948a6912a6) (w 0x10a43478955121a 0x1bac33a4a698a06 0x9f44a982530d42 0x30d43fa8221181a)) (q (w 0x29a41d883790efe 0x16b42cf8897027e 0x1a3c13881730b5e 0xbec1d747f58e96) (w 0x1fe441b86e914d3 0x2f345c284a30816 0x1d4c4a98c0f04b6 0x198a539c78b0d1e))) (q (q (w 0x183418382fb0602 0x1fd4331c3af0d1e 0x1fd621488b914e6 0x29ce17d83010fb9) (w 0x2ed64008c8d075e 0x1da42d6859f18fe 0x2f7e4aa890d1172 0x25443fa895b153a)) (q (w 0x18323fac5a10006 0x1e2c2d482110012 0x1fd449f89510d1e 0x127462140098006) (w 0x18343098c2f060e 0x256c5f08bdf0422 0x10a43fa893f0012 0x1a3c4aa890d0b42))))) (q (q (q (q (w 0x198a004c00312a2 0x2544004859b1172 0x7441c40038006 0x264ab8021002e) (w 0x252a001c1e90005 0x25ec4658c2714d6 0x3840904211924a 0x198e63289fc8b43)) (q (w 0x1e223fac4c10ba6 0x19ca45cc38f0daa 0x105c375854b0e72 0x20c2204bdf8d42) (w 0x327c49d83c517d7 0x252c451874b184e 0x166c2d485af0c02 0x22e462d8662987f))) (q (q (w 0x228c1c78613093a 0x25ec465893b0422 0xbec4c18959124a 0x12743fa42118602) (w 0xbec18082110c26 0x30fc492897b1196 0xc4b789591306 0x12f45da4211875e)) (q (w 0x228c613893b0c22 0x16bc2d6859f1296 0x24944bd88cb0b52 0x25644c182110c1a) (w 0x180422042118006 0xf1449d87910106 0x4fc2908c770a9e 0x252c451874b09ee)))) (q (q (q (w 0x1da42cd85a90b5e 0x22e636a87808feb 0xebc17d830113fa 0x31943b485db0ba2) (w 0x8443b487f50f22 0x25bc492897b1196 0x228a108c00312b2 0x16a42d7894b190a)) (q (w 0x1ccc3cc45d18b36 0x2f7c339826b0feb 0x105c3ab86eb1932 0x2ed6272886084d7) (w 0x17443d18ae304d5 0x1a1434889771276 0x9c42ff82110cfe 0xe001896f12b2))) (q (q (w 0xc940968ad31711 0x113a108c9c50e96 0x16c48b84d707ba 0x2fec2a085470bf2) (w 0x174620c84f70eaa 0x27f25c4c4f70a95 0x13b42844c3f98de 0x32be3dd80bc98ff)) (q (w 0xb0c31c87130f0d 0x10f265ac2c50582 0x188c31d4cb7879e 0x9ae350826a9973) (w 0x1a145e684a30cc9 0x311265dc25b0c46 0x36a65ec54f09ee 0x1ff420540c18182)))))) (q (q (q (q (q (w 0x330620b8454997f 0x135c48b4cc38d42 0x7a40014cc5899a 0x331e2ef8cb28007) (w 0x1484291848d07e1 0x332e009812d1993 0x1832666c6330f01 0x268c49e4ccf893a)) (q (w 0x334600180830f36 0x1eaa669c6ef0cf5 0x33566078bd517d2 0x320a63ec22518f9) (w 0x5c1f84cd7803a 0x1484291848d19b3 0x16bc1c7878499b7 0x33466688afa99bb))) (q (q (w 0x28c63768a310cf5 0x2f425eec4ed17b9 0x14825e8c9810042 0x1e4a66fc4f70aa2) (w 0x12bc3cc4ce18dc2 0x3396261861299c7 0x339e0a283f70a95 0x33a62a587390cf1)) (q (w 0x2f0c675c3791595 0x4fc0a0802299db 0x33460f48cd099df 0x306e20884191835) (w 0x1c441a482d50dbd 0x3372068c1c301a2 0x2e640e34cf18ed2 0xc3406c4cf38692)))) (q (q (q (w 0x3446798ac7038a 0x234419832501e6 0x151c22a84b3096a 0x16ec5e88c1b0a82) (w 0x4fc6278523091a 0x10a428184f7138a 0x13944c088d1114a 0x253453583ae81a3)) (q (w 0x24a44bf88cf01a2 0x1d443a2827110c6 0x1e6c3b08cd10ab6 0xeb2068c9a30006) (w 0x177c4d641c5871e 0xefa535c14f119f 0x7140684c4f825a 0x33ce27b89c481a3))) (q (q (w 0x33d60a284170a85 0x33de50883f508a5 0x11d2677c12d19dd 0x33e601183bf0b76) (w 0x19e433982f313bd 0x234272845485e7 0x25d42dd802099f7 0x1b3c3144cfd913a)) (q (w 0x115401d844c8c53 0x340612d8ad899ff 0x342681c3f50899 0x4b429140d19866) (w 0x341612d827c9867 0x1d443a280d11671 0x3460018cd10ab6 0x150a668c05b089d))))) (q (q (q (q (w 0x13fc1e04d079546 0x342e3b4878c9a13 0x73a068c1e901a1 0x1e6c0014d0d815e) (w 0x4fc56383448007 0xc535895a9a1f 0xe8c3cc400381a2 0x344639b832301a3)) (q (w 0x8ca689c07f191d 0x1dfc1d64d158fa2 0x5fc2d0817c9a2f 0xeba21ac3cf086a) (w 0xe341d845a185fe 0xd2265accb51a33 0x1b7c1fa82d90086 0x346e2288711091e))) (q (q (w 0xeb40bc83791925 0x2f7e3aa8bdf028a 0x53c649cc59075d 0x230c2e986638cc6) (w 0x1834309849d1232 0x8541a84d1d9832 0x347e331814f0426 0x184c24e8d218ba6)) (q (w 0x1ba2691cc190c1a 0x197c554c25f1552 0x348c1db88ab0cca 0x32d46328d1d0c46) (w 0x3064306849d0f16 0xeb2691c6130196 0x198e3318d25871a 0x348c3d14d278ba6)))) (q (q (q (w 0x205c1d74d238bfe 0x30c61fd8c309a53 0xf261e486d50c6d 0x12740658c191a41) (w 0x34ae65a86130c1a 0x348a696cc2b1211 0x5cc1b1867f0d46 0x1bac32f8d1c9a47)) (q (w 0xc4c36987110dc2 0xed41dd884d0c6e 0x12ec65a8d2b076e 0x347630984c50196) (w 0x347445889051a4d 0x184c30680cb093a 0xc4c5204d1d9832 0x326421089269483))) (q (q (w 0x349a695c287047a 0x184c30684c1097a 0x17fc68e87a29a5f 0x3476691817306c6) (w 0xc945d98269124d 0x4fc1198349004a 0x228c110894b0fa2 0xe3c31e850908c2)) (q (w 0x1c543b58379071a 0x1b4c3c087890e26 0x10cc43083130e22 0x12ec26084c5097a) (w 0x1bac492897b0652 0x34c6346868312ee 0xd241a682531765 0xd8c69886129767))))))))) (q (q (q (q (q (q (q (q (w 0x8845d94d3182e6 0xde45ca813f0c7a 0x1e2449687170e26 0x11e436a8ca90f02) (w 0x183424e85d30cc6 0x241434089350c26 0x34c449d88b1126e 0x1e8c0018d231a3a)) (q (w 0x2e560b983630bfe 0x22fc48a8d2f1265 0x2f25cacb9512d6 0x5f41a9804b05ca) (w 0x1f643dd814f03b6 0x18da025c91912e6 0x200c3df8d17086a 0x167c2d685af0b52))) (q (q (w 0x3284643889e85cb 0x1a8c0254bb3928e 0xe3403c8232990f 0xfdc443863f087a) (w 0x1f343398d17086a 0xb9440186210f7e 0x167c2d685af0b52 0x21345208636886b)) (q (w 0x1bac21a83b50776 0xfc221ac4c50976 0x10d40254a41891e 0x16b43aa8329190e) (w 0x16a42d78bb30b3e 0x12e26286010b36 0xb941da8d170c6d 0x2ecc194804b0c46)))) (q (q (q (w 0x12e2cd85a90b5e 0x2f6403c80730fd9 0xb960a7817d02f2 0xb941db83b50871) (w 0x85c00183290096 0x12e2cd85a90b5e 0x12f410bc5dd0c21 0x10e2025c04b05cb)) (q (w 0x2b7414b43fb87f6 0x123c1f8823d0076 0x131443083130e22 0xd2221ac67f0976) (w 0xa5c1338ac71a22 0x1cc3d580df1a56 0xd8c3aa806d00f2 0x25f446588cd02e6))) (q (q (w 0x21825d9c6eb124a 0x2bec03f8bb30626 0x200c0b983630b9a 0x25dc308897b124a) (w 0x10d410b88a3027e 0x228c4bb8c9f0dd6 0x19fc34686831296 0x5cc1b185ff0f46)) (q (w 0x16b42d785a90b36 0x1e8c0258b950b3e 0x2e540b983630bfe 0x85e62e86108097) (w 0x2f6402780270fd9 0x53c0be817906a6 0x12c4588905086b 0x2e542d785a90652))))) (q (q (q (q (w 0x22fc48a84348097 0x2e542d485af0096 0x1a467c404b8652 0x170c5fd854119fa) (w 0x153c6798cbd1892 0x22c60d6875509ee 0x22c45cacd2d1a41 0x32d430685cd1832)) (q (w 0x2e52458c6130196 0x183460c88b1183a 0x22c630980cb196a 0xfdc41d86e90cbd) (w 0x153c60185410fbe 0x102a5cac42909ee 0x197c5bd8bb380ae 0x1f7c3fe883b0dd2))) (q (q (w 0x1dac2c2871f042a 0x34a45ca8d2d1a3e 0x319460c84290c46 0x22725caccb50b9a) (w 0x1cec5ef4c039472 0x1bac64c8673050e 0x2f7e35d8755082e 0x17345ef88b112d1)) (q (w 0x32c5ca48b18c1a 0x170c2dd8c1a972b 0x153c6798c1d0a82 0x1fc44174c1d89ee) (w 0xbc62ec6d907b2 0x250c6548d26990f 0x25b445f8915183a 0x1e2c4588b951182)))) (q (q (q (w 0x17343098c190eaa 0x28e444d48b18c1a 0x22c46018b95196b 0x2f7c30987550f16) (w 0x31fa458c60d0b9a 0x32a4331876b199a 0x25d44628c1d128a 0x30644b488c31232)) (q (w 0xb2c64348c38b9a 0x1e043c28b958a16 0x198c3b5858518fe 0x245460e89431952) (w 0x1a04460896d117e 0x173460c84291186 0x1b5436b8d1e8cc7 0x2e4c3c287890ed6))) (q (q (w 0x22fe60c89691232 0x1dac23e82c51a3d 0xe3c3c287890762 0x22fc34089151136) (w 0x17345ef88b10cc6 0x1d5460c86130c1a 0x4a409d84708cc7 0x2b1c68d8349198a)) (q (w 0x99c134828d0e76 0x326433982870516 0x1aec3aa84170dd6 0x22c6613897d119a) (w 0x4043d9826115b1 0x22fe2308be70222 0x2dec3ef8057197d 0x230e3118d290cbe)))))) (q (q (q (q (q (w 0x232c2e98ca9117d 0x309c4a5892512f6 0x1b541e88990917f 0x183445f86129197) (w 0x22c633188b112ee 0x22c445fc1c51145 0x17fc02587a30cc6 0x184a331c17306c6)) (q (w 0x30f418448b1999e 0x300e12f834c97bf 0x198a60ec26106a1 0x126c32f46639162) (w 0x85e10b88b1893e 0xca448488b50869 0x166c2d485af193a 0x10e2025c04b0cc6))) (q (q (w 0x7a4025443587ee 0xeb418b8a7e8097 0x198e0a78bb902f2 0x241245ac8350dd1) (w 0x29fe1db83b50872 0xd606d803501b1 0x1a8c613c6eb0e21 0x321e18283b0987b)) (q (w 0x101e20382610cc9 0x1502025c04b0cc5 0xb2411946638bf2 0x12e0f4804a9933) (w 0x327637586a10ce5 0x1442638c75518e1 0x19d265fc3d50222 0x1e2c3398a37946e)))) (q (q (q (w 0xe243c14ccd8e9a 0x19a42578424999f 0x33e607981aa8cd3 0x171e2e584670b8d) (w 0x18422e5c3e30499 0xe9a67ec1ff098a 0x30a1d2c3a5056e 0x148a1d3c4b500c2)) (q (w 0x17343c84d118e86 0x346e1e5843c9a2f 0x2d9a68ec05f0849 0x2540cd4b6780ba) (w 0x348635587649a3f 0x2d72691c0910781 0x12b42124d278d62 0x13fc2a38d2b8a8a))) (q (q (w 0x58c4c74d2f8ea2 0x34ce3a483449a63 0x34d646c868711c5 0x34de02286430499) (w 0x34e60ca805b0335 0xf622e5c3e50b95 0x93269dc7a50fd6 0x30a69ec34715a6)) (q (w 0x13e42924d3f8962 0x350e3a583449a83 0x351636e82450c91 0x351e091812f103d) (w 0x60e33981830ce9 0x7bc6a4c5d90c21 0x353631386489a97 0x1f1625e87c508c1))))) (q (q (q (q (w 0x2efa6a7c4f70a8d 0x189c0c14bbf8796 0x1eca6a8c74f0d32 0x1184299814b02aa) (w 0x1f3440145339006 0x1adc5994d538466 0x355e27b851c9aab 0x3566358855b0ec9)) (q (w 0x18ea5a9c55b16a5 0xf8c28e4d5b8796 0x15345044d5d8ac2 0x167c2e7860c9abf) (w 0xe3461b83b09ac3 0x16042c2850a9ac7 0x84c10a834c9acb 0x85603f884c8427))) (q (q (w 0xedc25d84e70876 0x8540be443b876a 0x2f7a10ac1dd0412 0xeb413b807f071a) (w 0x22ac0f383af02fa 0x1f743e3819e9acf 0xebc063830503ae 0x774104817d109a)) (q (w 0x1e9a6b4c88f1156 0x14326b5c3b9076e 0x35b61da83b90226 0x24a26b7c6270e7d) (w 0x5141a74d718f36 0x35d63d089109ae7 0x15146bbc1450a4d 0x35ee3b4871e9af3)))) (q (q (q (w 0x35f628e80430a41 0x7a40be4d7f8e86 0x2f060fa8bc09b03 0x35d26c1c307075d) (w 0x30aa6b8cd711346 0x35ac4864d758b52 0xd141928c829b0b 0x8040bc4d878682)) (q (w 0x362e28689089b13 0x26f26c6c0ed0765 0x30aa4dec3b9076e 0x4dc6c64d8f8b66) (w 0x36466ba89089b1b 0x243448483b7137d 0x27326c9c5590aca 0x15346c24d958aca))) (q (q (w 0x4f41f2851e9b2f 0x151439085209b33 0x24343d3886e9b37 0xee41db854f0ad2) (w 0x367e11f83489b3b 0x16342ca8d8d0a41 0x5142ac85449b43 0x368e490834f121a)) (q (w 0x24126d2c68d1209 0x27448d4da789c2 0x1e7c6bd89289237 0x36a618c83bb0772) (w 0x21ba6d5c79f1251 0x24126d1cbb91b46 0xb7c2a28d670aaa 0x2b640a783af121a))))))) (q (q (q (q (q (q (w 0x21bc0b581e71ad6 0x359e6d1831f123a 0xedc2ac89bf1219 0x13846d28a7e937f) (w 0x81c4df861f0976 0x363c44781a31ace 0x1c842c685930b2a 0x1d2448a874b1212)) (q (w 0x35c44928da911da 0x3696270861e9acf 0xebc0f584e71099 0x1f0c1aa88d514e6) (w 0x26fc08d861f16ae 0x23b46ca89090a1a 0xecc18b831f0632 0x223c0d182071b46))) (q (q (w 0x22ac1dc81731472 0xed40068005123a 0x2d5e2c685930b2a 0xe3415580c7195d) (w 0x323462c817d03ae 0x22ac22e83af075a 0x53c0f3800b123a 0x6745ab886f018f)) (q (w 0x15946d04b579ace 0x24143438a7e995f 0x24343ab891909c2 0x26fc30f84bb137a) (w 0x164c6c7888f040e 0x2d824dfc9250b1a 0x81c4478da9871e 0x32bc4df89089b5b)))) (q (q (q (w 0x31e0ce80c6937f 0x2d5c4df8caf90de 0x23b24dfcd711ace 0x36844e687211af2) (w 0x16342c985950aa6 0x359e4de890c96af 0x2424063886f16ae 0x26fe4df89111aea)) (q (w 0x125a5abc7531895 0x104c3394c4b89be 0xd5411f83409b43 0x30dc16f8a4e9b5f) (w 0xcc43b681fb0c06 0x290c38f83ad0756 0x22ac1dc83190712 0xeec0068005123a))) (q (q (w 0x6dc1be888e949f 0x1eec06b80db0556 0x32442680bd0142 0x22ac22e86110976) (w 0xb0c17c800b123a 0x76417080b7075a 0x2de0f783af033a 0xaac064c369183d)) (q (w 0x235418380bd0f76 0x76416182e1016e 0xee422e83ad075e 0xeec005891d1156) (w 0x336205bc1ef033a 0x271437883eb07da 0xdc4476879916e2 0x33e41c483b306ea))))) (q (q (q (q (w 0x13dc2a989b701e6 0x7bc1d68755123e 0x177c4948d911222 0x2f648880b70b9a) (w 0x3261dd83b90191 0x1c7a05ec0bd1219 0xeec1dc819d8632 0x26fc4de80bc836f)) (q (w 0x1da42fa8928817b 0x1c8418c871f1b46 0x36346ca852111da 0x15641dd83b909ee) (w 0xda64c6892885c3 0x187a1bac5cd0bea 0x26342e68a7f0976 0x24a448c8dad0d0e))) (q (q (w 0x24142ac87550eae 0x19ae2f9866a8f77 0x5c66cc0b11351 0x368e48f83b30352) (w 0x2df42a080f30cd6 0xdd42a24db18bea 0x2fdc3358da301e6 0x1eec2ac8db11252)) (q (w 0x15121bac2e11212 0x81c0d480f30c32 0x24243dd855906ea 0x81c0d4437585c2) (w 0x2fde267861e8c33 0x13fc30c8da30be6 0xee45ed855906ea 0xdd61708909076a)))) (q (q (q (w 0x36c62f984cb0c3d 0xecc0d4812f1b45 0x31aa6d1c5591b62 0x7ac1d74db38eae) (w 0x23544268db5860e 0x3cc0c980a70146 0xdd42ac8da301da 0x2df46d6892886eb)) (q (w 0xdd430c80f701e6 0xb862ac82e11212 0xdd61dc83b70a69 0x14d61dc83b70a61) (w 0x26c21e869311a9 0x368e1da83b700da 0x24a46dbc3191af5 0x23541aa879f11da))) (q (q (w 0xeec1dc86931b73 0xeec1dc8db89b77 0x1f0440884c89b73 0x1422e8d8f0236) (w 0x359a3e0c459001a 0xb864df80bd05c2 0x204601080170765 0xe3c5244d8f899e)) (q (w 0x166c2df888f1b7b 0xb846dfc79f1252 0x166c61540bd817a 0x2f617080bd1212) (w 0x32e2170c749144d 0x154c6b34c2b8452 0x370e349843c9b83 0x151a6e2c3b5076e)))))) (q (q (q (q (q (w 0xb541244dc78eae 0x372e6ba89109b93 0x276a6e6c0a7032d 0xedc5f749db8eae) (w 0x136c6c74bef8776 0x373e0418dc49b1f 0x33fa6e8c3e30a45 0x24426e9c41709c2)) (q (w 0xc8c0d54dd59b22 0x105c22941ab8692 0x340e67f8d029baf 0x3766076813d0765) (w 0x369a05ec0bd195d 0x434286443b8876 0xed41dc854d1212 0x376e18c8bb89b4f))) (q (q (w 0x1e9c4864ddd91da 0xd2411e83629bbf 0x280a6f0cbf5068a 0x12b42a34a0386b6) (w 0x15442a24de38a8a 0xd641a24de58ea2 0x37a625685fc9bcf 0xc646f5c393138d)) (q (w 0x37be24685229bdb 0x13dc66f8551194d 0x37bc2904df18e86 0x37ce189829a9bdf) (w 0x3612653cca70a41 0x37b44768bf51be2 0x3dc0d44df1911e 0x21bc6c6856b194e)))) (q (q (q (w 0x359a6c6c7431be2 0x292c4764df189ee 0x66c1ad835911aa 0xf9401d8915120a) (w 0x148429181bb07da 0xeec1da856b1be2 0x376405e89250e86 0xe241974a4b8766)) (q (w 0x37d618980dc9be3 0x2ad442686130976 0xca41ae8df78402 0x6ac4764df990de) (w 0x6ec0df81c11bf2 0x14842cd8c830076 0x148c1f289051496 0x1d0c4df8d8d1bb2))) (q (q (w 0x24441d980bd124a 0x8a46fb88d48357 0xd0447683191be2 0x320c48a89050356) (w 0x6ec1f683e50076 0x148c2cd81c1037e 0xecc6ec87430a42 0x24946c68a4b10de)) (q (w 0x6ae48889bf017a 0x6ee48c8bef11a9 0xedc0d584f71bbd 0x3634525886f0772) (w 0x6ae4df80bd124a 0x377a0dfc41d1339 0x292c43781ab0aa2 0x24946c683b9076e))))) (q (q (q (q (w 0xdd20d5c9bf017a 0x243443781570bb2 0xdd648885510ad6 0x2434525c5fb1bc9) (w 0x844d189bd1252 0x3dc07983751bde 0x1d0c6c68dd90356 0x2f449289bf123e)) (q (w 0x1a2c5f740f79222 0x3de07b8dd48357 0xdd638f831911d9 0x28424dfc25b1485) (w 0x29526c6c4170d4a 0x1d146f343e187c2 0x363e48f8d8e9bab 0xda42fa89b31219))) (q (q (w 0x105c4864dd98b9a 0x379e3d089249bbf 0x147a05ec0f7017a 0x79c0be40f78b7a) (w 0x150403485449bef 0x37ee20f85429bf3 0x1d4427b85511bf1 0x37fe1c4899a9bfb)) (q (w 0x150c25484fd0039 0x156c22a8a110a8e 0x380602e80670ea2 0x3332701c0670a8d) (w 0x1fc0be4ccd8dd6 0x381e12d8a649c0b 0x280a704c5d71319 0xe1c1984a038ae2)))) (q (q (q (w 0x37463a38dd09c17 0x745fd85df1251 0x14842cd858d0c1a 0x153c27b891f1bde) (w 0x38343a58ddc9c1b 0x243405e8d910402 0x21bc6c480fb137a 0xb0c18f8bde9c1b)) (q (w 0xebc1d6834f18b2 0x38344828dcf00fe 0x249448e88ab02fa 0x53c43782011ae2) (w 0x177c05b4e0d90de 0x2f6c0c94e0f9252 0x6a2708c3b50772 0x173405b41a98b26))) (q (q (w 0x5a427b8553136e 0x24347068e0f1b22 0x115a05bc0bd137a 0x7743064d91899a) (w 0x383e6b580029c1b 0x243427b854f0a39 0x35ae306859b1ad6 0x384e39587351bf1)) (q (w 0x1eec48489cd06e9 0x2dd449484190ed2 0x15640b48df9136e 0x36aa1bac3bb0772) (w 0x24941ba890d16b2 0x32bc2c685930b2a 0x10841348b7686eb 0x23b22cac6871232)))))))) (q (q (q (q (q (q (q (w 0x150c6ec81a90262 0x640b484190326 0x18646b3856d0122 0xdd400c80c710de) (w 0x2f46b880b71222 0x5a429a890c8353 0x2eac50547bb828a 0x242409c813311da)) (q (w 0x32be0c98e1101f6 0x1b40478dc511a9 0x32be3dd8caf1b57 0x31c43780190c32) (w 0xd7c19487c09bb3 0x10f46dc82710102 0x18640c883b714fe 0x242450e80fb0032))) (q (q (w 0x156448683b50aca 0x6a448287bb1bb2 0x24441ba80c710de 0x2f46b88925016e) (w 0x6430c81911b76 0xed450e80fb0f76 0x156448685651212 0x21bc0d489051bb2)) (q (w 0x35c44928375018e 0x36ac05b8911017a 0x31c43781a9120a 0x2de6b88925017a) (w 0x187a05ec393111d 0xf7c22740c789aa 0x16fc69641a989aa 0x15546c243758b36)))) (q (q (q (w 0x365c6d385788c33 0x8560a782148af3 0xde43ddc1e70759 0x241405b82150396) (w 0x4fc6c547c18c32 0xed41dc87c101f6 0x365c4848d6d11da 0x15e4447437586ea)) (q (w 0x18640b9875906ea 0x15e611f834686eb 0x21ba30cc0fb1439 0x223a1bac3751b26) (w 0x362e10387c19472 0x113427d805f0781 0xf8c6ae8a510072 0x373c48284e1121e))) (q (q (w 0x360c4264d93915a 0x43444782091b2f 0x364c484814f02f2 0xde41d64d9383ba) (w 0x8244ca81cd1b4f 0x5e407d810d111e 0x26560ee80b7029e 0x241451c8215111d)) (q (w 0x19344ca890914a2 0x235411f86490dba 0xdd46c5886f1b26 0x1e7c1b442158e92) (w 0x363a1b4c61f0b9a 0x10ec1b44995803a 0xfbc0968bae8877 0x191c65782471906))))) (q (q (q (q (w 0x136c38389050c92 0x21bc456836909c2 0x147a6c7c7490876 0x363a6c9c13907c6) (w 0xda210ac375042a 0x24243cf89291b5a 0x85439c8375139a 0x12ec53f4d8f89c2)) (q (w 0x24143438d8b06d2 0x189c48c83751b1e 0x3246b44d8f842a 0x21340a787bb0b42) (w 0x1434086888f0412 0xed4006891d0772 0x10ec006c1dd08be 0x3261ba8d8f10de))) (q (q (w 0x7740648c9b1211 0x1ce46c7886f0876 0x3263a48375042a 0x21bc426820b06d1) (w 0x29fc04180810976 0x235210ac9051b8a 0x1abc48c89050356 0x3240d5c6970d5a)) (q (w 0x7741058d968193 0x117e1b4843b91aa 0xf940cb8069175d 0x13fc07c4c9b8272) (w 0x35a60b38125064a 0xa7414c830b04dd 0x152450f801c9b1f 0x1ebc1b282be943f)))) (q (q (q (w 0x1c443e4830f0616 0xb2437082e70466 0x18dc32f86650da6 0x2fbc46a86bb0c76) (w 0x243466189190d02 0x247c45683b7137a 0xed4002891d1156 0x365e27083290776)) (q (w 0x2fd46d5c4fb0a41 0x344844dad8e96 0x36b643783b31b5a 0x13841b480a70126) (w 0x32448a8d970076 0x13dc4ed4db986ea 0x1e9c4848145121a 0x2464437800d02fa))) (q (q (w 0x23543478bef08be 0xedc6cb806d1b72 0x77406489150772 0x361ba84e106d2) (w 0x113443787a71bbd 0x2fbc48c86a10876 0xee41db88d50d1e 0x27c6d6443b89c2)) (q (w 0x1aec22b80a70126 0x13841b4800d0876 0x36064891506ea 0x132403f8d8b10dd) (w 0x116422e87cf1026 0x854119443b8bfe 0xb2425d83690876 0x18ec31b8a7f087a)))))) (q (q (q (q (q (w 0x245400689050d1a 0xed400283b70192 0x1619483750776 0x2042006cdbf1a59) (w 0x247c4ca40c9803a 0x166c0064215899e 0x247c0644005800a 0x3260b48dfa801b)) (q (w 0x6a450f443b8be6 0x6a604881690832 0x374222cc1450325 0x189c326445f89f6) (w 0x51403681929023 0xed41db843c932b 0xed41dc8bda943f 0x17041b44bdb9212))) (q (q (w 0x36ec0cd4d8b89b6 0x241453f80b31b46 0xb5c25d84e109ce 0x7246c583690396) (w 0x166c08b888f040e 0x35b44378d2d0a1a 0x23b405b83b50772 0xdd40028bdb1212)) (q (w 0x81c5dc886e97b7 0x17bc296890c9a5b 0x6dc3b385990b9a 0x13e405b83b9076e) (w 0x362c2df8369042a 0x1447683191a5a 0x223a10acbdb06ea 0x144768215176e)))) (q (q (q (w 0xeec1dc8d7a800b 0xda60538454842b 0x19ea1bac09d089d 0x379a5edc757082e) (w 0x13f46fc4005800a 0x35b635387649a5b 0x19e26bdc4ff13b5 0x105c3a882f31c02)) (q (w 0x365e3138d8b8d4a 0x368e26f80af01b9 0x271a6d6c0051b95 0x367467949c78632) (w 0x24744558bde9b73 0xc5c6d38de097bf 0x8046b881731772 0x24243a580051222))) (q (q (w 0x1a044614dbb9b5a 0x1fc48a82630dd2 0x2f7c11f87d3106a 0x9dc1a482ab11aa) (w 0x1eec0be83790586 0x2b6418f83af18b2 0x3e40a288cf1772 0x2fd46dd83b3064a)) (q (w 0x2c48e88ab08ba 0x8046b88925016e 0x14a43a580051222 0x2e6d6890909ee) (w 0x37bc51885890039 0x1d5c65e82690a42 0x1a0448289191b3a 0x245431d867f0d1a))))) (q (q (q (q (w 0xeec1da891f047e 0x14a43a58d71124a 0x3742461c22109ee 0x383c6e789051b3a) (w 0x35c449288c311aa 0x242427b80051222 0x114a461c00b1b5a 0x24142e58d9d0832)) (q (w 0x383c6e781ab048a 0x24946d6890911aa 0x2c00289111ae2 0x24646ce89da919f) (w 0x18ec3468681120a 0x1b4467823f122a 0x3ec6c4817f028a 0xeec1da82211186))) (q (q (w 0x24441008d71124a 0x36b448484f7000a 0x173470985989187 0x184c308800d0b36) (w 0x284422a84bb099a 0x367420c86bb0126 0x13dc0028911016e 0x140258910919f)) (q (w 0x36b4484874b1ae2 0x199448c4a318a52 0xc4c14b825304d2 0x287c689806d109a) (w 0x241451881ab0b2a 0xeec1da83b7119e 0x35c44928dad1212 0x2c00289110402)))) (q (q (q (w 0x17346fc45959186 0xf8c5288d6b0e5a 0x373c0d589051b3a 0x230c2ca88d51c1e) (w 0x24441008d71124a 0x242427b874b000a 0x37746c2800b1b5a 0x1ab41f1844c8017)) (q (w 0x192a0d5c411099a 0x1a840dd45958442 0x1afa0ddc67f0d76 0x7ec1d648c384e2) (w 0x244254844e919f 0xeca518c1690a86 0xeca5fac16902ce 0x2fd42a380f90832))) (q (q (w 0x344e005886f016e 0x2e1432f822f1551 0x85438f863b0eda 0xee422e83b70d02) (w 0xeec1da891d1156 0x117618c8d71124a 0x2c0028a4f1221 0x144888a591157)) (q (w 0x244248ec5030b36 0xeca527c00514b2 0x37441f68905195e 0x154c09c8d71124a) (w 0x2dc405b8d6909ee 0x64a554c00b10de 0x2fd41f883b30122 0x235413a8352995f))))))) (q (q (q (q (q (q (w 0x5141aa863b143e 0x24140c9819b0d1a 0x24546578db90076 0x24941dd83b51552) (w 0x2dc405b8d691ae2 0x4e43a584f71bde 0x1f02657c00b10de 0x1f06005886f040a)) (q (w 0x27145fa89e70765 0x1f0442684c5120a 0x35a465781dd0c26 0x1448880b709ee) (w 0x293c2e6800b10de 0x23b405bcdc11ace 0x166c005886f123a 0x23c04d83b2923b))) (q (q (w 0x32be2128540949f 0x166c48e85091211 0x293a48ec3b50772 0x8fc3a4829d144e) (w 0x12ac0064d6b86aa 0x1ce427c867308aa 0x273464d83dd0e5e 0x246405385690a3e)) (q (w 0x22b43468681120a 0x19fc48e8d71124a 0x2c437813906aa 0xa644f483b2801b) (w 0xb3c5278af10646 0x35ac5138b6d068e 0x3448a823f1b5e 0x35d448481390e96)))) (q (q (q (w 0x244448f88ad06aa 0x19fc005886f000a 0x27a62b48d92801b 0x35d448289151212) (w 0x3446a86930d1e 0x35c449280051222 0x3648e800b10de 0x21343e08aa91acd)) (q (w 0xedc1da8439098a 0x2c43789e9120a 0x289e0028911123a 0x242400580b710dd) (w 0x9ec1d840b79b5a 0x241453f8a1f0c0e 0x19ca527c0051222 0x1ce427d83b30836))) (q (q (w 0x147c4e683e50e5e 0x1bbc52781bb0ad2 0xd5446a8bef1232 0x223c1a48347158e) (w 0x1dec2d7877f062e 0x18ec31b8221016e 0xed41dc891f115a 0x14488891d0776)) (q (w 0x1d2c005886f0272 0x36b44848a27122a 0x1ca4689400d801a 0x247428f852107ca) (w 0x2f450540b789ee 0x2c43780fb0266 0x344768d751212 0x14b205ec0051222))))) (q (q (q (q (w 0x1d4c05b890d1156 0xf8c48a845d1232 0x85449483b9076e 0x2f448e851f0632) (w 0x344768d751212 0x64a0ddc0051222 0x131442687c11ae6 0x241450f843900da)) (q (w 0x21bc1da83b70376 0x1448883190016 0x370405e800d11da 0x35d4484800b10de) (w 0x21ba05ec0051222 0x35d4484800b1b82 0x19d20ddc0051222 0x24a43a986eb1606))) (q (q (w 0x246448a87690c4e 0x23b4343868d036e 0x19fc6b88925001a 0x285c1d940bd817a) (w 0x2dc09b812717ea 0x24140dd800b10de 0x35d448484f7017a 0x2452005c0051222)) (q (w 0x147448c83e308ba 0x13dc00587210eae 0x23b46ba8909123a 0x6ec0028911001a) (w 0x166b380bd120a 0x2822005c1ef0759 0x355a006c1390aa6 0x13f42a240b787c6)))) (q (q (q (w 0x19346e48646817b 0x117a0dbc7270e72 0x2440cc41bb824e 0x11761038194842b) (w 0xd1a3e0c0a708ad 0x17f2426c1390e96 0x1bec324486f88ce 0x8fc0928346911f)) (q (w 0xb4c12448ab8e92 0x247636e8648920b 0xeb2504c5170c99 0x26bc1a84a178712) (w 0x5c0108826943f 0x209a513c949003a 0x3422527c125026a 0x1d5c2a185450842))) (q (q (w 0x99c185829a94ff 0x2fbe27585309553 0x11825fac7530ce5 0x313264dc4830b02) (w 0x1d4c33d4c4d8eae 0x1141244d098dd6 0x41c08c87b29a27 0x359e2d48aca9aaf)) (q (w 0x5c00e8021107d 0x4b43da4d6b9102 0x26bc1a74d7189f6 0xcc26c9c1571b0b) (w 0x1d1c05b4907920e 0x1d5427e8662816f 0x29c2b4819a8cc7 0x36b60f686109b3b)))))) (q (q (q (q (q (w 0x15642a14db9898a 0x27862de89e09b77 0xe4419782c90f11 0xab415b839a9b7f) (w 0xd4402b85309b83 0x7bc6594dc582ca 0x1b9a6e5c5d91b93 0x17ac5164dcf906a)) (q (w 0x2a3e0418a8e945b 0x33ca6ecc56b16d1 0x5445164cf38a9e 0x37762b489c4945b) (w 0x2dda6efc4e10e21 0x82c06d4b77882e 0x27742974de189ce 0x379e3138c7093bb))) (q (q (w 0xd1a700c07d02fd 0x153c6e84e0f8e7a 0x189c6354e1189ee 0x384e240843898d7) (w 0xfba70ac7ff09e9 0x1cd42a54e17891e 0x1ae43b247358f32 0x2c44398884c9c33)) (q (w 0x38762eb87909c37 0x1e0a70fc5a91369 0x1a346764e218db2 0x99c6694ced8796) (w 0x84627d821099a7 0x2b8a0f8c1f102fd 0x273c3744e2383ba 0x19d425784229c4b)))) (q (q (q (w 0x1d1c1f185249c4f 0x2cc60f48b309c53 0x38ae3a7869f1621 0xe82594c56d1651) (w 0x29c0c943a181f6 0x333634f8ccc9c5b 0x35ea717c09b0335 0x1b413f4d7b82ce)) (q (w 0x38ce02283ee9c63 0x202271ac55d13b5 0xeec40248098776 0x18961dd8624900b) (w 0x337a1ddc3bb100d 0x13dc6f248078e86 0x293e09c8a4e99bf 0x6ea05bc54f016d))) (q (q (w 0x1d2c00641bb8ad2 0x35ee2ae8d7a801b 0x235a487c561121d 0x1d2c64f48d78ada) (w 0x2e163408b84993f 0x60a63ac68118e9 0x1d3c5a941838e9e 0x292e27b8a4a96a7)) (q (w 0x36326aec7471ab9 0x15546d84d8d8ab6 0x246e2b6891a9b63 0x2aa25fec74b17f9) (w 0x153c0d54aa98d46 0x326e3618c9a8357 0x386a455c3551155 0x1a8c6694de586b2))))) (q (q (q (q (w 0x332e3a58cca99a7 0x232a108c01f0421 0x6469748cb8b62 0x16860f585a09a5f) (w 0x24aa0d4c55d0351 0x4e45d7492b8022 0x30163488c04975f 0x174245cc47b1171)) (q (w 0x1d2c68745d18a9e 0x386e0fe8d829a1f 0x320271bc6851971 0x1cb433d4c818582) (w 0xc9445546778cee 0x22ae3428bcc8cf7 0x24aa5e6c4fb1995 0x16c4631492b8126))) (q (q (w 0x30be23d8c2e98c7 0x32a2065c47b0195 0x10c67b4ca98b62 0x1a3c4b44ccb88a6) (w 0x2944304e398d12 0x1a0442d4e3b91d2 0x24c493485990b2 0x3ac5a34e3d91d2)) (q (w 0x38fe11489f4968f 0x3f6109810901f9 0x34d2084c02119ad 0x299c4394cd796c6) (w 0x1a046154a679696 0x34d61098d3a9697 0x20ba69dc25b06a1 0x12ec21f4e419026)))) (q (q (q (w 0x13cc0a585309c87 0x2f7c6334e4587fa 0xd325efc2130612 0x2af4330436786ce) (w 0xfc2633c2e3157b 0x37bc723c0450c86 0x392e1fe865e9c93 0x13a45dd4e4d8c46)) (q (w 0x5ea5ddc52d0872 0x3846234e4f82ae 0x3946109817f02fa 0x114a729c14b0a5d) (w 0x59c4194e558d42 0x1a3c4754e5782d2 0x147c1e284389cb3 0x313e0a08c4e9cb7))) (q (q (w 0x313c29284450a41 0x1d5427e854a9cbb 0x57419083509cbf 0x16c455585089cc3) (w 0x1e943de811a9cc7 0x4d468f4e658426 0x59c09281949a3f 0x177c2ec895a9ccf)) (q (w 0x39ae54e89829cd3 0x1832736c9a31305 0x39a43064e6f83da 0x78c0f688449ce3) (w 0x5c01088469ce7 0x399273ac85f003a 0x55c73bc15d02ca 0x1d542fa854a9cf3)))))))))) (q (q (w 0x39f61c687849cf7 0x2f32643c1fd190d 0x150a73fc12d05c2 0x2d12740c05b00be) (w 0x14ba5a2c757082e 0x1e3a741c1510bc6 0x1ff42064e859356 0x4441e9850c9d0f)) (w 0x10343fb87d90f52 0x1e9c1a98bd900ae 0x544275898f0bc6 0x3d38426)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,67),(4,981902380337037398),(5,794684),(6,990910129817165977),(7,14794586003383372529668),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(26,7674638256168252850309),(37,614092012373228779773375463449),(91,1031445275377049801),(94,9076798003793396162710),(96,62871780364736985262334088),(99,68010268698602297154412704),(100,8191327264457945718919),(101,57181383303245),(104,77078245480485829779865774),(123,8302007727800557535380),(126,14942159953224739758086),(132,8634058124478226407589),(163,17593863929875),(182,14362542231),(183,46734747541533),(193,9187550532977523703905),(206,67076786634805),(212,70730610069669692843434119),(213,1031442526463713481),(219,70126147096801536703266948),(221,1031441426146336915),(223,9408879927867479834831),(226,262173),(248,130618134431408136),(264,65289853477490068022427795),(265,35),(266,65289410679057909309161607),(267,3837386691975785865248),(281,10773132750418941878276),(282,10773348923201055662084),(283,10773348927599370608644),(289,12685050012),(292,810742502202318980),(293,1026919682631073957),(294,1026915284316102788),(295,1026919682362613892),(296,1026919682631049348),(299,17614360195764927671581866039235985412),(305,10847144907794660253702),(309,9408879931166014644392),(310,126455112851590),(311,126455515504774),(341,14499618255385133416482),(368,8449437547607555735699),(370,53331616145440),(377,74357498236005667501834374),(416,846777897163456660),(421,15905554492),(435,4094124070),(436,70125667467947571359850649),(439,9003056068993060806820),(441,9076897086833086128283),(442,65289669010057028514816133),(462,9187586561774139646105),(464,990910679572062229),(466,2080959),(467,122607224676495),(473,80273342496835),(477,216060880781411),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(484,468429893161033801),(489,262474119147017109002143678489),(491,11953868503918762827780),(492,11953940561512800755716),(493,11953940565911115702276),(496,8560262140434175819909),(503,954875284611965060),(504,1026932878649892996),(505,1026937276696404100),(506,1026937276964839556),(509,3837386682078973206596),(515,468430992672677895),(517,12027664488512367419398),(518,12027736546106405347334),(519,12027736550504854511622),(529,963883583378350214),(530,1035941177416278150),(531,1035945575865442438),(538,896273505820680260),(541,8302007728900203028615),(556,7969714099905478328343),(558,68010047175511386971357332),(559,8449581680389965119635),(560,15053020595190753755202),(562,923326993851793540),(565,932334193106534532),(568,986377388634980484),(570,119860593524899),(634,14757800630218742456338),(655,990910679573102740),(659,434198),(665,144295343829060670742321163990644801347588),(666,5839020054),(667,9408947493956987895931),(673,999917878962077846),(676,1013428127551529110),(695,9371959420870940672028),(700,73752924434039987816964244),(714,1062977070777794597),(718,53332421550112),(720,385041),(739,123160135106716),(741,7859218307238809895077),(744,77078171553884201188122744),(779,74357239909522245437104278),(780,81919455436868),(786,213861857525859),(788,15436906723),(791,4501496501875354517541),(805,1062977070777794724),(808,1071984270166614182),(817,1148538315999994054),(820,1076488417469587590),(821,68010194893611054185111712),(823,6510313552),(827,1071984270166769830),(829,1031423831812808851),(876,1639370194458083372),(879,130307430383788),(883,1648378493358686254),(884,1648386740299874350),(922,631423777755100336306609701014),(951,8523620443),(952,8523726907),(954,9408969982265559056532),(955,15905841244),(956,139654822838458),(957,4021845122763840700453),(970,74357940935343789932167343),(978,14351864145614343290884),(979,47834259308569),(981,14647012050793696116740),(982,9187541525778134745284),(983,14352044302795457003554),(984,14942159955973048942596),(985,15089733908562725355524),(986,7748447747163028619411),(988,3350793),(989,491545),(991,3252501),(992,70125667467947571225632921),(993,3318037),(994,685850821877394178768682688578),(995,3318043),(997,3219749),(998,3252517),(1000,3350821),(1003,14352044320389790793794),(1004,14499618272979467206722),(1005,14610298719827390726178),(1006,14905446625006743552034),(1007,15089914065743839068194),(1011,3350833),(1012,129202415255684),(1014,1703885830509216145507382959587332),(1015,3252549),(1016,3318085),(1018,9408947493957323702462),(1020,3252551),(1021,3318087),(1023,14794766178158820032578),(1024,14942340130748496445506),(1025,14610298737421724516418),(1026,224307217989731),(1027,1121517267924459668),(1028,222108194734179),(1029,468430992672219143),(1032,9003056070092773687460),(1033,3318097),(1035,468430992873758767),(1037,80273342496875),(1038,3252585),(1039,756685010740740136),(1040,1026900988382969956),(1041,900800198816596040),(1043,954843394345042004),(1049,1143994578694602878),(1052,963850593599782998),(1054,1035908187637710950),(1055,684627416702812184),(1056,1008886589873487968),(1059,657604719426961424),(1062,7859141737249454194841),(1063,9187509997278986576008),(1068,8486529173794392449040),(1075,9002857885867424587923),(1079,1144037465621381325),(1080,810728206269186100),(1091,486445941139210300),(1095,9003087595839921340580),(1096,3837377668281373466660),(1109,60480052568105),(1111,3837377668281373466665),(1112,468430992672694351),(1114,1765480330611507246),(1116,67076987953229),(1119,136349911810080),(1121,9150634525732254580777),(1125,6778691661),(1127,6510051357),(1131,1040455222470844551),(1143,1026930674324283433),(1154,810740302977540228),(1155,17613609731752801004877582749682155524),(1157,8449581680390435315848),(1159,1031448024021803144),(1161,604183654732200676539210301577),(1163,1117012568181407864),(1165,1031448023216103557),(1166,9003056068993060544676),(1168,712754),(1169,8449437547607555801236),(1171,1116972980930379896),(1173,69823878703367138647023751),(1218,491549),(1219,463922444504809545),(1220,382835107532316694),(1221,6936804533563372576901),(1222,1040478),(1223,51682885672982),(1224,59379802611780),(1225,8523595859),(1226,7969714099905477402633),(1227,1103494072113733764),(1228,53332152991769),(1229,46733271146521),(1230,9408812373322977894598),(1231,468430990793293846),(1232,463922444504735766),(1233,1040481),(1234,7564052382712138514580),(1235,47830903496724),(1236,66498963579883003948712076),(1237,1007638),(1238,8523595798),(1239,51682885394454),(1240,1826943),(1241,712757),(1242,50583374045204),(1243,9408839395470833500310),(1244,139654687866976),(1245,73751411787513494880026761),(1246,712771),(1247,6912647209),(1248,8523538517),(1249,73752444949314405024301189),(1250,7969952822025367494789),(1251,32988905840665),(1252,495453140528439366),(1253,977347095474798616),(1254,8117540287063797440665),(1255,13540387581146570522690),(1256,833250051756556328),(1257,977365238222061640),(1258,977365238222078024),(1259,468429892154327076),(1260,73753182891143743537709225),(1261,8523368657784919367830),(1262,572017632124526614),(1263,95668787273862),(1264,73752777004220180550230217),(1265,9371923354684687646792),(1266,6863004042621361627236),(1267,8191327264457543041159),(1268,8449599694788474871961),(1269,9408852905719019782279),(1270,8412724170455587283040),(1271,689132662241525788),(1272,9113790554088039424148),(1273,8117540287063462060180),(1274,3557064724),(1275,136905774579798),(1276,6198795141428650868776),(1277,9371635122109512581172),(1278,2150158270771006118241827568320546),(1279,3837377660034230853670),(1280,9002970478057333629075),(1281,9187586568369598701721),(1282,7933005284632488460420),(1283,75264192528645300509917319),(1284,604184865318429941228973097109),(1285,4026966036),(1286,7896039713597162946600),(1287,136903559987286),(1288,8560262140434176327816),(1289,977391630326628438),(1290,977365239832690760),(1291,434208),(1292,7969952819276588228755),(1293,1044936279962443912),(1294,47834460618772),(1295,51682885287958),(1296,68010047053911997807755400),(1297,46733808001044),(1298,70126220762169645747732615),(1299,981901280825409620),(1300,9187586561773535666329),(1301,9224371956933029240979),(1302,8523538457),(1303,136899399237656),(1304,534855084371945943980223701127),(1305,74357940935342691024781490),(1306,7969952819276588228756),(1307,616568497283720817802066059390),(1308,29),(1309,65289410570967669760229521),(1310,9002984003701568995476),(1311,8560262138234816569353),(1312,1067478469435760772),(1313,434214),(1314,10470227992),(1315,8523620444),(1316,8523579452),(1317,9408960992110882447510),(1318,65289410679057909577621637),(1319,815235655193903188),(1320,8560320698775009566884),(1321,74357940935341590908985522),(1322,8560262140434176311432),(1323,8560262144832491298952),(1324,6510329948),(1325,274854729019115366590001463342),(1326,4949482416688577983912224267509798),(1327,794672),(1328,8523595827),(1329,8523595814),(1330,69825498636326),(1331,900803498021822473),(1332,3154452512),(1333,8523620377),(1334,9002970490152766119957),(1335,4026966052),(1336,15905800284),(1337,14905446625006944854050),(1338,554002134774620196),(1339,572010484829167686),(1340,454914145604223049),(1341,50583239688243),(1342,1148555905367113890),(1343,69823657410009289765077124),(1344,62871706505693199774892168),(1345,7859069664260307075112),(1346,109413085282471),(1347,81919790981188),(1348,51682885550105),(1349,572010484829044761),(1350,47830903496712),(1351,436896997510029337),(1352,139652204601428),(1353,83015275585544),(1354,114905475416096),(1355,50583239442452),(1356,414377898519330836),(1357,3726571104149598183449),(1358,69825498677280),(1359,59379802226710),(1360,184665178586136593),(1361,1237030),(1362,74357940935341591244529842),(1363,50583239565337),(1364,1040432680737775752),(1365,67076383940677),(1366,6641476438213530296372),(1367,9371594577066536345673),(1368,70730683680981960566825122),(1369,1026930671908069381),(1370,436899746289025041),(1371,77078097897519442973646995),(1372,53332018634777),(1373,136901278285876),(1374,60480119693350),(1375,59379802611732),(1376,7248511027),(1377,468430988847120392),(1378,454914145604149268),(1379,8633927506343123763357),(1380,6174695484),(1381,50583239688252),(1382,3726625148994528288793),(1383,12819218605),(1384,382843355278901268),(1385,9002839869819446468756),(1386,66497856775238581375606917),(1387,756683907134595081),(1388,311321),(1389,436895898602676292),(1390,1368089),(1391,436900847075696665),(1392,3221463065),(1393,122602056810528),(1394,6510051353),(1395,12684369945),(1396,17593863831559),(1397,9187586561773334503608),(1398,47833453740057),(1399,136900472979496),(1400,8560320698775009263749),(1401,47833453846550),(1402,71939646587759314225987749),(1403,328785314934104086),(1404,8523825239),(1405,2147688456),(1406,9187541525778134745252),(1407,238708374114467845),(1408,3726571094801937383432),(1409,1368117),(1410,6174507059),(1411,50581561843732),(1412,8449599696438547349637),(1413,9371909852130196578344),(1414,1121495269771739165),(1415,62870046267194771252543621),(1416,9187586561773334364313),(1417,75264709168100798081990809),(1418,7674606730971398152334),(1419,13355376725),(1420,382838957232504861),(1421,53332622934045),(1422,9187586561773334241433),(1423,9076811516241478590614),(1424,6510313559),(1425,1144031961552789589),(1426,7674552683927042113669),(1427,103915929829531),(1428,68009493773195773224362132),(1429,32988100558865),(1430,8523620437),(1431,67075913981981),(1432,53332488675353),(1433,1121523864994226360),(1434,13825794191),(1435,3837251556495415623705),(1436,9187586568370605596856),(1437,47834460299284),(1438,46734747344916),(1439,8302003217603390636168),(1440,1121523316177813670),(1441,74357239914028594649227462),(1442,8523409192380991725769),(1443,9076770979995400183955),(1444,3837377677628094578708),(1445,4464575992129231691817),(1446,2576140873485644109582156943425570),(1447,3837386685926659637270),(1448,8560302678878136598664),(1449,9187577554024458166456),(1450,65288783413198209519108231),(1451,1148555359436914878),(1452,1040471),(1453,7969822190145161576581),(1454,9187586561774408368312),(1455,1121523316177961144),(1456,69824693108765),(1457,1035937873579024425),(1458,463918595878494230),(1459,9076843046387410083975),(1460,7969952822025031950489),(1461,1022420481855627428),(1462,1022418282630906004),(1463,8781690634858913120422),(1464,968391031027835033),(1465,9408911461862038323366),(1466,8302021240249378193558),(1467,1040457422434017446),(1468,103915594285212),(1469,495453140528439334),(1470,9408852906269715611798),(1471,136354542370936),(1472,68010231787082155549687944),(1473,8301827554674377588872),(1474,544992186539229222),(1475,463926292795432998),(1476,9076798001594171441302),(1477,7969930299079226892424),(1478,9076870068535266418886),(1479,73752444949314401467441285),(1480,1040494),(1481,126454307012669),(1482,2211030262614319319231187575676989),(1483,2150183033198643116711202311913476),(1484,125355601207437),(1485,712742),(1486,6510329885),(1487,8302007721203017785480),(1488,3557031965),(1489,141574248130456179305083031190782160961570),(1490,14942340133497879494722),(1491,9371972920119111884869),(1492,9371972920119112179817),(1493,12080873533),(1494,7859263343234412232836),(1495,544758907138954726934582444164),(1496,8412616116501197168692),(1497,12027664488512367419431),(1498,1117007620042850320),(1499,434205),(1500,409625),(1501,40545916528959928319303275651009159238),(1502,2150145892881844370974053398265860),(1503,3726656680789190877209),(1504,436895895045480456),(1505,465521072037195040879723323460),(1506,382843355748802580),(1507,14647012050794166018052),(1508,13429779179796848803884),(1509,144131132672245765),(1510,8412688192242479177875),(1511,53332488708128),(1512,1144034165945630846),(1513,972895727079120967),(1514,46731391868947),(1515,180243),(1516,204819),(1517,8781695141207319584934),(1518,53332421550148),(1519,1176501089039917271056484411686916),(1520,572010485097603104),(1521,77078171589914098054824056),(1522,679958),(1523,2147688468),(1524,382828510462550021),(1525,3837283095438514528281),(1526,887303695062114436),(1527,47834460635158),(1528,468430992873930793),(1529,8523726945),(1530,9408911461862038323398),(1531,8302034753247350743200),(1532,73752592536779443454517405),(1533,9408812373322977894601),(1534,8117540287063797440645),(1535,62870636594536924620849285),(1536,1007654),(1537,6912622639),(1538,3726625152843020312601),(1539,27490542338055),(1540,62871559003799854209179781),(1541,121501739794452),(1542,486445941273698340),(1543,22542136057863),(1544,76775201828339497806086180),(1545,2150185509683442860682403876225028),(1546,53332018855968),(1547,876604),(1548,876636),(1549,579421832775745762476176982148),(1550,56628204453895),(1551,67076786634811),(1552,6174507067),(1553,6174498845),(1554,9408965508355497582782),(1555,9408902454662783434928),(1556,69827176046639),(1557,3837386693623106936873),(1558,69825296998447),(1559,468429892288651341),(1560,3837386691975651647561),(1561,73752444949314404689027219),(1562,74960337607122626161082516),(1563,6174416941),(1564,17614238548355979832402798062946484240),(1565,8523227183),(1566,9408902454111483855017),(1567,21103644601263457654040081685394325538),(1568,12433582936723997425730),(1569,262470492148165809933201719312),(1570,8523395679932775022793),(1571,207996898847158477818943389702),(1572,9076798001594171465878),(1573,8707854107422026244236),(1574,1040449725718405270),(1575,7859209291242790887558),(1576,1703885830509216145508482672541700),(1577,40134926139417),(1578,58830852235300),(1579,468430990793400358),(1580,3288719382),(1581,6174761020),(1582,32946918275626545650696196),(1583,81915763957782),(1584,3837377684772772552709),(1585,57181383336013),(1586,753723),(1587,468430989384081446),(1588,486445941273698372),(1589,74357719601440902503653577),(1590,8523702366),(1591,8523595835),(1592,1148544913740849353),(1593,3837377684776262672452),(1594,544992186538844167),(1595,9003002018100078477460),(1596,8560194582591139094664),(1597,3837283095438648746009),(1598,468429891147505705),(1599,50583642480708),(1600,57181383041069),(1601,108312969494662),(1602,8117535783463566090397),(1603,32988368936977),(1604,3837377682025805750308),(1605,328785314934104084),(1606,483360),(1607,3837359656632179630088),(1608,6509953049),(1609,3154378774),(1610,3837107435808439205893),(1611,3837386660634603618309),(1612,10773389459995748507652),(1613,15053034108739421585474),(1614,9408947490108965724358),(1615,8117535783463230546077),(1616,58830852235332),(1617,972895730300346391),(1618,119687567288493310613225538),(1619,604182447060917304153515196564),(1620,5704917069),(1621,269902968788186869195566759980),(1622,1837529677708247086),(1623,4990042282019735149658621567631494),(1624,17047683169),(1625,53332622876704),(1626,15302099044),(1627,3837377671030823256069),(1628,468430992873914404),(1629,56631627472937),(1630,1040453574143418569),(1631,454914145603756037),(1632,70126220906306276918108296),(1633,8523368657784785150088),(1634,1117012568382709880),(1635,69825498619936),(1636,604183655912936430039030988932),(1637,574473094970082794893888102536),(1638,140204444541154),(1639,8188166197),(1640,65289669010057028514799751),(1641,1108012515215138985),(1642,119989023840504593890148377),(1643,1035937876733272169),(1644,544759511306622050728527675525),(1645,40546200519853740955700543665076764820),(1646,8188076061),(1647,1121518367436087446),(1648,16040058974),(1649,77078245480477032680317118),(1650,436899746557460497),(1651,9076798001593969074199),(1652,609136625549340423124380074134),(1653,103910023536708),(1654,55617265968618711317913673),(1655,959366236432547868),(1656,8523620381),(1657,968391031363379333),(1658,8523395679932774948887),(1659,574473094970082794893887996036),(1660,119859250946199),(1661,8560262138234951311495),(1662,436900845800595473),(1663,8560262142083443769477),(1664,6912548889),(1665,574473094970082798742581878982),(1666,468430989316923428),(1667,999917878962077734),(1668,1148545463832068262),(1669,8523726942),(1670,66498484090639526938181777),(1671,579420320474669516182225436829),(1672,9187451443338951557268),(1673,887308094182588581),(1674,15089670863666976956420),(1675,14966317178),(1676,3221594144),(1677,3837377677628094857224),(1678,1035941177416278153),(1679,65288783476248604302254213),(1680,9187586568371478134968),(1681,63778253305456582278062212),(1682,368672),(1683,9187586560124268388536),(1684,468430992873742368),(1685,4990042280206309504225034221305990),(1686,9076798003793396162695),(1687,75264118746180302954217619),(1688,6308946005),(1689,8449455563656138211476),(1690,247610980104290664207699984388),(1691,1049447026616762533),(1692,7969822190145161560199),(1693,56628204609558),(1694,604183654732200676539210301572),(1695,109413085077638),(1696,9003002020299101733012),(1697,7859159753297432559764),(1698,9003056068993060610221),(1699,6198813158030546354216),(1700,53332153073696),(1701,6510272592),(1702,9003074085041173471396),(1703,9076770979996407218326),(1704,1121527164602982497),(1705,17614096554156082120610028742137651204),(1706,1121514519011074232),(1707,123615801299355078483943430),(1708,75264709168099148814688440),(1709,3837377684775725768740),(1710,8449622216635707965641),(1711,9003024538847128756372),(1712,53332421566496),(1713,6174384160),(1714,52232909922324),(1715,53332018757692),(1716,968373436022988947),(1717,981897982155882520),(1718,75264709168100248393285801),(1719,75566940623003906559590578),(1720,959366236768223379),(1721,1237042),(1722,6510256195),(1723,1237045),(1724,9076798002144061571125),(1725,1040449724912705683),(1726,9003002018649834406021),(1727,9187469459386929922181),(1728,53327991848968),(1729,2751725585),(1730,6308945942),(1731,73751743860435318383739014),(1732,53327991848980),(1733,75264266387692935362191528),(1734,9187518998432538239112),(1735,70126183868677649702387846),(1736,8560262141533687939208),(1737,6308945945),(1738,8302025742199402438809),(1739,75264266387694584629633192),(1740,8117540287063193264261),(1741,549711876332749477534313398420),(1742,64382716314351885700243604),(1743,73752924452054386326446228),(1744,74357719601440902302261449),(1745,7563957791726800871560),(1746,8302034753247350694048),(1747,1548320),(1748,8523522077),(1749,9003002018649833898131),(1750,53332622835729),(1751,8449455562006065258644),(1752,8302025743298712903840),(1753,8781695141208057897161),(1754,335889),(1755,69825565704245),(1756,53332622778385),(1757,8302034750497363271830),(1758,8523579421),(1759,50581092057133),(1760,12685050031),(1761,4464440867097980248072),(1762,47834259144711),(1763,8523368657784919343254),(1764,6510329941),(1765,6510272597),(1766,65289410679062857111486612),(1767,1765472083670319150),(1768,8449581680390569533588),(1769,70126220946839223790018693),(1770,9187325324955051303060),(1771,70126220906306276448305288),(1772,9187437930889862357145),(1773,434201),(1774,7859258841835083341957),(1775,8781713156156255969456),(1776,8301827550826086908040),(1777,9076770979996205965462),(1778,9187523500931043066009),(1779,1148544913942175945),(1780,1144037465621479623),(1781,29140413816857),(1782,3557007385),(1783,9002984002601856114836),(1784,3557179428),(1785,8560118005452541927560),(1786,7674606730970861240456),(1787,1677901832),(1788,9076798002144061571207),(1789,8191327264457945694343),(1790,1121518367436087431),(1791,5704687641),(1792,184665178586120209),(1793,74356907868128918665224327),(1794,328780366661992465),(1795,572013784035156009),(1796,8523620439),(1797,29140413816852),(1798,88517196365916),(1799,9002961468658854166676),(1800,1031442526463664276),(1801,4021858626415561875526),(1802,2150158273189152981948456065581074),(1803,1067469673342738564),(1804,9187586568370605457577),(1805,2751668241),(1806,69827176439895),(1807,53332153114644),(1808,13429779179795774930988),(1809,122606351818844),(1810,311994441502525245713119985710),(1811,4990047236500344315685013342699654),(1812,8449599694789079015572),(1813,1121523315103957145),(1814,65289410611503914898604180),(1815,65288783422205408773832837),(1816,617050326306177060),(1817,954875284611965093),(1818,8523364151435908554902),(1819,463926291520102436),(1820,1035953266741813289),(1821,9150490359409638965264),(1822,74960817064825511073480744),(1823,55528894308372),(1824,2990417),(1825,941309501624598536),(1826,463918595274121235),(1827,1049450876786745509),(1828,4949484888639168088682494141178004),(1829,4058752127208774099017),(1830,4058752127208975425609),(1831,47830433693704),(1832,207996898847158476719700115462),(1833,423386199231766547),(1834,8523368650087532626056),(1835,9371914347487110922366),(1836,9371702663459204046949),(1837,544758907138806076256142565446),(1838,4949452701291341583086985149694086),(1839,9408839397120100843670),(1840,5838782483),(1841,67075914219597),(1842,163423802254450952530827460612),(1843,65289927187903518518485139),(1844,139652338819167),(1845,9372062948129248084000),(1846,139654620708961),(1847,53332622934033),(1848,1144031959606591520),(1849,85771571437601),(1850,981897982155816976),(1851,215421516030267306864873218052),(1852,26296571781038489540403204),(1853,9408852905719624155286),(1854,8188035117),(1855,65289853472986468395065491),(1856,999917878961578119),(1857,50033618206745),(1858,8523726870),(1859,15053002574194771812358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752633,get4 s2752633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27f23d4cc0b0c3d 0x302e10985e10bce 0x1492744c68d0871 0x37da745c7250e72) (w 0x11ec3064e8d82a2 0x84c5a64e8f8c22 0x95e1098256969b 0x1e925d1c2131745)) (q (w 0x84c00747a58426 0x2ef61098bbc801f 0x1eaa3d9c2130f65 0x84c3d847ab8426) (w 0x1f7610987dc8f63 0x1f6a3efc2130fbd 0x84c3d747db8426 0xaae10982aa8f5f))) (q (q (w 0x30fa609c2131825 0x84c4fe4c3f8426 0x29ce1098a7293fb 0x1fb266ac21319a9) (w 0x84c62847ed8426 0x311e1098c4698a3 0x14ca5e3c213178d 0x84c48345338426)) (q (w 0x84e1098d56920f 0x25626abc4bd13f9 0x21da748c8830aa6 0x3a4674885510ad6) (w 0x3a4e49f855f10e9 0x3a56091812f124d 0x1f563d887d504c5 0x31aa74bc5890bf9)))) (q (q (q (w 0x1ab45284c6b8d36 0x3a6e3d887dc9d33 0x1b9c41bc7ab106d 0x310c18289fc9d3b) (w 0x1d647488e929d3f 0xb5416687109d27 0x1ede3d287b69d43 0x1ec43e74ea3810e)) (q (w 0x1d3c4bc4ea5846a 0x744204ea78e9a 0x3aa64b18021002e 0x1982755c7b308c1) (w 0x290a756c3510e36 0x8a41994eaf84be 0xa6c01c82949d63 0x2ac610d8ab09d67))) (q (q (w 0x3a040c94eb58cee 0x20642da4eb782d2 0x10942a145b58fae 0xb4752481994fe) (w 0x290a752c32f0662 0xfe42964eb985ce 0x5343d54ebb8bce 0x8bc197414d8fb6)) (q (w 0x9a421086789d7b 0x157451d4ebf8eae 0x3b0e0708e649d83 0x2c62373c2e30dcd) (w 0xf1c7554387870e 0x3b162b4851e9633 0xdda763c3e5026e 0xd3a1bbc7330e76))))) (q (q (q (q (w 0x3b2e18c8ec982ae 0x11a43238e330c91 0x19f2719c6cf0d96 0x17c2114ecd84a6) (w 0x3b46325896c9d9f 0x19d2769c0fb13e9 0x1ac3394ed58d2e 0x1b3c3668ed78cea)) (q (w 0x200c3fc840c9db3 0x3b7612d82809db7 0x3b7e0ae81651d55 0x191a770c7270a95) (w 0x1b3c36583e30e8e 0x26342f28b4c9dc7 0x1d046ac4ee58f1e 0x2ccc7194d598ea2))) (q (q (w 0x13dc6574ee78e82 0xd4a657c7511bfa 0x3bae0a28ee984b6 0x19da4ffc25b13fd) (w 0xc47f4eed87ee 0x3a1e3d98e869ddf 0x32b2778c7690f01 0x8a447f4cad8fbe)) (q (w 0x3b6676c89de9de7 0x3bd61a8871d0f4d 0x19cc12983f715d9 0x1b3c6d989570cea) (w 0x344c3234ef78d9a 0x1b3c36582b30c92 0x3b6676c86749a27 0x3be609281350fd1)))) (q (q (q (w 0x2d5277dc3cb12d9 0x1e844b14b5580ce 0x1d5c5ac89569dfb 0x1e7c76c8eff9302) (w 0x3b6615c86cf0d9a 0x1b2c1e283cb1da1 0x10c07683be9da3 0x175c0ab89ac81db)) (q (w 0x3c0e17c8a5e9e03 0x3b6676c8f0592c6 0x64c0978123077d 0x79c1d74f07840a) (w 0x220456689489e13 0x3a32566c5590a9a 0x38c3bd4f0b8106 0x3b663878ed89e1b))) (q (q (w 0xae44b689e50c91 0x279636786cb057a 0x228409d81290fd1 0xeac1bc838f0682) (w 0xa14145826905f2 0x2f943d342859db2 0x1d4c77f428b82ae 0x1b3c36682850cea)) (q (w 0x3bfe1c483aa850b 0xa1447f8f0f85f2 0x2602142ced90d46 0x56c3d94ed98f3e) (w 0x25b43a489e482b7 0x3c4e29583529e23 0x18e278ac3171241 0x217a78bc2c70596)))))) (q (q (q (q (q (w 0xbe41d7831303d6 0x23c73387e89e33 0x25b477189389e37 0x29da78ec6810d0e) (w 0x29de4ab893907fa 0xe7a4c9c993130d 0x3c7e1a183470262 0x1e844b18f010005)) (q (w 0x3c86473888106ba 0x11524ffc68513fd 0x29944ab4f238146 0x1d943d0875112c6) (w 0x29941ac8f2094cb 0x25b44ff88ff0e8a 0xa144ba825b05f2 0x106467d49ff91ce))) (q (q (w 0x13fc27b83c11c66 0x1e844b18f0112ae 0xd64440875d0e7e 0x344c5328045066e) (w 0x27fc3a087ad0c92 0x1b2c46486d104b6 0x239c14289750d9e 0x3c6415c82b3062a)) (q (w 0x15c453b89488ebb 0xa144ba856b0abe 0x16a455388fe8ae3 0x154477389490006) (w 0x239c3b18f0112ae 0x3c643ae85711102 0x156c780895693ff 0x1d742b8888113fe)))) (q (q (q (w 0x188c45845719dfa 0x192c407896d0992 0xc41e284790f56 0xa0c21e825d0442) (w 0x20c7228c7b0502 0xff417c891f0d96 0x23fa3aec28512ea 0x3a432383330e92)) (q (w 0x1eac4b6822101c2 0x1ec1e283cb1da2 0x132421f843900ea 0x178440187d9101a) (w 0x2fbc75d852d1cc6 0x22042b2894909d6 0x1b2c36083fd0eba 0x1da44b1891f0d9e))) (q (q (w 0xcce14289750d12 0x1d7621e865d1721 0xa0414182211da2 0x153444089490106) (w 0xbe419989570ab2 0xa144ba868912c6 0xbe40418edc8667 0x24e414289750d12)) (q (w 0x25b45b88ef2901f 0xf14768864b1292 0x1b2c141843d0442 0x192c5c2896c93ff) (w 0x2996365822104ea 0xa144ba82f91a09 0x34163a3864894ef 0x2e14021896d07de))))) (q (q (q (q (w 0x29dc110827514ca 0x11a44ff806d0326 0x1a2417c86cf0d96 0x11a649c828512ea) (w 0xfdc4ffc9b10a85 0x2204775820b08d2 0x25f41428975101e 0x11a457c895688d3)) (q (w 0x258c49c83330ed2 0xc54062857112fa 0x3c6447382b90566 0x96c62b834c818b) (w 0x102c3d987fc8567 0xc8429584a3062b 0xd4c3c7804d0052 0x3b741a682b304fa))) (q (q (w 0x1a243b4825b131a 0x15c44be80c50852 0xa144ba8f1911ce 0x27f2062c91f05f2) (w 0x3c0c0624285871a 0xcce2ae8f22818b 0x3144c0879f1e09 0x2163db8084818b)) (q (w 0x11a62048165169d 0x1e022b8c38f1141 0x3123dbc76b0b46 0x1cc41a140c58e1e) (w 0x1734531480f8e42 0x29de041828294cb 0x2be62a38d1d0325 0x96c1598f1314c5)))) (q (q (q (w 0x315e0358e02969f 0x2e7a689c7df1075 0x2ae477e4d1d8ac2 0x1b2c57e4e039292) (w 0x1da43c14afd8d9e 0x2c4e3a88b129c67 0x1d145898e0912ad 0x2a589c79b1302)) (q (w 0x3aee47f8e458712 0x26fc47f4b139626 0x2c4c1ad835911ce 0x1b3c366818312ea) (w 0xff45444b139dfa 0x24e40c185d712ea 0x2ccc575896312ae 0x220436786cd0ac6))) (q (q (w 0x1c42544c9811626 0x1b3410085a9152a 0x2c4c44080c50d96 0x1e6c3b28a891292) (w 0x387477e4a899dfa 0x1da4544875112ae 0x23fa544c79b1302 0x2a243a287431c06)) (q (w 0xa544cb131102 0x22041ab88e71c3a 0x26043b48a891626 0x380e3158ebb0f36) (w 0x22041ab8d0111cd 0x60c4ba8a891626 0x29ba544c6cf0d9a 0x2a2447f8b138712))))))) (q (q (q (q (q (q (w 0x380c4b68afd0442 0x175c3044a899dfa 0x380e275850895fb 0x396a70ec1131789) (w 0x172272dc939027e 0x3aee28e8d110266 0x3b4654486b911cd 0x3b42773ccf90399)) (q (w 0x258c34f89751c0e 0x2a243cd89810f42 0x11bc2fe8cae9da3 0x1e843af86b708e6) (w 0x255c3cd8a890d3e 0x177c4c0446f9da2 0x1e840f7896288e7 0x11bc65989488ebf))) (q (q (w 0x1e6c3d0896308e6 0x8a4197446f8ebe 0x1d7e032842488e7 0x2f1a544c3cb0a19) (w 0x8843274ed180f2 0x3bf678888e69de7 0x18da781c5a919d9 0xcba782c63b1932)) (q (w 0xc7c1a64f118636 0x176c371878c9e27 0x11bc02589568f1b 0xff42bd8e5a8097) (w 0x2794315804b0a52 0x1d2c2d788a10852 0x17fc2cd8a1711fe 0x1a1c30985a91292)))) (q (q (q (w 0x2204237897d0402 0x10040178c5093cb 0x5f40bf84411cb7 0x2794473808318f6) (w 0x184c2d485af142e 0x1b2c36687110976 0x1a1c10080c5123e 0x2796237897d1102)) (q (w 0x3c663d987f307b5 0x2204790c201142d 0x358c6a9863a9e47 0x16a41e58bdd197e) (w 0xf24100891f0d82 0x20d46b087d89aa7 0x2e1c72682e70dd2 0x354c4a4874b0096))) (q (q (w 0x25b431183c9042e 0x247c36082710d5e 0x17fc3d1878b0402 0x23fc237897d0d0e) (w 0x16a42d78e5a8097 0x247c3098c7b0882 0x20c237897d0d0e 0x1efc64b81209aa7)) (q (w 0x167c2d485af1006 0x2f22090c91f0d82 0x27f43ef876b1062 0x358c63283af05f6) (w 0x12f448f86c10242 0x5fc0708d530982 0x1afc041862b02fa 0x2794791804b11ce))))) (q (q (q (q (w 0x25f421486530d0e 0x12e23788810402 0x1a8c090cadd0ce9 0x27963a986cf0d9a) (w 0x2fd425d83f718f5 0x1b3c36586cd0e22 0x11bc4be8693018a 0xc0418d814c9793)) (q (w 0x8a41d882df065e 0x1b041c48aff1602 0x5fc0be80e1123e 0x3a34001414d8106) (w 0x5346a9c8ff192f 0x20c5e4869712da 0x12c4ba89e511ce 0x11bc2ff82010f46))) (q (q (w 0x7f457d404b9102 0x139c42f814d80fe 0x31436586cd0e22 0x1b946408e9a93cb) (w 0x1b045c883af17b2 0x1cc5e4cc8d123e 0x396e0f38afb00f2 0x31fa791c7cf0465)) (q (w 0x3c9e1e58f258b46 0x1abc4ba8e5b12d9 0x26044f2867f0d46 0x217a4f2c9630f3e) (w 0x20aa70dc4e71c36 0x1b646148e5b8f5e 0x1e0c1d88483058a 0x32343b486c11492)))) (q (q (q (w 0x95c017875c9e53 0x23fc61a822104fe 0x3ca41bc8389071a 0x5f40bf80e101f6) (w 0x1a4c48f86c1191a 0x239c041846f12fa 0x1afc0f3862b1102 0x1c4423784290ca6)) (q (w 0x258c4c088e71c36 0x1b2c36680c51102 0x3ca63d88a728ebb 0x2c0457f83b100a6) (w 0x38448f86c10712 0x2bfe041817f02fa 0xe3c580ca730761 0xf3c795c7ed0f62))) (q (q (w 0x31ec2208c0500aa 0x25f4349891f0d82 0x3cb6070808308de 0x1fec1298a73166d) (w 0x14a43ab840f0cfa 0x1a4c36786c10d9a 0xfdc4ba846f12fa 0x89418082828ff7)) (q (w 0x1e442958956966f 0x1fee02a849b0ff6 0x3caa566cacd1479 0x1d2c566895702aa) (w 0xf141e583cf1292 0x23fc79687fb1536 0x5fc07080fb15fe 0x247c3608c8d02fa)))))) (q (q (q (q (q (w 0x25d434b896d0ed2 0x1b340628e1b0e22 0x13223fdc0830d96 0x79c3fd4a9b9882) (w 0x26044f288e70eba 0x220402589630f3e 0x321450b88fe8097 0x18dc07f8c988ebb)) (q (w 0x1bc1eb87b30c76 0x55c0be8179004e 0x1f3c3f7875d12ae 0x85c40084611006) (w 0x3c74771896d0c46 0x16b42d789491142 0x184c2cd859f0b52 0x80449c891f0d82))) (q (q (w 0x3bda1ebc46f12fa 0x217c1eb89750ea6 0x138427289630f46 0x9c435d87110976) (w 0x11bc06286cb0d9a 0x352c4ab43d79272 0x16bc4a488a10eba 0x24e4309859b0b52)) (q (w 0x39445a5475d8402 0x8040be8c751572 0x25b4237897d1aa6 0x173c1c48eee8fdf) (w 0x1dac2cf860d0f0a 0x85c3f7807d1886 0x1ab44b686230196 0x1a243ae84bb0e22)))) (q (q (q (w 0x247c36586c10d9a 0x25f41008939018a 0x12ec6a440cb88de 0x1a84638871112ae) (w 0x8043d180cb12ea 0x1b3c36586cd0bfe 0x239c49c846f018a 0x29cc14040cb87ae)) (q (w 0x247c36087b104ae 0x2cdc63a80e118c2 0x11bc4be817d02fe 0x1dc5e442578c46) (w 0x239c646825700e2 0x18ea038c88112ea 0x2e1212bc22b07aa 0x1c212ec25d0812))) (q (q (w 0x1a844b6888103ce 0x1c444c0867f0d5a 0x32c4b184e10f3e 0x1b34025893907ae) (w 0x12e44080c50d96 0x1304220847f0c25 0x32e271861e80e3 0xf5e3ed82590f55)) (q (w 0x1d763b585810f01 0x52e0a581550f65 0x55647f874b0e7d 0x1fbe3b683810f05) (w 0x108a3fdc0270f55 0xc640aa485f80d2 0x2c7c0a2834f062e 0x55636786d109ee))))) (q (q (q (q (w 0x184a440c5af15bd 0x13c77a45a78b4e 0x1eca450c15700a2 0xaac3e9496d80ae) (w 0x13ac731426384c6 0x1a5c77d843c8fa7 0x25240c9867500da 0x55409a893913be)) (q (w 0x1d5c53f84170842 0x1b3413882b312ea 0xfdc36782b91192 0x15644c685cd0a86) (w 0x5565ac89570096 0xd540cc8b5b1e35 0x255c2ac815511ce 0x3a720aac04b16b2))) (q (q (w 0xc8448f8eeb04b2 0x5141a982e7069e 0x5a40b387e9004a 0xd5471746cf8096) (w 0x3be43f486cf11ce 0x12940aa816902ce 0x15643b4878f131a 0x5560258b5912ae)) (q (w 0x77410385710759 0x147a0aac04b02aa 0x84c2da45718076 0x160464d8053035e) (w 0xd3c3c783ad094a 0xc64521898d1416 0xe243c18a490906 0x23fc48f86c10ed2)))) (q (q (q (w 0x5564b181550d83 0xd4a367c13d1611 0x96c5cd47e984a6 0x258c0aa8ed89193) (w 0x239e0538b9e82ab 0x25f4349868d1df9 0x377a237c67f08de 0x258c06286cb0d9a)) (q (w 0x11bc49c81550cfe 0x258a062c6c102aa 0x31606289810f3e 0x27f20aac7130cc1) (w 0x964732446f893e 0x17640b18d848d83 0x247e2d68ce48d97 0x290a49cc1650f55))) (q (q (w 0x3124b1c3ab04e6 0x98423449758d96 0xeb40f780c488d3 0x27962d4878492fb) (w 0x3140f78cb30189 0x342cd8a58959b 0x255c0258acd1292 0x12e47f80c512ea)) (q (w 0x12e025838912f9 0x113a47fc4bf13f9 0xf2c4eb49498976 0x275e1018d8292fb) (w 0x255c36686d11849 0xe8c02585cd12ea 0xaf415c85df1302 0x38b2025c0c50096)))))))) (q (q (q (q (q (q (q (w 0x4643d540c58aba 0xaf611089f48573 0x14c2366c1e7134d 0x1b460a587b30812) (w 0xf461e88c730a11 0x14b44abc4a31a15 0x13842bb49758bce 0x263a2bbc45308a2)) (q (w 0x168c62d498182a2 0x2bfe7418460959b 0x1ff42308f270819 0x1b5c3c147fd8f66) (w 0x2cde0288e8c9613 0x22ac73086c51d55 0x31543ec4b4b84b6 0x103473087f704ea))) (q (q (w 0xf544508b4b1d0e 0x393c6b2847f0796 0x12844de850b0a1a 0x55c4c784eb0f4e) (w 0x30bc65087fc881b 0x12847438c050796 0xf4a5a5c1010222 0x12843eb43d387fe)) (q (w 0x309602b827e9793 0x188c36883d115fd 0x13ac3d384a107a3 0x4040888157131e) (w 0xf4c5a546d1881a 0x1e9c250840d0da2 0x1b460ab898f09d6 0x1b2465085070f01)))) (q (q (q (w 0x1420686d10d86 0x1ee40f28086881b 0xf2c1ea88a108c2 0x269c7278d6508fe) (w 0x1e9c250850b0a1a 0x21e0ab898f09d6 0x128447288d507a1 0x55c4c784eb0f4e)) (q (w 0x1b462ec88de87a3 0x1e9c25083d30ff9 0x44408083d109d6 0x263c46a88e5010e) (w 0xf462068c6302ae 0xf4e415876d1c41 0x10362d187d713fa 0x11423dcc76d0f05))) (q (q (w 0x258442e84e30d5a 0x180c5cb896b126e 0x1b4041807700fa 0x5ec0bc83f70942) (w 0xed423f81510a62 0x142c2868d65078a 0x1ff64c083d109d6 0x303c0418d011d0d)) (q (w 0x14c425081e71d1a 0x4040a885351302 0x14d627587fd0222 0x2e5a2bbc6ad0aed) (w 0x5ec250802b085e 0x11fc4c78d650a62 0x1ff6275850b0a1a 0x239446a885d82a2))))) (q (q (q (q (w 0xd4a450c53507a2 0x15dc46c465d8cba 0xf14746806d085e 0x5cc29485030eb2) (w 0x14c41fb83d111c2 0xf4629a84eb02a2 0x23542308b370f65 0x160429884a111ca)) (q (w 0x4441e885090b62 0x5444c788a10202 0x333a1e8c53509d6 0x1b6229ac6c30d92) (w 0x17644c045779cfa 0xe1411783349143 0x2c261c68b0895ff 0x11320adc15b08c1))) (q (q (w 0x2d2e3508b3789c2 0x1032620cce10ced 0x31862d189fd06fe 0x3aaa639c37f0f71) (w 0x325264cc3cd07f2 0xb41414c95804e 0x2a6c2204ce1804e 0x1c7a6a4c3f919cb)) (q (w 0x34226a9c6c90d8e 0xbf43ed4d838d42 0x1384356844c85fb 0x189c5fa4ddf8ada) (w 0x202270dc6970dd6 0x38861fc83fd1002 0x2e5c3f584030c49 0x1df438f8e2107b2)))) (q (q (q (w 0x168c401462588fe 0xc0c17e4e218b62 0xb7c042827e85fb 0x143d587db05fa) (w 0xbf61c08f10810b 0xc0e3b683830f0d 0x27d20e8c1d106d5 0xd32113c119044e)) (q (w 0xffc64c43839582 0x5841094e2f878e 0xf1c71784610a62 0x17a42f1810709d6) (w 0x14c40288c249c5f 0xf44824c2582c2 0x5860b08530920b 0x3a1a728c15d0a61))) (q (q (w 0x38bc298835104b6 0xc6427581630bd2 0x9d421f4e2f820e 0x1fcc40283d90cce) (w 0x201624086d884eb 0x1bac76a4e8d8f12 0x103274ec7530c4e 0x10361d585b105f6)) (q (w 0x127425287b304e9 0x1c7c298815b02ba 0xcc42d8877d0c4a 0x142c28689f51aca) (w 0xc646e28d53044e 0x17a4710415b89d6 0x41c3d58d5304eb 0x13ac18c8dc502b6)))))) (q (q (q (q (q (w 0x1422312c227000a 0x140ad86251c5e 0x37146a982271a62 0x290a0adc4eb0632) (w 0xe443d887dd04aa 0x27d419781070702 0x354c6e2815b0452 0x142758319044e)) (q (w 0x5861ff816082b7 0x3b6a1ffc7f10f9d 0x14c412d83211932 0x58c2f48b9b1242) (w 0x3a744bf462589d6 0x96c312897312d6 0x35945cd825304b2 0x13ac285850d08fe))) (q (q (w 0x1a5c32346258bd6 0x2f5e0ae8bd68fe3 0x23e44818e9d11f5 0x6c40d783ac9933) (w 0x6c631387f0835f 0x2b1a15fc04b057d 0x12c00b47f18096 0x76025801c802f)) (q (w 0x336a010c04b0041 0x12c6874ac78096 0x306e0258c1a99b7 0x362a0d4c04b0351) (w 0x12c6cb4d0f8096 0x42602581089aa7 0x2ac26c5c04b1d69 0x3a74462404b8096)))) (q (q (q (w 0x2ac610d88c111a2 0x25746cbce9d12bd 0x307e3b68c1e9c5f 0x39da75ac01710e1) (w 0xc041d54e77800a 0x196c404440d881a 0x29cc11b871f04fa 0x10341bf838d0efa)) (q (w 0x128471088010f9a 0x399476180e30a62 0xf44002815b09d6 0x16c41388d310b02) (w 0xc042f48c60881b 0x1b0232dcce105f6 0x14240178b9b17ae 0xf44002815b09d6))) (q (q (w 0x2e6a360ca3904e2 0x28e4206877d84b2 0x1b042d8865b0d82 0x25fa206c0051a62) (w 0x372c20689610f3e 0x34c400286251382 0x18963758bf4881b 0x3b6a32dc79f1109)) (q (w 0x1c730825b0bc6 0x103453c8c63000a 0x1b0669884a109d6 0x1b04732825906a5) (w 0x14241ea8e790a62 0x140ad84eb0a16 0x966206827107a2 0x34c400287ab04e9))))) (q (q (q (q (w 0x10341ea825917ae 0x1c6c49042758efa 0x1b0620682750c76 0x46c2988bc90f79) (w 0x1434360802d1cf2 0x9642c08bd704ea 0x140ad8d3109d6 0x1034631827107a2)) (q (w 0x1f6c12a827c82b7 0x1b5c60f8085810a 0x96600287ab0c5a 0x21600287ab0109) (w 0x21438983950f0d 0x309412c83030c72 0x1f6c12a8382810b 0x307c11280050f56))) (q (q (w 0x45404286350c62 0xf4453c8b3d020a 0x16cc275850904e2 0x371212cc40d02b6) (w 0x21431a82591582 0x29e42848105022a 0x13ac0ad85b3167a 0x216206827107a2)) (q (w 0x13842b682070f51 0x16cc49b8961113e 0x30641e585070b52 0x13ac042887f1942) (w 0x9c469885cd07a2 0x132c5e84085881a 0x7441e415b89aa 0x371212cc0170042)))) (q (q (q (w 0x127421c42758632 0x9d410943038942 0x29c35d8b508427 0x8400e8eb484eb) (w 0xe5611d891c8707 0xf4600b8021103d 0x84a206c72113e1 0x2ac023421389d6)) (q (w 0x18c61c487888c5b 0xcba082c1050f65 0x25b429846c18e2e 0x11840b18b9b17ae) (w 0x142f485e30efb 0x26d42758509005e 0x1e1e38b89208bc7 0x20422f1c5e30fa6))) (q (q (w 0x15b471647a98d3a 0x3a9416083aa8f9b 0xe143ee4809865e 0xe3c445481186f6) (w 0x25b61038b28923b 0x1e124dac8310db1 0x15b447346c18d82 0x27c65b2893c91cf)) (q (w 0x2f2610e8219068d 0x37d213ac56d04e9 0x240a6e2c20b09ce 0x13ac3d34df59366) (w 0x44404387fc9c5b 0x2f5c1a980570f56 0x1ff60b180851c5a 0x200c3fe865b10f1))))))) (q (q (q (q (q (q (w 0x16042d880050bd2 0x77c0bc45e98bc6 0x17a62ec85e89d4b 0xeb42d0838d0fb9) (w 0xc7c5d2c5b1174a 0x77410288571242 0x2e960f58ba49d6b 0x3b5618986bb0535)) (q (w 0x215c050819b0ae6 0x2484129831f174a 0x22640988eb51736 0x143ac85290a06) (w 0x16cc04288df06aa 0x17a62f485d90bc6 0x1ea63a4823f0f51 0xf3450e80271a91))) (q (q (w 0x2fbc2f185b10b02 0x17a63cf85e89a93 0x3ad6053856d032d 0x12842f187fd1c41) (w 0x1e7c47b47fd9c5a 0x352418f8ba49db3 0x14c4250877d1242 0x16c42d4858109d6)) (q (w 0x3b623bec1630bc6 0x17a62f485e30b52 0x2e96091812f1081 0xa5c185830f057d) (w 0x21c42e4d498d76 0x17a64d985e8810f 0x4c4594877d1279 0x81c04288eb06aa)))) (q (q (q (w 0x229449487fd110a 0x178c2d489670b66 0x178e2f48df50bd2 0x5fc308806d1291) (w 0x178e2f18d308bd3 0x5c010801d0045 0x1ff605081928efb 0x3af242ec2df0699)) (q (w 0x38842844949870a 0x81c10588449653 0xf4600e83d09d7b 0x2c6276cc5a314b5) (w 0x4443d94b19879a 0x2d642f14ee38202 0x3bae164832e8bc7 0x3bbe3c786e70755))) (q (q (w 0x10e23e6c2070f99 0x3ec699447b88f6 0x34ce650850d12d6 0x25cc1e587a912d5) (w 0x239436386c51c96 0x3bd61e280850bc6 0x5b44b6c13112d9 0x25846998ef5126e)) (q (w 0x16cc2d48379113e 0x1b0c29487810f06 0xc5c47e808511ca 0x1b1c27586c90e3e) (w 0x3ec2bc4d338bc6 0x15e6650850d12d6 0x32842bc874912d5 0x21fc0988eb48af3))))) (q (q (q (q (w 0x141c44f89610d9a 0x1b0c3c085b30b52 0xc5c2bc8ef5126e 0x239436386c90e3e) (w 0x178c47e84eb010a 0x1d246cf45799a66 0x3ec2838ca112d6 0x1e0c3c083790d9a)) (q (w 0x23f41aa887f0d86 0x1c7c18b808511ca 0x1b1c27586c90af2 0x13ac0ce40858bc6) (w 0x2142f186c70d92 0x6767138678810b 0x15e6451810d1105 0x178e44c810d10f1))) (q (q (w 0x19d2366c0a51da9 0x16e448b489f8dde 0x2ad61018ab49943 0x2262699ce170c91) (w 0x142a59ec4eb167a 0x1fc41a04d9f8b52 0x3b8c2304e278262 0x3bd602b8e869dab)) (q (w 0x385a6b6c74f1ad9 0x385e32686490086 0x3bde3968731068e 0xd041918239057d) (w 0x25e277cc7f1068a 0x1e8447b4efb8f36 0x16e42e080209dfb 0x3c6e55d89009e23)))) (q (q (q (w 0x259278ec2e70f1d 0x212a795c9830f3e 0x12ec21a4f2d89ce 0x32862e08ca0886b) (w 0x3cbe36d83df0c95 0x109a798c5e71319 0x3cce2298457094e 0x108a79ac6e10ced)) (q (w 0xc45e246f78dee 0x1c84396864c9e6f 0xcbc31a86309e73 0xc642d483891ace) (w 0xd442508ef49e77 0x3bd62758531131e 0x27f279ec2e904dd 0x2d7279fc5b10b46))) (q (q (w 0x396c36c4b5d8d66 0x3d060f381789cb7 0x3d0e10c821b0529 0x102620484031d55) (w 0x14c2755c3f71e69 0x2a8279ac67307ee 0xed458c4aa183fe 0x3d1637686769633)) (q (w 0x19327a3c091124d 0x19e27a4c3e7048e 0x39644b84f4b80ce 0x22cc0538a1a9cb3) (w 0x1be637c86749437 0x3d3647c868f11a5 0x3d3e2948e691a61 0x1be27a2c4131e89)))))) (q (q (q (q (q (w 0x1be63a982bf0096 0x3d4637586ed17a1 0x3d4e34f86a11275 0x16627a3c09d1e8d) (w 0x3d563938723034a 0x30326d0c6ed1b41 0x7cc44c4c0d8d0a 0x3aae1298eaa9eaf)) (q (w 0x35327acc9bf12f1 0x88c1974d4d8d2e 0x2b560978ad48447 0x249a7adc0750501) (w 0xfc5f64f5d8112 0x2d162aa8b4497db 0x31aa72fc5f91cbd 0x1ab47974c6b8eae))) (q (q (w 0x3d163508f449e5f 0x25b2615c6851855 0x2846e2496d86aa 0x3d263a48f489b8b) (w 0x2ef26d0c6a11b41 0x13c47414bbd8772 0x39960028e649d07 0x3b7269ac3b51a69)) (q (w 0x15446574edd8d12 0x33a63ab8ce8995f 0x3a1a761c0051d85 0x54473b4e87876e) (w 0x2f265e48ef89cef 0x2e5a72ec74b1cb9 0xedc76d43b5876a 0x3b6e3908ef6972f)))) (q (q (q (w 0x319a204c3b70811 0x26f477a4c6784be 0x39363418e4c937b 0x5fa77ac4a70ce5) (w 0x217a77bc1fd00fe 0x79c441485f895e 0x3d7e04884549df3 0x14327b0c9c11305)) (q (w 0x3a540ca4f639632 0x7ec10088649d2b 0x3d9e03684509ecb 0x2540c94f6982fa) (w 0x23ec08b889c9ed7 0x3dbe47788d89edb 0x38e4470868111c5 0x3dbc34688e09c73))) (q (q (w 0x1a244bc4f6f91de 0x17346984f7191d6 0x110c24383ee9a63 0x3dce17c83aa8887) (w 0x3dd64b8868112f1 0x3dde47c868111f5 0x14b24f6c9ed12bd 0x1a0443e46558caa)) (q (w 0x1a044624f7990f6 0x1a0449a4f7b9182 0x1a1c4b44f7d8d1a 0x2dca7bfcf7d1266) (w 0x86c10f88d10dd6 0x2aa47678d8a96e7 0xf0a554c2b70dde 0x362e00e8021002e))))) (q (q (q (q (w 0x2bfc19a8231120d 0x2bfe020851e920f 0x2942767c3ed15e2 0x36a34dc6270d36) (w 0x9045784f818952 0xe2c3ee4f838c4e 0x121c1f84f8586fa 0x1b84776828a9f0f)) (q (w 0x55c3f481571d0a 0x287c75589dc9ddb 0x4ac43849dd9516 0x175c0ab89dc9d57) (w 0x3e263528aea93bb 0x11d400e80210779 0xefa7c5c3ed07d2 0xf7427d84f908ea))) (q (q (w 0x1484209841b07ca 0x1a942b3845508ae 0x2d9c10d83c09f1b 0x111c39c84fb0cf2) (w 0x3e34290851f0076 0x3e363a786a50ace 0x827c7c1fd1c09 0x13c42974f919456)) (q (w 0x1e943de811c9f27 0x4dc420411d800a 0x59460347bd824e 0x22bc1d0833482cb) (w 0x301e1ad8d6c8743 0x311e19a831d188d 0x34ea7cac68112d5 0x1c642964d3b8632)))) (q (q (q (w 0xe8e17783a29f2f 0x3e66430807f1275 0x24f2567c2ad159d 0x36227cdc885151e) (w 0x33344624f9d8216 0xf3c31d4f9f843e 0x11527d0c6910456 0x1aa41b44fa3899a)) (q (w 0x3e9612d8aec86d3 0x3e9e12d83fd15d9 0x257a7d4c0eb0285 0x11d41e04fab87fa) (w 0x248438e8b649f5b 0x30943d84faf82c6 0xc6c18e802f14e6 0x11cc45783350e3a))) (q (q (w 0x3156347822918aa 0x3e165348f850759 0x3ec6436813f10c9 0x3aa27afc5691ebd) (w 0xc3415f4fb387ba 0x21940fc8842861b 0x3ede051844e9f6b 0x3ee61f185690a39)) (q (w 0x14927ddc5691ba1 0x311c4574fbd8272 0x642623c22908e6 0x1dc5e54fbf8112) (w 0x31b6636897e9797 0x14b42978055172d 0xfdc2958f689f83 0x3b161f18ec48a57))))))))) (q (q (q (q (q (q (q (q (w 0x115a7b4c02d0239 0xf8c2b480a70d6a 0x37362b48dcc9f87 0x25ca49cc15d1271) (w 0x22d27e2c6c51c9a 0x2e1c45ac7d905ce 0x39427e2cfc51c9a 0xff4234811d09e6)) (q (w 0x1ad41f184509ca3 0x122c24386469f8f 0x25e4343893c9f93 0x23ec34388f09f97) (w 0x21f434388729f9b 0x187a7e8c2011f9f 0x4dc0db4fd38416 0x115c02f844c9fab))) (q (q (w 0x3f664fd88849faf 0x5a7edc141107d 0x10f27eec4cd09ae 0x13cc7294fdf805e) (w 0x32e10480ca89e7 0x19cc33a806b0845 0x3f660780fc9ca7 0x187a7f0cb670325)) (q (w 0x38408e4fe383ba 0x194417682969fcb 0xef402582bf16ce 0xbb639883250646) (w 0x194618487af0fc1 0x17124c9c5d71325 0x15542a04fe78b1a 0x2dc4a34fe98bea)))) (q (q (q (w 0x3fae60c859b0b52 0x19e27f6c379182d 0x3f727f7c4170d52 0x1a243304ff18cc6) (w 0x2e32363c6c70d8a 0x1c9c2a04b8d8dda 0x3fd667f83bc9fe7 0x223477e83591619)) (q (w 0x9541eb4b0d86b2 0x3bf63698cce87af 0x200c71085a50239 0x22622d2c0050f56) (w 0x6bc5244ff78f42 0x1e843cd89670662 0x2c3418c83891fee 0x3fde3d088de835f))) (q (q (w 0x3f5628f8fd50a39 0x6be0d78e451619 0x3e5e458849d1f2d 0x19ca5bdc25f16f5) (w 0x69a542c675150a 0x1c842a241a78576 0x3fee6fc84249ff3 0x3ff60be8ce7087d)) (q (w 0x1cfa03ec07d03e1 0x69a7ffc21d043e 0x10442a041a7803e 0x400e1e58c68a003) (w 0x40062f985552001 0x299e56b8a6711b1 0x5ec04181df1125 0x306c5a54ad782f2))))) (q (q (q (q (w 0x8400b8259077a 0x19f2802c555003a 0x401e3ab85410e72 0xe0a804c7390a81) (w 0x1c847f9500b89b6 0x40363aa8fe89fe7 0x5aa807c16b0a85 0x163c2fe50118022)) (q (w 0x5e22c7c5430a8e 0x302a809c17d004e 0x1f6a605c38d06fe 0x19ca80acd6318ca) (w 0x405e3a786270d32 0x406670d806b1d39 0x3e2c80dc5bd0a39 0x88e1c88222a03b))) (q (q (w 0x407e1238b6d15e1 0x7060e0836d073d 0x2ef2810c59f08c1 0x1444285804d0056) (w 0x1992811c17902fe 0x31d40be804f00a2 0x409617f8c4298eb 0xa165658c650509)) (q (w 0x357e3a5813f1abd 0x5f418f804f1d35 0x324c1a783532026 0x1cf42a0502797b2) (w 0xf042a050298e62 0x390c30f502b877e 0x1e141d5859b04ee 0x40b64d8861e9c87)))) (q (q (q (w 0x15643cf84e71066 0x3441385a91082 0x1e3c419502f8b36 0x8a818c6e10dd6) (w 0x16a42d78827193e 0x30f43d14c9f8b36 0x40ce1bc800a987b 0x192a81ac6990c99)) (q (w 0xcc411087171dfa 0xcd277ec389066a 0x3ee407d87391de6 0x1e0c2cd86d31d8a) (w 0x3bce1f187470f0a 0x19e281bc6df0e21 0x1d5c20b821b043e 0x17e41c150399176))) (q (q (w 0x315c7fa503b8bf6 0x1d5c6bd855d089a 0xe242394c57882e 0x11d281ec3191feb) (w 0x3c4c155503f8b72 0x9f2205c40b0fee 0x8961128c0d058a 0x20d41a8831f0555)) (q (w 0x21420586e91016 0x14407483148817 0x319c76e8353069a 0x2dba074c40b04b6) (w 0x22f25b7c21f0436 0x1d1478f4c0d8f42 0xaec10c821d055e 0xe240058c0c9e3f)))))) (q (q (q (q (q (w 0x157c3a88a2910e2 0x303600d8015003e 0x6c00a801f2061 0x207a818c8c50ed2) (w 0x7c35c9041937e 0x2312821c01b002a 0x3c7a821d0430d3e 0x410c4548f1f86b2)) (q (w 0x264c45e4c0d981a 0x40f440f49938f42 0x6c00a801f1436 0x4102821c8b30d6e) (w 0x7c4c9904306b6 0x22ec468801b002a 0x6c78f8871181a 0x261a4c9c01f002a))) (q (q (w 0x1e6c4c949879862 0x3e7c81888d09327 0x23343a7869f0cea 0x264c462821b043e) (w 0x1bec33a4993919a 0x1aac324821b0e9e 0x1bee10f87410432 0x5400f8a032081)) (q (w 0x22f2501c7410036 0x1e84468881f1c0e 0xfbc588879b06b6 0x6c00a801f1406) (w 0x1aac3268649091e 0x280e10f87410432 0x280c3a68e3311a1 0x1b4c1c486fb107a)))) (q (q (q (w 0x23043a086ab0c92 0x22ec10f82191326 0x233478f8871181a 0x21a400f80150036) (w 0x1d362e0903e8df7 0x1b844c9cb9116e5 0x86c10f87570cea 0x30367c583f09407)) (q (w 0x672501ca031189 0x67610f821b0036 0x1d4c618cb5911a1 0x231450188bb033a) (w 0x27bc3a58348833b 0xde41c4838f1152 0x544138219043a 0xeb2501c01b003e))) (q (q (w 0x2b24296853103aa 0x20cc3a9867d07ee 0x231400a801b003e 0x14b278fc21b043e) (w 0x11ea278c4f10b02 0x1a8c453447b88fe 0x231c456880114e6 0x27bc3a58bba9f3f)) (q (w 0x7ec30186071152 0x1e7c40f88bd18aa 0xeac1d68ab10d46 0x166c0428a03104e) (w 0x1d4c33e83f7115a 0x86c10f88c51066 0x5400f801b0cfe 0x19fc0428a031e3e))))) (q (q (q (q (w 0x7c0ce882316b2 0x181e45d801b002a 0x179433ec4830b69 0x29243c189851346) (w 0x1da45c8898d094a 0x2eee46388ad1406 0x4e462aca0b10e1 0x1dcc23a8def01f6)) (q (w 0x6c00a801f0e46 0x34278fc55309ee 0x3c7c00588bd0bea 0xad45dd88331406) (w 0x7c00a88270576 0x1c3430f40d18036 0x22242ac82070e9a 0x268c51c85cd117a))) (q (q (w 0x23145b7841d131a 0x22f215ac19d0c0e 0x22266e4870d8f3e 0xebc3098ca91f3d) (w 0x7bc2e985dd18ca 0x20cc444870d0b52 0x2dbc20e80d1056a 0x5446286070eae)) (q (w 0x3460ce801f0036 0x3a1215ac5cd0f25 0x156415a8543028a 0x181c5f988bc8c0f) (w 0x1b840ce866911a2 0x344375801b01a2 0x1bac618419d918a 0x2314068819d1176)))) (q (q (q (w 0x2314350899281a3 0x1a8481c419d81a2 0x676370819c8c0f 0x22ea334c41716dd) (w 0x19a6462866916b2 0x147c386c59b0f11 0x1d4c35086749113 0x3440ce86691066)) (q (w 0x7c10f821b118a 0x229a068c01b002a 0x3bcc41082290d76 0x21c419883350e2e) (w 0x5400f80fb0272 0x167c45e419d8036 0x1994730879f0812 0x1aec40f822b04b6))) (q (q (w 0x20841e286230c76 0x120c2cd8ec50a3e 0x5400f87830f0a 0x15a433f88c70036) (w 0x209c501819d0f0e 0x7c068867f010a 0x1e120cec01b002a 0x15a428f859b0f0e)) (q (w 0x22f2334c5031406 0xc843cf87b32042 0x207c12e822b1976 0xc64454884d06aa) (w 0x1b5449087170f0a 0x19a41e28c690c76 0x280c4108f7b0c46 0x86410e850314a2))))))) (q (q (q (q (q (q (w 0x194c46388ad043e 0x6c00a801f01a2 0x3bfc438425d833a 0x286c14b835505f2) (w 0x21434488a7014e 0x86412e8669916e 0x5400f80d10436 0x9760ce84290036)) (q (w 0x29c50d818d1e65 0x287434483c5114e 0x14a4329801b010a 0x31520c6c0fb0852) (w 0x3ec0c68a03149e 0x7c068819d04ba 0x207a0c6c01b002a 0x19fc35d819d969e))) (q (q (w 0x97600a801f0036 0x6c3298f7b0339 0xa5a0cec015003e 0x67405387879ee6) (w 0x8642818a511406 0x19a412e821f0436 0x10a40c688d104ba 0x6c068821b0432)) (q (w 0x34120c6c015003e 0xc220cec21f0432 0x7742b281f71c86 0x1f9445e85b50756) (w 0x20042e685d7191a 0x1b943718c3f169a 0x20847268b870dae 0x13c424186d3033a)))) (q (q (q (w 0x22b43b48a490f06 0x209c50183fd118e 0x7c00d8687010a 0xa5c453425d802a) (w 0x12ec21f806d04ee 0x86c10c82f90e22 0x280c1fe86d30756 0x39345c386e1010a)) (q (w 0x129476f46698d0e 0x1c543b58b650a5a 0x19a46348783079e 0x22b43118e4d0792) (w 0x21450183fd118e 0x22d433246698d0e 0x1dac23d88b11c96 0x1e0c3c484390e26))) (q (q (w 0x67432686d3078a 0x97433488c10e8e 0x231c456821f0432 0x214501882707fa) (w 0x5400f801b0d0e 0xb9c2528e2484bb 0x11ec72586650a5a 0x1c4c38a87690ed6)) (q (w 0x231c45687830f12 0xeaa334c68707fa 0x974357881f04ee 0x1b4c32783c5087a) (w 0x87c10c8a030cd2 0x21441388c10e8e 0x208c068868707fa 0x5443486fb031a))))) (q (q (q (q (w 0x2a6a3f2c01f0036 0x14b404084f10c02 0x1c4c38c881f0f0a 0x3e5c3f286650d5e) (w 0xf1421c843d08fa 0x1d1c33486d30c9e 0x22b410f82191182 0x209c50183fd118e)) (q (w 0x208c12e8687010a 0x7c37d80d1031a 0x19a6434801b002a 0x2d342b28fe31919) (w 0x180436b8fc5117a 0x1e143c1859b09e2 0x209c5018653115a 0x188c1e48e4d010a))) (q (q (w 0x6c3438f970976 0x17341fe8015003e 0x1da43b58fc48fcb 0x30fc7e248b58ca6) (w 0x1e0c3f284f10dae 0x22b47cb88b50f0a 0x280c1fe8653118e 0xb9c31183c9010a)) (q (w 0x13c63438e4d170e 0x86410e83551099 0x1ec43dc87dc8fcb 0x29bc0818635045e) (w 0x241c21c802b1ca2 0x13c35f87e510e2 0x1d6431584f1087e 0x209c1fe825d0ca6)))) (q (q (q (w 0x22b40428a03118e 0x19a47268b8705ce 0x3440c688230d0e 0x6c00a801f10d2) (w 0x18d444441038df6 0x101c3ff418d878a 0x160c07284f5001e 0x188c46388ad0ef6)) (q (w 0x97645883fa801f 0x31943c2876b13fa 0x6341188c69001e 0x29bc505822f01f6) (w 0x231c4568a030792 0x1a0460186230aa6 0x5441c88270632 0x3e068801f0036))) (q (q (w 0x229c05386bb0f0d 0x280c10d8219137e 0x3e068800f1166 0x20cc3b387551ffd) (w 0x14842cd8a490f0a 0x13dc5018a0b01f6 0x7c00a88270aa6 0x2edc01143fb8036)) (q (w 0x23043a383fa880f 0x7c41c8827001e 0xe7a007c01b002a 0xd2481988bd0b7e) (w 0x22a4527874b001a 0x8741578827001e 0x7c41c82bb0432 0xaca007c01b002a)))))) (q (q (q (q (q (w 0x261401143fb8d12 0xde400f801b002a 0xd444058ec289e3 0x142c38b8713005e) (w 0x16a456487851ace 0xc0418f89fc89eb 0x12942c085b105f6 0x29241d5834d1722)) (q (w 0x22f43cf88d1131a 0x96c27881ad09ea 0xde41aa881f0d12 0x86410e8349068e) (w 0x3c06888c7115a 0x22a437d88690206 0x13c600f801b002a 0x5400f8a390045))) (q (q (w 0x2f4c53144f58036 0x13d22c1c25b07f6 0x286a27ac8a90262 0x1a1c34488a706aa) (w 0x28c42346698cfe 0xeb40ee81eb0336 0x6c00a801f0aba 0xeb40f588468f0f)) (q (w 0x3c0c45e8207205e 0xe7c3c3882319da 0x864157834106f2 0x6c00a801f0576) (w 0x2a24071834c855f 0x10044018bbd0f56 0x231c4568f270792 0x151a071cb850c46)))) (q (q (q (w 0x22cc2ae82bb9546 0x32ec5c283f701c6 0xd5440f825b04ae 0x1d244108623055e) (w 0x13d427887210e4e 0x6c00a801f1072 0x22a43348103001e 0x3e43486fb01a2)) (q (w 0xc22063c5c1018d 0xabe0f580e38fc6 0x3160ca80c506bd 0xd3c45381450ff9) (w 0x156450580fb137e 0x7bc0f588bd108e 0x20e406883ad03ba 0x21a437d81030632))) (q (q (w 0x3c00f801b002a 0x40e08382b881a3 0x3e007838901a1 0x34608384ef0a15) (w 0xae610f82191d31 0x1822278c4a70849 0x8641b744f58bba 0x33bc1a4421f843e)) (q (w 0x2ecc32f436f9152 0x16fc28f465f8cc2 0x1bee2fa8b1e8cd3 0xde41c4838f06dd) (w 0x86610c801b043a 0x357a1b7c1fd1c01 0x16dc23a47878b7e 0x35dc58f47b98b7a))))) (q (q (q (q (w 0x4443d847e59362 0x1d1c29147fd8202 0x21a62a88d108fff 0xbca444c74b0a39) (w 0x1b40bf48ad8d4a 0x16bc6778524916b 0x22b2460c74b0b36 0x159c28e48ad8e9e)) (q (w 0x1d0c2b58eba918f 0x24862b28668920f 0x37e24c9c74b1f79 0x17bc6fc4a038be6) (w 0x293e38a85309437 0x148a5b7c74b1a81 0x4d441c4b87826e 0x4e46a14bb3824a))) (q (q (w 0x2f4e2d98cec9777 0x30c604a80891071 0x3156047809b1071 0x1fb2677c0e1069d) (w 0x34160028bd71d96 0x35064fb8fa71d4d 0xd046f78e471a21 0x2c142394d438e8a)) (q (w 0xc1c0f583b09c03 0x25f64be85089c4b 0x1cf43b286b71a85 0x1d0c5dd840d1c87) (w 0x27c2723c56b06b2 0x38ac3b289790d6e 0x51439784e912b6 0x1140cb852316e2)))) (q (q (q (w 0xd643a18d3d1226 0xce672383390ad6 0x15ac3a1872f1a41 0x51473489a09227) (w 0x27c4718819693e3 0x27dc12d87a112ce 0x24f43b28b330d16 0x244c6ec8dd11a6e)) (q (w 0x88419c8b5f12f2 0x23ac2b583590e86 0x9ba19cce4705a2 0x83c36682b700ce) (w 0x373430e81c3073e 0x37646f783f11b3a 0x1d94397840d139a 0x1d0c2b583591ada))) (q (q (w 0x8fc11e82390d72 0x240c4a689fb0672 0x1e845728966856f 0x1ae43b2840d06f2) (w 0x3a9219cc74306ae 0x1d0c70c89f702ae 0xce407d813f114a 0x1ae46f9433986ae)) (q (w 0x1b403f88630c3b 0x804576825302fa 0x240c1ab888502ae 0x256c1fe856312ce) (w 0x25342b3893d0aa2 0x18761ab861c8d9b 0x2892489ca8d12b5 0x5b46b849f18116)))))))) (q (q (q (q (q (q (q (w 0x1b414d804b06da 0xc4c4f888331226 0x260c1ab88630d4e 0x154411c823d110a) (w 0x5b64c188850672 0x20cc04582690c39 0x8f4431816d1402 0x5b64c1874306ae)) (q (w 0x5b20bbc0fb02ed 0x25e40ab81e91c0a 0x24f44b3895b0d9a 0xce42b385630aa2) (w 0xadc4428903129a 0x20c546416d9306 0x159c2a8893d12b6 0x3e2219cc98316be))) (q (q (w 0x2a34001461d8e9e 0x187449e86cd8106 0x23ac19d83391306 0xce644289831372) (w 0x7cc69b86691149 0x259c3a185630eca 0x260c3a783390402 0xcfc19d82d1110a)) (q (w 0x1adc7d3893c8673 0x1cbc27b876512b6 0x187644287430a46 0x172c3b28d411279) (w 0x23ac3a1861d1a6e 0xb4419d833f110a 0x15447cd895a867f 0x259c475833f0ace)))) (q (q (q (w 0x260c19c89790f42 0x13042d686128673 0x256c78588ea867f 0x22142b38551127a) (w 0x19a62ec8d928c3b 0x25e4489c41d1719 0x2b642c5825b1f16 0x148c69b86410e7e)) (q (w 0xc40384f7048a 0x1d0c334895b13ee 0x23ac15b8885129a 0xcde481833d066e) (w 0x4247a884cd1d41 0xadc30e83368cd3 0x390c1a24337929a 0x55c62f8743081a))) (q (q (w 0x27de4818983129a 0x256c00186ab1665 0x1874475888513ee 0xadc0b68339066e) (w 0x8044a689831206 0x5b64c182b7110a 0x26e215bce490a45 0x1b020b6c98302da)) (q (w 0xce62cd83378712 0x6da30ec04515fd 0x2c4a4fbcdd107c6 0x3f7422b4a258442) (w 0x2bfe27b8868951b 0x13dc022804110d1 0x5b6512816c90d3 0x5aa512c10b13e9))))) (q (q (q (q (w 0x152422780eb00b6 0x16dc60d8bd102b6 0x153c27b88d113c2 0x189c75f88ea971b) (w 0x24f433f8fcb0d26 0x3e2c80d8bd09a43 0x1d1c27b85f30bde 0x23ac12088329a6f)) (q (w 0x348649e86931a42 0x7d42f48ca302f1 0x8844fa8fd88bd3 0x328e4a68e1101f6) (w 0x229441984190bd1 0x3b4c481813f025a 0x328c0b98b8d12ce 0xf8c2a787470442))) (q (q (w 0x384402080fb016e 0x77c64545e9929a 0x23ac45285e9127a 0x3ec4a6823f027e) (w 0x2e344fa8902971b 0x2e3607d8221110a 0x3ec5c689f513f5 0x28e445249fb8442)) (q (w 0x154c29085bf171b 0x253427b874713f6 0xebc63389fc9947 0x22941be838b0ba6) (w 0x8141d689791f96 0x13042e6886314fe 0x184c306849d098a 0x25fc468819303ba)))) (q (q (q (w 0x395c290859b1252 0x13dc2a98523008a 0x17a44fd893d0e8e 0x328c4b3816d129a) (w 0x12cc2c4810886fb 0x12ec1fb87110a86 0xa0c220843d05f2 0x37bc290822111d6)) (q (w 0x395c32283c5056e 0x13dc2a98523008a 0x17a44fd893d0e8e 0xe2e1be806d129a) (w 0xe2c0508c8f10c5 0x13dc2a98523078a 0x17a44fd893d0e8e 0x1b46518967129a))) (q (q (w 0x12b47c5437d86fa 0xe2e53f85470b12 0x395c1be8fcb0eae 0x154c2918521008a) (w 0x1d1c27b816d11a2 0xdf64fd85e9129a 0xe2e3ab84f70715 0x1cfc2c589131f15)) (q (w 0x34843ab838b01ea 0x1d1c27b88d11f96 0x240a320c641008a 0x200c11f87ab01fe) (w 0x1cc26085d311d6 0x404c309860d0106 0x24a44bf817902fa 0x17a4290859b127a)))))) (q (q (q (q (q (w 0x27ec27b81e9028a 0xdf4442894d0e8e 0x8fc04188ea8c8b 0x77c481817d191f) (w 0x8842df88a5144a 0x184a651c7470a42 0x7a42cd8645097a 0x14840a28ca312ce)) (q (w 0x27ec27b85e9127a 0xdf4442894d0e8e 0x328e3ac8cb08c8b 0x323c4814d2182da) (w 0x22941fb8ded087a 0x259c69b85bf0a86 0xf1432086451a42 0x13dc2918521056e))) (q (q (w 0x24f44fd894d0e8e 0x5b41be88850bd2 0xdf60418ac2856f 0x15340b687590f45) (w 0x229215bc2b7129a 0x1cc57445e98b76 0x19160418ffc8c83 0x3602179cf4b05e5)) (q (w 0x16ec00b49fb8106 0xce430e4ac38b86 0x93c48182210a76 0x2ba629488eb0006) (w 0x183443181dd01a5 0x17341d3859b1542 0x51427b85410c3a 0x27ec49e40d38072)))) (q (q (q (w 0xb3457480d30a9e 0xc127824b055a 0x5145cc88eb0a52 0x33e40e340d38eae) (w 0xcde19b8902874f 0x1874022859b16e2 0x34c44285531cae 0x10745a140d38442)) (q (w 0x16dc00b4ae98eae 0x2b5a5a1c61d0b7a 0x27846f78d5f01f6 0x15340a284f70b7a) (w 0xfc44444ad78e96 0x2b5c5e88b450b6e 0x2d0c72b824f110a 0x34c4b3854d15d2))) (q (q (w 0x38da069c8eb09ee 0x13dc4448ad7878a 0x148a647c54d12e2 0x22940ef8c5f15ae) (w 0x22143a58c8f0b7e 0x13dc1108e57049e 0x25e4475814512e2 0x3a8256bc54d01a6)) (q (w 0x92c25384af0d7e 0x1c843a58ff32002 0x1045a185230be6 0x1d642a68ad7008a) (w 0x240a35fc0d309ee 0x34e06988eb1eb2 0x2dc456bc0031109 0x1140698c8f8a52))))) (q (q (q (q (w 0x34e35f896711d6 0x34c72b8ad7049d 0x23ac29486bf12ce 0x276c65c897881a7) (w 0x154c5b88cc9078a 0x1d2c0018fd9110a 0x14a4110824f0652 0x3964475897109ee)) (q (w 0x25340b682b701a6 0x15142c48de88d7f 0x187429187210a8e 0x10402284f70aa6) (w 0x22941c986c095af 0x16242568bd10b86 0x166c39085470a8a 0x13dc110861d0a46))) (q (q (w 0x2f4269bc041008a 0x22044524c4b9896 0x22062e68593039a 0x312c25a84a901ad) (w 0x173467e88631102 0x218c69f80d69103 0xfdc63d84bb098a 0x1c8428a88810a96)) (q (w 0x14562a7893d09ee 0x34dc28a833918ed 0xb541688ad7110a 0x240c12582ad059a) (w 0xe40228041191e 0x8842ff86bf0022 0x34c72c8b9911d6 0x92e4a6816d056e)))) (q (q (q (w 0x2d0c29185f31ff1 0xb362a684f70082 0x2f4441985f31bf5 0x148c2de85b7025a) (w 0xb34127874b1112 0x25e2166c54d09ee 0xce64688a7f1c6e 0x77c4f08c8b1279)) (q (w 0xce42f985ef0212 0x3ec7ec813f114a 0x23ac4b884f70442 0x1d2c19483c50a9a) (w 0x259c1668045049e 0xadc0b680d30496 0x15240844339929a 0x37bc66485b70a2b))) (q (q (w 0x93c3a583390a42 0x259c2a682cd008a 0x13dc0b680d30496 0x366a069c2b7129a) (w 0x92e27b85ef0b6e 0x1d2c166cb131205 0x145466443398442 0x13dc12583391bde)) (q (w 0x3dd465c424b808a 0x8844ed833992f2 0x14561e2897109ee 0x118c23385fd0a89) (w 0x145466483f10e42 0x92e02284f70496 0xac41688ee71149 0x12444818251144a))))))) (q (q (q (q (w 0xfc43a5851908ce 0xfc602282211992 0x73428aca251149 0x22141108cf9039b) (w 0x20ca35fc0451cae 0x73407985931bf2 0xac416882d30d7e 0x1d2c28c890304a2)) (q (w 0x395c44282210e42 0xce20e6c4f7008a 0x9464b88589197a 0xac64b882210671) (w 0x12cc22a82890ced 0xac465e86a90952 0x14841288c1b0212 0x22141f883dd039a))) (q (q (w 0x884468824b1cae 0x42602283c509ee 0x18ec0e6c71b1771 0x2ea444283c50442) (w 0x25c408485530a9e 0x240c28a88848213 0x20cc62781270256 0x23443ab85470842)) (q (w 0x145c02284f70442 0x25c411083390212 0x5b415b80d3078a 0x317c084424b929a) (w 0x240c09f88a503be 0x51472b8885057a 0x11408480fb0496 0x34c15b816d129a)))) (q (w 0x16240758e8a8213 0xa245e888331fde 0x133426b803900b6 0x105c65e844d08a6) (w 0x3dd42a78757189a 0x125c67f1752 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412530502476195242009),(2,67),(4,981902380337037398),(5,794684),(6,990910129817165977),(7,1335320),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(26,7674638256168252850309),(37,1040433780048076967),(56,3837359658831538552840),(62,184663529318678545),(66,66527433515093),(67,32039744336098753486462996),(91,1031445275377049801),(94,9076798003793396162710),(96,62871780364736985262334088),(98,5030572436789764755557528246599828),(99,68010268680581851062206621),(100,8191327264457945718919),(101,68010268698602296885616785),(104,50583239565331),(105,9371914355734387605588),(113,14610042008051426590736),(116,51839470470605192897086062602573089942288167714727343393591312388),(118,7342691439533838475398),(123,8302007727800557535380),(126,122406174390864112454410261),(129,14647097636781151133702),(130,123615801299341883471872004),(132,9371914371677306208340),(142,25388475337673277540712452),(144,9076870068535266394137),(163,17593863929875),(165,15089828501747556081668),(166,4899151889),(170,554003234286264358),(173,9371959419221405409406),(176,47834259333127),(178,47832111587335),(182,1144005023518097492),(183,46734747541533),(187,671053938342150152),(193,9187550532977523703905),(198,65289853238753650522161189),(206,1062977070777933987),(211,10940022939),(212,8449622213886123122823),(213,1031442526463713481),(215,136901614076057),(216,1099008066954502340),(219,70126147096801536703266948),(221,1031441426146336915),(223,9408879927867479834831),(224,121508719853723),(226,262173),(230,811033),(232,4501275802401721557015),(248,130618134431408136),(264,65289853477490068022427795),(265,15089828512195668254741),(266,65289410679057909309161607),(267,3837386691975785865248),(268,134154714112061),(271,1099005867796832419),(273,29140413947945),(274,3837386693621563334694),(275,46732801286149),(281,10773132750418941878276),(282,10773348923201055662084),(283,10773348927599370608644),(289,12685050012),(292,810742502202318980),(293,42207613787939310970045407296706519145),(294,1026915284316102788),(295,1026919682362613892),(299,3837377684775725506565),(300,1035947774888738918),(302,3837386691974577856580),(305,262474118076930293647676858374),(309,9408879931166014644392),(310,126455112851590),(311,126455515504774),(314,1013420430231675033),(322,2150163226158272814053234070536238),(325,5839044633),(341,1769972931565568044),(343,14610042008051426590753),(345,57181517430825),(346,14966317166),(347,9371977431967694045268),(348,125908377215139),(349,9076770979996205891622),(351,102266259734690),(358,139650057355300),(368,8449437547607555735699),(370,53331616145440),(374,315820422545321557051095735418349363150980),(377,74357498236005667501834391),(382,3959857188),(385,468426593351049284),(390,837766849014022289),(394,212949263467218831024366600196),(409,70125630574459423940616337),(411,1144013269855076388),(415,53331481927712),(416,846777897163456660),(421,15905554492),(435,4094124070),(436,69823436013043914066174105),(439,22541666254865),(441,9076897086833086128283),(442,65289669010057028514816133),(443,1022421581635739802),(446,3837386678228132069401),(449,981897982156111924),(451,46732801359901),(453,38386103597323469354081110995491799172),(458,9003056068993060544681),(462,9187586561774139646105),(464,4462664967279476049690038114787364),(465,12819316903),(466,2080959),(467,539798683504857145109359263884),(473,80273342496835),(474,262473514794756239832910438404),(477,216060880781411),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(484,468429893161033801),(488,981897982156013608),(489,14315123802946817974316),(491,262463237744544753136515039236),(492,11953940561512800755716),(493,11953940565911115702276),(496,8560262140434175819909),(503,954875284611965060),(505,1026937276696404100),(506,1026937276964839556),(509,66527366266921),(511,2662693),(515,702641815212294197),(516,262474421489161483201370275844),(517,94295447471459179536552369613503823440791609834569766),(518,1112492474403037332),(519,12027736550504854511622),(529,963883583378350214),(530,1035941177416278150),(531,1035945575865442438),(538,941361730507317316),(541,8302007728900203028615),(545,954878033323925636),(556,7969714099905478328343),(558,68010047175511386971357332),(559,8449581680389965119635),(560,15053020595190753755202),(562,923326993851793540),(564,57181517570055),(565,932334193106534532),(567,2251609936497483573855380341899308),(568,986377388634980484),(569,454896551270432809),(570,119860593524899),(573,468425493705203782),(632,1035942826683719814),(633,51682885181459),(634,53332488618063),(655,990910679573102740),(659,434198),(661,4706034071859284243751928628248601),(665,17614177713508382658974751463701684228),(666,876597),(667,9408947493956987895931),(673,999917878962077846),(676,1013428127551529110),(695,9371959420870940672028),(696,8117540287059636330629),(699,13429779184745188130892),(700,9150287705672744869909),(705,65289927034751441756282921),(711,628947897159993720095716720790),(714,1062977070777794597),(718,53332421550112),(720,385041),(722,2150165698411241641351949769031684),(723,436895898468458528),(730,2150173130585465956269840052797468),(739,123160135106716),(741,7859218307238809895077),(744,77078171553884201188122744),(753,8264843990133075779605),(756,9371941405372919562268),(771,127007083225174),(779,74357239909522245437104278),(780,81919455436868),(782,990910679572848773),(786,1148545463832297670),(788,15436906723),(790,59243416400319521383055493),(791,4501496501875354517541),(792,7248511029),(800,40134322102279),(802,40878264097695863098152565068404097049),(805,1062977070777794724),(808,32038674262801896899411984),(810,4095650118955552137298),(813,123705259704344),(814,61029808136214),(815,807170154911494033511581073480),(817,1148538315999994054),(820,4706091022239321729953967820284030),(821,68010194893611054185111712),(823,6510313552),(827,1071984270166769830),(829,1031423831812808851),(830,2211045119104011747347490360803356),(845,1040457422299799716),(864,50581561843748),(867,544994385696464934),(869,794711),(870,68915449876277844597014553),(871,8449599696438547423365),(872,1008898681883779112),(876,1639370194458083372),(879,130307430383788),(883,1648378493358686257),(884,1648386740299874350),(891,77077839584549018143350918),(892,631419546256495266526410383522),(893,9408947486809692741782),(902,14831943740),(922,631423777755100336306609701014),(934,1013431426018992285),(942,7248535643),(943,1035941177416278159),(951,8523620443),(952,8523726907),(954,9408969982265559056532),(955,15905841244),(956,139654822838458),(957,4021845122763840700453),(958,981897982155915292),(963,1013428127954018461),(966,572024229798355023),(970,74357940935343789932167343),(978,1751936540138848260),(979,47834259308569),(980,1040457421158785193),(981,1787965337157812228),(982,9187541525778134745284),(983,1751958533056086060),(984,1823994134176776196),(985,1842008532686258180),(986,7748447747163028619411),(987,7248502869),(988,1013431426489106595),(989,491545),(990,8265100695865148883040),(991,3252501),(992,70125667467947571225632921),(993,3318037),(994,685850821877394178768682688578),(995,3318043),(997,3219749),(998,68009493705635181274251412),(1000,3350821),(1001,67076048461901),(1002,252559716987521837668862312452),(1003,14352044320389790793794),(1004,14499618272979467206722),(1005,1783483730447679532),(1006,1819512527466643500),(1007,1842030525603495980),(1010,9076811512393052971061),(1011,3350833),(1012,1368086),(1014,207993875794555023565875363844),(1015,7248240693),(1016,851279847053607069),(1018,9408947493957323702462),(1020,3252551),(1021,14647012043646870560774),(1022,14942245541958624911366),(1023,8449581680390569492628),(1024,14942340130748496445506),(1025,14610298737421724516418),(1026,1639370194458026028),(1027,1121517267924459668),(1028,247607957346947703477079523334),(1029,468430992672219143),(1031,1112492474403037348),(1032,1819512527668027438),(1033,3318097),(1035,468430992873758767),(1036,4503229787095005882048728666259588),(1037,80273342496875),(1038,3252585),(1039,756685010740740136),(1040,1026900988382969956),(1041,900800198816596040),(1043,954843394345042004),(1049,1143994578694602878),(1051,1652857348336697348),(1052,963850593599782998),(1054,1035908187637710950),(1055,684627416702812184),(1056,1008886589873487968),(1059,657604719426961424),(1062,7859141737249454194841),(1063,9187509997278986576008),(1068,8486529173794392449040),(1070,3355844655),(1071,1076477972109123735),(1075,9002857885867424587923),(1076,1121514519010779269),(1079,1144037465621381325),(1080,810728206269186100),(1091,486445941139210300),(1092,8117540287063797563573),(1095,9003087595839921340580),(1096,3837377668281373466660),(1103,9076843046387410395302),(1104,53332153114649),(1109,60480052568105),(1110,75264155684696749931561094),(1111,3837377668281373466665),(1112,468430992672694351),(1114,75318694191124),(1116,67076987953229),(1119,136349911810080),(1120,64383048409795003325096029),(1121,9150634525732254580777),(1123,75264635273027666491023556),(1124,6912925737),(1125,6778691661),(1127,6510051357),(1131,1040455222470844551),(1139,1013420430365892761),(1143,1026930674324283433),(1151,17614238560735380151424580822902341649),(1154,98967322140813),(1155,616561847453757594453954560153),(1157,8449581680390435315848),(1159,1031448024021803144),(1161,9076843046387612049615),(1163,1117012568181407864),(1165,1031448023216103557),(1166,92369446215720),(1167,53331481591825),(1168,8301994207652605010068),(1169,8449437547607555801236),(1171,1116972980930379896),(1173,69823878703367138647023751),(1180,1787976885251268612),(1188,55528894382125),(1195,69825297244231),(1201,32988905938981),(1206,8301940156211544694937),(1210,69824827506767),(1214,31435797966661147733557284),(1216,51682885672985),(1218,491549),(1219,31435871780660140451684425),(1220,382835107532316694),(1221,6936804533563372576901),(1222,1040478),(1223,51682885672982),(1224,59379802611780),(1225,8117526774614708363417),(1226,7969714099905477402633),(1227,1103494072113733764),(1228,53332152991769),(1229,46733271146521),(1230,9408812373322977894598),(1231,468430990793293846),(1232,463922444504735766),(1233,1040481),(1234,7564052382712138514580),(1235,47830903496724),(1236,66498963579883003948712076),(1237,1007638),(1238,8523595798),(1239,51682885394454),(1240,1826943),(1241,712757),(1242,1837528578062385196),(1243,9408839395470833500310),(1244,139654687866976),(1245,73751411787513494880026761),(1246,252566065287064973457032888324),(1247,6912647209),(1248,8523538517),(1249,73752444949314405024301189),(1250,7969952822025367494789),(1251,32988905840665),(1252,495453140528439366),(1253,977347095474798616),(1254,8117540287063797440665),(1255,13540387581146570522690),(1256,833250051756556328),(1257,977365238222061640),(1258,977365238222078024),(1259,6509895697),(1260,73753182891143743537709225),(1261,8523368657784919367830),(1262,8560329651540653170713),(1263,95668787273862),(1264,73752777004220180550230217),(1265,9371923354684687646792),(1266,67076719550524),(1267,8191327264457543041159),(1268,8449599694788474871961),(1269,9408852905719019782279),(1270,8486529217774857560160),(1271,689132662241525788),(1272,70126220762169645747806343),(1273,8117540287063462060180),(1274,3557064724),(1275,4706086069875033720009534223843460),(1276,6198795141428650868776),(1277,436889298781020182),(1278,262470492037476332793191841836),(1279,972895730300797055),(1280,9002970478057333629075),(1281,74357239914028594649227399),(1282,7933005284632488460420),(1283,75264192528645300509917319),(1284,604184865318429941228973097109),(1285,4026966036),(1286,7896039713597162946600),(1287,136903559987286),(1288,8560262140434176327816),(1289,977391630326628438),(1290,977365239832690760),(1291,434208),(1292,7969952819276588228755),(1293,74357239927539943622721671),(1294,47834460618772),(1295,51682885287958),(1296,68010047053911997807755400),(1297,46733808001044),(1298,29139474292761),(1299,981901280825409620),(1300,9187586561773535666329),(1301,9224371956933029240979),(1302,8523538457),(1303,136899399237656),(1304,534855084371945943980223701127),(1305,74357940935342691024781490),(1306,7969952819276588228756),(1307,616568497283720817802066059390),(1308,29),(1309,65289410570967669760229521),(1310,9002984003701568995476),(1311,8560262138234816569353),(1312,1067478469435760772),(1313,434214),(1314,10470227992),(1315,8523620444),(1316,8523579452),(1317,9408960992110882447510),(1318,65289410679057909577621637),(1319,67625804152854),(1320,8560320698775009566884),(1321,74357940935341590908985522),(1322,8560262140434176311432),(1323,8560262144832491298952),(1324,6510329948),(1325,274854729019115366590001463342),(1326,4949482416688577983912224267509798),(1327,794672),(1328,8523595827),(1329,8523595814),(1330,14966317094),(1331,7379454317793766481929),(1332,3154452512),(1333,8523620377),(1334,9002970490152766119957),(1335,4026966052),(1336,15905800284),(1337,1819512527466668073),(1338,554002134774620196),(1339,3837251556495415607321),(1340,454914145604223049),(1341,50583239688243),(1342,1148555905367113890),(1343,69823657410009289765077124),(1344,62871706505693199774892168),(1345,7859069664260307075112),(1346,74357719601440902301991080),(1347,81919790981188),(1348,454910297112125460),(1349,572010484829044761),(1350,70125741290952663082532997),(1351,436896997510029337),(1352,139652204601428),(1353,83015275585544),(1354,114905475416096),(1355,50583239442452),(1356,414377898519330836),(1357,262472305868950137102397882384),(1358,69825498677280),(1359,59379802226710),(1360,436871705521209361),(1361,1237030),(1362,74357940935341591244529842),(1363,50583239565337),(1364,4706091021030469692804887165108393),(1365,67076383940677),(1366,6641476438213530296372),(1367,9371594577066536345673),(1368,89618654216292),(1369,1026930671908069381),(1370,53332488560657),(1371,77078097897519442973646995),(1372,53332018634777),(1373,136901278285876),(1374,60480119693350),(1375,59379802611732),(1376,7248511027),(1377,995412629462950021),(1378,454914145604149268),(1379,4949472509843348838667799039115412),(1380,6174695484),(1381,50583239688252),(1382,6107603004),(1383,1564845),(1384,382843355278901268),(1385,9002839869819446468756),(1386,66497856775238581711151237),(1388,311321),(1389,436895898602676292),(1390,1368089),(1391,436900847075696665),(1392,3221463065),(1393,122602056810528),(1394,6510051353),(1395,12684369945),(1396,8523409190731657134287),(1397,9187586561773334503608),(1398,47833453740057),(1399,136900472979496),(1400,8560320698775009263749),(1401,47833453846550),(1402,71939646587759314225987749),(1403,328785314934104086),(1404,334876068736615116461166612390952561721492),(1405,2147688456),(1406,572010485164728400),(1407,1121514519011033236),(1408,14905446626107060461600),(1409,1368117),(1410,6174507059),(1411,50581561843732),(1412,8188108845),(1413,9371909852130196578344),(1414,1121498022511058996),(1415,62870046267194771252543621),(1416,9187586561773334364313),(1417,434212),(1418,7674606730971398152334),(1419,13355376725),(1420,262470492295739760873408970758),(1421,53332622934045),(1422,9187586561773334241433),(1423,9076811516241478590614),(1424,6510313559),(1425,1144031961552789589),(1426,7674552683927042113669),(1427,103915929829531),(1428,119687567234442968259133506),(1429,32988100558865),(1430,8523620437),(1431,67075913981981),(1432,53332488675353),(1433,1121523864994226360),(1434,13825794191),(1435,8560302678878136615108),(1436,9187586568370605596856),(1437,47834460299284),(1438,8264843959346146222100),(1439,8302003217603390636168),(1440,1121523316177813670),(1442,1040455223679312073),(1443,9076770979995400183955),(1444,3837377677628094578708),(1445,8523409190730717511876),(1446,314470321470415540720478142508),(1447,572014334193623081),(1448,8560302678878136598664),(1449,9187577554024458166456),(1450,7969822193993922060423),(1451,1148555359436914878),(1452,1040471),(1453,7969822190145161576581),(1454,9187586560124268249257),(1455,1121523316177961144),(1456,69824693108765),(1457,1035937873579024425),(1458,463918595878494230),(1459,9076843046387410083975),(1460,7969952822025031950489),(1461,1022420481855627428),(1462,1022418282630906004),(1463,8117553797861740028052),(1464,968391031027835033),(1465,127558852305022),(1466,8302021240249378193558),(1467,1040457422434017446),(1468,103915594285212),(1469,495453140528439343),(1470,9408852906269715611798),(1471,136354542370936),(1472,68010231787082155549687944),(1473,8301827554674377588872),(1474,544992186539229222),(1475,73752444949314404688797829),(1476,9076798001594171441302),(1477,7969930299079226892424),(1478,17046929534),(1479,73752444949314401467441285),(1480,1040494),(1481,126454307012669),(1482,2211030262614319319231187575676989),(1483,262474119257666047147497807878),(1484,125355601207437),(1485,712742),(1486,6510329885),(1487,8302007721203017785480),(1488,3557031965),(1489,17282012711237326575327518455906025508),(1490,8264848494286016135264),(1491,9371972920119111884869),(1492,9371972920119112179817),(1493,12080873533),(1494,7859263343234412232836),(1495,544758907138954726934582444164),(1496,8412616116501197168692),(1497,7896021699202881994838),(1498,1117007620042850320),(1499,434205),(1500,409625),(1501,7859159753297432559769),(1502,32039670540121858879045636),(1503,3726656680789190877209),(1504,436895895045480456),(1505,465521072037195040879723323460),(1506,382843355748802580),(1507,1787965337627713540),(1508,73751264213558706180432020),(1509,184665178854596613),(1510,8412688192242479177875),(1511,53332488708128),(1512,1144034165945630846),(1513,55617265968618710848053277),(1514,46731391868947),(1515,712723),(1516,204819),(1517,8781695141207319584934),(1518,53332421550148),(1519,1176501089039917271056484411686916),(1520,572010485097603104),(1521,77078171589914098054824056),(1522,679958),(1523,2147688468),(1524,382828510462550021),(1525,3837283095438514528281),(1526,108313439338637),(1527,47834460635158),(1528,468430992873930793),(1529,8523726945),(1530,9408911461862038323398),(1531,8302034753247350743200),(1532,73752592536779443454517405),(1533,9408812373322977894601),(1534,8117540287063797440645),(1535,62870636594536924620849285),(1536,1007654),(1537,6912622639),(1538,3726625152843020312601),(1539,9187577554024525013145),(1540,62871559003799854209179781),(1541,314468810017979606455774847022),(1542,65894316409826377138217092),(1543,22542136057863),(1544,76775201828339497806086180),(1545,262473817100029646078455365636),(1546,53332018855968),(1547,876604),(1548,876636),(1549,65894390187793823386845316),(1550,56628204453895),(1551,6577340475),(1552,6174507067),(1553,6174498845),(1554,3837314625581896466439),(1555,9408902454662783434928),(1556,69827176046639),(1557,463926291520200745),(1558,69825296998447),(1559,468429892288651341),(1560,7895895594564756512854),(1561,73752444949314404689027219),(1562,74960337607122626161082516),(1563,6174416941),(1564,17614238548355979832402798062946484240),(1565,8523227183),(1566,74962108719764472925126825),(1567,2576128491365168170659189658861612),(1568,8560329690577946796126),(1569,262470492148165809933201719312),(1570,8523395679932775022793),(1571,2109620688057955812204622354128902),(1572,9076798001594171465878),(1574,1040449725718405270),(1575,7859209291242790887558),(1576,207993875794555024665588318212),(1577,40134926139417),(1578,7895967656007152246870),(1579,4706091021332848757699276466045081),(1580,3288719382),(1581,6174761020),(1582,32946918275626545650696196),(1583,81915763957782),(1584,2150183034105595744848604203171884),(1585,57181383336013),(1586,753723),(1587,57181517258799),(1588,486445941273698372),(1589,1071983720276877513),(1590,17046528094),(1591,8523595835),(1592,1148544913740849353),(1593,884795),(1594,299612925378856203508879925255),(1595,9003002018100078477460),(1596,8560194582591139094664),(1598,468429891147505705),(1599,50583642480708),(1600,57181383041069),(1601,108312969494662),(1602,8117535783463566090397),(1603,32988368936977),(1604,3837377682025805750308),(1605,328785314934104084),(1606,483360),(1608,6509953049),(1609,3154378774),(1610,468396903785209861),(1611,8412530502473175212040),(1612,6641575533349660557364),(1613,15053034108739421585474),(1614,9408947490108965724358),(1615,532373460936253588940776022109),(1616,9150598491985956544632),(1617,17046642785),(1618,119687567288493310613225538),(1619,604182447060917304153515196564),(1620,5704917069),(1621,269902968788186869195566759980),(1622,33551602663459632861003820),(1623,75264118773201901591314632),(1624,17047683169),(1625,53332622876704),(1626,15302099044),(1627,3837377671030823256069),(1628,468430992873914404),(1629,56631627472937),(1630,1040453574143418569),(1631,454914145603756037),(1632,70126220906306276918108296),(1633,8523368657784785150088),(1634,1117012568382709880),(1635,69825498619936),(1636,604183655912936430039030988932),(1637,574473094970082794893888102536),(1638,140204444541154),(1639,8188166197),(1640,65289669010057028514799751),(1641,1108012515215138985),(1642,14647097636780345917465),(1643,1035937876733272169),(1644,544759511306622050728527675525),(1645,64382089111547529435299997),(1646,8188076061),(1647,1121518367436087446),(1648,468400752277233669),(1649,77078245480477032680317118),(1650,144297005485757287149308028575904713277448),(1651,9076798001593969074199),(1652,70126220933327874010955926),(1653,103910023536708),(1654,55617265968618711317913673),(1655,3355615251),(1656,8523620381),(1657,968391031363379333),(1658,8523395679932774948887),(1659,574473094970082794893887996036),(1661,8560262138234951311495),(1663,8560262142083443769477),(1664,6912548889),(1665,574473094970082798742581878982),(1666,26297235755737102625587204),(1667,999917878962077734),(1668,1148545463832068262),(1669,8523726942),(1670,66498484090639526938181777),(1671,9187519004480523280552),(1672,9187451443338951557268),(1673,1652879341253935148),(1674,15089670863666976956420),(1675,14966317178),(1676,3221594144),(1677,3837377677628094857224),(1678,8301994210404135673992),(1679,65288783476248604302254213),(1680,1144005023517909076),(1681,63778253305456582278062212),(1682,368672),(1683,9187586560124268388536),(1684,468430992873742368),(1685,4990042280206309504225034221305990),(1686,9076798003793396162695),(1687,75264118746180302954217619),(1688,14965989461),(1689,4949482416688578056022604863799428),(1690,30225949719762040749342724),(1692,7969822190145161560199),(1693,56628405936150),(1694,604183654732200676539210301572),(1697,41376947705097637403051866470678438036),(1698,9003056068993060610221),(1699,6198813158030546354216),(1700,60755385385630143480086664),(1701,6510272592),(1702,1099008066954502308),(1703,9076770979996407218326),(1704,1121527164602982497),(1705,9187519006129790722216),(1706,1121514519011074232),(1707,17614238560735380151456110419145769004),(1708,1121522215726686392),(1709,3837377684775725768740),(1710,8449622216635707965641),(1712,53332421566496),(1713,6174384160),(1714,52232909922324),(1715,53332018757692),(1716,968373436022988947),(1717,981897982155882520),(1718,9187577554024525136041),(1719,75566940623003906559590578),(1721,1237042),(1722,6510256195),(1723,1237045),(1724,9076798002144061571125),(1725,1040449724912705683),(1726,9003002018649834406021),(1727,9187469459386929922181),(1729,1148544912062988454),(1730,6308945942),(1731,73751743860435318383739014),(1732,53327991848980),(1733,124809201172684),(1734,9187518998432538239112),(1735,70126183868677649702387846),(1736,8560262141533687939208),(1738,8302025742199402438809),(1739,9408870925062982385760),(1740,8117540287063193264261),(1743,53332018872340),(1744,1108012517094449353),(1745,7563957791726800871560),(1746,8302034753247350694048),(1747,1548320),(1748,8523522077),(1749,9003002018649833898131),(1750,53332622835729),(1751,8449455562006065258644),(1752,8302025743298712903840),(1753,8781695141208057897161),(1754,335889),(1755,69825565704245),(1756,53332622778385),(1757,8302034750497363271830),(1758,8523579421),(1759,50581092057133),(1760,12685050031),(1761,4464440867097980248072),(1762,1013402835159752844),(1763,8523368657784919343254),(1764,6510329941),(1765,6510272597),(1767,1765472083670319150),(1768,8449581680390569533588),(1769,70126220946839223790018693),(1770,9187325324955051303060),(1771,70126220906306276448305288),(1773,434201),(1774,7859258841835083341957),(1775,8449622206189340754073),(1776,8301827550826086908040),(1777,9076770979996205965462),(1778,9187523500931043066009),(1779,1148544913942175945),(1781,29140413816857),(1783,9002984002601856114836),(1784,3557179428),(1786,139650057355351),(1787,1677901832),(1788,9076798002144061571207),(1790,1121518367436087431),(1791,5704687641),(1792,454914143926263849),(1793,50583374045252),(1794,328780366661992465),(1795,572013784035156009),(1796,8523620439),(1797,29140413816852),(1798,88517196365916),(1799,9002961468658854166676),(1800,1031442526463664276),(1801,4021858626415561875526),(1802,2150158273189152981948456065581074),(1803,604184865318429938479321612437),(1805,140203236565190),(1806,382843355748802585),(1807,53332153114644),(1808,14610298739071461736514),(1809,122606351818844),(1810,4026867729),(1811,55617266207344130883035289),(1812,8449599694789079015572),(1814,47834460635161),(1815,9408848375174713344096),(1816,617050326306177060),(1817,8523710524),(1818,8523364151435908554902),(1820,1035953269896061033),(1821,9150490359409638965264),(1822,74960817064825511073480744),(1823,55528894308372),(1824,2990417),(1826,794677),(1831,47830433693704),(1833,609138438975003871660595593416),(1834,8523368650087532626056),(1835,9371914347487110922366),(1836,9371972902526926135401),(1837,32947139744644019507281964),(1838,544758000333999643855835906182),(1839,1148538315932745878),(1840,5838782483),(1841,67075914219597),(1842,15717068780756244143063044),(1843,65289927187903518518485139),(1844,139652338819167),(1845,9372062948129248084000),(1846,139654620708961),(1847,53332622934033),(1848,1144031959606591520),(1849,85771571437601),(1850,981897982155816976),(1851,3209967671400791711748),(1852,26296571781038489540403204),(1853,9408852905719624155286),(1854,8188035117),(1855,65289853472986468395065491),(1856,999917878961578119),(1857,6107619353),(1858,8523726870),(1859,30830486416546749686530052),(1860,4464566973385440542788),(1862,13429680096205456506924),(1863,53332622811168),(1864,977398225181523992),(1865,1121515609998917656),(1866,5030572427419076916943468037718136),(1867,1144037465621504206),(1869,262463237744553761983627837444),(1870,140203236565158),(1871,17614096561584327188257083268694155310),(1873,178283314408939000453610389508),(1874,15944596504596),(1875,136905774579814),(1876,1008926177124515936),(1877,64381941429492603098791988),(1878,495453140527923222),(1879,6912647215),(1880,454892702778335252),(1881,8560118009301034123397),(1882,68009493773195772754575508),(1883,67103352950413652806238343),(1884,7449518127),(1886,1013398437112283152),(1887,8560329705974398263431),(1888,64987179116064012466552977),(1889,15717068780757343856017412),(1891,990909029500002437),(1892,5838880793),(1893,5838905369),(1894,9076870067985174806567),(1895,70126147164368727669645445),(1896,14647043593583743655945),(1897,9999654948),(1898,2150158272886700134584116373004294),(1899,9076870068535266394247),(1900,2251609940124703795096031819481134),(1901,611612505554079163135789801636),(1902,544992182982221832),(1904,9076901588234025877654),(1905,15089819494548301324294),(1906,38387896242231008918192172),(1908,6912548886),(1909,490925348289396781),(1910,1044962115666501657),(1911,13503588686185122873404),(1912,8523710556),(1914,74357719601440902302277839),(1915,40133852299281),(1916,136349643374625),(1917,136904633729126),(1918,1044961020785106964),(1919,434224),(1920,69825498636313),(1921,55617265968618711653457993),(1922,722988418740655753939327975428),(1923,4381493223491685054086858595696774),(1924,393241),(1926,32946955245681382145564691),(1927,1450037),(1928,1013431426018943123),(1929,483366),(1930,1466455),(1931,468429893160902701),(1932,247613398103503846055725809668),(1933,98964503199796),(1934,69827176030247),(1936,6509994009),(1937,14905203422929881440260),(1938,6107603012),(1939,55531444805705),(1940,262463237744567271133242507268),(1941,136347898544224),(1942,1013424827203485712),(1943,125907840344228),(1944,8523538511),(1946,609138438975003871652071751702),(1947,3136216737647807332357),(1948,1112516666678870180),(1949,55531847458869),(1950,126455716831366),(1951,262471398990104467996261335084),(1952,1677901844),(1953,1044936280432255139),(1954,127007486189734),(1955,9150490368207477612664),(1956,8560320698774204096645),(1958,8412526037911579992116),(1959,139644487000149),(1960,1076487319165960318),(1961,128108607766600),(1962,9039904516195933970589),(1963,1008892084880678937),(1965,3837251556495415623687),(1966,74959046177398833338679416),(1967,70125556787483129102409863),(1968,1144050652847726677),(1969,2150158272886847717547753259286534),(1970,85772108308513),(1971,8560226109437932765193),(1972,25388807397082652290990086),(1973,65287897906426778783719557),(1974,8486313007608073199637),(1975,1026930677478531177),(1976,9371981909726180876393),(1977,1450044),(1978,9371981942711529709673),(1979,8486529193585601749044),(1980,8486529178192438960152),(1981,1035953269560516713),(1982,1035937873579024485),(1983,1035953272043544681),(1984,67405252188283597323616392),(1985,8560329707623531487365),(1986,1819512526325678109),(1987,1026935627428962436),(1989,1031444175731146949),(1990,616567892562502540363203944596),(1991,40133852315665),(1992,75566055071188231870718099),(1993,51683154124822),(1994,1026887242675462247),(1996,9150485859658302169097),(1998,436878302859436054),(2000,454917443333464069),(2001,8560262141533687955592),(2002,463918595072925721),(2003,463918595274252313),(2004,6641530511650326749316),(2005,8486511133005321936967),(2006,65894242622850078675615876),(2007,6912925769),(2008,7858997604460735463448),(2009,67707889638215354966122592),(2010,5756068777312087449624),(2011,65289669010057028514816145),(2012,73752924596187168736092313),(2013,8449568167941815607444),(2015,55616491349509745386070151),(2016,2150187986168168849249794175631432),(2017,8449568166842304110745),(2019,69218862422772157221511304),(2020,9003056068993060839629),(2021,9371981927318366920809),(2022,8486403092796035375156),(2023,8486403077402872586264),(2024,69520614010084332227272737),(2025,68010268698602297355346065),(2026,40546159957511018193840255936633307289),(2027,8560262142083443753095),(2028,9371617095063800545304),(2029,64381978300462753186365464),(2031,3837251568588701106181),(2032,40878466961410820707698436323297886343),(2034,25388475337674377253666820),(2035,1008927826794610843),(2036,77078097811945002739769542),(2037,1031442525657587809),(2038,1548395),(2040,77076990962261284754079877),(2041,1103503968993730758),(2042,55528894382121),(2043,136900472733736),(2045,4990042282019735149658621567631559),(2046,40878264097695863098152565067800059912),(2048,9076811512392852299977),(2049,3984965150914137202761),(2050,557138912068617926376649146470),(2051,71939609662750368669941926),(2052,9076820523440800456902),(2053,8302016732800855998516),(2054,9408852905719624179910),(2055,67103352950434543460040838),(2056,83573018345605),(2057,17593863946245),(2058,1783483732729380896),(2059,1121527164602982598),(2060,140203236565127),(2062,4949474987839121394242693149343949),(2063,70126147105802138955186309),(2064,123314344747336098625716290),(2065,262471096758649569834780794900),(2066,2150158271677774314972788484874287),(2067,3911007005393234894870),(2068,999917878962077875),(2069,609133602681357510002217107588),(2070,8302025743848535490687),(2073,1548385),(2074,75264635322576059558822052),(2075,71939646583255715068379308),(2077,9408843898519966613556),(2078,6778429481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x712128c74b1865 0x4fc452828983e6 0x88476989031fb2 0x1d2c19b42b1929a) (w 0xac428f85230b36 0x253408484f70442 0x1c6c78b90268563 0x25fc5dc814f0f76)) (q (w 0x154c44282011252 0x25c4158854d12ce 0xadc06981090496 0x942069c94d02da) (w 0xe041eb410989f6 0x88c07f810f0497 0xc641a889f514de 0x884494897f1206))) (q (q (w 0x114207fc8eb02ae 0x1ba2087c41b011a 0x3ab462c8077106e 0x100c730827d04fe) (w 0x1de0ab8fa504b6 0x2d2a087c4e5021d 0x218c55089670ac2 0x43e20d86a1021e)) (q (w 0x14bc29884a1172d 0x1c6436a857f02ca 0x18ec31f86690e36 0x8841e285cb07ba) (w 0x59635086530852 0x37441e2863b12e1 0x88e27487190a46 0x25c2128c6cb12b5)))) (q (q (q (w 0x25e45a583e302ca 0x884494897f00ee 0xfdc2b0827102ae 0x15841118531184a) (w 0x55c07d8d2112ce 0x9c407f874b0442 0x3d044a680d312b6 0x1de069895b02ae)) (q (w 0x280471483790e19 0x1b4c41984fb025a 0x91c1f181b1021e 0x55c03b8f711cb2) (w 0x1d2c3ac817306c6 0x34c4ad827101fe 0x326a03bc94d02da 0xc7c3c287830fbe))) (q (q (w 0xa2c1a789ab07f2 0xbec1d483011b0a 0x1a4c0418a7702fa 0x24a44bf8077127a) (w 0x256c0ab816d0442 0x1dfc3dd407781a6 0x1c4c11f8c1081ff 0x88453787831206)) (q (w 0x25c40e68638821f 0x43c1c48903047e 0x3fe475822101fe 0x15c21787ed1c9d) (w 0x55c1458bd706a6 0x1c6c1a7410f879e 0x43a0b2c9710c76 0x26ac3c2410f871e))))) (q (q (q (q (w 0x8fc4b88165021e 0x55c11089290652 0x256c03b88eb01fe 0x8fc49e8ba901a6) (w 0x8840b68b131206 0x324a07fc07711d6 0x16d44fe810f83d2 0x1d7423f838d071e)) (q (w 0x25fc56087830c7a 0x240c11f89711252 0x1dc47582211626 0x128418f871b0e2e) (w 0x55c4d7871d0a62 0x2a520b2c0d312b6 0x34744b38c3d03d2 0x4fc4dd8345051e))) (q (q (w 0xde43bf838f114a 0x1eec36989030e96 0x1c7429883f702ca 0x1d647ba8ec9062e) (w 0x2c4c481823f02ae 0x5b4069895b129a 0x3fc03b88eb0442 0x34c764895a82cb)) (q (w 0xfdc35d8b36839b 0x1c7431d8531078a 0x259c2b081cd0e36 0x25c407f81651a42) (w 0x23ac5898903047e 0x2534110815700ee 0x184203bc0d312b6 0x127426340ff9cd2)))) (q (q (q (w 0x187a0b2c6130c1a 0x24441941cd8ac2 0xa3e1698bec8447 0x2ebc2908747049d) (w 0x16fc73889668563 0x369c0e742b78b36 0x81409982b7057b 0x219c0de80f8856f)) (q (w 0xb4e192818f0312 0xb4c15885bf0f45 0xadc5cc89050e8e 0x284044883309f6) (w 0xe4099875911a2 0x24f40dd8222856f 0xc1c14186931cb2 0xb32111c06d11d6))) (q (q (w 0x131407f42d39cfe 0x20cc169856512ce 0x29c148808f127a 0xe415b88630446) (w 0x25b416640ff8442 0xb3215bc6cb12ce 0x1594103819b06aa 0x39a46dc42cd8266)) (q (w 0xadc49e82cd12ce 0x221407f895b0442 0x5b44a680d300ee 0x259a15bc1c5114a) (w 0xd540cd85650d96 0x814166cb131206 0x256c11082b710c6 0x71445280ff0266)))))) (q (q (q (q (q (w 0x5b40698077110a 0x190c17942b7929a 0x73c12d8b9912f2 0x2e6c034872f0e72) (w 0xd7c5d789cd0676 0x16fc0cd81930a3e 0x23ac09988d10aca 0xcde128896685a7)) (q (w 0x23fa19cc95b05a6 0x3a3c2d0838d0b3e 0x38946468b211a96 0x8144b38e6910c6) (w 0x256c494897f040e 0xb445b7839a879f 0x7240e789a906da 0x1140098b210b36))) (q (q (w 0x16fc30e403d807a 0xce401e89670aca 0x3fc15b88eb079e 0x1d640e288a50266) (w 0x34c4ad8077110a 0x259a01ec16d129a 0xade2b280ff83de 0x16fc07f43398c3a)) (q (w 0xb4c07f43398672 0x256c19c81dd0eb2 0x1204242803281ff 0x1f0c40087b1023e) (w 0x29cc3b58c250932 0x1e243c28ac917a2 0x170c2dd8c650d82 0x1dc494897f0b36)))) (q (q (q (w 0x256c14183a9035a 0xf4110894d01a6 0xcc15b82b08067 0x20cc34980df09f6) (w 0x218c0518089127a 0xce407f806d0446 0x221411088d10266 0x5b44a680d300ee)) (q (w 0x2292019c8eb007a 0xf401980ff83c2 0x77411082cc8067 0x73a07fc0ff0266) (w 0x218a08fc1c9164e 0xcc07f80a103d6 0x34c4ad894d007a 0xf6a019c077110a))) (q (q (w 0x17bc05e403d88f2 0x1d04313903480ef 0x3fe2af8a2881a7 0x2e1a0b6c4171695) (w 0x16ec29041c987ca 0xac609989208447 0x14820e6c5bf0399 0xade3a584fb025a)) (q (w 0x189c7538a37202d 0x148401d8bac859b 0x16fc1588d390336 0x29cc1d742d3840e) (w 0x1e021cdc8010673 0x200c793876b0aee 0x20b42d484c1097a 0x80466a85a90c26))))) (q (q (q (q (w 0x16a46548612879f 0xfc60b3854687b7 0x100e231846d0b91 0x2062217c5d70c19) (w 0x104400b44858b9a 0x12241c145159836 0x148228cc5890952 0x140c2cd85af13de)) (q (w 0x3de1f480f68a5f 0xe0a2bbc5b70705 0x3362268c4dd09a2 0x64a26ec4670b82) (w 0xbd406145b5825e 0x5a40b3887085eb 0xbcc03488708b97 0x2c32034c73909f6))) (q (q (w 0x104c7d1463d8b76 0x3324290863d0706 0x2c440c380691bde 0x1d0c2b58c070e9e) (w 0x374442f46698d3e 0x1a64313806905e6 0x23dc2e586691aa2 0x15ac603874f0f42)) (q (w 0x2ad442540698e86 0x19a625884a7161e 0x240c35fc5cd1359 0x19a40b8899d0a82) (w 0xfc1f2838311e2 0x34446f7859b0c7a 0x5143d088f71afe 0x15ac03480110026)))) (q (q (q (w 0x1d3c58881850e86 0x3b1c24484568c7b 0x12bc1c1842307d6 0x13dc27c82f30306) (w 0x2c440c3863d0e72 0x301c3a787a111ee 0x1a400887430ad6 0x20c5e040698d3e)) (q (w 0xbce5ac88f48307 0x50a31ec55f180d 0x133c80546698022 0x1d760ef8afa8e1b) (w 0x234a3f6c1d51319 0x8846ad482d9a02 0x217e18f83d6906f 0x1de20f1c1e31119))) (q (q (w 0xdce1b9873f0b2e 0xe0a2cbc32701f1 0x2ba40b68b4507ba 0x27842bb477989ee) (w 0x3ddc3a380b70356 0x15de2a684f70ef2 0x1de63a3901d0705 0x16dc03b80eb0a41)) (q (w 0x3afc7c188710ef2 0x189c574874711a6 0x3f345d886930eae 0x13dc2a6857711e2) (w 0x164439f45778cfe 0x3be07580ef0a8a 0x162c1c580f50e7d 0x13dc07785210a46))))))) (q (q (q (q (q (q (w 0x3d631387570e8e 0x6c21c5c7571225 0x16467c5858b8db6 0x21c407a838b0706) (w 0x189c4698ebf1f06 0x22a44788fcd0d26 0x113239fc7470cfe 0x146665e84170a32)) (q (w 0x7e405b859b0c25 0x212c1c185bb111a 0x6ac25d84e509ae 0x7fc0bf41f9816e) (w 0x1b4052886d1096 0x3ec0fc84571f86 0x1a2446983e31c22 0xf8c05b851911f6))) (q (q (w 0x5f20fcc67f0e7e 0x294436884b03fe 0x514661806d014e 0x172a28cc4f713b6) (w 0x36b4425473f9d8e 0x173428c84bb09ca 0x2ec47bb8f4d197a 0x2bec43641f983f2)) (q (w 0x10dc30845198aa6 0x7e42a788f10a32 0x154c43685df03d2 0x2adc37c443783f2) (w 0x146421b89028a33 0x3afc7c18871072a 0x1d5c313874711a6 0x23c47e68bb10d26)))) (q (q (q (w 0x13dc45481f90a9e 0x15dc47b41f98cfe 0x4c07a41f983f2 0xe5681d89b681eb) (w 0x10de3318d2d0849 0x150217ac4b705e9 0x21b225bc4f70aa6 0x154761451983d2)) (q (w 0x15de296898f005e 0x23da37cc9a311ed 0x186c25d859b0cde 0x22065d589848ef3) (w 0x1502307c5df0c1d 0x23fe3a8855109ee 0xd3c5a6871d1cc5 0x2aea489c7690f1e))) (q (q (w 0x96c53149218c1e 0x26a64c6890292db 0x150c2a385cd0eaa 0x13dc3bc873f135f) (w 0x276e0538b8b0a9e 0x30723e0c6bb0f81 0x172c71a480b9016 0x298e1008a9c946f)) (q (w 0x142c1dac02f0769 0x14542a14a778a12 0x2a866418452953b 0x183255bc09d1a45) (w 0x118c43741e383c6 0x25b44ed88d290df 0xf34016850c93b7 0xf1c56d4237846e))))) (q (q (q (q (w 0xe2e34b838a9577 0x10e42208051081d 0x182625e860895af 0x25c5ff4adb8bb6) (w 0x2d616b80b495f7 0xb5e0888bbd0a11 0x16162c280e51c29 0x3f1a586c4211b8d)) (q (w 0x29da593c093082a 0x145253bc4eb0b9e 0xfc462480f90b26 0x147c1ee88a90e7e) (w 0x153c29087290e42 0x29ac436472989ee 0x10642a185cb0e7f 0x10644d74b438a9e))) (q (q (w 0x20b24d7c4f70a9e 0x23ec5a188f71a3a 0x1d543ab853f1206 0x16c43684190022) (w 0x26c46fc482d935e 0x13dc478854f105a 0x1de462f851e9687 0xf7447b844f03d2)) (q (w 0x2d0c481903b1fd2 0x51402d882d1bf2 0x153c20c886d135e 0x240a416c4f711e2) (w 0x150c3aa85cd13b6 0x28dc0b488fb0a8e 0x13dc0088419105a 0x2232416c8f10a9e)))) (q (q (q (w 0x14842df89af9102 0x2e3a4edc871024e 0x1c844ed8a37826e 0x276e2a984f70a8a) (w 0x172c01d82b1135d 0x15c24edc9db1687 0x15c62a985cb0302 0x23ea4edc9b113b5)) (q (w 0x23c58688d30b06 0x154c27b89db02d2 0x240c5a18b7c8b07 0x160e2a984f70b06) (w 0x166c4258ab511e1 0x172c2b88095013a 0x17342e181e28ae3 0x268c48189b7072a))) (q (q (w 0x15c42a9859b09ee 0x21c4093872903c7 0x1ca6478882d013a 0xf142a383f70879) (w 0x78c290851f0e42 0x154c27b8871024e 0x78e39481f900da 0x3a0442585cd1b71)) (q (w 0x276e39485530112 0x7b42a285cd0c21 0x28dc4258721098a 0x1ca44ed81e3012a) (w 0x23da0f1c55309ee 0x30320f1c1e30b06 0x2bfc6f78589088e 0x17c4388127100e)))))) (q (q (q (q (q (w 0x337c51b85471bc6 0x78c48087430ea2 0x24020f1c55309ee 0xec47b8aff0b06) (w 0x78c2e581810ae2 0x212c262892083c7 0x109420184b1164a 0x1de42cd806902d2)) (q (w 0x7bc2a984f71afe 0xf9447887a111ee 0x172c09b890115fe 0x183c5928aac80d3) (w 0x17f42e48903096a 0x1a42a085892076 0x166c3bc81ef11e2 0x35fc6f788f707ca))) (q (q (w 0x1d0c3a887a115fe 0x4dc2a984f71202 0x1de40e740698b96 0xbe4055820501ba) (w 0x2c1d783791756 0x2ac6e241ed83de 0x23dc105819b06be 0x26bc3ac813703da)) (q (w 0x75c2c3819e83db 0x1f1c3d880b903b6 0x16841d6838d0fba 0x6b40f6884b03d6) (w 0xd3c18f8321135e 0x2e601288fd11da 0x1a20ebc5d313f9 0x78c0a285cb0172)))) (q (q (q (w 0x319415540698aa6 0x167c3c287810596 0x1ba441a87d90ed6 0x77410b88fd11da) (w 0x27ba05cc4770326 0x2e1417380b9173a 0x7e40f186231392 0x23dc281878b072a)) (q (w 0xfdc4db85cd16fa 0x1a42a987550a8e 0x2e7444640b989ee 0x23c46dc884b1e0e) (w 0x2e447d84170842 0x1d542a381e31152 0x26dc2e68b7d11ee 0x2e603484f70aa6))) (q (q (w 0x14744f7859b1635 0x23e43a38f8b0a46 0x1d546f185030172 0x17e42e68b7d11ee) (w 0x1a427b8553136e 0x28820f6c9a90173 0x177c47b89af0266 0x1a40f1855303da)) (q (w 0x3c6c05cc0b91206 0x240466f85cd131a 0x3aaa034c0690172 0x3ac1df40b9827a) (w 0x78e47f8dfd19be 0x26c466f814502f1 0x1e8447b820101f6 0x21b20f6c06910da))))) (q (q (q (q (w 0x14842cd806914c6 0x1d0c3d088f703da 0x2b7c44641ed89ee 0x18fa1cac59b0b86) (w 0x1a439f42c7858e 0x29222c1c8f70ae3 0x160c2cd85bf1756 0x166407984708b0f)) (q (w 0x18fe27b851507ca 0x774394cbab0759 0x12ec425861f0412 0x23c421e843900fe) (w 0x15146fc83f70c7e 0x1c843918ff3078a 0x160c2c385210a3e 0x1a443684f71152))) (q (q (w 0x26c40f6890103f2 0x404c32087b28b0f 0x17b42f281dd08c2 0x15c447b898d0c3e) (w 0xf7481588f101be 0x23b428f848707d6 0x1a443688a911fa 0x15140a28df908ee)) (q (w 0x161c6f789b10e42 0x177c1ca448789ee 0x121c1cac5bd11ee 0x121e034886d0b0e) (w 0xe56034839510d9 0x50c00c89b11031 0x6b423188a90086 0x26c42a240438852)))) (q (q (q (w 0x147431fc7210b0f 0xe5424380690086 0x18fc4f0404389ee 0x23c231fc4f70b06) (w 0x40b2021c63f0086 0x3bdc42584d10412 0x119c2c1839501f6 0x10c44680b9105a)) (q (w 0x10e034886d090e 0x79442584d11501 0x16c030817903ba 0x3ec034886d0172) (w 0x21b21cac14508ce 0x1a41ca888d0512 0x14621cac4870086 0xe5447b817900d2))) (q (q (w 0x1a44368043028a 0x19a2021c48701f6 0x3b42cc43958032 0x17cc1c140ed8a3a) (w 0x53c43644d18bde 0x77c28cc17900d2 0x121c03480fb10da 0x187c0ee851883bf)) (q (w 0x14662df806910da 0x12ec220807f1e59 0x1c8428e83c50a32 0x16fc05c882d1bf2) (w 0x23dc26881df111a 0x121c07d80430ae2 0x13dc0f6890103f2 0x3812021c06910da)))))))) (q (q (q (q (q (q (q (w 0x15342c1407f83fe 0x3ec0bf40438086 0x77e16190268173 0x23f44768ae51922) (w 0x7b6034886d0402 0x201a0fcc743118d 0x13dc2a88d7f03c6 0x14663cf8902890f)) (q (w 0x82430f45718086 0x23dc0a781ec8b07 0x7b62b8806910da 0x81c009812f09b9) (w 0xfc24883ee8ae3 0x105c3548cf68c7f 0x111c0694669814e 0x1ac414682910cf2))) (q (q (w 0x2a82148c74f0c4e 0x1cfe2ae8d7b082e 0x5ea40cc4ff02d5 0x42c44b482d94ce) (w 0x129c81b483590ee 0xc2c6698aa908c6 0x108c2568ce2918f 0x12b62808a328847)) (q (w 0x2252490c50114a5 0x80465949a9871e 0x276e3a48d449393 0x11a510c0831b85) (w 0x7ac42b40478276 0x294e41888049467 0x23cc480808511e9 0x125e482849694c7)))) (q (q (q (w 0x148c28e85bb0729 0x160452d490589f2 0x1e443c782e3094a 0x333c2418c170756) (w 0x299e1c48a490ed2 0x2a062db85bd07a1 0x3952550c12d1fb5 0x7c2554c3bf077a)) (q (w 0x99c3f8410b8216 0x3b6c6d789230cea 0x189c3a4823f1c2e 0x273a0f8c6a306aa) (w 0x29243c18eef0906 0x1da43c285810ed2 0x248e5c8898d094a 0x2dca166c6990599))) (q (q (w 0x1d2c45449cf8d42 0x2b947908219155b 0x8641c48aac9637 0x1a343438ab08433) (w 0x404c02b8d04955b 0x55c14589a706a6 0xa2c32b835280af 0x1d1c6b749a782ae)) (q (w 0x1bee3aa86fa9687 0x1834308859f1aad 0x13bc5444b4b9d1e 0x1f243e787a50ffa) (w 0x14425b7c07300f2 0x13fc43842d785ae 0x1b9c61d8d12970f 0xeac16287828dcf))))) (q (q (q (q (w 0x11f47094b8b871a 0xeaa5c7c47b1de2 0xbc44ef4b97871e 0x18e33b84b900c6) (w 0xb3207fc75101fd 0x1d2c50042cd8ca6 0x2a8609c8aa09403 0x3ee256ac20515a9)) (q (w 0x50480f4b998e8e 0x27862b089e09757 0xfc250dc4fd1435 0x15540b643f189fe) (w 0x2eb63a18f8c82db 0x13725d7c68d1a35 0x1b1465644dd8026 0x2ee623a90049763))) (q (q (w 0x89210dc21b18ad 0x1a2c1be42258d0a 0x25f61e5897c86fb 0x40925dec7471fa9) (w 0x5cc4164bc1854e 0x2be66f18af8905b 0x2cea176c21d05d9 0x15740624bed821a)) (q (w 0x2f065e08e9e818b 0x31d25ffcc192029 0xbac0614c078d02 0x1652175c0dd01aa) (w 0x141c31886c10da6 0xd222cac389078a 0x303650e80fb1fda 0x13ac5f784051651)))) (q (q (q (w 0x444771814b000a 0x9c434a881d1052 0x1432984290c56 0x3d244ed82ed181a) (w 0xf14042867f0c4e 0x28743a4823f0f52 0x196a0a5c7a9078a 0x18641a3440586aa)) (q (w 0xde47194619878a 0x101450e80fb0692 0xbb4369814b0c32 0x276c7a48d4d078a) (w 0x19fc3a4823f0f52 0x28720a5c627010a 0x2c5c47342138426 0xbb46db886c85db))) (q (q (w 0x179c3ec440589d6 0x20941dd84048c33 0x194c31582710d2a 0xeee04284290296) (w 0xf143cf82131205 0x20a41dd865b04ea 0x194c31582710d2a 0x21421480050296)) (q (w 0xeee76589028427 0x26043e985e10c31 0x101600288fd0ed2 0x84c0a5879f0775) (w 0x17860ab8f348777 0x52c1dd8ecb0809 0x18ac1388695104a 0x84c3298429010a)))))) (q (q (q (q (q (w 0x1b6c24b8f2e8297 0x142c60c83b48427 0x17ac7e043b58a12 0x101636981b08777) (w 0x3f0224bc3df0b15 0x1a562f5861998da 0x2b343db8b9518fd 0x116e275845b0b46)) (q (w 0x7400b83bf1c35 0x18a40ecbd10042 0x3d4440e84131a62 0x52c27080850cfe) (w 0x2a12031c9c1139e 0x2076388867505d2 0x1bac481816f1149 0x1d2410985c1103a))) (q (q (w 0xf7c36d84970e42 0x21433f84eb00c6 0x27040a5862709c2 0x27043cf8b8c80c7) (w 0x81c698861e8297 0x5be2dc84e10ada 0x84e0f3838d204d 0x55c4bf89290f76)) (q (w 0x5bc414c885104b 0x2704031879f0296 0x52e4d3808480c7 0x52c442816f1719) (w 0x1e7c0318b5912f2 0x5be3d58b288297 0x26061038b591109 0x1f5c5a68c0b07a5)))) (q (q (q (w 0xf4e5c886e50d8a 0x20a232ac6551a15 0xe3464348298f3e 0x26345c583d2934f) (w 0x1f4c4ba8a2d10fa 0x13ac414876908b6 0x14031862b0852 0x239c3cf8f7087a7)) (q (w 0x13ac296865507ee 0x195604283d300c6 0x1e7c4c085eb1149 0x13842cd85b30c3e) (w 0x17341e9856d02e6 0x1e241c78e769053 0x109c24c83b50902 0xfdc048859517de))) (q (q (w 0xf140178ddf16a2 0x1954414850b0a12 0x19fc275852908b6 0x15b4031862b0852) (w 0x3db232ac08507a6 0x3ec3e68eb506aa 0xf145f78a1d028a 0x18c473827507ee)) (q (w 0xed213ac65507a6 0x3dc43b489750fa6 0x13ac04288290f3e 0x18ac22d806304ea) (w 0x12647e042758852 0xf7c28482590b62 0x14b41fb8ddf078a 0x10a4275845b04ea))))) (q (q (q (q (w 0x25cc1e9814b0c56 0x3d9a031c0630caa 0x19fc50e817b078a 0x52e5f783f7010a) (w 0x11440fe80a510b1 0xfdc71c867f0a56 0x3a1c7ca846084eb 0x79c0be80511dc6)) (q (w 0xf1428485a30b62 0x52c088810104ea 0x2fbc4c783b70942 0x18c270842909d6) (w 0x18cc63f414b810a 0x2142d187b708b6 0x52e0a8814a84eb 0x38e40a582ed1ef1))) (q (q (w 0xeea0a5c08500c6 0x232c13a887f0ca6 0x22144ba806310f6 0xbb4275814b0f3e) (w 0x1f4c34a42ed8852 0x9d41dbc76912ea 0x52c329842909d6 0x1e7c72c414b8f16)) (q (w 0x18c04282ed0296 0x29f4174867480c7 0x18a176c7530e66 0x52e3cf814b104a) (w 0x12e21ddcaad1165 0x8fc69943d3899e 0x14ae31387490f52 0x52c3cf8b591751)))) (q (q (q (w 0x13ac0b0452d810a 0x24f422d83b682c3 0x1e7c2758161076f 0x14b431586530296) (w 0x1e7c27583b682c3 0x52c296862b0ca6 0x21433f8eec88b7 0x444080816e8cab)) (q (w 0x1e9c04383f9085a 0x1a4c32a897f1252 0x1e7c04284eb08b6 0x1bf414e416182c2) (w 0x14ac0f886490076 0x189c3a487a9047e 0x19fc2818df502df 0x21434988eb0776))) (q (q (w 0x7c41aa8df483e3 0x14b40b0888511d6 0x214349814b0f3e 0x1e7c27583b716b2) (w 0x14b431586530296 0x5be1aa816e82c3 0x2140b08b591f95 0x29ba0a5c14b0f3e)) (q (w 0x5861c88e330592 0xe2c5a283df1771 0x2de20f8c65302da 0x16043c243b7855a) (w 0x54c77143bb8ed6 0x169a1fcc17f02fa 0x3b8c0a3445b8982 0xfe403c80730f66))))))) (q (q (q (q (q (q (w 0x59c0b48840828f 0x1d542fa8df887f3 0x169e0958daa8a5b 0x8fc221c4431039) (w 0x189c3ab8673048e 0x1d2434b81b11a9a 0x195e32b89bc8cab 0x24ea34ac3571ad9)) (q (w 0x2e2c1eb46fd8f42 0x1cce190831f0e2e 0xd4a250c4a112ad 0x1cce002834f0e66) (w 0x127e24f849d1a15 0xe243d3c1eb0759 0x20967fd8ff28f9b 0x340a2dac09d0b69))) (q (q (w 0x3662414c44d091a 0x96c4cf48598b7e 0x31c28a48b38d12 0x13e42db8d5c818f) (w 0x2606383844c92af 0x36524dec4170665 0x341a4e0c4f90b6e 0x383a4e7c2b307ee)) (q (w 0x1d2c09c8a370072 0x1c163828db2943b 0x1aec6c78cff053a 0x2ab420b8d8e955b) (w 0x1c9c7074aad8d76 0x13b42778b18962f 0x852594c5110a16 0x2df210ac1690aba)))) (q (q (q (w 0x2de62ac816709fe 0x2a6a5bec68118d1 0x3b8a5cac5a30b62 0x7f41b7817d00aa) (w 0x301424d84611536 0x1a445108c631e4e 0x29e21b7c0830796 0x2a6e1e485b10e32)) (q (w 0x29da5d4c1ed11e5 0x1a3c30685d507b6 0x23cc47e890114c6 0xc0468c4a7791ea) (w 0xb6c24a86de980b 0x1b5c78b8e3285b7 0x302e1008c14892b 0x9fa606c1e519a9))) (q (q (w 0x3e8411586211d9a 0x2d644814c118d22 0x2bcc1a74c178f36 0x306e1f5851e95e7) (w 0x2092186c3110619 0x1ff43ee43118e4e 0x10c66388f2904b 0x23dc0f7879b1206)) (q (w 0x78c6644c1d8f42 0x28c78341e389ee 0x21c2619c5430832 0x2adc20c851507c2) (w 0x15142a180bd09fe 0x11b42e243e19152 0xe452848a988c6 0x23d2528c739036e))))) (q (q (q (q (w 0x184a60bcc1d182e 0x380a60ec1fb0b5e 0x1f7c5294c3b8b52 0x51e0a3846094a7) (w 0x20c423086d90f6d 0x312e3a38d4c987b 0x21c262bc4e70c3d 0x1bc3d548718246)) (q (w 0x31b603d8cb698bf 0x31b403d83f71821 0x31b66e488f69823 0x212a63ac5cd0bea) (w 0x26c44814c7b9b6a 0x5543c04c7f8bea 0xebc36c82df05c6 0x32346b189fd1a52))) (q (q (w 0x30ca0aac801105e 0xb940a3482f8aba 0x3daa0a3c59d08b6 0x10c1794c33825e) (w 0x32462cd8a46991f 0xebc16f82e30ccd 0x13cc80984088ccf 0x17640f4899902a2)) (q (w 0x51e0f481468813 0x39e24b6c5df12d9 0x29dc64dcbef03f6 0x240c0178e1b07ee) (w 0x3824285850911f6 0x1a243498f4d0b52 0x23b447a8a6309d6 0x305c469890111e6)))) (q (q (q (w 0x23ec6f388f094c7 0x240434486931e9a 0x21b253bc8d3182e 0x305c0ee8201018a) (w 0x1fac33387ae995b 0x358c69a83d900aa 0x5140708cad07b6 0x23cc2d48c6511fa)) (q (w 0x32541a980fb11e2 0x23cc2d4850b0a12 0x339c33247eb84b6 0x1c74274871906a2) (w 0x188c11280e8995b 0x32544558cbb170a 0x96c656850b0fd6 0x23f4478826b11f6))) (q (q (w 0x1d542d4852911da 0x240447988d318ea 0x298c4818a77182e 0x7ec7618ee881d3) (w 0x10042158c0b0c26 0x39f4529442b8b52 0x1c6c3898c030f02 0x142464a842b0cca)) (q (w 0x96c656850b14f2 0x23cc2d48c6511fa 0x1d9c53881b08857 0x2a1417787990e46) (w 0x32641e286970c4e 0x23cc53c850911f2 0x199648188fb0dd6 0xf343b3c3d70699)))))) (q (q (q (q (q (w 0x386c21a881c8f33 0x10d637586970c4e 0x10d447c8c110ecd 0x1e0473e86d30f32) (w 0x199438e871509de 0x3a421588fb0dd6 0x240c3aa8c7514ee 0x319453188ed11fa)) (q (w 0x268c46988f30b52 0xc414140e991ee 0x1c541da402b8056 0x1b2c47a442b8f02) (w 0x3a647b80e903da 0x7120f6c6cb11ed 0x31b4479443583f6 0x19960f688f500d2))) (q (q (w 0x199443689c91751 0x19960f688f511ee 0x43e4fe814f021d 0x1d9e0f68ba911e9) (w 0x302c24e859d021d 0x16a463283db1ac6 0x80433288ed11fa 0x43e47b876710da)) (q (w 0x5145ee8c930509 0x1aec3e083e1078a 0x3a447688fd0aba 0x173437c89030eaa) (w 0x184c24e84bb07b6 0x43c03488f30b52 0x199447b81ed11ea 0x2fc5c3854a87c3)))) (q (q (q (w 0x1be448187550962 0x23d42e586650b9a 0x30a05fc10f03da 0x397c4fe806505ba) (w 0x2bc05f83830afe 0x2c5457d80dd0b96 0x212c05082050626 0x12741f088f1098a)) (q (w 0x358c1ed86130976 0x23f444685a918ca 0x240c07488f711da 0x1a447986650df2) (w 0x28e40f688f5021e 0x1e7c034c8f703de 0x7741038728817f 0x17940aa40e980d2))) (q (q (w 0x212c4c68b8f03d6 0x23c458a88fb1f9a 0x15241fb84b1083a 0x240447688fd0a86) (w 0x166c05f8903182e 0xe0c24c84d10ef2 0x26bc03485c10b72 0x26b42f28912821f)) (q (w 0x32345c88c931762 0xb9c4898bb083db 0xe344d683530bca 0x5145c8878506fe) (w 0x16e41c18499021e 0x1a4476859b0b82 0x10c47989af0ed2 0x2dd2087c0bf1206))))) (q (q (q (q (w 0x5143438b8f07ee 0x7b46468bb113fa 0x1da45c581eb0b42 0x15fc5c8898d094a) (w 0x187c273870d1096 0x1a447688fd1362 0x10c4798c171202 0x21c20f6c0bf1206)) (q (w 0x14f420c81930b6a 0x138447380a70c3e 0x1a408781ed11e2 0x2fc48182f3135e) (w 0x52c47a40e981d2 0x24042b2855911e6 0x31ea087c069182e 0x23ea0f6c06909ce))) (q (q (w 0xbce1fb841d0566 0x5142e580250e65 0xe0c179854307c3 0x187c4d785c10b72) (w 0x36d463f884b0416 0x43c47e869303da 0x2404479814b11ea 0xf820f6c069182e)) (q (w 0xfec47d42f391fa 0xbcc2a183f7082e 0x43c60b89011362 0x52c47a81ed11e2) (w 0x2fc481806911e6 0x323c4698c171202 0x2fc481810f01d2 0x2ec416e8a8481d3)))) (q (q (q (w 0xdfc34b8627021f 0x248c47c86e1094a 0xdbc5c88b8b131a 0x17fc47688fd0ed2) (w 0x23ec3ab80e910da 0x323c479814b11ea 0x1a460b890111a6 0x2f1c12b823683db)) (q (w 0xc7c3d787db0f92 0xb0417d871b0e3a 0xdf476e834d06a6 0x1a4c04181ed04b6) (w 0x323c47988ed11fa 0x2404074886d11a6 0x1a244e741ed982e 0x40246d9423784b6))) (q (q (w 0x23ec3ab84170d42 0x2e444d886e1046e 0x23d40f688f10aaa 0x1a464788f30296) (w 0x7b64698c171202 0x7b60f680bf1205 0x84e3dd814f0425 0x3cfa137c05d04dd)) (q (w 0x1b943718ef118e6 0x1da45c886d31716 0xebc0fe884a85e7 0x3a443682f90626) (w 0x1904412436f83da 0x2e2c0fe8ef7191a 0x3234328437d8ed2 0x1b941be81e7075e))))))))) (q (q (q (q (q (q (q (q (w 0x23c43b48b911716 0x7b413888ed11fa 0x3a443688f311f6 0xdf605f89030086) (w 0x138435d82f30e21 0x10c479836f06fa 0x7b403488ed11fa 0xbce05f890311f6)) (q (w 0x55c5c8865d0515 0x1b845c8436f91ea 0x240c1b782f306fb 0x3a443688fb017e) (w 0x54c6b28f62817f 0xd341a981750e3a 0x2ec437382e7075e 0x3b620bac4a517b2))) (q (q (w 0xa961528c650b62 0x23c41a9855519e9 0xa945d8817505ce 0x2e2c4d8898d094a) (w 0x23d402188f31722 0x23b447e87691dda 0x194c074886d00d2 0x14640f680bf0d46)) (q (w 0x16fc2c1404380d2 0x2fe2aa80c680d3 0x1452063c4b10ebd 0x1a1c22040e988ea) (w 0x32a43d886e7004e 0x3cfc4fe87dd0a22 0x2c6464683af1852 0x2e440ac815f03aa)))) (q (q (q (w 0x17942f687691716 0x398c4fe4175931a 0xd4c38e831f05ce 0x2e2c5c88175069e) (w 0x26342f285ed0ed2 0x1844161846e82eb 0x30b43b78c6f1d1e 0x7bc1d783ad17e6)) (q (w 0xa9623f8aaa83db 0xb0e2f885f70011 0xbce12d8c010f1d 0xdbe50d8a030039) (w 0xe0e313869713b5 0x1d2c5b58a090681 0xfee4b18a6e87c3 0x1da237c5fb17c5))) (q (q (w 0x5a4586447f82ce 0x13463ba80428933 0x304a28cc32110bd 0x343a29ec5a9197e) (w 0x28ac50245838e4a 0x30822e5c7730bf2 0x120462e45f18702 0x1d542fc80bc8903)) (q (w 0x19062de89f28bef 0x113232ec56d0272 0x361c51e4665882a 0x16bc58246e78e96) (w 0x3a1a37ccdeb0726 0x3a3c24d80510812 0x17646b089990c22 0x10260f4901302fa))))) (q (q (q (q (w 0x12e2249c4930dbd 0x21da25cc4110be6 0x2532031c87500c6 0x2252386c95b0296) (w 0x289a394c8970296 0x1b7a004c0090296 0x15843204733855a 0x254c0a589448c83)) (q (w 0x1d9e3a38c768ebf 0x1b623b7c2c90669 0x11f623e84c71c82 0x1dd62d485af1129) (w 0x823bcc03708d5 0x156c6eb47999242 0x1fae38b8cce8f83 0x1f7a2c1c58316a5))) (q (q (w 0x1fac198481d871a 0xe8611483a09097 0xe861d0859b1c01 0x5a42fc0030085) (w 0xd72436c5c10b72 0x21c602f8c4f0316 0x35f2399c7330e21 0x2ae442f488d9586)) (q (w 0x239e5b3883291a7 0x1152476cb231371 0x22b402e87018e02 0xe6a478c6271682) (w 0xe6e632800508b6 0x223a0e3cfe7038d 0xc641c4832f0442 0xb3434c86270e82)))) (q (q (q (w 0x359a479d03d12e2 0x157c5af8ba70712 0x23b455c888506b6 0x23ce4dc88f311d6) (w 0x3fa34ac7450d29 0x23cc02188ed0d3e 0x25fc00283ce91eb 0x259c47a8885127a)) (q (w 0x22d414d48f78f42 0x19dc1a2870301f6 0x9a475f84210e76 0x22d64c588671066) (w 0x22d447cc3791acd 0x2214100874511da 0x23cc021835711ea 0x259c47b88eb0d4e))) (q (q (w 0x1ea45d348b58f42 0x23dc47588b5078a 0x213a45ac8f30086 0x189c29587a90076) (w 0x60c475452b8d32 0x23cc02185030a56 0x259c45a88a5127a 0x60e47a88850f42)) (q (w 0x16ac0c18bbf12e1 0x23d444288b5114a 0x60e49e87a112ce 0x156c34a8ab90085) (w 0x2ab2295c8ed0306 0x19a449587250e7e 0x22141ad863d014e 0x1a5435285030a56)))))) (q (q (q (q (q (w 0x14ae47681830ab6 0xda41c4899b1109 0x14ac4b38b4502b6 0x105c2ad86950086) (w 0x23aa0adc8ed0306 0x40f4021436991a6 0xda444283590a57 0x23ac2c187a112ce)) (q (w 0x60c294897102b6 0xa44380415b91da 0x56c1668d271aa6 0x60c352855b082e) (w 0x35220adc74f11da 0xde41348ebf06ee 0x3ec5a383311552 0xe942c48593100e))) (q (q (w 0x11541f284a917a2 0x1a9446887c11b1a 0x1a5402183190e9e 0x253465e80330ace) (w 0x2f420c1c41702b6 0x12cc2908def0b12 0xa344198677168e 0x105c0c18093013e)) (q (w 0x2bac3a18cbd09ee 0x25342b3874f0d4a 0x3b2c442418382b6 0x10c58e818312b6) (w 0x253435285670d2a 0xd720c1c74f02b6 0x1d0c15b8521024e 0x14ac475428d89f6)))) (q (q (q (w 0xb6616c86de8523 0x2f44256866d0e21 0x218a1b4c4550826 0x259c10084e51656) (w 0x2b8445243778c36 0x104c17c8bd10b76 0xb641bb845506d2 0x22141a48def06f2)) (q (w 0xa445148325025a 0x23ac14684fb0e86 0xcc34d89710306 0x1d3c3528aeb0ace) (w 0x259a148c15b129a 0x28a444287a1192e 0x60c475829100da 0x1a6c3a786a50ace))) (q (q (w 0xa460ad894d0066 0x16ec2e18f4517a1 0xa446e0824313be 0x159c0c1828d0032) (w 0x25343a786a515d6 0x4b41a4424382b6 0x3fd44b8428d864a 0xc640c188eb0d36)) (q (w 0x1d0c121828d0086 0x90e0ad894d0066 0x23604c808d1065 0x3b1c28f814106b9) (w 0x12ec60e89668133 0x2b0c452861b051b 0x106c2098aa90132 0xa46468845708a6))))) (q (q (q (q (w 0x13345e8828d0bd1 0x11541ee82d98c36 0xa441f28aa90836 0x90c3a78aeb0306) (w 0x25342b386a511a2 0x4fc1ae436982b6 0x13e445285210266 0x1d0c2668bd1051a)) (q (w 0x2aa420d845507ba 0x2bac0c1829107ca 0x1a9446882430e9e 0xda40ad894d0ace) (w 0x2d9c1e0428d8f42 0x2bac0fc80990e72 0x2662b3874f0d4a 0x112c04c848905b1))) (q (q (w 0xa340ad894d11a2 0x2caa04cc1830486 0x7f40fcc34906f2 0x27439e888506ba) (w 0x106c43888331a22 0x1d0c01988d1089a 0x159c3a786a515d6 0x60c475815b129a)) (q (w 0x90c146808d10c6 0x146c0fc42918132 0xd7447587430066 0x2d9c39d8aeb0306) (w 0x218c0fe874f0d4a 0x20cc0488885011a 0x56c4a6829107ca 0x2eb20c1c28d0486)))) (q (q (q (w 0x256c0ab818302ee 0x16c4428c4d03fa 0xa441f288330122 0x1b404688630132) (w 0x56c4a68243051a 0x3f641008c8a811b 0x23449e815b0652 0xb3204cc0fb12ce)) (q (w 0x189c34c8177911e 0x2640218e3f12e2 0x56c4a687430066 0xe24505409981f6) (w 0x1a540fcc0430307 0x3ec28b809911d6 0xa5a04cc15b129a 0xfac1e0826916ce))) (q (q (w 0x13e42f087031ea2 0x1484274873909f6 0x256c3a1803311a2 0x2c744428099100e) (w 0x56c4a6874f0d4e 0x90e17c83b083fb 0x90c14e806d02f9 0x55c4b382010712)) (q (w 0xec4734243910a 0xa74167804a851b 0xc8c192828d0532 0x10c5b683470682) (w 0x1d0c01987630486 0x25343a786a7163a 0x256c47581fd02b6 0x56c4a68099100e))))))) (q (q (q (q (q (q (w 0x7f654788848097 0x64c61980890781 0xa3672280428487 0x2c5c290429192ce) (w 0xb363a1856b06b2 0x7f2167c5cf1f25 0x256c0258291059a 0x25344b38099100e)) (q (w 0x23449e815b0066 0x2ba4563404b8f42 0xcc31381768133 0x1a7c0ad894d0e86) (w 0x221410086cc82ef 0x25c481e804306b2 0x2214790804283fb 0x7f44758b1d0d2a))) (q (q (w 0x1e843b2896702ee 0x24f43a1874f0d3e 0x25340258513011a 0x154428e404b82b6) (w 0x20ca0bbc74309ee 0x49c09b8e57161a 0x5146c441fd89ee 0x259c07d84f7161a)) (q (w 0x7f444281770c2a 0x25342a8804b15fe 0x2b7c452429182b6 0x259c14888330256) (w 0x23440f185cd0c2a 0xcc069808d0e86 0x7f444281770b36 0x25342a8804b15fe)))) (q (q (q (w 0x2b7c4b3408d82b6 0x166c66f85cd0c2a 0x34c0a28f9c81a7 0x504021813d114a) (w 0x15440fe8885011a 0x2534025817715fe 0x16f45e8408d82b6 0x2344b38ae90b6e)) (q (w 0x253427b855102ee 0xcda025c04b02b6 0x1e6c025c04b0f42 0x34e4468cc8811b) (w 0x56e00b8ac31835 0x21e43cd8e090095 0x2ccc6b688770ac6 0x78e43a87430d4e))) (q (q (w 0x21e20fec3570519 0xd6c0fe828d8f42 0x1e84722894083fb 0x1d3c0fe81e3163a) (w 0x1bbc46342918d4e 0x27bc44a8bc9055a 0x1e6c02585d7173a 0x3a4c294874503fa)) (q (w 0x1d6434a89cb0852 0x10c43a839d1282 0x5bc353874f0522 0x10a4353800f10ea) (w 0xa4402186951396 0x2c740f1416f8eb2 0x7f4353874f02de 0x78e5ac804a82df))))) (q (q (q (q (w 0x1e840fec94f0f36 0x1e6c523804a8523 0xa440b782cd8b52 0x155c16688788523) (w 0xa4435380ff0d2a 0xad42a0416f82de 0x1e847228878859b 0xcde0b7804305b3)) (q (w 0x290c0a2825319d1 0x3334025435d8a4e 0xd321b4c63d0e4a 0xc643a7867504a6) (w 0xdde353863d0e4a 0xefc0b382b514fd 0x1c0c16686711d66 0x3afc1b483770dc2))) (q (q (w 0x157c31e87250e4e 0x5bc021833706b6 0x3c14886a70e9e 0xd3c28c835282df) (w 0x2d644a74291800a 0x1e6c025828d0abe 0x28a41fd8042856b 0x237c146874f056a)) (q (w 0x43a15ac69f02de 0x1cec3c786530dc2 0x4c44a78dd51e62 0xdfc021889901fe) (w 0xde41c4838f071a 0x1d3c3b4869f056a 0x1e6c025816f051a 0x5be1c483fa821f)))) (q (q (q (w 0x10a087c7a1021d 0xe44125428d8dce 0x268c087424b800a 0x92a087c79b0096) (w 0x88a125c1070232 0x29d4667422389f2 0x16a447c8bc2856b 0x23641e588da859b)) (q (w 0x43c4ee808c866f 0x1e6415f408d8d4a 0x12bc1c184970dde 0x1d3c41c88ad064a) (w 0x189c7a488bb0e8a 0x106c47843698d4a 0x23740018d5106d2 0x1a9434a810f011a))) (q (q (w 0x1e844a740038086 0x21b478883be811b 0xc0f1808c86d3 0x263402540038f36) (w 0x1ce42a085cd03c7 0x1e6c3a784171a1e 0xe764e488da86ef 0x10c34a83770005)) (q (w 0xdde00b8fac8007 0x210441c8a8b16e5 0x383a1f5c3f7077e 0xfee5fe81410c3a) (w 0x2922225c38f112d 0x177c02544a9923a 0x53c6fb44af8f36 0x237c289c08309d3)))))) (q (q (q (q (q (w 0x43c3d084af1262 0x1e6c0f144af8d2a 0xe0218003095e 0x1a64313874f0241) (w 0x2e440254121821e 0x189c09086e1199a 0x78e0f3810e8243 0x2f646078be91d35)) (q (w 0x12be0028c8d14d2 0x1e6c02587691612 0x25744b088df03c6 0x78e08780030aae) (w 0x215c4dd80fb1ded 0x3afc4f8829b0e76 0x219c4c5884104d2 0xbe41bc838f1132))) (q (q (w 0xd5c0f383af075a 0x1d14087869f03c6 0x155c2ad89310086 0xc2ab89410006) (w 0x1fa433b41218242 0x38b43c783f70dc2 0x1a943cd804b0ed2 0x15d4087894f02ae)) (q (w 0x484001810f02e6 0x78e1298d088243 0x2502090c7a10241 0x48609085178f42) (w 0x4842b1855103f9 0x268c02540038006 0xdda001c0030f36 0x382449f404b803a)))) (q (q (q (w 0x7f61bd82628243 0x17f2131c3270f31 0x376c00143278f36 0xe4c3c14003821e) (w 0xe447758782821f 0xd5e1ab804286ef 0x169a1bdc3c51df9 0x4c80845198b7e)) (q (w 0x1d4427b90008027 0x310c62f88028a57 0x51c2ce8bd50bba 0x404c0f48cb3182a) (w 0x7a40a7817d07b6 0x15ae0998a348aaf 0xed22bac8c10085 0x13ac3e987810c66))) (q (q (w 0x1c5c32b8350876b 0x2f5c5f7802f076a 0x16a40428c3b1c3e 0x13cc0a88408876b) (w 0x97c13088248813 0x160e3508bda89e7 0x7b22c9c4111461 0x137c06e41ed8bbe)) (q (w 0x10262ec840889bf 0x236c1ed8bc11815 0x239446a8e391c22 0x247c18445ab91b2) (w 0x199c3d789fd0fc2 0x23542ee85d30b56 0x3234472840911ba 0x23a22d5c1e711c6))))) (q (q (q (q (w 0x2ef22e7c8e30006 0x161a2f0c56907c6 0x10c18c834f028a 0x1d5c5748a81139a) (w 0x222a2c3c55309ee 0x3fcc33582071102 0x154c27b89cd0a42 0x24744c245e98be6)) (q (w 0x17a42df861b9116 0x17d44c688ea8bd3 0x2a042908ff30b9a 0x13dc54185e9084a) (w 0x26c418844258aa6 0x2a0447585210e42 0x156421285e90a5a 0x1e7c475431189ee))) (q (q (w 0xc64705888a884b 0xc4407d89f90266 0x1e1c02143118a06 0x18763d088e88bd3) (w 0x7e231ec79f11bd 0x186c0fcc0fb0262 0x239446a82128c37 0x186e30d865790d6)) (q (w 0x10a09fc13f0085 0xe2458341318262 0x1e6c52388ea8ccf 0x10da334c8db0b52) (w 0x201a21bc46d0bf2 0x23ac30d86691922 0xc94021461b8f36 0x1d943218d3c864b)))) (q (q (q (w 0x1cbc28f83fb162e 0xfee3a185210e7a 0x190e30d86cb11b9 0x1df22c8c7470b21) (w 0x5a46264669871e 0xa5c19e829a8cd7 0x6ce2d981b28cdb 0x10a1ccc3990085)) (q (w 0xd6402142398472 0xd0e1a1804286b3 0x10a1a3c3470085 0x4e40214345868a) (w 0xd261a480428273 0x50a1a0c3410085 0x265c02141438652 0x4ee09d80428ce3))) (q (q (w 0x10a094c1290085 0x4b40214125824a 0x4d609a8042825b 0x10a0a0c1410085) (w 0x1d14021433d867a 0x1a663a580428d2b 0x10a34fc7490085 0x8f4021435586aa)) (q (w 0x1a964dd8042847b 0x10a191c3230085 0x8fc0214397872e 0x9161228042847f) (w 0xd82123c2470085 0xca41af43618652 0x926194824886bf 0x10a127c329049d)))))))) (q (q (q (q (q (q (w 0x2734021433b8676 0x1b363f880428d4f 0x10a36fcb690085 0x2b4c02146e796e2) (w 0x1c0e5b580428e03 0x10a39fcb6d0085 0xb8402147459786 0x1d2661a804285c3)) (q (w 0x10a3a5cbcd0085 0x271402142118422 0x1d8e66d80428e9f 0x10a3c3cc850085) (w 0x36bc021479993d2 0x1f066b480428f53 0x10a3e9c84d0085 0xca40db47b58f6a))) (q (q (w 0x1f866798042836f 0x10a3f4cddd0085 0x19ec021400d801a 0x1fc672e80428cf7) (w 0x10a412cde50085 0x347c021484d9cce 0x21b66768042909f 0x10a438cc4f0085)) (q (w 0x3c0c021480f901e 0x10362068042911b 0x10a447ce270085 0x219c02148ad9db6) (w 0x22d67a4804290cf 0x10a460cbab0085 0xca47d448c7993e 0x31619480c491a3)))) (q (q (q (w 0x10a07fc0ff0085 0xadc02148e79776 0x47e194811e856f 0x10a444c8890085) (w 0x264c02148ed9a86 0x23ce69e804291e3 0x10a084c1090085 0x11c02148f59402)) (q (w 0x23de4ed8042808f 0x10a47dc3291209 0xca41ca48fd9542 0x22061948880872b) (w 0x10a480c9c10085 0xca452846558caa 0x241650e80429207 0x10a489cbd30085))) (q (q (w 0xf8402149219766 0x24ae19489f687c3 0x10a32ec65d0085 0xb3402143838706) (w 0x258e5fc8042859b 0x10a194c3290bc1 0x19b402143fb87f6 0x252c00189448087)) (q (w 0x19b67b089588bc3 0xcd20bdcbc702f5 0x3a924c5c1191e6e 0xde41a4410d821a) (w 0x265e2aa8cc09327 0x266619183970691 0xb4a4cdc73f0c99 0x1d545c442d38aca))))) (q (q (q (q (w 0x20761bf881c935f 0x26ee1eb8f5b0f61 0x270627b854f17f5 0x20f4030837d0971) (w 0x27166688d4e8973 0x220445249c98832 0x3c1df4881931a 0x27360b98ec7024e)) (q (w 0x366409589b11065 0x278439089c90c82 0x155426a83dd09ee 0x3c23249cf8f3e) (w 0x276e0b98ec7024e 0x13dc3cf88811111 0x2c7a440c55507ba 0x220409589cf02d6))) (q (q (w 0x278439089c913b6 0x155426a83dd09ee 0x3ac0b548818c82 0x276c44085cd163e) (w 0x19044f087211392 0x13dc2aa84d507ba 0x7c076802089ab 0x23440a185490a86)) (q (w 0x1554390872b1afa 0xd0a076c4d509ee 0x1c3c06b80b5051e 0x2e7c67d806106c6) (w 0x106474087310a86 0x2d6270855506de 0x5ac03b80e90a8d 0x1de2aa900106de)))) (q (q (q (w 0x69c23a85ef0b31 0x1cac0b583bd0a92 0x2dd400e40e980ee 0x69e20c85550a92) (w 0x138430f80b50419 0x13dc28e8d7d09aa 0x3a40d3853f0aaa 0x1d446be851d0286)) (q (w 0x13dc2aa80770e42 0x3b405e40b589aa 0x3ac2a480210bde 0x13542aa8019056e) (w 0x60459f40b5816a 0xdbc4e683bd1a9e 0x3b1c26a84f70aaa 0x3a60b9800f024e))) (q (q (w 0x14741de8169034d 0x49c00780e90e42 0x13dc2aa81731d8e 0xf4c00e40e989aa) (w 0x11540da86ff0b32 0x16c03084e10c3e 0x155420c81a70a7e 0x3a405a84d509ee)) (q (w 0x1aec7a140ed8e56 0x3ac478488a705f2 0x20841de831906c2 0x1d4428e80ed107e) (w 0x3ec05b84f70e42 0x4ac2f485551b32 0x4ac03b80e9016a 0x135427b80e9016a)))))) (q (q (q (q (q (w 0x3e442f7802080ef 0x1e7c3f28832816b 0x1c8c80080b50d32 0x13dc290872106de) (w 0x1dc28f83e509aa 0x271c00740b58aaa 0xf941de80230726 0x1c841b786990a3e)) (q (w 0x135427b80770a42 0x166205ac0b50aaa 0x842f780bd01e6 0x1c843919001016a) (w 0x155426a80770a42 0xe4c583407789ee 0x2f63b48ee4816b 0x261445240e9863e))) (q (q (w 0x2e7c35283791492 0x5147f985272052 0x16fc28a89c10be6 0x152407585550b36) (w 0x16f400f85b70042 0xd8c10840ed80ee 0x5140b3852701da 0x842a485550a56)) (q (w 0x3b603b85bd0b6e 0x146c2278e810ef1 0x148c1f284b88303 0x1dc4bc88c50302) (w 0x15244e084e101da 0x10442f98ff315d2 0x23ca0d3c4f70aaa 0x2e444758d3b06c6)))) (q (q (q (w 0x4402d8181173e 0x3b403b816b0036 0x6ac4e087a109c2 0x17cc7f98549028a) (w 0x400439885550822 0x11aa0d3c1a709ee 0x3fcc27b81811386 0x1840b541818822)) (q (w 0x3b40d386e107a6 0x69e20885f30a92 0x5cc064800f0301 0x1dc2aa85f3034e) (w 0x35aa0c0c4e101da 0x1e141c986e71a02 0x2f4435d87691502 0xefc1de900d089a))) (q (q (w 0x743dc80170efa 0x3b427081811772 0x166c2db85bd0b7e 0x1de2aa84f700ee) (w 0x84a076c0f31349 0xd1a079c909128e 0x228a0c0c7210e62 0x32244be41a78e52)) (q (w 0x1ec11582828357 0xf2c0d541b58d22 0x378c0c283a68357 0xd041a489990e62) (w 0x3324563803f008a 0x4fc11184f70dce 0x1ab432341858d32 0x64a106c3df0db6))))) (q (q (q (q (w 0x846048855d02d2 0x254a141c4830db1 0xa3e46e8003137e 0xd8635a823f0c95) (w 0x183426085d31001 0x1ab4546436f8c26 0xe9e3d089588727 0x253c58e8b2d127d)) (q (w 0xf964ac86b9074e 0x12e61d38a47129d 0x12e429785a9127d 0x1d6c3978721129e) (w 0x39144ac83a707ca 0x25621f2c3a7129e 0xf961f2895b0f36 0x199c1c485951acd))) (q (q (w 0xf9414744d58b52 0x3a4c1fd428f92b2 0x16bc2d489ef127e 0xe9c4a781730b36) (w 0x12e44ac835907ca 0xa3e4ac8a0f051e 0x253a1f2c221068d 0x1a7c09c82d303de)) (q (w 0x2c4a743fb9176 0xde462a819b0aca 0x12e609c87a90cf6 0xeb40f083fb112d) (w 0x21540a28fbe87f7 0xc5c41c8db5069e 0xd041a288f5048e 0x12e446e83fb06f2)))) (q (q (w 0x1ea225cc1390d3e 0x12e40ee81391b4e 0x8146da88548a37 0x146c46e83fb0896) (w 0x82c2b943fb8972 0x5140448191032e 0x20e46da834f10aa 0x23741238317064a)) (w 0x1a7c3d48341068a 0xa3c3ac83fb0852 0x146e098844a8973 0x25cc3790972)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,67),(4,68010121097625910757654649),(5,794684),(6,990910129816936500),(7,1335320),(9,10201784453),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(21,468412297619251205),(25,139649050722388),(26,7674638256168252850309),(30,11953940565911451246596),(33,70124191552762044386181172),(35,59243416400315122732539956),(37,981900731069595794),(43,391859349217312793),(49,68009973514660070887989272),(52,68010268680586249578455185),(56,3837359658831538552840),(59,123709488275657),(62,184663529318678545),(63,436889297707253777),(66,66527433515093),(67,32039744336098753486462996),(70,136903559741526),(76,332153976198160758330770122894113783742612),(90,50581091885076),(91,1031445275377049801),(92,81915763957768),(94,4685936907269716787244),(95,4564091872093458728512109260570781),(96,62871780364736985262334088),(98,614083246664664680362432167989),(99,126457260597391),(100,8191327264457945718919),(101,68010268698602296885616785),(104,50583239565331),(105,4949472509238775234883043886080148),(113,14610042008051426590736),(116,4685936907269716729900),(118,61964717119177838510112915),(119,4990076945549871644891738849583251),(121,14227767321),(122,571997517233665424539738456211),(123,8449622214436684669076),(126,122406174390864112454410261),(127,1121523864993734708),(129,14647097636781151133702),(130,123615801299341883471872004),(132,972894630654926900),(133,238706724847099912),(134,46731190542358),(135,67077457485853),(142,25388475337673277540712452),(143,66497266479428222669914165),(144,963886877013450836),(146,84122639949876),(148,86321663205428),(150,117107988783156),(152,86321931657268),(154,84122639835188),(156,117108257234996),(157,86321663090740),(159,117108525670452),(160,117107988668468),(161,5756068780064155664437),(163,3911146639524423548953),(165,123703179010133),(166,4899151889),(170,2150192940648482885388703977979936),(173,65894427121817113412665477),(176,8523259949),(178,101553347930352102320373776),(182,1040455223410761924),(183,434217),(186,4686017988556959064130),(187,1121517267924459716),(189,14647012045846028025860),(192,1112490274037334068),(193,434196),(194,4624924244717174159023738228777012),(198,65289853238753650522161189),(206,1062977070777933987),(211,9150598488138068492316),(212,8449622213886123122823),(213,3837377677628094783524),(215,136901614076057),(216,1099008066954502340),(217,3136216726102398369804),(218,454903697760395269),(219,70126147096801535897665589),(221,1031441426146336915),(223,9408879927867479834831),(224,121508719853723),(226,262173),(227,4543806984795933870967810870640780),(228,73752444949314405024342149),(230,68010268667072701447536797),(232,4501275802401721557015),(235,2150175607069564678944540112306220),(239,32038969464751920242696214),(241,1148545463832068135),(246,69826102698050),(248,1040457423105220809),(252,10537345173),(254,2150187976193165593699170983927814),(262,1099004218328064201),(264,7933005263191407755399),(265,7114080281),(266,7933005276386017091719),(267,3837386691975785865248),(268,14295523389),(269,574474001627545014367587459225),(271,1099005867796832419),(273,9002997515050206601364),(274,463926289976598566),(275,46732801286149),(281,10773132750418941878276),(282,10773348923201055662084),(283,8191327264452173946921),(284,95119098552372),(286,92919806599220),(287,125905424130100),(289,35893435875760034625076810092987433105),(290,125905692565556),(291,125905155432500),(292,774711505958502453),(293,32039670441028920833007637),(294,1026915284316102788),(295,1026913085091250229),(296,139652339056737),(299,3837377684775725506565),(300,1035947774888738918),(302,3837386691974577856580),(305,74357940935334443680751763),(309,9408879931166014644392),(310,126455112851590),(311,126455515504777),(314,544985588530061384),(321,1639370194458222636),(322,2150163226158272814053234070536238),(324,237593),(325,5839044633),(326,534855084593248318369779728436),(327,117658012811350),(328,477405752508727300),(338,8187912261),(341,1769972931565568044),(343,14610042008051426590753),(344,1013427027301343385),(345,57181517430825),(346,486445941139087396),(347,990910679572701236),(348,125908377215139),(349,9076770979996205891622),(350,8117288054694178029600),(351,102266259734690),(353,9408852910117939150934),(355,3984965149812410785837),(358,55614425079957168006398004),(359,53332421566486),(361,604182749107760623844534198420),(363,262471096758649569837196713990),(364,136899398639640),(365,15906668685),(368,8449437541009076674612),(370,53331616145440),(373,62871743399174749788635270),(374,631425288912419899384035377314),(377,69826371182633),(378,16040190086),(382,3959857188),(385,468426593351049284),(390,102266460979345),(392,569520428081687577722849796136),(394,212949263467218831024366600196),(401,12550823988),(402,12013690932),(403,1121519467484627150),(404,574473397349116154738472329269),(409,70125630574459423940616337),(411,7822320299544079278120),(412,1819512527466602528),(413,103916265316404),(414,101715899752500),(415,53331481927712),(416,846777896022474804),(417,9002857885867223318580),(418,9002857885867223187508),(419,9002839868169239298100),(420,9002857882567748780084),(421,15905554492),(426,101716168220724),(427,136901614182452),(428,136901614051380),(430,8560329703775375245365),(431,136351858360373),(432,8707894637619649519668),(435,4094124070),(436,68010231742054406217244806),(439,1002763471934460534692644405280),(441,76775866442615785679896731),(442,65289669010057028514816133),(443,67073766473773),(445,1044961012262281236),(446,1958015),(449,127008962355252),(451,46732801359901),(453,127008962699471),(457,69219046926241691201503365),(458,702645114753835061),(459,103916399468596),(460,103915459944500),(461,2150175606163313076630331983208480),(462,7822176145322870636569),(464,65289853040595266313822249),(465,12819316903),(466,2080959),(467,123709420404822),(473,80273342496835),(474,299610809278993474452854472726),(475,12685009052),(477,6376087612),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(484,468429893161033801),(487,32040113270984077713154073),(488,981897982156013608),(489,8781663611061588770958),(491,262463237744544753136515039236),(492,11953940561512800755716),(493,53332018831392),(496,574473397238435683150463270964),(498,9002839868168164769829),(501,4706091024053079385222146354610201),(503,954875284611965060),(504,9076770979995400216723),(505,1026937276696404100),(506,1026937276964839556),(508,8265109703064537825376),(509,69218899338768953908052020),(511,2662693),(513,123160135065756),(514,1099005318040944749),(515,702641815212294197),(516,477434892654280729),(517,94295447471459179536552369613503823440791609834569766),(518,1112492474402766900),(519,12027736550504854511622),(529,631424986976031819071848169606),(530,123706333446184),(531,1035945575865442438),(533,267425275025738785371078623304),(535,572010485164728352),(538,794653),(539,77078097834465200302645448),(541,8302007728900203028615),(545,334877398370301189759007104410694945407108),(549,117658213859389),(556,7969714099905478328343),(557,436895898267099168),(558,68010047175511386971357332),(559,8449581680389965119635),(560,15053020595190753755202),(562,923326993851793540),(564,57181517570055),(565,932334193106534532),(567,9408956492909435781240),(568,986377388634980484),(569,454896551270432809),(570,119860593524899),(573,468425493705203782),(574,32946918298147842523758608),(575,74357239927539943622254739),(576,4021840607618468773892),(578,4381532850872712662539311218983007),(579,9187478468785342161058),(585,130307430523052),(586,572014334059495469),(587,1099005318041018569),(588,8523368657784918974599),(591,8523489359),(592,8523472967),(596,756690507828789288),(598,74357940935342691024519315),(599,3911092573786758971417),(603,9076798001594171441305),(604,567041222313144465716647796788),(616,9408969982263881269300),(618,1044961014141591605),(622,8301958159064376705157),(623,7563957791725995524232),(628,204808),(632,1035942826683719814),(633,2150190459327278751536607739977749),(634,53332488618063),(649,4899282969),(650,8043748802220925706402),(651,136903425523796),(652,9003024536647970824339),(653,7895895596210063908916),(655,990910679573102740),(659,434198),(662,9408852906269715611783),(663,604180029024783579567373393972),(665,17614177713508382658974751463701684228),(666,876597),(667,9408947493956987895931),(670,262473817284497086815886540806),(673,999917878962077846),(676,1013428127551529110),(683,477434892520013849),(693,7969952819276588228761),(695,9371959420870940672028),(696,1013422626637553797),(698,64383048409769162318782516),(699,1906761930002791919634795867602965),(700,9150287705672744869909),(705,1071983719337238694),(706,2150170652589545835751205056823317),(707,571996308160258320679455154216),(709,1099005318041018564),(711,628947897159993720095716720790),(712,8523427206229543993549),(713,65289927291497307480203399),(715,7748474768760792842387),(718,53332421550112),(720,385041),(722,2150165698411241641351949769031684),(723,9003002018649833971859),(725,2564814392174764865696122756158530256426565657),(730,65289410570969868984828037),(739,123160135106716),(741,5172559208745083154613084496306308),(743,92367030632488),(744,77078171553884201188122744),(752,116556286443604),(753,8264843990133075779605),(756,1013428127953821748),(760,6174498869),(763,1148538315999994006),(771,127007083225174),(772,436900847076106313),(775,572010485164671008),(779,74357239909522245437104278),(780,5151984607508616071993987365961800),(781,1121514515990323240),(782,123706333397032),(786,1148545463832297670),(788,15436906723),(790,59243416400319521383055493),(791,4501496501875354517541),(792,7248511029),(798,140199007617064),(799,116561655931021),(801,136900472741928),(802,40878264097695863098152565068404097049),(805,1062977070777794724),(808,32038674262801896899411984),(810,71939794170730649237487668),(811,11275534376),(813,123705259704344),(814,8301994212603360124980),(815,807170154911494033511581073480),(817,1148538315999994054),(818,70125667467950870096281735),(819,6174449684),(820,981897982155915325),(821,8523364153085175996551),(822,1144050659156230229),(823,6510313552),(824,1103494072113332276),(827,1071984270166769830),(829,1031417233669251124),(830,2211045119104011747347490360803356),(842,16712114228),(844,16443416628),(845,1040457422299799716),(847,16443547700),(851,8117540287063797211188),(863,14966317078),(864,50581561843748),(867,544994385696464934),(869,794711),(870,851275997957562420),(871,8449599696438547423365),(872,1008898681883779112),(876,1639370194458083372),(879,7969952822025031721012),(883,968391031027605556),(884,1648386740299874350),(891,77077839584549018143350918),(892,53329870954521),(893,1148541614467752086),(894,123708480880712),(896,9002839868169843277876),(897,1022420481855488052),(898,70126220951342273258922161),(902,9371959417022582866041),(916,8301998720048258031644),(921,71939646583255715068379311),(922,631423777755100336306609701014),(927,1022418281489924148),(930,465521069196382937781298036788),(932,74960337548573631176671284),(933,8412688192242478899252),(934,1013431426018992285),(935,7969952822025367101492),(942,1946361864),(943,8486515701484524347494),(945,64382089098034530724585524),(947,8449599695888791928980),(951,490925348289355796),(952,8523726907),(954,116558702321757),(955,15905841244),(957,4021845122763840700453),(963,8117535783463565893684),(966,572024229798355023),(970,74357940935343789932167343),(972,8449599694788474642484),(978,1751936540138848260),(979,491537),(980,8449455555407921709108),(981,1787965337157812228),(982,9187541525778134745284),(983,1751958533056086060),(984,1823994134176776196),(985,1842008532686258180),(986,7748326147773932134452),(987,7248502869),(989,491545),(990,8265100695865148883040),(991,3252501),(992,968358592548855860),(993,3318037),(994,685850821877394178768682688578),(995,3318043),(997,3219749),(998,434193),(1000,3350821),(1001,7859141735599247138868),(1002,252559716987521837668862312452),(1003,14352044320389790793794),(1004,14499618272979467206722),(1005,1783483730447679532),(1006,1819512527466643500),(1007,1842030525603495980),(1008,968391031362986036),(1011,3350833),(1012,7859258841833204129844),(1013,7248191539),(1014,8523096087),(1015,7248240693),(1016,544758000333999643854560608308),(1018,9408947493957323702462),(1020,3252551),(1021,14647012043646870560774),(1022,14942245541958624911366),(1023,8449581680390569492628),(1024,14942340130748496445506),(1025,14610298737421724516418),(1026,1639370194458026028),(1027,1121517267924459668),(1028,247607957346947703477079523334),(1029,468430992672440327),(1031,1112492474402897972),(1032,1819512527668027438),(1033,3318097),(1035,468430992873758767),(1036,968389928563171462),(1037,80273342496875),(1038,224857241919534),(1039,756685010740740136),(1040,1026900988382969956),(1041,900800198816596040),(1042,9187523500929902125108),(1043,954843394345042004),(1044,574473095154568256077478568134),(1046,7379454313387733991444),(1047,549710364621833915466157047953),(1049,1143994578694602878),(1050,7895909108658213396501),(1051,6087893974217313132617),(1052,963850593599782998),(1054,1035908187637710950),(1055,684627416702812184),(1056,1008886589873487968),(1059,657604719426961424),(1061,59377654865940),(1062,65289927187891973176582196),(1063,65288783381669163299807284),(1068,8302007727800288780421),(1070,3355844655),(1071,8412152194057900466201),(1075,9002857885865813893172),(1076,1121514519010779269),(1078,55615052269252925352124468),(1079,139653010940109),(1080,7859209280796557885492),(1091,486445941139210300),(1092,8117540287063797563444),(1094,55615052269255674131193908),(1095,55617007907890002828402740),(1096,3837377668281373466660),(1103,9076843046387410395302),(1104,53332153114649),(1108,123160135106767),(1109,60480052568105),(1110,611612505554079163135789662260),(1111,3837377668281373466665),(1112,468430992672694351),(1113,544992184458616854),(1114,8560320698774203703348),(1116,67076987953229),(1119,136349911810080),(1120,8560320691626237272116),(1121,9150634525732254580777),(1123,532373459644927459483718492212),(1124,6912925737),(1125,6778691661),(1127,6510051357),(1128,5756068781163868618805),(1129,8412152194060115058713),(1131,1040455222470844551),(1139,7859159753297231028276),(1142,41376947705097637403051866470678167604),(1143,1026930674324283433),(1144,8117526774614708133940),(1146,959370087072161844),(1147,1044961022799355956),(1148,103910359081028),(1149,604180935829842289423585173557),(1150,959348643239198744),(1151,1121518367436087494),(1152,1013430326977044532),(1153,4706086068968265568331063597539381),(1154,65289853400911828973822004),(1155,616561847453757594453954560153),(1157,8449581680390435315848),(1159,1031448024021803144),(1161,55615052269249076255948829),(1163,1117012568181407864),(1165,1031448023216103557),(1166,92369446215720),(1167,53331481591825),(1168,7895895596213285339188),(1169,572015433637969980),(1171,1116972980930379896),(1173,4706086069875033720002935811768373),(1180,1787976885251268612),(1188,55528894382125),(1195,1031448024424554697),(1201,73752592536779443454320692),(1206,69825901371433),(1210,69824827506767),(1214,3837377681477190885412),(1216,8744801644812623724740),(1218,491549),(1219,31435871780660140451684425),(1220,382835107532316694),(1221,46733271146501),(1222,1040478),(1223,51682885672982),(1224,59379802611780),(1225,9002812838873819226164),(1226,7969714099905477402633),(1227,70126220946838673564442760),(1228,9002853371271070253108),(1229,604184865318294815094921658420),(1230,9408812373322977894598),(1231,468430990793293846),(1232,463922444504735766),(1233,1040481),(1235,3020103697),(1236,116558702215229),(1237,1007638),(1238,8523595798),(1239,9408839394920943370390),(1240,1826943),(1241,712757),(1242,1837528578062385196),(1243,9408839395470833500310),(1244,139654687866976),(1245,551275048792415818920908291244568434851844),(1246,70126220901798828529885329),(1247,6912647209),(1248,1148536116775346377),(1250,4990007617582904262690735348285575),(1253,977347095474798616),(1256,833250051756556328),(1257,977365238222061640),(1258,977365238222078024),(1259,6509895697),(1260,73753182891143743537709225),(1263,95668787273862),(1265,9371923354684687646792),(1266,67076719550524),(1267,8191327264457543041159),(1269,9408852905719019782279),(1270,8486529217774857560160),(1271,689132662241525788),(1274,3557064724),(1277,436889298781020182),(1278,262470492037476332793191841836),(1279,972895730300797055),(1282,7933005284632488460420),(1283,75264192528645300509917319),(1285,4026966036),(1286,7896039713597162946600),(1288,8560262140434176327816),(1289,977391630326628438),(1290,977365239832690760),(1291,434208),(1292,7969952819276588228755),(1295,51682885287958),(1296,4464440867097980248089),(1297,46733808001044),(1298,29139474292761),(1302,8523538457),(1303,136899399237656),(1305,123154966773793),(1306,7969952819276588228756),(1307,73752444949314401802985605),(1308,29),(1309,65289410570967669760229521),(1310,9002984003701568995476),(1311,8560262138234816569353),(1312,1067478469435760772),(1313,434214),(1314,10470227992),(1315,8523620444),(1316,8523579452),(1317,9408960992110882447510),(1318,65289410679057909577621637),(1319,67625804152854),(1322,8560262140434176311432),(1323,8560262144832491298952),(1324,6510329948),(1325,274854729019115366590001463342),(1326,4949482416688577983912224267509798),(1327,794672),(1328,8523595827),(1330,14966317094),(1331,69825834008629),(1332,3154452512),(1333,8523620377),(1334,9002970490152766119957),(1335,4026966052),(1336,15905800284),(1337,1819512527466668073),(1340,454914145604223049),(1341,50583239688243),(1342,1148555905367113890),(1343,69823657410009289765077124),(1344,8302030245798761267240),(1346,74357719601440902301991080),(1347,81919790981188),(1348,454910297112125460),(1351,436896997510029337),(1352,139652204601428),(1353,83015275585544),(1354,114905475416096),(1355,50583239442452),(1356,414377898519330836),(1357,468429892288618569),(1358,549711271869839665271319838870),(1359,59379802226710),(1361,1237030),(1362,74357940935341591244529842),(1363,50583239565337),(1364,571993587560425658023180025988),(1367,9371594577066536345673),(1368,89618654216292),(1369,1026930671908069381),(1370,53332488560657),(1371,7785431311701242953865),(1373,436895898602676297),(1374,60480119693350),(1375,59379802611732),(1376,7248511027),(1377,995412629462950021),(1378,454914145604149268),(1379,4949472509843348838667799039115412),(1380,6174695484),(1381,50583239688252),(1382,6107603004),(1383,1564845),(1384,382843355278901268),(1386,8117414155484079988869),(1387,807168341448901064183173947460),(1388,311321),(1389,572010485164662857),(1390,1368089),(1393,122602056810528),(1394,6510051353),(1395,12684369945),(1397,9187586561773334503608),(1398,47833453740057),(1399,136900472979496),(1400,8560320698775009263749),(1401,5839044630),(1402,71939646587759314225987749),(1403,328785314934104086),(1404,40878426359450087458611458900663386260),(1406,572010485164728400),(1408,14905446626107060461600),(1409,1368117),(1412,8188108845),(1413,9371909852130196578344),(1415,62870046267194771252543621),(1416,9187586561773334364313),(1417,434212),(1420,262470492295739760873408970758),(1421,117108927897625),(1424,6510313559),(1425,1144031961552789589),(1426,7674552683927042113669),(1427,69218862422775455957721223),(1428,32039928803546089866297350),(1430,8523620437),(1431,67075913981981),(1432,53332488675353),(1433,1121523864994226360),(1434,13825794191),(1435,8560302678878136615108),(1436,9187586568370605596856),(1437,47834460299284),(1438,8264843959346146222100),(1441,75566940564456010818404530),(1444,3837377677628094578708),(1445,2150175606767148711559750597574688),(1446,314470321470415540720478142508),(1447,572014334193623081),(1448,8560302678878136598664),(1450,7969822193993922060423),(1451,1148555359436914878),(1452,1040471),(1453,7969822190145161576581),(1454,9187586560124268249257),(1456,69824693108765),(1457,1035937873579024425),(1458,463918595878494230),(1459,9076843046387410083975),(1463,88557542911920581306949641),(1465,127558852305022),(1467,1040457422434017446),(1468,1148541614467260563),(1469,495453140528439343),(1470,544994935452770372),(1471,136354542370936),(1472,68010231787082155549687944),(1473,8301827554674377588872),(1474,544992186539229222),(1477,999469),(1478,17046929534),(1479,572014332448677958),(1480,1040494),(1481,126454307012669),(1482,262472305979648617592566333456),(1483,393245),(1484,8449599694789079015577),(1485,712742),(1486,6510329885),(1488,3557031965),(1489,17282012711237326575327518455906025508),(1490,8264848494286016135264),(1491,9371972920119111884869),(1495,4464566976134219612168),(1496,4095636594410358423596),(1498,1117007620042850320),(1499,434205),(1500,68010121102126211715899494),(1504,2150158271677774314972788484948017),(1506,382843355748802580),(1507,1787965337627713540),(1509,184665178854596613),(1511,53332488708128),(1514,46731391868947),(1515,712723),(1516,204819),(1518,53332421550148),(1519,1176501089039917271056484411686916),(1520,572010485097603104),(1522,679958),(1523,2147688468),(1525,3837283095438514528281),(1526,47834460299289),(1528,468430992873930793),(1530,9408911461862038323398),(1531,8302034753247350743200),(1533,9408812373322977894601),(1535,217709476692000),(1537,6912622639),(1538,3020234784),(1539,36573806527539157284364295),(1540,62871559003799854209179781),(1541,53332018855961),(1542,14647097636780345860113),(1543,22542136057863),(1546,53332018855968),(1548,876636),(1550,6510215197),(1551,6577340475),(1553,6174498845),(1554,3837314625581896466439),(1555,9408902454662783434928),(1556,69827176046639),(1557,463926291520200745),(1559,468429892288651341),(1560,7895895594564756512854),(1561,65287897924442826694860933),(1563,6174416941),(1564,17614238548355979832402798062946484240),(1565,53332153114692),(1566,1010191112280821755587106193452),(1567,2576128491365168170659189658861612),(1568,8560329690577946796126),(1569,262470492148165809933201719312),(1570,8523395679932775022793),(1571,2109620688057955812204622354128902),(1572,9076798001594171465878),(1573,1062976521022120100),(1576,207993875794555024665588318212),(1577,40134926139417),(1578,7895967656007152246870),(1579,8302034753247350358161),(1580,3288719382),(1581,6174761020),(1584,2150183034105595744848604203171884),(1585,57181383336013),(1586,753723),(1587,57181517258799),(1588,486445941273698372),(1589,1071983720276877513),(1591,8523595835),(1592,1148544913740849353),(1593,884795),(1595,9003002018100078477460),(1596,8560194582591139094664),(1598,468429891147505705),(1600,57181383041069),(1601,108312969494662),(1603,32988368936977),(1606,483360),(1608,14832099425),(1610,468396903785209861),(1613,1967609158813304195538070045630468),(1614,9408947490108965724358),(1616,9150598491985956544632),(1617,17046642785),(1618,119687567288493310613225538),(1619,604182447060917304153515196564),(1620,5704917069),(1621,269902968788186869195566759980),(1623,75264118773201901591314632),(1624,17047683169),(1625,53332622876704),(1626,15302099044),(1628,468430992873914404),(1629,56631627472937),(1630,1040453574143418569),(1633,8523368657784785150088),(1634,1117012568382709880),(1636,604183655912936430039030988932),(1637,574473094970082794893888102536),(1639,8188166197),(1643,1035937876733272169),(1646,8188076061),(1648,468400752277233669),(1650,144297005485757287149308028575904713277448),(1653,103910023536708),(1655,3355615251),(1656,8523620381),(1659,574473094970082794893887996036),(1661,8560262138234951311495),(1664,6912548889),(1665,574473094970082798742581878982),(1668,1148545463832068262),(1670,66498484090639526938181777),(1674,15089670863666976956420),(1675,14966317178),(1682,368672),(1684,468430992873742368),(1685,4990042280206309504225034221305990),(1686,9076798003793396162695),(1687,75264118746180302954217619),(1692,7969822190145161560199),(1699,6198813158030546354216),(1702,1099008066954502308),(1703,9076770979996407218326),(1706,1121514519011074232),(1708,1121522215726686392),(1709,3837377684775725768740),(1713,6174384160),(1714,52232909922324),(1715,53332018757692),(1721,1237042),(1722,6510256195),(1723,1237045),(1724,9076798002144061571125),(1725,1040449724912705683),(1727,9187469459386929922181),(1729,1148544912062988454),(1730,6308945942),(1733,124809201172684),(1736,8560262141533687939208),(1739,9408870925062982385760),(1740,8117540287063193264261),(1743,53332018872340),(1744,1108012517094449353),(1745,7563957791726800871560),(1746,8302034753247350694048),(1747,1548320),(1748,8523522077),(1752,8302025743298712903840),(1754,335889),(1756,53332622778385),(1757,8302034750497363271830),(1758,8523579421),(1759,50581092057133),(1764,6510329941),(1765,6510272597),(1767,1765472083670319150),(1768,8449581680390569533588),(1769,70126220946839223790018693),(1773,434201),(1776,8301827550826086908040),(1777,9076770979996205965462),(1779,1148544913942175945),(1783,9002984002601856114836),(1784,3557179428),(1788,9076798002144061571207),(1791,5704687641),(1792,454914143926263849),(1795,572013784035156009),(1796,8523620439),(1797,29140413816852),(1798,88517196365916),(1800,1031442526463664276),(1803,604184865318429938479321612437),(1805,140203236565190),(1806,382843355748802585),(1807,53332153114644),(1808,14610298739071461736514),(1809,122606351818844),(1814,47834460635161),(1815,9408848375174713344096),(1816,617050326306177060),(1817,8523710524),(1820,1035953269896061033),(1821,9150490359409638965264),(1822,74960817064825511073480744),(1826,794677),(1833,609138438975003871660595593416),(1835,9371914347487110922366),(1837,32947139744644019507281964),(1841,67075914219597),(1842,15717068780756244143063044),(1845,9372062948129248084000),(1846,139654620708961),(1847,53332622934033),(1849,85771571437601),(1850,981897982155816976),(1852,26296571781038489540403204),(1853,9408852905719624155286),(1856,999917878961578119),(1857,6107619353),(1858,8523726870),(1860,4464566973385440542788),(1862,13429680096205456506924),(1863,53332622811168),(1864,977398225181523992),(1866,5030572427419076916943468037718136),(1867,1144037465621504206),(1870,140203236565158),(1873,178283314408939000453610389508),(1876,1008926177124515936),(1879,6912647215),(1883,67103352950413652806238343),(1884,7449518127),(1886,1013398437112283152),(1887,8560329705974398263431),(1888,64987179116064012466552977),(1889,15717068780757343856017412),(1891,990909029500002437),(1893,5838905369),(1895,70126147164368727669645445),(1896,14647043593583743655945),(1897,9999654948),(1898,2150158272886700134584116373004294),(1899,9076870068535266394247),(1902,544992182982221832),(1904,9076901588234025877654),(1905,15089819494548301324294),(1912,8523710556),(1914,74357719601440902302277839),(1916,136349643374625),(1917,136904633729126),(1918,1044961020785106964),(1919,434224),(1920,69825498636313),(1922,722988418740655753939327975428),(1924,393241),(1926,32946955245681382145564691),(1927,1450037),(1928,1013431426018943123),(1929,483366),(1930,1466455),(1932,247613398103503846055725809668),(1934,69827176030247),(1936,6509994009),(1937,14905203422929881440260),(1938,6107603012),(1939,55531444805705),(1940,262463237744567271133242507268),(1941,136347898544224),(1943,125907840344228),(1948,1112516666678870180),(1949,55531847458869),(1950,126455716831366),(1951,262471398990104467996261335084),(1954,127007486189734),(1955,9150490368207477612664),(1959,139644487000149),(1961,128108607766600),(1962,9039904516195933970589),(1963,1008892084880678937),(1966,74959046177398833338679416),(1967,70125556787483129102409863),(1970,85772108308513),(1972,25388807397082652290990086),(1975,1026930677478531177),(1977,1450044),(1978,9371981942711529709673),(1980,8486529178192438960152),(1981,1035953269560516713),(1982,1035937873579024485),(1983,1035953272043544681),(1984,67405252188283597323616392),(1986,1819512526325678109),(1987,1026935627428962436),(1989,1031444175731146949),(1991,40133852315665),(1992,75566055071188231870718099),(1996,9150485859658302169097),(2000,454917443333464069),(2003,463918595274252313),(2005,8486511133005321936967),(2007,6912925769),(2008,7858997604460735463448),(2009,67707889638215354966122592),(2010,5756068777312087449624),(2011,65289669010057028514816145),(2013,8449568167941815607444),(2020,9003056068993060839629),(2021,9371981927318366920809),(2023,8486403077402872586264),(2024,69520614010084332227272737),(2025,68010268698602297355346065),(2027,8560262142083443753095),(2028,9371617095063800545304),(2031,3837251568588701106181),(2032,40878466961410820707698436323297886343),(2034,25388475337674377253666820),(2037,1031442525657587809),(2040,77076990962261284754079877),(2041,1103503968993730758),(2043,136900472733736),(2046,40878264097695863098152565067800059912),(2049,3984965150914137202761),(2051,71939609662750368669941926),(2052,9076820523440800456902),(2055,67103352950434543460040838),(2057,17593863946245),(2060,140203236565127),(2064,123314344747336098625716290),(2065,262471096758649569834780794900),(2067,3911007005393234894870),(2068,999917878962077875),(2069,609133602681357510002217107588),(2073,1548385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64406d80611071 0x4c410288671812 0x215427280a30896 0xde434f82f9060e) (w 0x66a030c4b9125e 0x225c05180db8262 0x7ac0f089d510aa 0x14ae49781dd03de)) (q (w 0x1ea225cc4b9075e 0x12e228dc3790a36 0x18628d88dd00c2 0x7840c88131112d) (w 0x315403083ad03ba 0x3dcc14944b98cf6 0x315425c817100ce 0x5c6030823f0cf6))) (q (q (w 0x14ac74e817512b5 0x24fc4868955075a 0x94c14783fb00c2 0x5c446e825b12a6) (w 0xf92149c14506a6 0x1b4618827f064a 0x1841d643e58322 0x3a74491895a87f7)) (q (w 0xf94129825b12a6 0x644051892f0d26 0x237434f890d12aa 0xa4c0ee806102e2) (w 0x78444b4061851e 0x1861fd80610262 0xfec03081eb10a9 0x1fbc114828280c3)))) (q (q (q (w 0x3eea0b8c2a105fa 0x71444542838266 0x2adc2b4890a8527 0x1722150c1bb0572) (w 0x1ab419443e58912 0x1224266804a8653 0x6ec27c82a107f7 0x129c02543298652)) (q (w 0x1ad44ec84530916 0x1ce42b483e30e8e 0x6ec15c8ab709f2 0x1e62194c3290542) (w 0x13e4150832907f6 0x2441df42a18376 0x184a194c457089a 0x2d444c43fb9ce6))) (q (q (w 0x374407d828307f6 0x13845cc84bb0b36 0x724356832909ca 0x1b7c15c81bb0e8e) (w 0x2d61f185690542 0x219442281ff0c25 0x215c08588788377 0x3ed430941c99132)) (q (w 0x6ec05a86f90507 0x12ec27084e50392 0xf8c229844d00da 0x6ee2cd86ad016a) (w 0x172427c8ed31ba1 0x109c34d84970442 0x6ec3a385290806 0x28fc0bf41c98bfe))))) (q (q (q (q (w 0xf8c77e42a18c26 0x122670880fb0d5a 0x225c43b81f50541 0xf8c0e48489106a) (w 0x7262cd86ad016a 0x1a6c0fac2211449 0x226443c8403084e 0xa860e481bb016a)) (q (w 0x27c01b89031ba1 0x3ec77e442787c6 0x243c21383bf08be 0x1ab41f182b90542) (w 0x1b4c08741bb8376 0x1cb44b386470ed2 0xf8c3a38c49136e 0x3cba087c07709ee))) (q (q (w 0x43c2c485c903ea 0x3844356842711a2 0x1dc05a88791132 0x43a0fac1c90376) (w 0x192a087ce1101d6 0x43c23880410e0e 0x7d422b83e50b12 0x6ec70880771132)) (q (w 0x1ab41f182b90392 0x83448785c88083 0x374449587390126 0x104008839511f6) (w 0x1ab405a83e30e8e 0x13ec76781428083 0x10428e851f0e72 0x1ab405a83e30e8e)))) (q (q (q (w 0x24c6c8801c8083 0x13e40db83c1041a 0x147436785a70e72 0x1ab41f187470572) (w 0x1334593410f8082 0x13ec02581b70782 0x6de35683e30572 0x6ee00e84cd0cc9)) (q (w 0xf0c22687070c8d 0x6dc6e8812b077e 0x16ec0dd87470572 0x1ab4020810f0b86) (w 0x109c1c9412b87c6 0x10408785bb0256 0x11aa020c6ad07c6 0x1ce402581bb116a))) (q (q (w 0x4fc51a8dd10446 0x42435687470572 0x1722087c3e30082 0xf04226888909c2) (w 0x1ab415c83bf08ca 0x43c1f180410212 0x6ec26b8fd68257 0x22d439c874e836f)) (q (w 0xf8c0db812a8377 0x4ae35680410376 0x237a0dbc28310f1 0xfec44c885700fa) (w 0x43c05a84bb036e 0x166c6e880fb12ae 0x6ec2388fd709ca 0x222408482b90d5a)))))) (q (q (q (q (q (w 0x4ac27c83e30082 0xd84385804280fb 0x3f5c02f806b00fa 0x42415c81bb08e2) (w 0x10409584f91ba2 0x215a021c3e30d5a 0x6dc0bf81e51ce6 0x10c229806d0976)) (q (w 0x3ec4ab810f016a 0x13e4444859b1ba2 0x4ac2388fd709ca 0x10408482b90376) (w 0x12a020c3e30d5a 0x2e6a021c4fb09f2 0x2444109404b84a6 0x43e43c807d92c2))) (q (q (w 0x4ae0208561016a 0x1fd20dbcd0112bd 0x84c43b41bb8e5a 0x1042a780b512aa) (w 0x1b2c0954041800a 0xd2c32540418082 0x96c74e89768257 0x1bd438841c984a6)) (q (w 0x7d61c4884a83cb 0xa0e44581fb0525 0xa4e2ff81ad11be 0xc420e6c4e10399) (w 0xa8603b84250b0e 0x5e441681dd18ad 0x148429386988573 0x13dc03b82b901f6)))) (q (q (q (w 0x23aa188c1450a9a 0x5142e685f5135a 0xa84144886a8697 0x1a47c7884886c3) (w 0x51426783611116 0xa84435807711b2 0x2a0418843618a9a 0xa84435834b06c2)) (q (w 0x3ec0a782b88623 0x16fc25442b98a42 0x151439082b90b36 0xa84435854d09ee) (w 0xc4437d88eb00ee 0xc4437d88eb1362 0xae65ac84248543 0xa86150831191ba))) (q (q (w 0x237a1a5c2450691 0x237a1b0c2a10d96 0xe4e1c482a10016 0xfee3aa89a311d5) (w 0x1fa40f78da70309 0x5a40b3881f07da 0x154c27b82a111be 0x6161b088dd0dce)) (q (w 0xf440c283fb1bc5 0x37bc15088df0446 0x237427b81390aa6 0x6161c9869906c2) (w 0x1c5c4758d73136d 0x329c3c28a490b12 0x4e40068185123a 0xe4c34c85530a5e))))) (q (q (q (q (w 0x237427b82a111be 0x84c435418586c2 0x239446a81850543 0xd860f688ea830b) (w 0x236a1c9c61b1fed 0x316a1fdc1851b92 0x1092213c9fd1e7e 0x117e1fd88df131a)) (q (w 0xe24089837b1c39 0xe760c2839c86f7 0x367a245c2c114dd 0xe7426a8c3b0aee) (w 0x13ac0a588df0526 0x236c00188e911ba 0x2e444754293830a 0x23aa1cec6e10dd6))) (q (q (w 0x14dc47544a98dd6 0x195225ccef10f02 0xbbc26a84b90da6 0x17341ce8675150a) (w 0x16a43ab862708be 0x2e4225cc18511b6 0x277c16e85ed14b6 0xf44778857f0b62)) (q (w 0x1b4c3cf86db11d6 0x194c22f88d511ca 0x12e446f818511b6 0x19d4339841d1dae) (w 0x110a25cc7570c4e 0x12e43238649008a 0x1d5c3138673030a 0x114521869e808b)))) (q (q (q (w 0x1d5c313867504a6 0x114254837d008b 0x15647e940458d2e 0x12a63728b908887) (w 0x10e225cc04511c6 0x1fea27cc3c70982 0x2e3c27784410802 0x1b6428885091952)) (q (w 0x146e3438ef1100a 0x16c42c08b4d0f1d 0x20743ed88310a36 0x146e3b4837f071a) (w 0x32ac72d84a50ee1 0x29242d88b8b0a3b 0x1da428d8e330776 0x23941c988e90972))) (q (q (w 0x18ac0c288db11aa 0xe4e02288e308be 0x12e62f285ed08c1 0x239448e82070541) (w 0x187c0ee83ad11aa 0x177c46f855509c2 0xe4c46c845f0b9a 0x115c7e485148727)) (q (w 0x1c9c326803908a6 0x1ab41f384fd0e72 0xc147514039914e 0xebc813817d2026) (w 0x5a443581e717aa 0x12420c8543028a 0x239427f80390782 0x61446d88d5114e))))))) (q (q (q (q (q (q (w 0xe6214845f0b9a 0x235447281670541 0x1e7c2d588de8543 0xde442483b1190e) (w 0x1b412387490c5a 0x5f444580fb0226 0x117c0f3810d02f2 0x21ac3ac839311d6)) (q (w 0x10a4022818511b6 0xf9c2a083f7028a 0x37e44db82a1103e 0x1d5422f85cd0072) (w 0xd3a086c39311d6 0x6f41a4851b862e 0x2c41e887730b32 0x173434f8247008e))) (q (q (w 0x4bc29383e708be 0x207c04e814517f6 0x1d546fc89b70542 0x23ac086845f0b9a) (w 0xd22023c0390726 0xeb41a78379062e 0x2e8434f8247026a 0x434023888b03c2)) (q (w 0x1d546fc82a1103e 0x23ac01c89b7028a 0xe622f85cd0726 0xe4c01c8aef11d1) (w 0x61460588da8073 0x15742aa88df10d6 0x1bc62140478072 0x4447718bc702fa)))) (q (q (q (w 0x32a423088032046 0x23942e980470c02 0x804214845f11aa 0x1574435855511be) (w 0x11e01c818511b6 0x61446d849d1815 0x15742aa88df10d6 0xe6023845f0072)) (q (w 0xeec1648abb1955 0xe243188ac90d82 0x16a431588d511ca 0x11e46c818511b6) (w 0x174c037c1ef02a9 0x236c2d488d511ca 0x9c73240b1830a 0x14442778c0b0802))) (q (q (w 0x130427c84350882 0x4362d483c71576 0x23a434380470162 0x114471845f0c86) (w 0x61446d803911b2 0x23ac31e845f0bba 0x52c36840398726 0x236c01c88dd08be)) (q (w 0x1e7446f4045830a 0x11602288e90c86 0x237402285eb11d5 0x5d201cc45f0072) (w 0x61446d88d511ca 0x11621288d90c3a 0x11e52180530a4d 0x18c411a87d11369))))) (q (q (q (q (w 0x279438a86c11576 0x199c08c83890c56 0x14c38b8dbe80a7 0x61446d838913ca) (w 0x237c46c80390b36 0xf142024053808a 0x236c34f8d670f12 0x11401c88df0b36)) (q (w 0x207a058c053030a 0x394c76b858d0f82 0x19341ce85c5048e 0xe445486970b16) (w 0x1a7c4358045030a 0x71a097c62700a6 0x5562e3863f091a 0x1d5c3a98b0b0525))) (q (q (w 0xde40aa812f0d2e 0x212410281310162 0x166c46c8053156a 0x11401c85c711be) (w 0x1ba058c86b030a 0x434097c5d30bba 0x166c46d88d511ca 0x238c66b818507f6)) (q (w 0x236402980390162 0x11446f864311d2 0x237c46a88e5028e 0x61446d88d9008a) (w 0x14e0818b28808b 0x2c628884792045 0x10aa086c6b101fd 0xf6c6b185d31956)))) (q (q (q (w 0x2354472849d0c0a 0x10a401c859b0c56 0x29640c288db008a 0x166c33780390b36) (w 0x19fc26a41558072 0x71e5438348837b 0xa4e0aa82b911bd 0xe42e085b907a1)) (q (w 0x2922150c15511be 0xe4e01c82b98b36 0x23ac5bc891b103d 0x237c32b81a90726) (w 0x11414988dd02aa 0xf9c1ba4393923a 0x132c2a48167103e 0x17042dc82a10a2a))) (q (q (w 0x155432b81a90726 0x55446f829311ba 0xe64538039008a 0xd7c47589931491) (w 0x113c3b08c830f3e 0x351c40f809d149a 0x3fcc41481672052 0x132c2a485f30192)) (q (w 0x17042dc83d10a2a 0xe40c288a70b36 0x3692022c2070aba 0x207c26e83d10bde) (w 0x1146d8855d02ce 0x2f2064cd47040e 0x23a471c8c6f092a 0x17bc1e884770f42)))))) (q (q (q (q (q (w 0x2354224861f0b9a 0x23843118db10aba 0x23ac4ff88e30072 0x64c40f8d7b16f2) (w 0x15746a380c90b6a 0x23aa022c045040e 0x5a44f585431362 0x1162ae80450832)) (q (w 0x1ce46c584d70435 0x198c6c18c710bf6 0x1a8420b855d04d6 0x237c46a88e506c2) (w 0x4bc6e440c9808a 0x23940aac5a918c6 0x38e447188e111aa 0x11446f80390192))) (q (q (w 0x190c474818511b6 0x197a022c04511be 0x22c461c40c98dd2 0x239471c8613185e) (w 0x188c0c288db11aa 0xa4e01c88e111c6 0xa4c71c891f025d 0x32cc2e6826b11c6)) (q (w 0x80421480390b52 0x190c47481ed11d6 0x239446a818511b6 0x12e2135c04510d6) (w 0x232c1d68791103a 0x1da41d78b9105c6 0x2354472829383ce 0x61446d803911c2)))) (q (q (q (w 0x1e7c475804510d6 0xd22022c26b11be 0xc0c304426b81f6 0xb411987c90fae) (w 0x232c288897d071a 0x2f742d48f3b1ace 0x23943cd88e91ede 0xe4470833711aa)) (q (w 0x61446d804511b2 0xb41968d148543 0x25f45ee851108c2 0x2b6c7b786d50dae) (w 0x16a44748ef11492 0xcdc46a88e50c86 0x236c46c803911c2 0xb2c1634303830a))) (q (q (w 0xa8418188ea858f 0xb2e7fb82a1808a 0x23840c288cb11b5 0x1a0c2e743038072) (w 0x236401c88e11ede 0x4443fe8f2286bf 0xdd61c48bc486c3 0x14221c9c5051591)) (q (w 0xcac1c9c3930ef6 0xdd61ba832d0657 0x1444264877f0f4d 0x3c14014802d0882) (w 0x11843ec87d1101a 0x32e412e83751e4a 0x188c16588e916fa 0x236446d88d511ca))))) (q (q (q (q (w 0xe44708185066e 0xc0c022835f0542 0xa42078bae8597 0x1f443fb8f050002) (w 0x356c27684610fb2 0x126c5d7439d8e32 0x13c1a843d18882 0x8cc3e487a5009a)) (q (w 0xb241ce83d10052 0x1c642778d5b0c6e 0x236c46a88e50e3a 0x61419b88d90a52) (w 0x23a4181803911c2 0xd7c16588e30006 0x3c3408d4029808a 0x3c143e78b6f0f86))) (q (q (w 0x14240d688d50c6e 0x2384544802d066e 0x61446d835f0072 0x46a026c04511b2) (w 0x1f3c5b787c319de 0x1c6c3898b090466 0xb40d688d5009a 0xe447080291512)) (q (w 0x11446c818511b6 0x8cc3898b08809b 0xf4423087d11e0a 0x23940168f25009a) (w 0x2a24181833711aa 0x23a401c88e10052 0xd7c16588e30006 0x11446c818511b6)))) (q (q (q (w 0x1547c7811a809b 0x1efc3fc840f000e 0xec2003ce21172a 0x103a027c0cd019e) (w 0x13c5d780070002 0x1fe44068ad70992 0x67928e210fb2 0x1092003c4a10849)) (q (w 0x40038e89093e 0x2a24284804d0356 0x236c46a88e50052 0xcdc46c8529035a) (w 0x237c01c88e1030a 0xc47483030542 0x1141af82cb11c6 0x22441958bc4800f))) (q (q (w 0xcdc46d8389110e 0xd7c01c88e1030a 0xc44003c007008a 0x263c2ea83b48053) (w 0x237a01cce1f1cf2 0x1c46e80291b96 0xe1a003c18511b6 0xa0a014c50f0e3a)) (q (w 0x2d844754045800e 0x61446d879f123a 0x237a003c0071116 0x2562003c007008a) (w 0x962022c93b1342 0x245a026c9170006 0x91c1f7404f8bde 0x33e2558ef4819b)))))))) (q (q (q (q (q (q (q (w 0x61600289bb0fb9 0xc22119c31919dd 0x47412cc7e303ee 0xeb41d58bd71272) (w 0x300c23483fd15e6 0xc644044283800a 0x28544f342a1800a 0xb2e0b485291276)) (q (w 0x19fc3488ebf000d 0xc4678e8a428607 0x21ca01bc0371479 0xdba195c87b0d1a) (w 0xb940eb433785ca 0xd461e481d79696 0x39921afc6832005 0x110421c802700a2))) (q (q (w 0x1462d48abe804f 0xdbe32985a90bc1 0xe1e33a86f70cf1 0x762014c1170051) (w 0x1a08bc5ed0176 0xb844ae41d9853a 0xa76349868d000e 0xd12170c6870565)) (q (w 0x1a1dac7250e76 0x1cf41a2423f847e 0xc941a343fb8e4e 0x181c5544405824a) (w 0x8544268926881f 0x5a449342158aba 0xc0c4bb442582ce 0x151a181c97d0d06)))) (q (q (q (w 0x5a40cb805f07f6 0x80c262860a87f7 0x24443085cd1276 0x150a048c0891d02) (w 0x5a404881931c46 0x200464683388857 0x11dc70685dd0ba6 0x14215841f122e)) (q (w 0xfec4e885f712f6 0x2440c981dd0eaa 0x17346e4409182d2 0x246048828e8673) (w 0x13dc6f7846f136d 0xc1c13e441f8d32 0x1a2c12d88610442 0x1cf44bb820b0692))) (q (q (w 0x29fc1658eb70e4e 0x5cc00785f50a5a 0xfec4e881690022 0x16a404842cb8eaa) (w 0x107c4a582cb12ca 0x25ba048c28f02d2 0xb2e2d4869f0606 0x2a40d981150209)) (q (w 0xc3445180d7071e 0x118425d8861040a 0x1422d8613156a 0x1940c885a912f6) (w 0x1cf4191854b00be 0xed411082cb068a 0x1260b480490682 0x16a44bd81ef0735))))) (q (q (q (q (w 0x17742e9804913a2 0x5cc00781ef1b92 0x154c4a583390eaa 0x24450a855912ca) (w 0x1a3c0424049851e 0x1a02fc821104e 0x2d644b3406596ba 0x14a40a5866c8123)) (q (w 0x41634480848153 0x1a047c08f000d 0x59c69741158d72 0xb4a0d9c55f0006) (w 0xa6400342cb8266 0x14a46bd840e8533 0x58c50f42d38aba 0xe6e16f87d48607))) (q (q (w 0xa2c1a983f703c5 0x105c80441e382ae 0xad2145c75318e2 0x1bbc2c142b58452) (w 0x103e2528bb087f7 0x1c5c530841f8f1e 0x10e60168fe48857 0x2162224c527008e)) (q (w 0x158428c445f8ac2 0x7bc0f3887888f3 0x3d947ab8878892b 0x12ae0f78a32893f) (w 0x2154430814b10a5 0x132e0f788408993 0x137645181f31105 0x13e636a82a516f9)))) (q (q (q (w 0x11d2282c4e51f6d 0x217a23ac5ef0be6 0x11d480745199856 0x14ae0b9854d07d2) (w 0x206c3cf82931065 0x1dc41388210766 0x1922149c3bd001e 0x3bc455386d30ce2)) (q (w 0x211c4d380bc8a5b 0x8c0ee80cb191a 0x166c2d985b10c3e 0x11d43cf88330a5a) (w 0x209c14983df0d5a 0x1554270800f107a 0xecc1e1860700ee 0x8e29483bd1906))) (q (q (w 0x67436982191c65 0x67601183bd07de 0x87c413837b0d3d 0xef4419819d07d2) (w 0x6761de800f0f3e 0xf1451083f70a55 0x67400786af000e 0x208c3d08927077a)) (q (w 0x3034710421f8046 0x126c20082d7172a 0xfbc23b8beb087a 0x20f4041821f104e) (w 0x1abc34b8007001e 0xecc40d819d0cfe 0x208c2ff83bd078a 0x8643dd419d8046)))))) (q (q (q (q (q (w 0x6741f983bd001e 0x2d6441c40238046 0x8e3cf88330046 0x6763cd8b2d1065) (w 0x86641380231082 0x85c60383610a79 0x87e16486230402 0x87c08985a90a21)) (q (w 0x3dec65c8c690a32 0x206c303800f107a 0xfcc1de83c50766 0x210410c89271042) (w 0x30ea10cc8270046 0x209c0118841078a 0x3c1de42198432 0x1e6c7808832843f))) (q (q (w 0x3a0c80985328527 0x5460f481510bb2 0x87c10c8b1b0779 0x3a10cc0231082) (w 0xde4135421f9636 0x9ae2d48d670a22 0xb5e2888113001d 0x87610e85a904d6)) (q (w 0x16a410e82d70d3d 0x210464183c5104e 0x87c1de82190046 0x8e1de80231082) (w 0xb0a10cc6bb000d 0xc657421d8bea 0xb0e1028c32843f 0x164209ec13d02b5)))) (q (q (q (w 0x1a644b1415b88c6 0xd862ae859285af 0xda21dec755086d 0x1b0c72d43698e9a) (w 0xfce34f899a87df 0x2dea21bc023118d 0x1a6429744758dca 0x3be07880ee8937)) (q (w 0x32aa078c3b90b09 0x1d4c1c343b98d86 0x14662d48b94870f 0xf42121c2050485) (w 0xb1465543d18d1a 0x14ae3118c06858b 0x1a1adc35b000d 0x8e4003430f861e))) (q (q (w 0x14b635980068473 0x1a297c6bd000d 0x1a7400345338d5e 0x14fe35a80068a6f) (w 0x1a2a4c6a3000d 0xc4c00345738d52 0xc2e18580068627 0x1a050c0a1000d)) (q (w 0x29c00340a5814a 0x26e04d8006814f 0x1a04bc097000d 0x24c003408b8116) (w 0x8f611e80068127 0x1a132c265000d 0x9a4003426784ce 0x8ee11d800684d3))))) (q (q (q (q (w 0x1a120c241000d 0xa1c003409f813e 0xd561aa8006850f 0x1a1abc357000d) (w 0xa6c0034295852a 0x1e14b80068537 0x277a136c27104d9 0x9c4126429784e2)) (q (w 0x9261388248849b 0xd8a127c271049d 0x77c3dd427184e2 0xc7c79441df9e12) (w 0xd8e1a9834d02b2 0xaee1e083bf0575 0xd4c4c681450909 0x20cc3aa82ba890b))) (q (q (w 0x20f412d846b090a 0x39ec4c688328577 0xf041df8dc91082 0x15de56c883e890b) (w 0x3724265845b025d 0x15dc2ac8ea90b52 0x11941d9881b04b6 0x208c41e846b08e2)) (q (w 0x14cc34b88270576 0x2f3a2bfc67f0d5a 0x26fc41e45818b3e 0x15da2c2c5330d2e) (w 0x15fc12d85850dce 0x8c2998697107a 0x15fe2aa8b368aef 0x161634f823f0c99)))) (q (q (q (w 0x18322c3c55b1301 0x184c260858b825e 0x291c4198e1b107a 0x7bc1df83b31036) (w 0x15640b5458d886e 0x1d5410e8e7b0a82 0x5d4413421d8a52 0x20cc71986690bd2)) (q (w 0x21043d08927043a 0xefc1d9881b0b1a 0x11ac23884650782 0x8c34f86470da6) (w 0x9222c6c5770786 0x1eb4326824985aa 0x92432342d58e82 0x156441f42498c9a))) (q (q (w 0xaec26a837b1082 0x1d1c41384290ca6 0x8c2bb858d0492 0xdf441942bb8786) (w 0x20f470d837b8ce6 0x163412487210576 0x15dc1df80230786 0x20fc0a28dba8577)) (q (w 0x21042e68ddb0a4e 0x16141df89a3131a 0xaec1e180230aee 0x12dc26a882686fb) (w 0x8c2bb8585077e 0x1214413458d8786 0x12162e685530a72 0x16342428d770a8d))))))) (q (q (q (q (q (q (w 0xf0c01185850eaa 0x15dc15d821d1d52 0x119423584710782 0xefc70d883d0d0e) (w 0x18342cd8766890b 0x209c5f385cd01f6 0x5ac0a381e90a96 0x8747548485107e)) (q (w 0xf0401183b31036 0x1d54235847108ca 0x3b440bc416b877e 0x200c29280fb02fe) (w 0x1834747859b0b3e 0x1d642be874705ca 0x12160f485ff0852 0x206c242879b124d))) (q (q (w 0x121641f80230766 0x262407d87ff104d 0x12142a3814502f2 0x16141df87550782) (w 0x7a41e180230aee 0x5ac4194485907e 0x209a292c37d02d7 0x152c10f81451312)) (q (w 0x1d4423583c1077e 0x173424285fc8a73 0x7a429289270a72 0x10a42358471107e) (w 0x8c2bb85850bfe 0xd6c3b244858786 0x14963a087510abe 0x149449389a302d5)))) (q (q (q (w 0xaec242416b8aee 0x1a4c6ed8584890b 0x15dc01183c3090a 0x1d5c1bd457d907e) (w 0x20ca1bdc3c31c36 0x20f4343837d043a 0x11941e083bf06f6 0x1a4c15d421d8aee)) (q (w 0x87610e884086f7 0x155c754437d8afa 0x208c020857f104e 0x8c1d9881b06fa) (w 0x11ac2388465077e 0x14e21bec83f0aee 0x7a43458585064e 0x3aa4026883f090a))) (q (q (w 0x119423584710f42 0xf0c3d685871046 0x8c1df8577124e 0x3fc16a8524809b) (w 0x8c1e18927009a 0x10dc54a404d8aee 0x157475484cb0652 0x8c15d88230afe)) (q (w 0x11ac2388465077e 0xaee026837d0aee 0x3aa463881ed1065 0x1a244118bb9107a) (w 0xecc40d82bb0d26 0x11ac23884650786 0x173473742bb809a 0x141481585a9108e))))) (q (q (q (q (w 0x8c2bf855d1d52 0x11ac2388465077e 0x1c84026837d0aee 0x208a16ac747104e) (w 0xaec12482d506f6 0x1342bb80230786 0xdf40b5821c8493 0x114a0b5c249009a)) (q (w 0x208c10ec55d014e 0x1341be824902d6 0x1361df80230aee 0x151a05cc0b91479) (w 0x209c05c87211526 0xf041df8023182a 0xf04549854a8173 0x208c10c821d107e))) (q (q (w 0x14f20b5c023077e 0x20cc0a98be11daa 0x17340b5875502fa 0x209c25f84c31966) (w 0x1b4052854f108e 0x184c25d8451089a 0x13441083b31036 0x11ac238857f1d52)) (q (w 0x86410e883f08ca 0x54e01183bf1046 0x5ae10c80a518f1 0x113403684bb0171) (w 0x16a4413854f08a6 0x5ac42381ff02a6 0x15fc754821d107e 0xefc01188230432)))) (q (q (q (w 0x2e6235847108ca 0x20ca0a9c2b1080d 0xecc40d81750f3e 0x1b943c741ff8172) (w 0x29c10c84528493 0x14cc3a3864c8563 0xb560b9800e8577 0xc9e1108b130471)) (q (w 0x3272194c7eb1be1 0x93c158437b8ea6 0xdf605a85690dbe 0x1a0405c80851071) (w 0x1352127c821049e 0x209c214824f0d5a 0x8c1e083bf06fa 0x8fc0828838849f))) (q (q (w 0xce42a04105809a 0x21441c87550aba 0x41441086810673 0x8c1be8827049e) (w 0xefc1bd883d0782 0xf0419c41058786 0x1614410424f877e 0x93c33f86810d12)) (q (w 0xefc1bd883d0046 0x1c1c228424f8786 0x1a2441080a70c96 0x20f4011867f0d02) (w 0x4141e183bf06f6 0x20e44df80b8820b 0x10a41278105010a 0xf0c1df837b107a)))))) (q (q (q (q (q (w 0x1b7c4df82b0820b 0x20f408288270ad2 0xf041e1802306f6 0x308c3ed4105877e) (w 0x10e407085af0f56 0x29bc5058231045e 0x27f40c6825c81c3 0x307c41c876b0aa6)) (q (w 0x206c1d98b650e3e 0x93e34386230792 0x2b2408ec5af0239 0x384127433981ca) (w 0x3ec117881b0766 0x282c53782310672 0x1a1c31183191016 0x1982070c1730a06))) (q (q (w 0xe240708eb904be 0x210408288230d0e 0x2c8441c424f8c46 0x93c2ba825f8dce) (w 0x93e42083c10046 0xce63608a6d0669 0x191c11086d30651 0x8c3a385330576)) (q (w 0x189441e42bb8786 0x1e8c1df83c3049e 0x17fc15d88210eb2 0x9241c480e08653) (w 0x20f412788330ed2 0x38615d88210bfe 0x38607085490651 0x2102124c5690561)))) (q (q (q (w 0x92441180e102a6 0x38616a8023077e 0x1a4c41080411045 0xe8441041538d1e) (w 0x154c0078389009a 0x3840a981731072 0x309408e88408493 0x1c7418e8565005e)) (q (w 0xe844578e01066a 0x140c0b9822908e6 0x18c453681f4823b 0xce4110864f0da6) (w 0xf0408e88210e8e 0xf0c011800f0712 0x924070815302e6 0x20cc25d8afc81c3))) (q (q (w 0x54e1778296823b 0x23c4420859b04bd 0x3c1e085230aca 0x38409c869902e6) (w 0x80c21740e18046 0x2e442388331072 0x8c214816b020a 0x5ae0b9800f077e)) (q (w 0x208a101c5330b09 0x209c420816b111a 0x80c410835501c2 0x2e20b5c0230786) (w 0x209c0b5800910da 0x11ac238846501c2 0x20841aa8173001e 0x5ae01183c30406))))) (q (q (q (q (w 0x16a442081ff0011 0x1194070882702d6 0x5cc007846b08e2 0x208c0ba883282d7) (w 0x36d473a85050f3e 0x8c40d83b30ab2 0x11c423283bf104e 0x20e40b9800f08d6)) (q (w 0x3840bac62b00be 0x1f1401341ff82d6 0x8ac072838f0236 0x3c9c5628a791ace) (w 0x232c2d483cb12fa 0x14144eb884681cb 0x210407288230aba 0x1a3c02f883903fe))) (q (q (w 0x8c40d83b30c56 0x3c1df80e1104e 0x20ca02fc16b02e6 0x20f43698e1b1de2) (w 0x16a433f86890c8e 0x2441c8841010a 0x17c410869f009a 0x1194238846b02d6)) (q (w 0xf0c011800f077e 0x17e070882702e6 0x268c4198ab10209 0x46e34486931046) (w 0x5ae41c800f0099 0x209c0b9811b010a 0x5aa08dc82101c2 0x208408d88410296)))) (q (q (q (w 0x46e070882702e6 0x5ae4d885f51065 0x5d607081750235 0x2a64360824b1485) (w 0x8a40ba88410b52 0x384413881b0236 0xcb4562411b80be 0xf2c2d4897d1ace)) (q (w 0x2e402688210d1a 0x41408e8450809b 0x8c3468823014e 0x21433f85a9077e) (w 0x46c16a804d1072 0x2e6070882700be 0x19fc05c84d51041 0x209c0268839010a))) (q (q (w 0x46c16a805f01c2 0x5ac6bb8542809b 0x13442080090ab2 0xefc232847108d6) (w 0x136070805f05aa 0x1194483819d104d 0x3c23880230782 0x249c3d0884102e6)) (q (w 0xefc3394023809a 0x20cc1e186eb16e6 0x1eec41f404d8a92 0xb9202fc3890046) (w 0x2e6204815103d2 0xcbc623871d1849 0x2e62d680b881c3 0x2102082c7530099))))))))) (q (q (q (q (q (q (q (q (w 0x8c41f87a10526 0x10dc523411b924e 0x1e843cd88411066 0x249c08d883900be) (w 0x47661486508237 0x20fc40d83b30425 0xb9c21541518046 0x5ae1a78353063e)) (q (w 0x14ac69487ab17fd 0x416082883282eb 0x1da43c78b0902d5 0xc4c1048b8282d7) (w 0x7fe2708996833b 0x137a101c6990691 0x11142a2422b8626 0xc4b942498a96))) (q (q (w 0xc3c0ec424b92f6 0xc3c18582be849f 0x24ec50a8a9c84bf 0x11b42318529119a) (w 0x29c10c84548527 0x13e2f9804e8563 0xaee36d83e90c95 0x16606e805901b1)) (q (w 0x542173c3170405 0xb411a42ef811e 0xe0418d82fd0662 0x147a155c7cb0556) (w 0x3aa4420858901d6 0x135c2668093013e 0x3aa2075c44d08a6 0x42442042fd8cc6)))) (q (q (q (w 0x2b0c6cc430f8fc2 0x28d41118ea8863b 0x172a194c699027e 0x270418e86630b76) (w 0xce61c483a0865b 0x6842cb437d8d1e 0x2d5c7aa83a28743 0x16ec2fc87730446)) (q (w 0x267a1d1c133077a 0xfdc0a2895f0d0e 0x3aa44ce8de3037e 0x13dc49882530746) (w 0xde41a043a38eaa 0xeb41aa823d0767 0x1a1c15984ab142e 0x12c41fc895f164a))) (q (q (w 0x378c0df83f7094e 0x1d5427b8931133a 0x250443c894f0266 0x25741be8548877f) (w 0x3a7416b87250cea 0xef42dd82230dd6 0x13dc1d183bf1d52 0x21e44a781330eaa)) (q (w 0xdf434c43a39282 0x13dc6f7874712ba 0x97c38843bf8266 0x126402685490742) (w 0x1363aa878b0dd6 0x13457c81dd142d 0xfe45208f87077e 0x4f43a386990a3e))))) (q (q (q (q (w 0x118c2338def0b86 0x1d5427b88bd0746 0x250443c894f0266 0x4f62968524809b) (w 0xe8e0cb8a071749 0x145475485fb0a85 0x46a1dfc5f7117a 0x284427f809f0126)) (q (w 0xfa428f411b8a8e 0x28e444c43c18b86 0x1a3c70d895c8787 0x19da1f4c00312ca) (w 0x83a203c41b04d2 0x106e0cb81950142 0x115c59a849101ad 0x118c10c83130536))) (q (q (w 0x66410780d789b2 0x7621dfc0a7077e 0x34ac6a7442b8626 0x189c1208af0885f) (w 0xf9422744378a6e 0x198c75483dd1112 0x12b2222c9c109ee 0xc9465384170c52)) (q (w 0x1fc450288710082 0x1a643a784450832 0x111627b8755117a 0x353c2a08fb301d5) (w 0x270427b87550cc6 0x111c17e40eb8432 0x353a17ec9c107ba 0xbf4187841900b6)))) (q (q (q (w 0x1d9202dc755088a 0x295217ec52f06ae 0x2262187c3df0d5a 0xfb437343df9c16) (w 0x1116532823687db 0xd02223c23f1049 0xbf2226c135047a 0x13fc50242fd8d2a)) (q (w 0x10be27b842e889f 0xd1a01bc03b006d 0xd543a58325047e 0x104498403b8d32) (w 0x118e08a8b1088a3 0x66a223c52d088d 0x3cf414c44658136 0x1e6c048446783b2))) (q (q (w 0x3ec09983de8123 0x4c459e89408267 0x27d21efc0fb0272 0xa72018c031005e) (w 0x24c40a88b1307be 0x23c053809b0442 0x2444b2829b052a 0x1a34717429d8cfe)) (q (w 0x1c05389310d0e 0xa741aa8b130442 0x259c04889650cfe 0x1c94664429d96b2) (w 0x54427d8e9d070e 0x1fcc0c6803c870f 0xff43d9843f087a 0x37c1c3895f08d2)))))) (q (q (q (q (q (w 0x26c0c7893102a2 0x1c036808f014e 0xe245ac89671222 0x2144a083190266) (w 0x60c0168221053a 0x259429483551626 0x2524141403d8122 0x1524498895d12be)) (q (w 0xb401e82190a66 0xe2418c8b130306 0xa74042817306aa 0x257a01ec09112ca) (w 0x8642a489311f5e 0x3e1c37987108267 0xdb447882bf1482 0x8e40c480f90382))) (q (q (w 0xec19288f5047e 0x1ef40a88b1309f6 0x23c053809b0442 0xf4099829b052a) (w 0x22f414e80851282 0x2d644b3809112ca 0x12ac1d7403d8096 0xf418982f90097)) (q (w 0x360c7d08930807b 0xc7c1298b0907ae 0xd3c1a989ab0e36 0x2f9429883f717ae) (w 0x2d644b389611222 0x3c4c5394091807a 0x257c0b1809081f3 0x365a048c03d1192)))) (q (q (q (w 0x2e6c099c25304b6 0x2d644b3809112ba 0x14bc575403d807a 0x25e04b842a8123) (w 0x62636b822f0c71 0x257c4f6868708a1 0x8643758406831b 0xafc11c81d88383)) (q (w 0xc0a02ec26500ba 0x53c4fd422f8bb2 0x1524133889e8507 0xc0e12d8abc853b) (w 0xdb604083071db9 0xe1e299823f0c95 0xf7e48d81a902a1 0x101e7c586db070d))) (q (q (w 0x54202ec05d0529 0x5e010801d002e 0x1b74625401d899e 0x26c02f40218476) (w 0xf44a7405f811e 0x10ae10b89fc8477 0x77e002814f03bd 0x10f618980a103b1)) (q (w 0x223a097c12f1269 0x319c44e8969047e 0x30f43ef82dd075e 0x4ba21fc355000a) (w 0xeb41c7843f111a 0x18346328c19093a 0x16a41ed8d630c26 0x1416a8a1706aa))))) (q (q (q (q (w 0xd041e288f8825f 0xb56299823f07e6 0xe1e36983c5070d 0x4ba21fc86d12a1) (w 0xe1c288412f83de 0xd5416a80fb00a2 0x19fc7bf85a909aa 0x125450b412f825e)) (q (w 0x21ea228c12f05ab 0x3c9c79287b7070e 0x16a460c887d00de 0xf6c60c80050aae) (w 0x16a4309860d093a 0x4440ba8480870f 0x40679287b70202 0x24d4439806f2046))) (q (q (w 0x184c306849d070e 0x306400283db1ac6 0x4bc22884950b52 0x5d60de8f7e8223) (w 0x2b04135843308f9 0xbfc16f834d062e 0x127461e87df075e 0x18341ed8d630c26)) (q (w 0x16a460c8c651aea 0x8fc34f8fd1037b 0x4447bf8f7d02ea 0x26c0a84111825e) (w 0xc2c02e81d9025f 0x14cc098888f1332 0x8fc1aa869f080a 0x9ae4d483ac82eb)))) (q (q (q (w 0xbfe230881d0759 0x167c6328d6306a1 0x188c694821705fe 0xcfc13581751286) (w 0x1a1c4848947116e 0x24b44a28e4503de 0x1b2c49f43518222 0x8044a381de870f)) (q (w 0x446088835110ea 0xa821a8c4bd09e9 0x18ac150ca4304c2 0x11460c181070712) (w 0x25741e5837506bd 0x2262228cb1308a2 0x11b645e8175038a 0x188c694825d05fd))) (q (q (w 0x25741e588cb1e4e 0x1a1c4b0891108da 0x22f40ba83c285ff 0xeac0f5830888db) (w 0x118444787e705ba 0x97436b82210efe 0xd7c6ad886d1132 0xf2c4658f270c46)) (q (w 0xbfc236895d1226 0x2584488845106aa 0x43c4af8687117a 0x44608889411262) (w 0x18212ec1e703bd 0x1e7c08842ff86aa 0x40c3e680e28223 0xe241d580470582))))))) (q (q (q (q (q (q (w 0x1cc5ef40e39626 0x53478482a700f2 0x2f64002821309d2 0x5400d815080e7) (w 0x25cc12e4015803e 0x57c130899e8037 0x25cc2ab401f8802 0x300c071818280f3)) (q (w 0xc640028e4512be 0x40e6ff887881c7 0x8d2071c79f01c5 0xb2431a83d907fe) (w 0x262c19a8bc50b62 0x44c1c48aa703ea 0x3140ee83ac8227 0x35dc3ac8a0b01f6))) (q (q (w 0x3c8443a40c58712 0x4444a080c5029b 0x322062c79f01c6 0x44c43c40c99076) (w 0x38e2148e450476 0x44e3cf80c50222 0x7d644a81fb04d5 0x31408989b3127d)) (q (w 0x119c11e8150818b 0x44e1aa816902ce 0x358c058810100dd 0x1be659849d1952) (w 0xee2058c239049d 0x358c028849d1aca 0x3ec1ed860d0c26 0x44c0cc819703ba)))) (q (q (q (w 0x14053855d06aa 0xf6c2c540518b52 0x12542d48c19000a 0x97410c805110fa) (w 0x26da028c5a91832 0x44c2268543089e 0x406053855d06aa 0x2ffc3ef87f90191)) (q (w 0x40443e86231a52 0x173424e83ad06f2 0x10a430686131ac6 0x16a46328c19010a) (w 0x32610c878b001e 0x15741aa81130331 0x77424a8101814e 0x97402882190192))) (q (q (w 0x21e2028c5a91832 0x258423680c984ba 0x65c09883be83f7 0x29c2ae83550226) (w 0x1444b080c90432 0x2e8a028c0c50222 0xa6c110825306ce 0x167417c83ad03b2)) (q (w 0x85c042890d14be 0x188c1aa894f1a52 0x254c04282ff12a2 0x31405381ef010a) (w 0x2140288219129e 0x1bc60540c98222 0x32443b82010b52 0x254c4aa890d129e))))) (q (q (q (q (w 0x214088842900a2 0x11542dc80be80a3 0x138c05280cb0412 0x71a037c555002a) (w 0x192c32483c50e76 0x32636980bf8d3e 0x36a028c79f00a1 0x44c0cb40cb840e)) (q (w 0x29c2ae83550262 0x71e24a81bc81b7 0x3de4340823f0d3e 0x19fc06d887910fa) (w 0x36e062811100a2 0x139406b85150561 0x40408985f7041e 0x35e053855d06aa))) (q (q (w 0x35c24f81c510c9 0x3c028867f01b6 0x7ea007c0c50222 0x35e11f869f037a) (w 0x35c4f6896b0aad 0x27b206bc173092a 0x35c315868100f2 0x3c0628051000a)) (q (w 0x16a45648d9e801f 0x3e3cf800e80f3 0x223c14c826508cd 0x4aa06bc0a706aa) (w 0x254206dcacb078a 0x71c43c41018d02 0x18ac11f869f02ea 0xbc01c4113802a)))) (q (q (q (w 0x4ae13a8c3b1c3e 0x27b4095810112a5 0x8040de4101800a 0x1a7c089807d038b) (w 0x10a4080862b047e 0x1440628111035a 0xde406d4113801e 0x1dd412f83230686)) (q (w 0x29c11d835503b2 0x71e34f823f002a 0x21a0dec1bd10f1 0x7144b0894f0bc6) (w 0x1a7c0e3849f037a 0x1433f862b047e 0x27b421a8100810f 0x4440898429010e))) (q (q (w 0x21e0078051018a 0x254417f821300c5 0x1d7c4aa890d0d02 0x14400780870296) (w 0x8a007c0c50222 0x65c11e816902ce 0x15741aa813101ae 0x84c43a4051814e)) (q (w 0x24244a38051010f 0x44406288b70432 0x3c4a081f5001e 0xd5406540518f3e) (w 0x250206bc56d014e 0x146028800f070e 0x1ae14c806b08cd 0x8fc4a186811971)))))) (q (q (q (q (q (w 0xac41e2806b0442 0x144270856d16a2 0x29c10c800f128a 0x14606283550222) (w 0x3c02880f310e9 0x1461bc80c8801f 0x19d433c842105e9 0x34940fe40c5966a)) (q (w 0x297c00582df008e 0x21e2064ca4303de 0xf9c16940f38476 0x105c2b980a7043a) (w 0x3a72080cb7704d2 0x221a088c00f1606 0x25741e5868d0726 0x2c4c0c18e451262))) (q (q (w 0x44608883890632 0x1bac0888b030b05 0x3fc41694113801e 0x1524053855d0436) (w 0x105c37585830382 0x4420decc710e72 0x38e3cf811301c6 0x193436983c51321)) (q (w 0x189c11f869f0c92 0xafc19183468223 0x8fc34f829d1c2e 0x152400a86270706) (w 0x71619183428227 0x2172088c5370221 0x358c16287dd1582 0x297c19b82e507b6)))) (q (q (q (w 0x1449981ef0b3a 0x184a0e3c5a918ca 0x167452f85dd1782 0x22340f781fb9b92) (w 0x319400281c71196 0x306408883550b52 0x12f401341c78b52 0x359c277839d071e)) (q (w 0xf2c54d8a79158a 0x16a4439887b0d1a 0x3064002855683fb 0x71c0fe42178b52) (w 0x44400285290ca6 0x7ea0e3c5a91832 0x232c2d48005092a 0x71c21481bd10f6))) (q (q (w 0x44460c8c65042e 0x71e00780e30b52 0x7f61298ad910f1 0x3c0718e9d08da) (w 0x99c36683b4843b 0x15243758d0917ea 0xc2c133829a846b 0x6843e0424f8a92)) (q (w 0x223c15f823d020a 0x2ebc03680b1049e 0x4c411a83f70842 0x1e2c1aa89131132) (w 0x84c43c40b18a92 0x8744ae80b1049f 0x38c4b080051262 0x2c60e38015001e))))) (q (q (q (q (w 0x2c42c181bd03f9 0x2c600786eb038e 0x71e73c82cf0071 0x24ba095c4350255) (w 0x326c30941fd887e 0x2140028433085a 0x18cc1c78788843b 0x2acc10e8933038e)) (q (w 0x140428c3b1c3e 0x283443b41c78b52 0x4440e3821703fa 0x232c0fd41c78b52) (w 0x3064002895103de 0x7ee21485a918ca 0x10a40fd80050255 0x2c40718111038e))) (q (q (w 0x3ca071c5a9001e 0x1524071894f03c6 0x2c63cf800f0162 0x60c58981730891) (w 0x2c44a081f5035a 0x1e7c0588941029a 0x59c1d082be81c7 0x41411c829d09fe)) (q (w 0xd542268341076a 0x8d421090330262 0x1e7c4a083550262 0x54007875301c6) (w 0x251c04380b10f16 0x1e7c4a081f51212 0x2c44a083870162 0x81468640878f3e)))) (q (q (q (w 0xe043b689e48163 0x416770834881c7 0x44634f83990695 0x2a92095c7031c2d) (w 0x13bc38f414d8646 0xcfc0eb41ad8642 0x16a47468d66838f 0x2e14112840a83f7)) (q (w 0x96c4558cbb0c46 0xac670851083fb 0x253c71680f28057 0x25741f48de707ee) (w 0x1a4c347895f1262 0x1cd210bc0870d12 0xd4c37083f7028a 0x1d5412d83030566))) (q (q (w 0x6ac099895c843b 0x4c4138413384fa 0x4cc11083490686 0x1c8c39b8c711262) (w 0x257c3758b570376 0x1d6452f8899043a 0xeac1c7838906f2 0xf5c54b4133810e)) (q (w 0xa440af81591d86 0x4c4058859b0056 0x5cc52f89611132 0x17e424a84ab002e) (w 0xe3c1bf81330bf6 0xebc1d583790712 0xf5a099c005010e 0x1452180e301a2)))))))) (q (q (q (q (q (q (w 0x54a068c5a91832 0x412071ce9d2032 0xfdc0a283170442 0xacc1a9834d04fa) (w 0x564148410584b6 0x24c416e81b5030a 0xfe41b8882f057e 0x25841bc8ad50396)) (q (w 0x3994562893082a7 0x5140ac815f105e 0x54c2cd802b0522 0x4144af80e312ba) (w 0x12c56784950262 0x4cc3aa80150426 0xde41d781dd000a 0x22641bf838912c2))) (q (q (w 0x297c04383ab071e 0x253a015c1330f2e 0xae042802b14be 0x1e7c015838d0755) (w 0x2b0473183ee8057 0xac52f82168097 0x4165bc83de8057 0x30f2015c79f0055)) (q (w 0xf6c3098165097a 0x204c41581fb0752 0x31943ee87af0fbe 0x592099cd750b52) (w 0x89c068415383de 0x54a068c5a9186e 0x18ac46588d301ca 0x319453981331026)))) (q (q (q (w 0x214002830705f6 0x3962d48c371832 0x346043802b01a2 0x1c5c38e831f0095) (w 0xd34251831f1e7e 0x258400283030566 0x12e1808c6704b6 0x32ec0fe8f271001)) (q (w 0x319c07c804b1196 0x3444b0895f04b6 0x21c002802b0f16 0xc1c17d81328097) (w 0x25cc099c5a9186e 0x21c01586890d1e 0xf42025c04b042e 0x25f4793828504f6))) (q (q (w 0x54e46582fb0796 0x2d5a0b2c16f010d 0x1b6c00b87730bf2 0x1bac1c580e30caa) (w 0x3e41e88800830b 0x6d61e5827304f6 0x41e882770699 0x6ac31d8b490e36)) (q (w 0x21432983cb036a 0x168c46589611222 0x5ec3ed40018b66 0x18dc639827b0a0e) (w 0x95c43c86d30c72 0x139431089bd0e22 0x449886a118e2 0x258448886eb05f2))))) (q (q (q (q (w 0xc1c42b830105f6 0x5940c2895d0056 0x21c0258085129e 0x2f1c54f400181a2) (w 0x1c4412b88790da6 0x13941298621137a 0x24c4350858318e2 0x463281530fb6)) (q (w 0x215c0b2818512ba 0x253c18382fb0602 0x214068891112c2 0x1bac01582f9010e) (w 0x306409940018096 0xac000868f0b52 0x1e7c0008217010e 0xae17d81c68003))) (q (q (w 0x2e2c4968a5f03de 0x51438b831f105e 0x275c1a9834d10a6 0x96c4848947002a) (w 0x12e000808703ea 0x40258ad910e9 0x131a025c08704b6 0x204c251831f03ae)) (q (w 0xacc1a686111d1e 0xbec18080f90606 0x173452f81ef060e 0x448489470096) (w 0x25144a0808704b6 0x44a083870002 0x34611480e08097 0xaa070c55d0515)))) (q (q (q (w 0xae52f8c8d180a 0x384496815383de 0x217c43a8909128e 0x594025893f030a) (w 0x38600080871282 0xeb442983790161 0x7bc6da80170b36 0x17342fd85f914b2)) (q (w 0x217c43a813101c2 0x250449f81f5030a 0x594043804b0002 0x1e7c00089410d96) (w 0x250c6f383868097 0x2514349892d0d1e 0x4043804b0d12 0x6000879f1282))) (q (q (w 0xfdc2188a93135d 0x1d542a98d788097 0xb54043c00109ee 0x70c01b819a81c3) (w 0x12342e4828d02a2 0xd541de8df90076 0x154c373800d0272 0x59634c84f70eaa)) (q (w 0x32346928c67038d 0x3f3c24a887f14be 0x3840b2887310fa 0x2262070c001000a) (w 0x594026817b976e 0x140c07088790aa6 0x1a070c5290002 0x75a0b2c23f0a66)))))) (q (q (w 0x323419f8d291902 0x31440258fde8357 0x140c0be817f1ffa 0x5fe00084f70eaa) (w 0xaa41518073126d 0x386070825d00e7 0x27c29f824103b1 0x6d6057822a813f)) (q (w 0xcb45028a190a29 0x544e0854f063a 0x6ec722817a8377 0x1d54070854f0a82) (w 0xbdc00109ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(1,2040039),(2,67),(3,8560081975006121230376),(4,68010121097625910757654649),(5,794684),(6,990910129816936500),(7,1148544363044741160),(9,10201784453),(10,163),(11,14631420108),(13,15435874329),(14,123709689569484),(15,57181517455367),(16,1040457422299570216),(17,84122438516868),(19,2109568691251464584298080327868434),(20,414377899526103069),(21,3911146632926883815456),(24,4630945797),(25,139649050722388),(26,7674638256168252850309),(27,9002984003701568512133),(28,20106541052833911133917060327675232260),(29,534854479650565519360508985384),(30,123155570753623),(32,15369674953),(33,117112150016204),(34,74961296923356459604623382),(35,434183),(36,5172628524015820398903995317010484),(37,5172564159296240149042029454950425),(38,42373686160245960478071451927922245656),(39,9150598493086072537208),(40,574473395282612384192801513524),(41,8052379083746471807875246555832326),(43,391859349217312793),(44,7674638256168252833927),(45,5172569111358703126988606445191220),(46,4705979597358883394684320961953832),(47,689131016530862120),(48,8449572657244570042420),(49,68009973514660070887989272),(50,9187586560124268249128),(52,68010268680586249578455185),(53,70126183936239890450153512),(55,574472188497092523602652307496),(56,3837359658831538552840),(57,109958343753753),(59,123709488275657),(60,53332018692116),(62,15033171993),(63,436889297707253777),(66,66527433515093),(67,9408839394916916207669),(69,79723788034088),(70,136903559741526),(71,84121834545192),(72,9187586551327168593960),(73,110510113611816),(75,8560118002702353473576),(76,332153976198160758330770122894113783742612),(77,84121834528808),(79,8449514110450958114856),(80,84122371432488),(82,110510650499112),(83,110511187370024),(84,1144050659894157397),(88,66498484090637877402304657),(90,125908377215129),(91,1031445275377049801),(92,3911146643923409584153),(94,4685936907269716787244),(95,584377824689692690899568074804),(96,62871780364736985262334088),(98,74357498236005668642996367),(99,126457260597391),(100,477437642104283176),(101,68010047175511386971242548),(102,69218825511269061469970484),(103,9076843046387410673871),(104,2109620688964945342841769637093417),(105,4949472509238775234883043886080148),(107,8301940143016330559528),(109,8560320664682027982908),(112,631418941535313043726177083432),(113,1148544913941979177),(114,36573843403005760710778921),(116,4685936907269716729900),(117,5172569111358703126988609263763496),(118,61964717119177838510112915),(119,609140252142318316026823090323),(120,262472003489934794403223273493),(121,123159664394264),(122,571997517233665424539738456211),(123,8449622214436684669076),(124,1819512526862622758),(126,122406174390864112454410261),(127,1121523864993734708),(128,8523427204579470811176),(129,1008889885857849397),(130,9408870925616027345049),(132,972894630654926900),(133,238706724847099912),(134,9187509991233014669364),(135,15033630816),(136,8449410521610939695156),(137,609136323244053498928696819752),(138,16712015912),(139,572000585533046801),(141,40878466924269294577489390548217167912),(142,314473646126955815360006520848),(143,66497266479428222669914165),(144,963886877013450836),(146,84122639949876),(148,86321663205428),(149,40546159957508599751792619730750316596),(150,117107988783156),(151,689131016531525672),(152,86321931657268),(153,3911160156921180594217),(154,84122639835188),(156,117108257234996),(157,86321663090740),(158,1121522215726293032),(159,117108525670452),(160,117107988668468),(161,5756068780064155664437),(163,3911146639524423548953),(165,123703179010133),(166,74357940935341591244529716),(168,9798992004),(169,477434891714707497),(170,32040371606481298183069762),(173,1040457422635442381),(176,8523259949),(178,8449401510561984184360),(181,69825834295318),(182,1040455223410761924),(183,434217),(184,1639361395613409321),(186,8449338455220539523112),(187,1121517267924459716),(189,631418941535313043720874926120),(191,23295158020341244393034620891927875833280489127942),(192,1112490274037334068),(193,434196),(194,77077544427637190095700009),(196,468429893160837165),(198,8486511197329034125408),(206,8301741978034784763944),(211,9150598488138068492316),(212,8449622213886123122823),(213,2150192940648814958304478691205152),(214,67076786659347),(215,136901614076057),(216,1099008066954502340),(217,1121514518138265747),(218,7563885732482690121768),(219,1035951066040311833),(221,9408807868623234850973),(222,9408879927316784029736),(223,9408879927867479834831),(224,1148544912062472232),(226,9002857887516893413428),(228,9408956496201593987111),(230,8302034749398053027997),(232,4501275802401721557015),(235,2150175601326982523293919311396896),(236,8560118009300698333224),(239,7113801753),(241,1148545463831158809),(242,8707908152267560583343),(246,69826102698050),(248,1040457423105220809),(252,10537345173),(255,8560329705424642711688),(257,7859159749997756579892),(262,1099004218328064201),(264,7933005263191407755399),(265,7114080281),(266,5030569956677818536771427964485684),(268,15638011944),(269,574474001627545014367587459225),(271,9187478466036428816584),(273,9002997515050206601364),(279,6510272550),(281,3556941843),(283,8191327264452173946921),(284,95118829191208),(285,123159664861280),(286,90718635196456),(287,125905154768936),(289,4381522934052627903213456376086673),(290,125905692565556),(291,125905155432500),(292,74357129229057803381416086),(293,8053940326),(294,1026915284114505769),(295,1008889886529028162),(296,139652339056737),(299,3837377684775725506565),(300,119685464129957286631448605),(302,868377),(303,102266460979240),(305,74357940935334443680751763),(306,96218475716648),(307,127005338427432),(310,126455045472297),(311,126455515504777),(312,136351858229289),(314,544985588530061384),(321,53331213230105),(323,101716034101288),(324,237593),(327,117658012811350),(328,477405752508727300),(329,614085362801569509209841533000),(330,8560118009300832780328),(331,95668719894569),(332,8560118003803140194344),(334,1108012517094187048),(336,3800479672135810613266),(338,8187912261),(341,118780872937270045722378280),(343,14610042008051426590753),(344,7969930299079226761256),(345,57181517430825),(346,486445941139087401),(347,990910679572701236),(348,14832099388),(349,1044961021927202980),(350,8117288054694178029600),(351,102266259734690),(353,7969700589106730508421),(355,468429891147636781),(357,73752776990693435527897241),(358,55614425079957168006398004),(361,69823399088004176815374468),(362,15033630773),(363,8117540287063797243956),(364,136899398639640),(365,15906668685),(368,544992184660181033),(370,53331616145440),(371,7859159742300100657203),(373,62871743399174749788635270),(374,631425288912419899384035377314),(375,689131016531509288),(377,69826371182633),(382,9187586552976434954280),(383,8449572640197643239464),(389,11879702568),(390,102266460979345),(391,1031443075682607240),(392,69827176079407),(393,11879456808),(394,212949263467218831024366600196),(401,12550823988),(402,12013690932),(403,11611185192),(404,554662427453350380565204566068),(405,8412616101108034379800),(409,70125630574459423940616337),(412,7969952763744539287593),(413,103916265316404),(414,101715899752500),(415,53331481927712),(416,846777896022474804),(417,9002857885867223318580),(418,9002857885867223187508),(419,9002839868169239298100),(420,9002857882567748780084),(424,53332488609865),(426,101715093651496),(427,136901613223976),(428,136901614051380),(429,136901614051368),(430,8560329703775375245365),(432,7933032307332046069895),(433,32038969410704327070236676),(436,8302030241950000717958),(438,544992184659943441),(439,1040448070208987229),(441,76775866442615785679896731),(442,4021845118364854689829),(443,67073766473773),(445,1148544913740734662),(446,7969952773090388123689),(449,127008962355252),(453,127008962699471),(458,702645114753835061),(459,103916399468596),(461,252559717098202302111119622148),(464,7748474770410060284051),(465,2776758596476330626842296342956709694493753440),(466,2080959),(467,123709420404822),(473,828752501322260532),(474,1022420481855356980),(475,12685009052),(476,32946918338680239438708780),(477,6376087612),(478,9408875425917187055816),(480,8449581680390233628820),(481,15033663584),(484,468429893161033801),(487,32040113270984077713154073),(488,36573732668494825799581704),(489,8781663611061588770958),(495,8449622213886123122834),(496,574473397238435683150463270964),(498,1008927827197304988),(501,4706091024053079385222146354610201),(502,8449577176787116400692),(504,9076770979995400216723),(505,70126147029240944149037108),(506,1026937276964839556),(508,8265109703064537825376),(509,1040449724912885926),(513,123160135065756),(514,9002839860471919697972),(515,69219046912733641701752872),(516,477434892654280729),(518,1112492474402766900),(519,4095636603756207259692),(525,554662426383214017919933644840),(527,38387896237737854114316332),(529,631424986976031819071848169606),(530,9150553418602596302968),(531,2150145891370613264440178894028844),(533,1182081070102560498961714816132588662172254240),(535,609136020532996767301737037958),(538,794653),(539,1040457422299242536),(540,25388807397082652425232390),(541,8302007728900203028615),(542,8560118002702890442792),(545,68010268698601747599532177),(546,65289926931165350583410726),(547,9187509990130280988712),(548,3099291715506299666453),(549,117658213859389),(550,6936804518167793008680),(556,7969714099905478328343),(557,436895898267099168),(558,68010047175511386971357332),(559,1013427027636887685),(560,15053020595190753755202),(561,9187586551326027489320),(562,65288783381669163501133864),(563,70126183868674899044253736),(564,57181517570055),(565,932334193106534532),(567,9408956492909435781240),(570,572014334193737775),(572,9003024534997898076307),(573,468425493705203782),(575,74357239927539943622254739),(579,9187478468785342161058),(580,1031442526463664181),(581,32988906004525),(585,130307430523052),(586,15033630753),(587,1099005318041018569),(588,8523368657784918974599),(589,65289853518005416600772660),(592,8523472967),(596,8523669551),(598,74357940935342691024519315),(599,3911092573786758971417),(603,9076798001594171441305),(604,15053115179580162408514),(612,9150598488138068394000),(616,9408969982263881269300),(618,1044961014141591605),(622,1116978479696379937),(628,204808),(632,1035942826683719814),(633,2150190459327278751536607739977749),(636,549505681905721421),(649,4899282969),(650,8043748802220925706402),(651,136903425523796),(652,32039965697035886888763408),(653,1466390),(654,21103705478205852493701871097472204844),(659,434198),(662,136904835899432),(665,15638241320),(666,876597),(671,128108474212392),(676,15638257704),(683,477434892520013849),(693,7969952819276588228761),(695,9371959420870940672028),(696,1013422626637553797),(697,128108608430120),(700,9150287705672744869909),(704,6510305312),(705,1071983719337238694),(711,628947897159993720095716720790),(718,53332421550112),(720,385041),(722,2150165698411241641351949769031684),(744,77078171553884201188122744),(752,116556286443604),(756,1013428127953821748),(760,6174498869),(763,1148538315999994006),(775,572010485164671008),(779,74357239909522245437104278),(780,5151984607508616071993987365961800),(788,15436906723),(791,4501496501875354517541),(799,116561655931021),(802,40878264097695863098152565068404097049),(808,32038674262801896899411984),(810,71939794170730649237487668),(813,123705259704344),(814,8301994212603360124980),(817,1148538315999994054),(821,8523364153085175996551),(830,2211045119104011747347490360803356),(842,16712114228),(844,16443416628),(847,16443547700),(851,8117540287063797211188),(863,14966317078),(867,544994385696464934),(869,794711),(870,851275997957562420),(883,968391031027605556),(894,123708480880712),(896,9002839868169843277876),(897,1022420481855488052),(898,70126220951342273258922161),(902,9371959417022582866041),(916,8301998720048258031644),(921,71939646583255715068379311),(927,1022418281489924148),(930,465521069196382937781298036788),(933,8412688192242478899252),(935,7969952822025367101492),(942,1946361864),(945,64382089098034530724585524),(951,490925348289355796),(954,116558702321757),(955,15905841244),(963,8117535783463565893684),(966,572024229798355023),(970,74357940935343789932167343),(979,491537),(981,1787965337157812228),(984,1823994134176776196),(985,1842008532686258180),(986,7748326147773932134452),(987,7248502869),(989,491545),(992,968358592548855860),(995,3318043),(998,434193),(1001,7859141735599247138868),(1003,14352044320389790793794),(1005,1783483730447679532),(1006,1819512527466643500),(1007,1842030525603495980),(1008,968391031362986036),(1014,8523096087),(1015,7248240693),(1016,544758000333999643854560608308),(1024,14942340130748496445506),(1025,14610298737421724516418),(1027,1121517267924459668),(1028,247607957346947703477079523334),(1031,1112492474402897972),(1032,1819512527668027438),(1035,468430992873758767),(1036,968389928563171462),(1038,224857241919534),(1042,9187523500929902125108),(1051,6087893974217313132617),(1061,59377654865940),(1062,65289927187891973176582196),(1063,65288783381669163299807284),(1071,8412152194057900466201),(1076,1121514519010779269),(1078,55615052269252925352124468),(1079,139653010940109),(1080,7859209280796557885492),(1092,8117540287063797563444),(1094,55615052269255674131193908),(1104,53332153114649),(1109,60480052568105),(1110,611612505554079163135789662260),(1113,544992184458616854),(1114,8560320698774203703348),(1116,67076987953229),(1119,136349911810080),(1120,8560320691626237272116),(1121,9150634525732254580777),(1125,6778691661),(1127,6510051357),(1128,5756068781163868618805),(1131,1040455222470844551),(1139,7859159753297231028276),(1142,41376947705097637403051866470678167604),(1143,1026930674324283433),(1146,959370087072161844),(1147,1044961022799355956),(1150,959348643239198744),(1151,1121518367436087494),(1152,1013430326977044532),(1154,65289853400911828973822004),(1161,55615052269249076255948829),(1163,1117012568181407864),(1165,1031448023216103557),(1167,53331481591825),(1168,7895895596213285339188),(1169,572015433637969980),(1206,69825901371433),(1210,69824827506767),(1218,491549),(1219,31435871780660140451684425),(1222,1040478),(1226,7969714099905477402633),(1228,9002853371271070253108),(1230,9408812373322977894598),(1233,1040481),(1236,116558702215229),(1237,1007638),(1240,1826943),(1241,712757),(1243,9408839395470833500310),(1244,139654687866976),(1247,6912647209),(1248,1148536116775346377),(1250,4990007617582904262690735348285575),(1253,977347095474798616),(1257,977365238222061640),(1259,6509895697),(1265,9371923354684687646792),(1271,689132662241525788),(1278,262470492037476332793191841836),(1279,972895730300797055),(1282,7933005284632488460420),(1285,4026966036),(1289,977391630326628438),(1291,434208),(1296,4464440867097980248089),(1297,46733808001044),(1302,8523538457),(1303,136899399237656),(1307,73752444949314401802985605),(1308,29),(1309,65289410570967669760229521),(1313,434214),(1314,10470227992),(1315,8523620444),(1316,8523579452),(1317,9408960992110882447510),(1318,65289410679057909577621637),(1319,67625804152854),(1323,8560262144832491298952),(1326,4949482416688577983912224267509798),(1327,794672),(1331,69825834008629),(1332,3154452512),(1333,8523620377),(1335,4026966052),(1336,15905800284),(1341,50583239688243),(1342,1148555905367113890),(1343,69823657410009289765077124),(1351,436896997510029337),(1352,139652204601428),(1357,468429892288618569),(1361,1237030),(1367,9371594577066536345673),(1370,53332488560657),(1371,7785431311701242953865),(1379,4949472509843348838667799039115412),(1381,50583239688252),(1382,6107603004),(1384,382843355278901268),(1388,311321),(1390,1368089),(1393,122602056810528),(1394,6510051353),(1395,12684369945),(1398,47833453740057),(1400,8560320698775009263749),(1401,5839044630),(1402,71939646587759314225987749),(1403,328785314934104086),(1404,40878426359450087458611458900663386260),(1408,14905446626107060461600),(1412,8188108845),(1415,62870046267194771252543621),(1416,9187586561773334364313),(1417,434212),(1420,262470492295739760873408970758),(1424,6510313559),(1425,1144031961552789589),(1426,7674552683927042113669),(1430,8523620437),(1431,67075913981981),(1432,53332488675353),(1433,1121523864994226360),(1436,9187586568370605596856),(1437,47834460299284),(1441,75566940564456010818404530),(1446,314470321470415540720478142508),(1447,572014334193623081),(1448,8560302678878136598664),(1450,7969822193993922060423),(1452,1040471),(1453,7969822190145161576581),(1456,69824693108765),(1457,1035937873579024425),(1459,9076843046387410083975),(1471,136354542370936),(1472,68010231787082155549687944),(1477,999469),(1478,17046929534),(1480,1040494),(1481,126454307012669),(1483,393245),(1486,6510329885),(1491,9371972920119111884869),(1496,4095636594410358423596),(1498,1117007620042850320),(1499,434205),(1504,2150158271677774314972788484948017),(1509,184665178854596613),(1515,712723),(1523,2147688468),(1526,47834460299289),(1528,468430992873930793),(1531,8302034753247350743200),(1537,6912622639),(1538,3020234784),(1540,62871559003799854209179781),(1541,53332018855961),(1543,22542136057863),(1546,53332018855968),(1548,876636),(1550,6510215197),(1555,9408902454662783434928),(1556,69827176046639),(1557,463926291520200745),(1566,1010191112280821755587106193452),(1567,2576128491365168170659189658861612),(1568,8560329690577946796126),(1570,8523395679932775022793),(1577,40134926139417),(1580,3288719382),(1584,2150183034105595744848604203171884),(1587,57181517258799),(1589,1071983720276877513),(1591,8523595835),(1592,1148544913740849353),(1593,884795),(1595,9003002018100078477460),(1598,468429891147505705),(1600,57181383041069),(1601,108312969494662),(1606,483360),(1608,14832099425),(1610,468396903785209861),(1616,9150598491985956544632),(1617,17046642785),(1618,119687567288493310613225538),(1619,604182447060917304153515196564),(1620,5704917069),(1624,17047683169),(1625,53332622876704),(1626,15302099044),(1629,56631627472937),(1630,1040453574143418569),(1633,8523368657784785150088),(1634,1117012568382709880),(1636,604183655912936430039030988932),(1637,574473094970082794893888102536),(1639,8188166197),(1646,8188076061),(1650,144297005485757287149308028575904713277448),(1653,103910023536708),(1656,8523620381),(1659,574473094970082794893887996036),(1661,8560262138234951311495),(1664,6912548889),(1665,574473094970082798742581878982),(1668,1148545463832068262),(1675,14966317178),(1682,368672),(1684,468430992873742368),(1686,9076798003793396162695),(1692,7969822190145161560199),(1702,1099008066954502308),(1706,1121514519011074232),(1708,1121522215726686392),(1709,3837377684775725768740),(1721,1237042),(1725,1040449724912705683),(1727,9187469459386929922181),(1729,1148544912062988454),(1730,6308945942),(1744,1108012517094449353),(1745,7563957791726800871560),(1747,1548320),(1748,8523522077),(1754,335889),(1756,53332622778385),(1758,8523579421),(1759,50581092057133),(1765,6510272597),(1767,1765472083670319150),(1769,70126220946839223790018693),(1773,434201),(1776,8301827550826086908040),(1777,9076770979996205965462),(1783,9002984002601856114836),(1788,9076798002144061571207),(1792,454914143926263849),(1795,572013784035156009),(1796,8523620439),(1803,604184865318429938479321612437),(1805,140203236565190),(1807,53332153114644),(1816,617050326306177060),(1817,8523710524),(1821,9150490359409638965264),(1822,74960817064825511073480744),(1826,794677),(1835,9371914347487110922366),(1841,67075914219597),(1845,9372062948129248084000),(1846,139654620708961),(1849,85771571437601),(1852,26296571781038489540403204),(1856,999917878961578119),(1858,8523726870),(1864,977398225181523992),(1866,5030572427419076916943468037718136),(1867,1144037465621504206),(1879,6912647215),(1883,67103352950413652806238343),(1886,1013398437112283152),(1888,64987179116064012466552977),(1891,990909029500002437),(1893,5838905369),(1899,9076870068535266394247),(1912,8523710556),(1916,136349643374625),(1917,136904633729126),(1919,434224),(1920,69825498636313),(1924,393241),(1927,1450037),(1928,1013431426018943123),(1930,1466455),(1932,247613398103503846055725809668),(1936,6509994009),(1939,55531444805705),(1941,136347898544224),(1943,125907840344228),(1948,1112516666678870180),(1951,262471398990104467996261335084),(1954,127007486189734),(1955,9150490368207477612664),(1959,139644487000149),(1961,128108607766600),(1966,74959046177398833338679416),(1967,70125556787483129102409863),(1972,25388807397082652290990086),(1977,1450044),(1978,9371981942711529709673),(1983,1035953272043544681),(1984,67405252188283597323616392),(1986,1819512526325678109),(1989,1031444175731146949),(1991,40133852315665),(1992,75566055071188231870718099),(1996,9150485859658302169097),(2003,463918595274252313),(2005,8486511133005321936967),(2007,6912925769),(2008,7858997604460735463448),(2021,9371981927318366920809),(2023,8486403077402872586264),(2028,9371617095063800545304),(2032,40878466961410820707698436323297886343),(2037,1031442525657587809),(2051,71939609662750368669941926),(2060,140203236565127),(2064,123314344747336098625716290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752633 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71e32985350191 0x2584109808710f1 0x21e0bd8005038e 0x2c4c21a84490305) (w 0xc942568ca682f7 0x281443881bb0fe2 0x1f846fc85410c52 0x1d542a781c78082)) (q (w 0x38400a869909ee 0x66a070c001010e 0x88c04d8097041e 0xec00b80231906) (w 0x4e41aa81bf1bde 0x13dc2a984990dce 0x33220fac5490d32 0x10840a883a10a76))) (q (q (w 0xd1411e82871a12 0xafc19189991686 0xde440e82dd14fa 0x1a6427b8755075a) (w 0x5409f8cbd0a92 0x8e4173834c83f7 0x11840eb81fb05be 0xcfc6928379027e)) (q (w 0x323443282e50b02 0x28e40f78a5f0016 0x32f40fa887f10e6 0x1cc0ef41d78002) (w 0x140eb807383d2 0x404380e1197a 0x75c4b0824e83af 0x32f4043800503ea)))) (q (q (q (w 0x21e3cf800101c2 0x386000850302f5 0x3c620ebc16f010d 0x5240bf8a211796) (w 0x2bdc0388c0f0096 0x13dc28187550c8a 0x217c31580830002 0x54a025c0870a52)) (q (w 0x13dc2a9849b1832 0x1c604381d70002 0x14038887f02a5 0x7a40254071810e) (w 0x75c043869300e2 0x3014148404b800a 0x5140b38151004a 0x154c2a28df903de))) (q (q (w 0x24dc00084f70eaa 0x24dc12e4071810e 0x12c03888730293 0x153c65e81c68097) (w 0x5434c84f70eaa 0x12e0eb80010096 0x22cc00b81bf12bd 0xf0c1fb85bb028a)) (q (w 0x3409c85451bde 0x13dc3aa8553096e 0x40eb8699010e 0x1e7c025810f0096) (w 0x8e09b80228097 0x140c070804d0785 0x14a402585f50852 0x21e2038c0010aa6))))) (q (q (q (q (w 0x140c038808782f6 0x1c6000804b0bea 0x17d4038817305a9 0x56c19540718096) (w 0x56c4ae40e19f9e 0x154c09c8dee826f 0x309a0adc69909ee 0x20741d8417b8a92)) (q (w 0x5ec43e81ab1a52 0x12ec63b8313091e 0x4fc2e1884308c2 0x36e417285810c22) (w 0x21ec0f7843510ca 0x1734002887f01c2 0x56c34c842908ee 0x17e400b8071080e))) (q (q (w 0x386000804b0bf6 0x43c070842900e5 0x5c038815b0bea 0x402585fb0bf2) (w 0x5c41c48b0080e3 0x14d43eb88011056 0x17ec2fc801708ee 0x167c30884bd000a)) (q (w 0x12c2e680710c1a 0x14015407383de 0x1cc0ad807110fe 0x12c2fd85f9002e) (w 0x1cc0ad84950002 0x17e400b85f50002 0x314c015c04b0bf6 0xae01581e900e2)))) (q (q (q (w 0x17e400b8a1702b5 0x1ce02580010bf6 0x1cc0f0804d1131 0x140c29488790aa6) (w 0x17d401584290002 0x1c4629802b8096 0x295a015c02b03ce 0x2712026c219014e)) (q (w 0x4fc47e8a0507ca 0xf746f781091112 0x56c439854f0fc2 0x13dc3aa8e450d32) (w 0x17e400b85f50002 0x54015804b0bf6 0x1c4015814880e3 0x1c6790807080e7))) (q (q (w 0xf9450289c502a1 0x37bc4448109027e 0x1cc2a787e107ba 0x13dc3aa80710d32) (w 0x17e400b85f50002 0x1c600a804b0bf6 0x29444c810b10ad 0x21e452b81bb00da)) (q (w 0x153c026821901d6 0x17d401580711262 0x12c2fd85f9002e 0xce44ae40738002) (w 0xac498854f0912 0x12c2fa80710002 0x1a3c09b818c81c3 0x5c2fa800101c2)))))) (q (q (q (q (q (w 0x1c402585fb0bf2 0xca402d407380e6 0x1c4498854f00e6 0x12c2fa85fb0056) (w 0x39c0cf402b8002 0x59c09183a08097 0x11c029405b89fe 0x18044bf85d31006)) (q (w 0x116c0158c15097a 0x131425e851880a7 0x253402986110c1a 0x268c002802b12fe) (w 0xac2ef893c80a7 0x14e029892d1966 0x1c636486c50f1d 0x1e4a029c1ef00a5))) (q (q (w 0x12c0ed4073969a 0x3860ac87aa8097 0x1e4a039c29f00e5 0x2ec2073c5db0dc6) (w 0x18a407740eb85c6 0x81476040ef802e 0x43e0d78b328217 0x17343d0898d12cd)) (q (w 0x145c00a84870f36 0x40c09bce450b36 0x26fc4af41499c8a 0x20dc0ec41718006) (w 0x24c40d9868300be 0x257c09e895d0c46 0x293202fc35b0006 0xe8c1fc8a1703ba)))) (q (q (q (w 0x3bfc17c805f014e 0x17e2af835b022a 0x4dc722814902e2 0xf7407741378f42) (w 0x50c2178de3016e 0x35fc3a1839511a2 0x13dc0bb8551100e 0x21d205bc7510006)) (q (w 0x2de05b88950512 0x166c05b87a10205 0x43a05bc1371c8a 0x257c615895d0d56) (w 0x118a077c3c50006 0x5dc077875106b6 0x2262077c7a11282 0x2dc07787a10b66))) (q (q (w 0x2de722859b026e 0x3be05b8ddb1105 0x2182081c7a710c1 0xab408f410f8f9a) (w 0x16406c818b0186 0x16474a80af1b46 0x109408180af1e1e 0x17cc027857109b6)) (q (w 0x1662ac82070712 0x139c061cdb510c1 0x156410380590c3e 0x40c05081b480b3) (w 0x2861c48207009e 0x28430f84e7021d 0x3bc103855900b2 0x2dc2cd8e4512ca))))) (q (q (q (q (w 0x1645db88a280b3 0x13c406a4059816e 0x16a443a40a1818e 0x3562d4894c816f) (w 0x1092077c4b51f01 0x16ec00b41038136 0xf1c1dc410f8b86 0x142c288878109da)) (q (w 0x4de00a82be823f 0x11aa09ec0150d99 0x543b14143802a 0x5c600a85148293) (w 0x21c20bbc01514fd 0x5407a417b802a 0x5fe00a8ab681eb 0xbb20c5c015090d))) (q (q (w 0x54186418d802a 0x6ae00a8242833f 0x28120d7c0150595 0x540ba41b5802a) (w 0x6ee00a825e82eb 0x260a00ac01500b9 0x17ec149405d9492 0x1ce4662821a838f)) (q (w 0x75e1bd8d830cc6 0x6ae57c84ff0355 0xac20edce4512c9 0x77e2ae84cd0822) (w 0x245a070c15f01c1 0x10ea0e3c1c70bee 0xe2402e41e18ab2 0x1660ed80590f3e)))) (q (q (q (w 0xa5a02ec1ef1cd5 0x76e1e9900705e2 0x1a8420b855d03ad 0x7a61e2844083af) (w 0x50e0a181691bc5 0x7d614a826f03b1 0x332456380131495 0x15441de874309ee)) (q (w 0x376c16c41fb8006 0x17c1e141fd80b2 0x1e8408a8b111282 0x5bc722875106b6) (w 0x1e0a02cc05903fa 0x17e3b48a490cfa 0x3d72011c1270045 0x26cc4ac4095812a))) (q (q (w 0x16cc014412780b2 0xbac2588b0e8053 0x85e147887683fb 0x1640938e450119) (w 0x49e3cf895a811b 0x3bea046cecb0119 0x1044b8421b8006 0x29ba10ec79b127a)) (q (w 0x89618c83311ed2 0x16404689b3042d 0xc703894480b3 0x21cc020887a811b) (w 0x31bc0e9836a844f 0x74e3b483810636 0x254a114c3130529 0x5a115c9790056))))))) (q (q (q (q (q (q (w 0x19f42f842358bde 0xac4b342398fde 0x24341094241929e 0x25fc109424392aa) (w 0x90c015824f9252 0x257c05c8b308487 0x218a05cc9731232 0x8e2114c2530452)) (q (w 0xe0463783bb0bda 0x7626d801c8473 0x97e4aa802b12fd 0x9861c8876f1095) (w 0x2214134c00514cd 0x1646ed88770056 0xe1424583aa84d7 0x9ae4d9826a84df))) (q (q (w 0x30fc4fe86031919 0x9ce3b4878d0b3e 0x140c5db82390179 0x2924241887f000a) (w 0x22143b48ccf0712 0x356a11cc0590056 0x147431183cb06ea 0x8e443a8acd0f22)) (q (w 0x2924667848304e6 0x1425487690712 0x2214135868710fe 0x376c02c88770056) (w 0x261c2d2423984de 0x8b423d87130e2a 0x29bc0ae8dbf06ee 0xff418c846904c2)))) (q (q (q (w 0x5761c880590d0e 0xeac11287ab04b1 0x2c4c0168bd7142e 0xc642348c030306) (w 0x1643438085000a 0x9ac11c8ddb0712 0x5745278376844b 0x8e411283fd0632)) (q (w 0x5bc6ed887f04d6 0x896317832e82bb 0x8b64b8802b12a1 0xd7412985cd1881) (w 0xac49e42399486 0xac44b4259925e 0x44a64261914a 0x9be2d6902084d7))) (q (q (w 0xad4700848301a1 0x3461c480590d1e 0x21d43b48b2f10c9 0x1449142739bb6) (w 0x164015888510fe 0x74c5a6427b9bb6 0xeb45c885b10b46 0x188c34081891492)) (q (w 0x1dc43a800504f6 0xac442815d10e6 0x8d20c4cddb00b2 0x294037830f0be6) (w 0x210a052c5550432 0x62443d80a50f9a 0x574439807704e6 0x376c02c802b110a))))) (q (q (q (q (w 0x268c43c40a58712 0x21dc01588850313 0x21dc0528ddb00b2 0x21a052cb591bb6) (w 0x221400085030f3e 0x21e6ed8059014a 0x21f420b86a10471 0xac4428087137e)) (q (w 0x5746ed887300b2 0x21c1be8226814b 0x16405280630ac2 0x376c43c815d10e6) (w 0xac44289a300c7 0x29602c8ddb10ee 0x574347808501a1 0x34602c8087014a))) (q (q (w 0x1a244ba8e630c31 0x21427585d70ed2 0x443a888504ea 0x57405280d1044e) (w 0x18c02c80871bb6 0x1e7c533895a80c7 0x21e03180050476 0x98a052c2690455)) (q (w 0x1264011815101ee 0x10dc01084f7026e 0xa741c585590e8e 0x373a010c7570c4e) (w 0x26345c882ab0bda 0x41c02388088047 0x5761b48f9081a3 0x48e09181a30395)))) (q (q (q (w 0x8d62a480a703fd 0x290c023839b0755 0x60c53782330462 0x9a411680050712) (w 0x29402c423180b2 0x1da41888022814b 0x3440c1402382c2 0xc64010894d0712)) (q (w 0x21c01580a504d2 0x18ac031800500b2 0x18ac01140218462 0x16411889610482) (w 0x8e4d980218042 0x8a043c6530d96 0x194c043825f0192 0x10e4198408780b2))) (q (q (w 0x2960318173065e 0x21c32989a30045 0x7c052834e8047 0x1643438319176e) (w 0x96428180878712 0x16401189b30456 0x94c7b98006814b 0x29bc1108219069a)) (q (w 0x29418c80a70712 0x3265ac80a580c6 0x1b5411284a501e1 0x38cc505898d1722) (w 0x21c49780b512a2 0x255428180630632 0x254c05283890ed2 0x8ea043c0230192)))))) (q (q (q (q (q (w 0x3c4a6870d1e9e 0x18c02c8023010e 0x74429340c996b2 0x16c43718427142e) (w 0x140b087851722 0xe243b48eaf0632 0x3c4ad895312aa 0x21c49f80590046)) (q (w 0x2e2c3ef400f8192 0x141d684b903a6 0x292043c3890ed2 0x21c4c640c99346) (w 0xe246678a490906 0x21e01087690952 0x324007852900e2 0x88456840a5814a))) (q (q (w 0x1ec400380310232 0x94c0ac88110432 0xd3c02383ad05f2 0x1452f81ef1486) (w 0x300c4bf8063014e 0x3c01589790632 0x268c4a680590046 0x29400780530056)) (q (w 0x14a4043400780b2 0xc629a8007001e 0x3bfc64080e1055d 0x14150834f142e) (w 0x41c18c8c030712 0xc44a681830232 0x14a405280070042 0x1e02c800f0056)))) (q (q (q (w 0x1cac0ae802904c1 0x395c15883c50492 0x6a42708b510bde 0x1354120891b07be) (w 0xc3c0ef801709fa 0x2d42ae80a7129a 0x19fc0188f751f96 0x14a40118063000e)) (q (w 0x5bc02c800f0056 0x2746bd8150800f 0x3c6e982d2801f 0xd8463583f4801f) (w 0x5dc2c7886f0966 0x157400881690cd6 0x3a008c4170eae 0x2240a8400f91ae))) (q (q (w 0x8e12d84448043 0xd5401d81810285 0x154c05a8139047e 0xa600383ed09ee) (w 0x126420e83f102a1 0x1c22340318eae 0x14e003814c808f 0xc2c132808b02c9)) (q (w 0xd5c0324059800e 0x15443a88063800e 0x21e0cf871080cb 0x8fc1f18f390121) (w 0x226003852d06ae 0x7b2045cf011261 0x1624696409d90fe 0x604202801702a2))))) (q (q (q (q (w 0xa42a9800d07da 0x274014c13906aa 0x8fc34f85330576 0x21da04ec005000e) (w 0xa2052c00705fe 0xa6003823f0d3e 0xa443c85e91489 0x29411f85330576)) (q (w 0xa6052809d000e 0x14cc0ba88f7073d 0xd041a38323000e 0x1a7c09c83550e7e) (w 0x1c0c324409d847e 0xa2064c3790da6 0x1e2c658402996b2 0x257c2f48b9281a3))) (q (q (w 0x263452485cd046e 0xc47c540f1800e 0x13dc24c815101ea 0x1c1f686e70aa6) (w 0x17a46de88a28063 0x166c01880f112ca 0xc60038553001a 0x1a430f844b0571)) (q (w 0xdb442a84cf0416 0xa3c4c685cd0aca 0x81c2df8bf680d3 0x173403489230896) (w 0x240407b8017131a 0x25544a7892f0aca 0x4e401480050062 0xc600380d1016a)))) (q (q (q (w 0x9f418b82210405 0x3ac5d88255069a 0x248c5c5837906fe 0x145c886c5169e) (w 0xc2034c0070ed2 0xe3c491403196b2 0x17a42a68865046e 0x26342e689a310f2)) (q (w 0x1c43b887f000a 0xe3c7d8806881a3 0x2d3c4c689230bce 0x1431582270d26) (w 0x220c00380d110fe 0x272014c0290062 0x140a94031800e 0x2d412c825f00d3))) (q (q (w 0x9842f48126813b 0x90405aca39000e 0xc4365809d813a 0x15bc30f40d18052) (w 0x361475e85cd0f3e 0x15940b18a391b6a 0x3dc00b84cf01e3 0x1c48081390aca)) (q (w 0xa404e80d1007a 0x10944db40318062 0x13dc0ad83ed08de 0x27600382171d22) (w 0x34629486cb0475 0x91c57840f596fe 0x3d404e40f7800e 0xc601480311306)))))))) (q (q (q (q (q (q (q (w 0xac43b86cb10f1 0xc44418029110a 0xa601880290cb6 0xc6192812d068d) (w 0x1c600280710425 0x3d6014809d8486 0x15e51c81e700ad 0x3d601480f50a06)) (q (w 0xa2083c14f0051 0xc4c0b2411995ba 0x49e003806d1f32 0x49c100810702f9) (w 0xa407a80410232 0xeb2083c0f512ca 0xe3c014817309ba 0x256408385e91146))) (q (q (w 0xc208cc00701ea 0x2d645bf4031800e 0x41e07a81070232 0x29a4646841f1319) (w 0xa0c4b241198ed2 0x49e00388a30bd2 0x41a03fc14f00fd 0x104014893b024e)) (q (w 0x20c3ae412781ea 0x10449d8029024e 0x3d44ac810701ea 0x4240c68af48107) (w 0x33c1f584230062 0x406470d80e304e2 0x3dc5ac89830ea6 0x189c1c186970dda)))) (q (q (q (w 0x24ec0838fa712ee 0xf0434f8223002e 0x20c29485ff0af6 0x3d4020802902e6) (w 0x260a067c007027e 0x33c4b2879f145a 0x33e07a80290106 0x108a07bcb590105)) (q (w 0x38c138817b09a2 0x260c3a990191c36 0x25dc294817301ee 0x41c01480831f4e) (w 0x33c07a80411276 0x1cc40e4029800e 0x16b42cf826f06fe 0x1062ef8a47075a))) (q (q (w 0x1e8435580ff0311 0x2212039c0070052 0x1c355879b01fe 0xa43ac821700e6) (w 0x13dc64882d680e7 0x337444e4083800e 0x6dc3b48d010106 0xa42a880650006)) (q (w 0x25e2041c0290f42 0xc3cd80cf9a02 0x196041802900ca 0x4fc1db870903e9) (w 0x203c39681810c92 0x8fc1ab852d00c6 0x1c01480030d3e 0xc680895280c7))))) (q (q (q (q (w 0x1cc03280630052 0x14b457383e08107 0x158c4a7823f06ae 0x1cc03280290106) (w 0x1944a98d01000e 0x19603980290006 0x219442180590279 0x5442eb88cf1b72)) (q (w 0xde4460869f0062 0xd5c296823f07c2 0x3cc023808910e6 0x1c01485630a52) (w 0x18c0238065145e 0x3eac57940478052 0x1660ab8ae50116 0x4f41cb830b0029))) (q (q (w 0x2abc60e4073800e 0x22941db81f50626 0x1e6c10e896700e6 0x158c1f080030c56) (w 0x8fc018815100c6 0xd5c29688c10d3e 0xc02c80070052 0x11c1bc808900ca)) (q (w 0x18c11f83e10ac6 0x1c01483570a5a 0x11e67888928063 0x16600385bf05ad) (w 0x2092031cb5900c9 0x1aac3cd88850066 0x18c00380290a06 0xa410d80311a02)))) (q (q (q (w 0x144778402980c6 0x221405b803181b6 0xd5444188750002 0x1c299823f0052) (w 0x33ec1078b5480a3 0x29c035829908ce 0x5d4299823f0202 0x152a031c55d000e)) (q (w 0xd1c70b873915c6 0xc4c0dd8e730646 0x23c0b481d900d6 0x22b408987750d3e) (w 0x5d40318533047e 0x19600380290bfe 0x1ce0a8809b08cd 0x2534452838f01b5))) (q (q (w 0x44c03280728107 0x1a7c2028063115a 0x17fc299823f0052 0x32406d4065800e) (w 0x21d444280b71de2 0x8fc014869f00ca 0x1c05280510a66 0xc4c55a886080cb)) (q (w 0x44c039808f03b2 0x16a420280631276 0x43aa894b1106 0x1a7c299805100ca) (w 0x29411f85ff0052 0x1c0184051800e 0x22d400881508063 0x1c35686271af6)))))) (q (q (q (q (q (w 0x253401189448023 0x1960998a5e80c7 0xa43158feb00c6 0x39b42ff80110aba) (w 0x2a440728a5e80c7 0x226003802916c6 0x46432a86030eed 0x26343c78b8b0dc2)) (q (w 0x1c32980290ed2 0x9644bf81528117 0x22600280890116 0x2244a58b2d1305) (w 0x18e028802900c6 0x22e4a6896d1289 0x3262ae8429038d 0xf9c1838bb508ad))) (q (q (w 0x15742128187075e 0x275c43040e38d5a 0x38c064830f0146 0xa4000855d03de) (w 0xd2418b834c81c7 0x369c00381310d3e 0x28e445140e583de 0xa400080e501eb)) (q (w 0x5c26980c081ef 0x67c09b818f1b46 0xe8410281ab0346 0x3d400384ff0f6a) (w 0xcec212804902a2 0x3dc1228247067a 0x38c49d8ab510c2 0x6142d4897704b6)))) (q (q (q (w 0x18c00087551296 0x18e00380510052 0x22c3158feb00c9 0xa400085ff0022) (w 0x1960da84548023 0xa400880010111 0x3241f384248023 0x1c3568f2f07e6)) (q (w 0xed40dc87b48113 0x65c1068f470e72 0x91c21282150192 0x28e445181310112) (w 0x174003855d0d3e 0x176014894b0b52 0x91c2128e310321 0x4c407282050442))) (q (q (w 0x16a449d8ab510c2 0x3d400380291296 0x6144bb825b0d16 0x24ec2d48a471306) (w 0x18c008894b00ba 0x46003802900a2 0x255400081ed12b5 0x14014801112b2)) (q (w 0x40f688848023 0xa4008888310fe 0x38240414011800a 0x8fc29981750eea) (w 0x1c00880290002 0x1e0473c89aa80a3 0x6c470f86d3005e 0x142434483c512f2))))) (q (q (q (q (w 0x16a42758085086a 0x1a7c0288e09129a 0x440148001000a 0x3824442402f800e) (w 0x440148001005e 0xa46e5894a805f 0x2532008c02f0022 0xbe014800114d6)) (q (w 0x155a028ca6b0021 0x144014800112fe 0xbe0088005005e 0x14601485a91295) (w 0xde40038a71017d 0x1c3b4823f1492 0x32345e083ae80bb 0x1834605849d0b3a))) (q (q (w 0x252c4bd891f0402 0x18e02880290402 0x38ec1898add02c9 0x1c49d806310c2) (w 0x25ec014894b028e 0x29241c684ae80c7 0x72456c40838402 0x25ec02880831306)) (q (w 0x4403180291296 0x2252008c02f000a 0x2342eb8175173a 0x3fc0308029129a) (w 0x1c1ac879b0d56 0x1aac07f80611b96 0xbe003801106b2 0xa401780b7148d)))) (q (q (q (w 0xbe008802f145e 0x81469c884f02a1 0x712028c0070262 0xd02031c007072e) (w 0x4844a640898256 0xa41ab879b1ab2 0xa42f08d01000e 0x16a402e408b8eb2)) (q (w 0x54192815080bb 0x3ec0dd8347013e 0x13ac452850b00c6 0x356402e895b17da) (w 0x1a7c11f83570f36 0x1c04585a90d56 0x16a460c8082802b 0x17400180ce80bb))) (q (q (w 0xbc3cd808b002a 0x251c02040158022 0x25343b4878d0052 0x1d642f082010f36) (w 0x3ec1d9405d8052 0x1c1008be70f76 0x18e003823f06ae 0x18c0018d011269)) (q (w 0x2b6412d824a8107 0x1740318083079e 0xbc00a80050eb2 0x1a7c04440118022) (w 0x8a00ac0070052 0x1a245a7893f0ab2 0xa443a826b02ea 0x28e444a402f800e))))))) (q (q (q (q (q (q (w 0xa40088941005e 0x7dc21e8852805f 0x5d444a89a9075a 0xa443a823f06aa) (w 0xde4091405d800e 0x9e47a283ab0012 0x187a031c20704a6 0x24b44e984e11a2e)) (q (w 0x2504103826b0ed2 0x18fc52e40838052 0x3ac5d881cf04aa 0x12941bc837f071a) (w 0x1a4c5c88923131a 0x1434f80830852 0x1a5c313826b128e 0x444a08207128a))) (q (q (w 0x20e00381310052 0xa5c178861507a5 0x1bb446b84131e8a 0x353406681b08113) (w 0x5c0448ef10da6 0x20c2cd85c10b72 0x9ac00889410d3e 0x20e0038029128a)) (q (w 0x17404189a91245 0x9ac01789450d2e 0x251c4a087a11296 0x44002802910ea) (w 0x1760038342805f 0xd12041c007068d 0x1c1a4408b800e 0x27e0038340811b)))) (q (q (q (w 0x49205fc007027d 0x1c09640c1800e 0x33600381348193 0xc92067c0070281) (w 0x1c34a40e3800e 0x3ae003869881cb 0xc8a07ac0070d3d 0x1c12340f7800e)) (q (w 0x41e00389ee8203 0x4f2084c0070d4d 0x1c3734121800e 0x49600387008247) (w 0x1d12093c0070e7d 0x1c3a5412b800e 0x4c6003874e825b 0x522099c00710bd))) (q (q (w 0x1c3c34135800e 0x4fe00387c0827b 0x1ed20a0c0070fa5 0x1c3f04143800e) (w 0x36003800c8293 0x21320a6c0071049 0x1c436415d800e 0x596003888c82c3)) (q (w 0x22b20b7c0070819 0x1c7ec417b800e 0x60600385e882fb 0x239a07fc00701fd) (w 0x1c15b4183800e 0x62600388ec830b 0x23f20c6c00711e9 0x1c32a418f800e))))) (q (q (q (q (w 0x6ae00389048323 0x24820d8c0071225 0x1c32e41b7800e 0x71600383828373) (w 0x24020e3c00705ad 0x1c09441c9800e 0x73e00382cc8253 0x4e20e8c00706b1)) (q (w 0x1c09d4139800e 0x74e00389988277 0x432030c00700c1 0x1c1ab410d800e) (w 0x7de003823e83db 0x9a106c00706a9 0x1c01c4027800e 0x85600383b48073))) (q (q (w 0x12210dc0070479 0x1c2024049800e 0x5d60038174843b 0x35a112c0070899) (w 0x1c06540d7800e 0x89e00382fc8197 0xea101c0070405 0x1c089403b800e)) (q (w 0x44600381108227 0x1ca003c00702b5 0x83410e853f0352 0x25920adc1f701ea) (w 0x16cc06d41a98046 0x185a06dc1f71132 0x2d540bd8e170e72 0x1ac014855902b6)))) (q (q (q (w 0x1cc047829900ce 0x7dc10680f5043a 0x29459d81a680cf 0x3ec06d87a100ce) (w 0x3dc02e808306f2 0x1cc04781d90376 0x3d41068175043a 0x7dc32980110052)) (q (w 0x12c08b405d8a66 0x3cfc25c87c70176 0x16840f5881d0fba 0x168c2d8838d06fe) (w 0xc42d88c608097 0x2e4437286e31716 0x22143b4887f0c56 0x7dc00280290002))) (q (q (w 0x4443c87a11106 0xc6017805d0a66 0x52c02ec7a11105 0x6a4120406790ee) (w 0x23e086855d12ca 0xd3458c8f3f14f5 0x1fb40ac8b8b191a 0x1b8c00f83530bca)) (q (w 0xbcc3b4898d0dca 0x1a2c4b0825b0482 0x1aac07f40bb9262 0xf404780bb12ca) (w 0xbc008800501e6 0x36d4431408f8062 0x2e340b380c10216 0x30a05dc5590046)))))) (q (q (q (q (q (w 0x36e0b380c10216 0x36c07bcda91145 0x4141ef80bb1306 0xb0c01040bb8f42) (w 0x288a010c1f90326 0x1ec41a683cd005a 0xa0413f80f9003e 0x64c010806d01be)) (q (w 0x1a2455186c703f2 0x218c1058b8d04b6 0x14a4011825906da 0x37200fc0010ab2) (w 0x40405581d3033e 0x3d404a8021084a 0x31c4ff402d83f2 0x68409b819f05ee))) (q (q (w 0x4fc0b3826d0222 0x139c016801901c6 0x15641d28db510c2 0x7e410387a10f16) (w 0x1da43c786e101ee 0xa4002801f0ca6 0x7c5bf87a10176 0x1401487a10176)) (q (w 0xa9464a850e8033 0x3cfc3ed80bd0f56 0x6b438e831f00aa 0x19641a683531716) (w 0xbcc15986e50dc6 0x1a24363870d0ed2 0x85a00fc25b0002 0x1e845bf402d96b2)))) (q (q (q (w 0x1400f802d00ab 0xc404780190052 0x8c4424019805e 0x1e8444180290002) (w 0x3254286402d90f2 0x179425c8b190f66 0x100438e83211cc6 0xb844c6834d0942)) (q (w 0x21cc344876904b6 0x4442802d0aaa 0x1401487a11106 0x6443c887f005e) (w 0x21e403380310022 0x6601780110032 0x20747198acd0a39 0xb7409b402d987a))) (q (q (w 0x5c5d8803180a6 0x64436986db18e6 0x26345c586e1094a 0x259412087691722) (w 0x189c0e2838b0eae 0x21e4079803d0006 0x4401480f512be 0xbe45cb40538032)) (q (w 0x44c1db889d03ea 0x8741ef817b002a 0x7dc299820d02ea 0x103a00ac02901ea) (w 0x26345c8837f071a 0x36d442d40679246 0x23e0b380c10216 0x23c44e8b9316c1))))) (q (q (q (q (w 0xd4a047c1f107be 0x81c0fc8281132a 0x19c5c982fb04aa 0x2564b98b631246) (w 0x3b5c03382dd052d 0x2e4437086c50cea 0x11fc00b40bb800a 0xd45b380af02a2)) (q (w 0x1d5c2ac8de101b2 0x2ea01ac4e7040e 0x25431386970eae 0x542ac8005011e) (w 0x23e017801900a6 0x67c72b805b0041 0x3af42738035164a 0x28e46da826110c6))) (q (q (w 0x1a5c1c58757018a 0x54047822b0c4e 0x52c01480010032 0x560298559005e) (w 0xde413e82210119 0x19c49182fb04aa 0x1ca42dc8062806b 0x9e47a28b97002e)) (q (w 0x16e46b815104a6 0x81c2b68aa30325 0x7ac04482bc80c7 0x2cc0a181a30012) (w 0x18c05181870992 0x5440db87590e5e 0x187a004c20711ae 0x3c4409b85010f2a)))) (q (q (q (w 0x246d08263002e 0x189c0308029040e 0x138407a8497038a 0x246c0a880e30ada) (w 0x112c5b0400991ae 0xd402d80090e52 0x246c0db815101c6 0x1407a88d7092e)) (q (w 0x255401480010e1a 0x52c00a8953014a 0x2600c8053005e 0x1cc422581f90069) (w 0x24bc34980bb1246 0x255431386970012 0x5405289530e1a 0xa407a80010296))) (q (q (w 0xbc00c8053000a 0x5442128fe08013 0x1c1c30f40158eae 0x4042b88d4d009e) (w 0x3284103855901ea 0xdca01ac7a10716 0x54071813f09fe 0x228c10381f9006a)) (q (w 0x1d5c3cf89831b52 0x15644bb86270d2e 0x2a200ac0f50f42 0x5410b87a10f3e) (w 0x240298019005e 0x16c401889fc8013 0x3bc43db8c73002e 0x263436986db094a))))))))) (q (q (q (q (q (q (q (q (w 0x2e4437081911716 0x189c002802901ea 0x1d5c1c58769038a 0x1e7c0a5888510ee) (w 0x21fc43e80031106 0x14c00c802f0012 0x5607082908013 0x46008807d0011)) (q (w 0x1da47428b8b1699 0x4a471e80648033 0x1c4004402f8276 0xe342798ad88063) (w 0x79c5248be7191a 0x14a412f8212806b 0x24002803116fe 0x542029c0110f42))) (q (q (w 0x1c4386405b8276 0x2400880290002 0xc402a400980a6 0x9a004c0110012) (w 0xa94654811f09de 0x1b8c01685b11cc6 0x1da45c8898d1716 0x9e135894a8023)) (q (w 0x256a014c24112c9 0x259a016c9590002 0x652018c0010296 0x7e410380cb0206) (w 0xa2029c20d0ab2 0x221201ec879007a 0x1e8a02ac8830002 0x70c0cd40618f16)))) (q (q (q (w 0x77c66481ab044a 0x154c09c84f701d6 0x18e004800d021e 0x19606480cf02a1) (w 0x3ac067821b0105 0x226106841a80e3 0x59c641851b0281 0x4e4044814502d2)) (q (w 0x22610685530246 0x224047c20d00c5 0x3340da8cca8113 0x86405381970182) (w 0x47204ac0090aba 0xebc1d68c8d0096 0xc7c00c404b8ed2 0x12c0ea834f02d6))) (q (q (w 0x3c9c58488cb02c2 0x663b48a39131a 0x12e08c81d502d5 0x76409387051985) (w 0x1094066821b00e6 0x25410c816902ce 0x1ce2ae820d014e 0x7bc020c0e70081)) (q (w 0x2a61bc812a814b 0x544057c21b013d 0x2ba059c18d031e 0x542057c151019e) (w 0x63405740bb8436 0x30613383fa815f 0x18da02dc12900b5 0x1a0c1e586230efe))))) (q (q (q (q (w 0x2922062c1e7075a 0x2b2a063c3cb0152 0x31406340a98152 0x2ccc4a080ff10f2) (w 0x1d942ad89310d06 0x3943a881ed022a 0xc4af895d129e 0x31e4d1800900c2)) (q (w 0x3263a8855b044d 0x33e0c58403043d 0x13dc2a880bf1991 0x23fa06cc00901ca) (w 0x37bc11181711362 0x154427b80e5017e 0x70c0c440db80c2 0x21cc0a681d10336))) (q (q (w 0x3640998869006e 0x39405f81c701b6 0x1842a884f7018e 0x33c443240378012) (w 0x240e880db8266 0xdc03080c71aaa 0x4a01bc037008e 0x2922009c06103a2)) (q (w 0x4c599818906f2 0x364069859b1bc6 0x1d4407280bf038e 0x10a4030855109ee) (w 0x3a5a009c009006e 0x36c06cc00d0806 0x184063878b019e 0xdc21480130012)))) (q (q (q (w 0x36d445c84c68027 0x22ac37184950c1e 0x1da423a881d102a 0x2443f887b0d0a) (w 0xc063813310fa 0x2dc524800900c2 0x4c06381d10266 0x39459c800900c2)) (q (w 0xde030855b0ea2 0x11c02889d710a1 0x21cc2af81d10366 0x18406380370266) (w 0x125402040378012 0x4cc001887d10fe 0x140048061018e 0x11e03081d10083))) (q (q (w 0x143c786c50149 0x275c42d40a58ed2 0x6cc0288003014a 0x184063855f0852) (w 0xde01b80470082 0x73a020c775148d 0xdc02040478796 0x36d442b40138026)) (q (w 0x74435b81b300a2 0x184009855f01fe 0x340443c4037818e 0xc009895f006e) (w 0x2ce201bc0c700c2 0x1063a880e50ab6 0x2502028c0d9019d 0x1adc1c7805116c2)))))) (q (q (q (q (q (w 0x2264030878b01fe 0x2262028c013006e 0x14443c80370512 0x4cc43b40138026) (w 0x253c0638759051e 0x4e00480610026 0x614021841502a1 0x13476382b10212)) (q (w 0x13340f240378ad2 0x3324185810f0926 0x2fc09a81c7024a 0x1cbc398800900e2) (w 0x7b407285670122 0x2d640094043822a 0x136092824c8027 0x1460e8816f1621))) (q (q (w 0x1cbc16881310499 0x159c588814d00a2 0x1adc004813903a2 0x1ac0b380ba80a3) (w 0x86405380950832 0x156403b84e10562 0x60465a4061841a 0x28e4008406b8012)) (q (w 0x2e44372806b1286 0x8c03089331efe 0x15644b589150ca6 0x254443d87a112de) (w 0x262008c0090026 0x13dc03b81390392 0x1ae004855901d6 0x32c0ae8d39025d)))) (q (q (q (w 0x36a444d820703f2 0x1ac4a18559041a 0x3a038c0090026 0x1162007c5590d42) (w 0x774036835303f2 0xe3c1d782811136 0x19c49182fb04aa 0x25a4038800f11de)) (q (w 0x1e842ac896f0022 0x25ac48a801310f6 0x84a008c00912a2 0x24008896b122a) (w 0x207402f401196b2 0x17fc51c85e50972 0x2e44362898d0026 0x2e44371805f89f2))) (q (q (w 0x140c002868108ea 0x8340d740718ed2 0x246075818110ee 0x1ae44e806b112d) (w 0x2440388a451472 0x1ac43240718026 0x1c6038801080d7 0x1294002847500bd)) (q (w 0x1da4347898d1722 0xc5c101405f8022 0x1ac1a68221017e 0xde41c7825504fa) (w 0x46449180670752 0x2e443628b0900be 0x4c3b480710d1e 0x17e2818011000a))))) (q (q (q (q (w 0x1ae0cc8b5b05dd 0x32c75b815d025d 0x22540838071840e 0x1c2048c559041a) (w 0x1c62ac820d03f2 0x224a030c23500c1 0x4451c80910032 0x1c45c886c5041a)) (q (w 0x184009898d0b9a 0x18602f8013000a 0x1ca406b8019125d 0x83400880131472) (w 0x27f200cc93f12aa 0x12942f2806709f2 0xebc5c8898d1852 0x443b48b09191a))) (q (q (w 0x14030801880cf 0x12c4c6401980be 0x1da458480230097 0x6400985590022) (w 0x4c00f804a8047 0x643b48b09000a 0x17c011893f0022 0xd3c27c80e88033)) (q (w 0x2c2403381d502d6 0x7e008898d0ed2 0x6600c887f000a 0x25da011c425032d) (w 0x1a4434286fd001e 0x29242cd800c8097 0x228c6d4838f1296 0x4c3d0801300a6)))) (q (q (q (w 0x228c2cd8dbc80a7 0x17e0098181001a 0x139c058804f0885 0x1e8406181f90f42) (w 0x1b5405e40618026 0x1da458480678f02 0x1bb420e81da80e3 0x78403889770123)) (q (w 0x166c2e08ca1009e 0x15641bc837f00c2 0x252c6d488a30022 0xeb400987a100be) (w 0x7f4387833280c3 0x28c21280ab1812 0x7e43d082110216 0x110a038c4e7040e))) (q (q (w 0x25600984e71362 0x21a033c76900cd 0x19c37086d306ca 0x25dc46188ab0f02) (w 0x31f402781e10122 0x2542cd85c11942 0x139c038893b0796 0x4403081eb10c2)) (q (w 0x36a445187690ab2 0x4c3d0805f1296 0x1e84025404f8012 0x440098005009e) (w 0x7e422e404b80a6 0x85c025805c809f 0x7a00cc0130032 0x7e0028b910d8a))))))) (q (q (q (q (q (q (w 0x340c08d812101d9 0x7fc0b680c11c7a 0x1dc3ab8dd3082e 0x8642aa84e1005e) (w 0xc14279402f8012 0x25ec0028ad91e12 0x345c037886117ce 0x25dc10c8ef9191a)) (q (w 0x1dc4a580f7005e 0xbe3b4801302e6 0x31140bb8e811031 0x3d4c6e981ff0d7e) (w 0x10a40a78d0112ee 0xbc0b980130aaa 0x440628034805f 0x2182008c019000a))) (q (q (w 0xd649d814f1f1e 0x4dc00b81a50395 0x1c4437786ed0242 0x6746d182db015a) (w 0x82418984e70a92 0x1bb4388404b8012 0x67402582db1942 0x5e407d84e900da)) (q (w 0x152401a84e70626 0x6044a5801112ee 0xbc49d897b0026 0x7c0a781731df2) (w 0x3be445f80090032 0x4600f801902e6 0x24ec00885130031 0x1e8400f8019005e)))) (q (q (q (w 0x7c1d340118026 0x6ba008c0110026 0x2d64008401381d6 0x2402680828023) (w 0x29c5c080368033 0x7e2b084e10272 0x1ac21280cd08c9 0x834441402f82ba)) (q (w 0x6bc65a403583da 0x407586cb12ba 0x24106822d12e2 0x21ec004896f0022) (w 0x25ac10940378012 0xde00280370012 0x12e43b802b1109 0x136008820d006a))) (q (q (w 0x444ad80891109 0xc5c6b9819680a7 0x21dc09c81830ad2 0x2bc04980530056) (w 0x440254053809a 0xeb41bc80528097 0x9a029c5ff03de 0x97c002805302aa)) (q (w 0x14e00880370d02 0x32346928c670855 0xf2452f81ef0b02 0x188c002805304b2) (w 0x4401b868104be 0x17651c826080a7 0x17e008804b01ae 0x4407581af00b9))))) (q (q (q (q (w 0x13c04d8e5680c3 0x13e2ac82610196 0x9c000802d0362 0x90402f825900c2) (w 0x13401b804b00a6 0x52401140538022 0x29c50980730272 0x14c4ac8883009a)) (q (w 0x341de85c88047 0x1e7488007011e 0x1a0c0038047004d 0x194c2ff80231276) (w 0x220c4c1804d006e 0x1e008805312b2 0x1c011c79f0051 0x1e00880531306))) (q (q (w 0x11e008825f04ba 0x12b2029c10f0279 0x5442908ca701c6 0x174402fc0eb00ca) (w 0x52427b89c100a6 0x25643aa80770a9e 0x13ca032c0111306 0x2f9c6468ad91a4a)) (q (w 0x9c4bd80050402 0x18a4003804700ca 0x8c00480110ca6 0x8e00880471306) (w 0xe3c0b9857900f1 0x19600880271146 0xe3403f88170ca1 0x323434187bb1e12)))) (q (q (q (w 0xdc49d897b0402 0x1e02380070046 0x228c011c38f15c9 0xa40238b7e80cf) (w 0x196a003c011000e 0x1c365803d01ae 0x1b2c01e40478022 0x21cc106801300d7)) (q (w 0x1a040428027008e 0x3ebc0088007006e 0x83400f4013800e 0x224a00fca3910ca) (w 0xf400f8faf1472 0x21401380130d96 0x4401b8681000e 0x1a0404280568027))) (q (q (w 0x4e00380370026 0x14a40b185d90089 0x1e7c3658964803f 0x4400380131306) (w 0x4e008824e800f 0x444bf825d0099 0x44047805c806f 0x8941e28cea808b)) (q (w 0xf467b84530b52 0x29c2ae8573082e 0x440048027046a 0x6c40278240808f) (w 0x9c023825902ca 0x1c4bc804b008a 0x4401b895b12e2 0x50201bc0130012)))))) (q (q (q (q (q (w 0x83401380331e2a 0xe2022c011110a 0x10d413a850907aa 0x214018868d0b52) (w 0x444b8850309d6 0x84c02240318012 0x144bf80370062 0x85476b40318022)) (q (w 0xde42a486eb0166 0x4e43a9804d0016 0xf4000802b10ee 0x8ac43b804d00c2) (w 0xc40158001000e 0x1e7c01e400b8022 0xc400580110d96 0x78a01bc09d0017))) (q (q (w 0xc4003801b0a92 0x4da005c00b006e 0xc9c14e84ff0742 0x27c10a842502a2) (w 0x260c3a98049044a 0x220c0fc803512b2 0xdbc1e58ceb0022 0xd44b780630bc2)) (q (w 0xf444181bd1276 0x25dc4c189590f3e 0x6e0048011000e 0xbc6418097041d) (w 0x4e401d8cc90932 0x3ac27b8e910246 0x6f43cf8549006a 0x2444189591306)))) (q (q (q (w 0xf2c565402f8022 0xe3c2d7802f0bc2 0xf449d801b1146 0x25dc4b7879f037a) (w 0x220c4ac8983000e 0x6e00580090022 0x1942017c9c100a5 0x3234784838d18b2)) (q (w 0x1fc0a78201075a 0xbc49d800b12f6 0x260c4ac879f0052 0x19c008801b0016) (w 0x260c3cf80290036 0x232018c0110016 0x48402d808b050e 0x7042c187250e76))) (q (q (w 0xd63758c710182 0x1401a81471275 0xc400d85e112f6 0x1c4bb879f0052) (w 0x44005898312b2 0x1e7c014803100ca 0x4400d800b1306 0x440058f2b0d96)) (q (w 0x140c019814c800b 0x35459040078022 0x259c07f8217000e 0x143ac87a1022a) (w 0x143cd8011110a 0x259c01188a4800f 0x1c49e87a10086 0x2e0088005129a))))) (q (q (q (q (w 0xff45768f8f0451 0x2ccc4ad81570016 0xc4bc81ed022a 0x25340198007000a) (w 0x2e002879b0022 0x2c06488a112b5 0x1e0088005000e 0x2e9c49e8683039d)) (q (w 0xc4bc8971000e 0x44005800503da 0x1e002879b0012 0x1e6c005c0111371) (w 0x1e8a002c005000e 0x221449e894d00a2 0x9a003c0050022 0x24ea00dc0110f36))) (q (q (w 0x28ea011c02b005e 0x275c0a28855040a 0x14497825b06a6 0xa5c1748732804f) (w 0x1a847a284131ebe 0x133437880270456 0x15a4111856b002e 0x2fc0758959125e)) (q (w 0x4400280090046 0xbe12d822e804f 0x9e00d86cb004d 0x8c01386cb10ed) (w 0x112c4c240238036 0x9e008802b04c2 0x17440a4862900bd 0x25640eb84f70eaa)))) (q (q (q (w 0x6c01389cb1276 0x220a013c009000e 0x4403580270096 0x4401e80070046) (w 0x3ba003c0070f36 0x5fc0e68863033e 0x16410381d31b6a 0x6e400b80eb08f2)) (q (w 0x2e3400280110392 0x24f4019817d13c6 0x4400385ff110a 0x5c3cf8006802f) (w 0x9c439e8018800f 0x3ac05f805908be 0x253200bc0050ac2 0x4400380198036))) (q (q (w 0x4cc4bf8408800f 0x1c00480050022 0x5e407e8f848037 0x14494897f03e6) (w 0x1d6400b88a50022 0x1dc4ad815702e6 0x260a00bc011127a 0x259c00380170016)) (q (w 0x2e2005c0110036 0x4cc3508017805e 0x5a00dc009000a 0x14099801b03c6) (w 0x1f4003800b0012 0x240994017800e 0x24c400386cb000a 0x1e7c0054007802e)))))))) (q (q (q (q (q (w 0x1e0088019000e 0x183400a84c11949 0x7bc1a88d250c26 0x34664859b004a) (w 0x3ac21484f70aa6 0x44002892912fe 0x22144b382510012 0x2e008817d0022)) (q (w 0x259c0058a8f0265 0x1c00480050022 0xac4aa80688017 0x1d6401e86cb000a) (w 0x3600580070022 0x20410b81e90245 0x25dc00f8005098a 0x1a4401e88610852))) (q (q (w 0x24002879b12de 0x6fc06940158022 0x34410b8e9109ee 0x2fc0758429002a) (w 0x36d442140158012 0x28200ac005002a 0xfc0b4899d037e 0x8466480d3146e)) (q (w 0x3a4427b8123025a 0x10a410280d1042e 0x2400a80bf01d6 0x7ec3658216802b) (w 0x2fc00a88791106 0x228a00ac0090852 0x543cd803d086a 0x2c003800d0022)))) (q (q (q (w 0x53c24a8af68017 0x1c005800502e6 0x1c0088018800f 0x1e8405a8982800f) (w 0x74078400b8022 0x2c00280110392 0x44003894d110a 0x1e7c00980070f3e)) (q (w 0x4cc0144007800e 0x2e00280090022 0xa2006c503000d 0x25c434780851946) (w 0x1400880071306 0x57c18a40138012 0x2fc412b835302b2 0x25e43118cbb04b6))) (q (q (w 0x444b88929001e 0x9640048007000a 0x260c3478085005a 0x24002801112e2) (w 0x3392007c00d000e 0x1c1e5868f07a2 0x9dc1b14015800a 0xb1c1484017800a)) (q (w 0x64c00b81450756 0x54036807500f6 0x1a3c494897f1b6a 0x1c00289710796) (w 0x2a6c79380110012 0x15642ff81f9040e 0x4400389710d1e 0x2b2a00ac009000a))))) (q (q (q (w 0x54130838f0b66 0x25c41e5868f010a 0x140048011000e 0x1a3c042802d001e) (w 0x14008898312e2 0x4c004800d000e 0x3c1278054801f 0x1092007c00d0022)) (q (w 0x42c10284e51812 0x297c4eb82f910c2 0x28e4451800503f2 0x3c000893b1106) (w 0x3c0008959001a 0x44b2800b001a 0x25946e5800d001e 0x34003800f0002))) (q (q (w 0x25ec0a980048017 0x340078001124a 0x2c007800112ca 0x6007879f001a) (w 0x3540208ba70151 0x14a4099888503a2 0x25c400189790d0a 0x2400380050022)) (q (w 0x400889b9001a 0xc3cd80008007 0x259c00380111646 0xe000879b0022) (w 0x187a10001 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h15 h27 h28 h32 h44 h58 h59 h62 h64 h91 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z796 32),Z1775,Z2437⟩,⟨⟨Z160,Z3935,Z160,Z160⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1911 37),Z2649⟩,⟨⟨Z463,Z4047,Z463,Z463⟩,(R u32 Z1193 32),(R u121 Z2109 121),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z593,Z4161,Z593,Z593⟩,(R u62 Z1507 62),(R u37 Z2278 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,Z1811,Z2488⟩,⟨⟨Z184,Z3956,Z184,Z184⟩,(R u21 Z1046 21),(R u37 Z1969 37),(R u120 Z2679 120)⟩,⟨⟨Z484,Z4093,Z484,Z484⟩,(R u57 (R u27 Z1251 27) 57),Z2166,(R u121 Z2930 121)⟩,⟨Z650,(R (R Z1552 u96 96) u126 126),Z2333,(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,Z925,(R (R Z1844 u44 44) u164 164),Z2577⟩,⟨⟨Z336,Z4002,Z336,Z336⟩,(R u21 Z1077 21),Z2022,Z2700⟩,⟨⟨Z505,Z4115,Z505,Z505⟩,Z1335,Z2217,(R u121 Z2974 121)⟩,⟨Z707,(R u101 (R u65 Z1703 65) 101),Z2370,Z3417⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3915,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z956 27),(R u37 (R Z1888 u5 5) 37),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u1 Z408 1),Z4026,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1132 21),(R u120 Z2054 120),Z2806⟩,⟨⟨(R u15 Z530 15),Z4135,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1443 u91 91) u96 96),Z2260,(R u128 Z3096 128)⟩,⟨(R u32 (R u15 Z780 15) 32),Z1751,Z2394,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3670,(R u1 Z10 1),(R u1 Z10 1)⟩,Z818,Z1785,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z172,Z3942,Z172,Z172⟩,Z1018,(R u101 Z1933 101),Z2656⟩,⟨⟨Z470,Z4081,Z470,Z470⟩,(R Z1205 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 (R u120 Z2900 120) 128)⟩,⟨Z600,(R u62 (R u32 Z1513 32) 62),(R u101 Z2304 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,Z898,Z1818,Z2537⟩,⟨⟨Z247,Z3984,Z247,Z247⟩,(R u21 Z1057 21),(R u101 Z1986 101),Z2683⟩,⟨⟨Z491,Z4101,Z491,Z491⟩,Z1288,Z2170,(R u121 Z2934 121)⟩,⟨(R (R Z666 u69 69) u79 79),(R u32 Z1620 32),(R u62 Z2341 62),Z3319⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,Z930,Z1851,Z2589⟩,⟨⟨Z363,Z4008,Z363,Z363⟩,(R u21 Z1083 21),(R Z2035 u56 56),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u27 Z515 27),Z4119,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1339,Z2221,(R u121 Z2981 121)⟩,⟨Z719,Z1724,(R Z2379 u126 126),Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3921,(R u65 Z129 65),(R u65 Z129 65)⟩,Z972,(R u101 Z1892 101),Z2626⟩,⟨⟨(R u1 Z420 1),Z4031,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1156 85),Z2064,(R Z2830 u56 56)⟩,⟨⟨Z547,Z4141,Z547,Z547⟩,(R u21 Z1456 21),Z2264,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u15 Z784 15),Z1755,(R u15 Z2400 15),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3692,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),Z1796,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z176,Z3948,Z176,Z176⟩,Z1029,(R u101 Z1938 101),Z2663⟩,⟨⟨Z474,Z4085,Z474,Z474⟩,(R u120 Z1224 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2908 120)⟩,⟨Z612,(R u62 Z1518 62),(R u101 Z2316 101),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1825,Z2551⟩,⟨⟨Z291,Z3993,Z291,Z291⟩,(R u85 Z1062 85),(R u101 Z1997 101),Z2687⟩,⟨⟨Z497,Z4105,Z497,Z497⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨Z690,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u62 Z2346 62),Z3325⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3906,(R u1 Z92 1),(R u1 Z92 1)⟩,Z934,Z1867,Z2593⟩,⟨⟨Z396,Z4016,Z396,Z396⟩,(R u85 Z1107 85),Z2046,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u15 Z519 15),Z4125,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2252,(R u121 Z3028 121)⟩,⟨(R u15 Z725 15),Z1729,Z2385,Z3496⟩⟩,⟨⟨⟨Z149,Z3927,Z149,Z149⟩,Z989,(R u101 Z1898 101),Z2639⟩,⟨⟨(R u65 Z441 65),Z4038,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u120 Z2840 120)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4147,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R u85 Z1487 85),Z2269,(R u57 Z3118 57)⟩,⟨Z788,Z1761,Z2411,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z862 65) 85),Z1800,(R u128 Z2471 128)⟩,⟨⟨Z180,Z3952,Z180,Z180⟩,Z1039,Z1958,Z2675⟩,⟨⟨Z479,Z4089,Z479,Z479⟩,(R u57 (R u27 Z1239 27) 57),Z2160,(R u57 Z2926 57)⟩,⟨Z616,Z1543,Z2325,Z3263⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,(R (R Z1839 u44 44) u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u15 Z305 15),Z3997,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1068 85),Z2009,(R u120 Z2691 120)⟩,⟨⟨Z501,Z4109,Z501,Z501⟩,Z1319,Z2203,(R u121 Z2942 121)⟩,⟨Z700,(R u37 (R u1 Z1677 1) 37),Z2359,Z3359⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3910,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z944 27),(R u37 Z1874 37),Z2606⟩,⟨⟨Z403,Z4022,Z403,Z403⟩,(R u85 Z1111 85),Z2050,(R Z2776 u56 56)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4130,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,Z1436,Z2256,Z3052⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),Z1735,(R u15 Z2389 15),Z3519⟩⟩,⟨⟨⟨Z156,Z3931,Z156,Z156⟩,Z996,(R u37 Z1906 37),Z2644⟩,⟨⟨Z455,Z4042,Z455,Z455⟩,Z1182,(R u121 Z2096 121),Z2850⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4153,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1500,Z2273,(R Z3155 u126 126)⟩,⟨Z792,Z1770,Z2420,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u32 Z797 32),Z1782,Z2439⟩,⟨⟨Z161,Z3937,Z161,Z161⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1913 37),Z2650⟩,⟨⟨Z465,Z4049,Z465,Z465⟩,Z1194,Z2117,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z594,Z4166,Z594,Z594⟩,(R u62 Z1510 62),(R u37 Z2281 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3774,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,Z1813,(R u57 Z2490 57)⟩,⟨⟨Z185,Z3958,Z185,Z185⟩,(R u21 Z1048 21),(R u37 Z1970 37),(R u120 Z2680 120)⟩,⟨⟨Z486,Z4094,Z486,Z486⟩,(R u121 Z1268 121),Z2167,(R u121 Z2931 121)⟩,⟨Z651,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u62 Z2335 62),(R u128 (R (R Z3313 u96 96) u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3895,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,Z1845,Z2583⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4003,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1078 21),Z2026,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z506,Z4116,Z506,Z506⟩,Z1336,Z2218,(R u121 Z2975 121)⟩,⟨Z713,(R u101 (R u65 Z1704 65) 101),Z2373,Z3418⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3917,(R u65 Z126 65),(R u65 Z126 65)⟩,Z959,(R u101 Z1889 101),(R Z2617 u179 179)⟩,⟨⟨(R u1 Z414 1),Z4027,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1133 21),Z2055,Z2823⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4136,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,(R (R Z1445 u91 91) u96 96),Z2261,(R u128 Z3097 128)⟩,⟨(R u15 Z781 15),Z1752,(R u15 Z2395 15),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3689,(R u1 Z11 1),(R u1 Z11 1)⟩,Z821,Z1787,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z173,Z3943,Z173,Z173⟩,Z1020,(R u101 Z1934 101),Z2657⟩,⟨⟨Z471,Z4082,Z471,Z471⟩,(R u120 Z1215 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2901 120)⟩,⟨Z605,(R u32 Z1514 32),(R u101 Z2310 101),Z3211⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,Z1819,Z2541⟩,⟨⟨Z284,Z3989,Z284,Z284⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u120 Z2684 120)⟩,⟨⟨Z492,Z4102,Z492,Z492⟩,Z1296,Z2188,(R u121 Z2935 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z2342,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3901,(R u1 Z89 1),(R u1 Z89 1)⟩,Z931,Z1857,Z2590⟩,⟨⟨Z369,Z4011,Z369,Z369⟩,(R u21 Z1085 21),Z2042,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z516,Z4121,Z516,Z516⟩,Z1340,Z2222,(R u121 Z2982 121)⟩,⟨Z720,Z1726,(R Z2381 u126 126),Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3922,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z983 u91 91),(R u101 Z1894 101),Z2630⟩,⟨⟨(R u65 Z434 65),Z4033,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R u120 Z2837 120)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4142,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R (R Z1470 u31 31) u157 157),Z2265,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u32 (R u15 Z785 15) 32),Z1756,(R u15 Z2401 15),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),Z1797,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z177,Z3949,Z177,Z177⟩,Z1036,(R u101 Z1939 101),Z2667⟩,⟨⟨Z475,Z4086,Z475,Z475⟩,(R u120 Z1227 120),Z2154,(R u57 Z2923 57)⟩,⟨Z613,(R u62 Z1519 62),(R u101 Z2317 101),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3818,(R Z61 u130 130),(R Z61 u130 130)⟩,Z904,Z1830,Z2553⟩,⟨⟨(R Z296 u69 69),Z3994,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1998 101),Z2688⟩,⟨⟨Z498,Z4106,Z498,Z498⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨(R Z697 u142 142),Z1659,(R u62 Z2348 62),Z3327⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3907,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,Z1868,Z2594⟩,⟨⟨Z400,Z4017,Z400,Z400⟩,(R u85 Z1108 85),(R u120 Z2047 120),Z2753⟩,⟨⟨(R u27 Z520 27),Z4126,(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2253,(R u121 Z3036 121)⟩,⟨(R u15 Z728 15),Z1730,(R u15 Z2386 15),Z3500⟩⟩,⟨⟨⟨Z150,Z3928,Z150,Z150⟩,Z990,(R u101 Z1901 101),Z2641⟩,⟨⟨(R u65 Z443 65),Z4039,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u120 Z2841 120)⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,(R u85 Z1490 85),Z2270,(R u121 Z3143 121)⟩,⟨(R u32 Z789 32),Z1762,Z2413,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z868 65) 85),Z1801,(R u128 Z2475 128)⟩,⟨⟨Z181,Z3953,Z181,Z181⟩,Z1040,(R u37 Z1959 37),Z2676⟩,⟨⟨Z480,Z4090,Z480,Z480⟩,(R u57 Z1242 57),Z2161,(R u57 Z2927 57)⟩,⟨Z617,(R (R Z1548 u96 96) u126 126),Z2329,(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R (R Z1840 u44 44) u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u15 Z309 15),Z3998,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1069 85),Z2011,(R u120 Z2692 120)⟩,⟨⟨Z502,Z4111,Z502,Z502⟩,Z1325,Z2205,(R u121 Z2943 121)⟩,⟨Z701,(R u37 (R u1 Z1678 1) 37),Z2362,Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3911,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z945 27),(R u37 Z1875 37),Z2610⟩,⟨⟨Z404,Z4023,Z404,Z404⟩,(R u85 Z1112 85),(R u120 Z2051 120),(R u120 Z2791 120)⟩,⟨⟨(R u15 Z525 15),Z4132,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1440,Z2257,(R u128 Z3084 128)⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),Z1737,Z2390,Z3521⟩⟩,⟨⟨⟨Z157,Z3932,Z157,Z157⟩,Z1001,(R u37 Z1907 37),Z2645⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R u32 Z1187 32),(R u121 Z2100 121),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4156,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u32 Z1501 32),Z2274,(R u62 Z3166 62)⟩,⟨(R u32 Z793 32),Z1771,Z2425,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R u1 Z7 1),(R u1 Z7 1)⟩,Z814,Z1783,Z2444⟩,⟨⟨Z163,Z3939,Z163,Z163⟩,Z1016,(R u37 Z1915 37),Z2651⟩,⟨⟨Z466,Z4079,Z466,Z466⟩,(R u32 Z1196 32),Z2124,(R u120 Z2895 120)⟩,⟨Z597,(R u32 Z1511 32),(R u37 Z2287 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,Z896,Z1814,Z2511⟩,⟨⟨Z186,Z3960,Z186,Z186⟩,(R u21 Z1050 21),(R u37 Z1972 37),Z2681⟩,⟨⟨Z488,Z4097,Z488,Z488⟩,(R u121 Z1271 121),Z2168,(R u121 Z2932 121)⟩,⟨Z654,(R (R (R Z1602 u79 79) u91 91) u96 96),(R u62 Z2339 62),Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3896,(R u65 Z71 65),(R u65 Z71 65)⟩,Z927,Z1846,Z2586⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,(R u21 Z1080 21),Z2029,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,Z1337,Z2219,(R u121 Z2976 121)⟩,⟨Z717,Z1712,(R Z2376 u126 126),Z3420⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3918,(R u65 Z127 65),(R u65 Z127 65)⟩,Z968,(R u101 Z1890 101),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u1 Z415 1),Z4028,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1141 21),(R u120 Z2056 120),Z2824⟩,⟨⟨(R u27 Z532 27),Z4138,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1447,Z2262,Z3102⟩,⟨(R u15 Z782 15),Z1753,(R u15 Z2398 15),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z824 u79 79) u96 96),Z1788,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z174,Z3944,Z174,Z174⟩,Z1023,(R u101 Z1936 101),Z2661⟩,⟨⟨Z472,Z4083,Z472,Z472⟩,(R u120 Z1218 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 (R u120 Z2902 120) 128)⟩,⟨Z607,(R u62 (R u32 Z1515 32) 62),(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,Z900,Z1821,Z2547⟩,⟨⟨Z287,Z3991,Z287,Z287⟩,(R u85 Z1060 85),(R u101 Z1995 101),(R u120 Z2685 120)⟩,⟨⟨Z495,Z4103,Z495,Z495⟩,Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨Z671,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R u62 Z2343 62),Z3322⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3904,(R u1 Z90 1),(R u1 Z90 1)⟩,Z932,Z1865,Z2591⟩,⟨⟨Z371,Z4012,Z371,Z371⟩,(R u85 Z1103 85),(R u120 Z2043 120),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u15 Z517 15),Z4123,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2250,(R u121 Z3026 121)⟩,⟨Z722,Z1727,Z2382,Z3491⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,(R Z986 u91 91),(R u101 Z1895 101),Z2632⟩,⟨⟨(R u65 Z437 65),Z4036,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u120 Z2838 120)⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4143,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R u85 Z1481 85),Z2267,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u15 Z786 15),Z1758,(R u15 Z2402 15),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z847 1) 21),Z1798,(R u128 Z2464 128)⟩,⟨⟨Z178,Z3950,Z178,Z178⟩,Z1037,(R u101 Z1941 101),(R Z2670 u56 56)⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,(R Z1229 u96 96),Z2155,(R u57 Z2924 57)⟩,⟨Z614,(R u62 Z1520 62),(R u101 Z2320 101),(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,Z906,Z1831,Z2560⟩,⟨⟨(R Z298 u69 69),Z3995,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1065 85),(R u101 Z1999 101),Z2689⟩,⟨⟨Z499,Z4107,Z499,Z499⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2196 u59 59) u171 171),(R u121 Z2940 121)⟩,⟨Z698,(R u37 (R u1 Z1666 1) 37),Z2351,Z3328⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3908,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z941 27),Z1869,Z2600⟩,⟨⟨Z401,Z4020,Z401,Z401⟩,(R u85 Z1109 85),Z2048,(R u62 Z2770 62)⟩,⟨⟨Z521,Z4127,Z521,Z521⟩,Z1434,Z2254,(R u121 Z3037 121)⟩,⟨(R u15 Z731 15),Z1732,Z2387,Z3505⟩⟩,⟨⟨⟨Z151,Z3929,Z151,Z151⟩,Z992,(R u101 (R Z1904 u69 69) 101),Z2642⟩,⟨⟨(R u65 Z446 65),Z4040,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1171 85),Z2086,(R u120 Z2842 120)⟩,⟨⟨Z566,Z4149,Z566,Z566⟩,(R u85 Z1493 85),Z2271,(R u121 Z3144 121)⟩,⟨Z790,Z1763,Z2414,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z873 65) 85),Z1808,(R u128 Z2477 128)⟩,⟨⟨Z182,Z3954,Z182,Z182⟩,Z1041,(R u37 Z1960 37),Z2677⟩,⟨⟨Z481,Z4091,Z481,Z481⟩,(R u57 Z1245 57),Z2164,(R u57 Z2928 57)⟩,⟨Z618,(R (R Z1549 u96 96) u126 126),Z2330,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,Z923,(R (R Z1842 u44 44) u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z323 u5 5),Z4000,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1073 85),Z2016,Z2693⟩,⟨⟨Z503,Z4113,Z503,Z503⟩,Z1328,Z2214,(R u121 Z2944 121)⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),Z2366,Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3912,(R u65 Z117 65),(R u65 Z117 65)⟩,Z946,(R u37 Z1878 37),Z2613⟩,⟨⟨Z405,Z4024,Z405,Z405⟩,Z1129,Z2052,(R u120 Z2792 120)⟩,⟨⟨(R u27 Z528 27),Z4133,(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R Z1441 u91 91) u96 96),Z2258,(R u128 Z3085 128)⟩,⟨Z777,Z1749,(R u15 Z2391 15),Z3524⟩⟩,⟨⟨⟨Z158,Z3933,Z158,Z158⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1908 37),Z2646⟩,⟨⟨Z460,Z4044,Z460,Z460⟩,Z1188,(R u121 Z2102 121),(R u120 Z2889 120)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4157,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R u32 Z1503 32),Z2275,(R u62 Z3168 62)⟩,⟨(R u32 Z794 32),Z1773,(R Z2432 u79 79),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R u1 Z9 1),(R u1 Z9 1)⟩,Z816,Z1784,Z2450⟩,⟨⟨Z164,Z3941,Z164,Z164⟩,Z1017,(R u101 Z1932 101),Z2655⟩,⟨⟨Z469,Z4080,Z469,Z469⟩,(R u32 Z1199 32),Z2135,(R u128 (R u120 Z2899 120) 128)⟩,⟨Z599,(R u32 Z1512 32),(R u37 Z2291 37),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,Z1817,(R u121 Z2516 121)⟩,⟨⟨Z187,Z3982,Z187,Z187⟩,(R u21 Z1052 21),(R u101 Z1985 101),Z2682⟩,⟨⟨Z489,Z4098,Z489,Z489⟩,(R u121 Z1280 121),Z2169,(R u121 Z2933 121)⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R Z1604 u79 79) u91 91) u96 96),Z2340,Z3318⟩⟩,⟨⟨⟨Z87,Z3899,Z87,Z87⟩,Z929,Z1848,Z2588⟩,⟨⟨Z359,Z4007,Z359,Z359⟩,(R u21 Z1081 21),(R Z2034 u56 56),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u15 Z513 15),Z4118,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1338,Z2220,(R u121 Z2980 121)⟩,⟨Z718,Z1723,(R Z2378 u126 126),Z3447⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3920,(R u65 Z128 65),(R u65 Z128 65)⟩,Z969,(R u101 Z1891 101),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z417 1),Z4029,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1142 21),(R u120 Z2057 120),(R Z2829 u56 56)⟩,⟨⟨Z542,Z4140,Z542,Z542⟩,(R u21 Z1452 21),Z2263,Z3105⟩,⟨(R u32 (R u15 Z783 15) 32),Z1754,Z2399,Z3551⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3691,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z827 u79 79) u96 96),Z1791,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z175,Z3947,Z175,Z175⟩,Z1026,(R u101 Z1937 101),Z2662⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,(R u120 Z1221 120),(R (R Z2142 u58 58) u170 170),(R u128 (R u120 Z2903 120) 128)⟩,⟨Z611,(R u62 (R u32 Z1516 32) 62),(R u101 Z2313 101),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,Z901,Z1822,Z2548⟩,⟨⟨Z288,Z3992,Z288,Z288⟩,(R u85 Z1061 85),(R u101 Z1996 101),(R u120 Z2686 120)⟩,⟨⟨Z496,Z4104,Z496,Z496⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨Z684,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R u62 Z2345 62),Z3323⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3905,(R u1 Z91 1),(R u1 Z91 1)⟩,Z933,Z1866,Z2592⟩,⟨⟨Z372,Z4015,Z372,Z372⟩,(R u85 Z1104 85),(R u120 Z2045 120),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4124,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2251,(R u121 Z3027 121)⟩,⟨Z723,Z1728,Z2383,Z3495⟩⟩,⟨⟨⟨Z146,Z3926,Z146,Z146⟩,(R Z988 u91 91),(R u101 Z1896 101),Z2636⟩,⟨⟨(R u65 Z440 65),Z4037,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u120 Z2839 120)⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4145,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,(R u85 Z1482 85),Z2268,(R u57 Z3117 57)⟩,⟨(R u32 (R u15 Z787 15) 32),Z1760,Z2409,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z849 1) 21),Z1799,Z2468⟩,⟨⟨Z179,Z3951,Z179,Z179⟩,Z1038,Z1957,(R u120 Z2674 120)⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,Z1235,Z2158,(R u57 Z2925 57)⟩,⟨Z615,Z1532,(R u101 Z2322 101),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,Z908,Z1837,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,(R u85 Z1066 85),(R u101 Z2000 101),(R u120 Z2690 120)⟩,⟨⟨Z500,Z4108,Z500,Z500⟩,Z1316,Z2198,(R u121 Z2941 121)⟩,⟨Z699,(R u37 (R u1 Z1672 1) 37),Z2356,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3909,(R u1 Z104 1),(R u1 Z104 1)⟩,Z943,Z1870,Z2604⟩,⟨⟨Z402,Z4021,Z402,Z402⟩,(R u85 Z1110 85),(R u120 Z2049 120),(R u62 Z2771 62)⟩,⟨⟨(R u27 Z522 27),Z4128,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1435,Z2255,(R u121 Z3039 121)⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),Z1734,Z2388,Z3517⟩⟩,⟨⟨⟨Z155,Z3930,Z155,Z155⟩,Z995,Z1905,Z2643⟩,⟨⟨(R u65 Z450 65),Z4041,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1180,(R u121 Z2093 121),Z2849⟩,⟨⟨(R (R Z587 u44 44) u140 140),Z4151,(R (R Z587 u44 44) u140 140),(R (R Z587 u44 44) u140 140)⟩,Z1496,Z2272,(R u121 Z3150 121)⟩,⟨(R u32 Z791 32),Z1765,Z2416,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z875 65) 85),Z1809,Z2483⟩,⟨⟨Z183,Z3955,Z183,Z183⟩,(R u21 Z1044 21),(R u37 Z1961 37),(R u120 Z2678 120)⟩,⟨⟨Z482,Z4092,Z482,Z482⟩,(R u57 (R u27 Z1248 27) 57),Z2165,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z643 u5 5),(R (R Z1550 u96 96) u126 126),(R u62 Z2332 62),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,(R (R Z1843 u44 44) u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z333,Z4001,Z333,Z333⟩,(R u85 (R Z1075 u69 69) 85),Z2020,Z2697⟩,⟨⟨Z504,Z4114,Z504,Z504⟩,Z1331,Z2215,(R u121 Z2945 121)⟩,⟨Z706,(R u101 (R u65 Z1698 65) 101),Z2368,Z3415⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3913,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z954 27),(R u37 Z1882 37),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z406,Z4025,Z406,Z406⟩,(R u21 Z1130 21),(R u120 Z2053 120),(R Z2804 u126 126)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4134,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,(R (R Z1442 u91 91) u96 96),Z2259,(R u128 Z3095 128)⟩,⟨(R u15 Z778 15),Z1750,(R u15 Z2392 15),Z3525⟩⟩,⟨⟨⟨Z159,Z3934,Z159,Z159⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1910 37),Z2647⟩,⟨⟨Z462,Z4045,Z462,Z462⟩,(R u32 Z1190 32),(R u121 Z2106 121),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4160,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u62 (R u32 Z1504 32) 62),Z2276,(R u62 Z3178 62)⟩,⟨Z795,Z1774,Z2435,Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
