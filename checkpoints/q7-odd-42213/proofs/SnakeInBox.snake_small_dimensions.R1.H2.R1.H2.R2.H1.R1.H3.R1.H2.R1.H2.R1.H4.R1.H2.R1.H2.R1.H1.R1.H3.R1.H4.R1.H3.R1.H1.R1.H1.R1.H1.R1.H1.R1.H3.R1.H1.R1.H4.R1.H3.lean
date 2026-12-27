import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2744923 : Store4 := (node (node (node (node (node (lf 57349) (lf 100617059360903) (lf 52232641372183) (lf 3227941)) (node (lf 9731956871) (lf 7583703081) (lf 123710025162959) (lf 3187075)) (node (lf 47832446984199) (lf 139100906021045) (lf 62129722662989) (lf 136351656640566)) (node (lf 12819112091) (lf 7315529805) (lf 1761463) (lf 12819112091))) (node (node (lf 4630814725) (lf 8560118009301034123400) (lf 122060556427418) (lf 3178813)) (node (lf 1204243) (lf 103916265447589) (lf 53332622934048) (lf 100065759117336)) (node (lf 14429905047) (lf 69823216672815) (lf 1135039063399170220) (lf 131955623329876)) (node (lf 6509830169) (lf 5436465223) (lf 69826438225983) (lf 6509830169))) (node (node (lf 4764917767) (lf 11879686309) (lf 105181121531399715726983196) (lf 3195211)) (node (lf 46730922074117) (lf 855785096552431766) (lf 128108474179749) (lf 117658213859356)) (node (lf 7969822190145161560200) (lf 4026925088) (lf 132507191861423) (lf 139653010145376)) (node (lf 55528894308389) (lf 53331750412305) (lf 3162371) (lf 55528894308389))) (node (node (lf 92918464454791) (lf 7449600047) (lf 121510330736797) (lf 3277149)) (node (lf 99516339658901) (lf 104466222637210) (lf 66528037642343) (lf 139649252048936)) (node (lf 3394345040695296950284) (lf 127008023044231) (lf 141303419347121) (lf 3394345040695296950284)) (node (lf 1368103) (lf 712789) (lf 3293455) (lf 1368103)))) (node (node (node (lf 1106053) (lf 26940786663461) (lf 119311441764505) (lf 3227943)) (node (lf 13892706439) (lf 132503030849705) (lf 17114603743) (lf 92368640737296)) (node (lf 100615582834835) (lf 139100905971869) (lf 68726792429645) (lf 1753174)) (node (lf 855771900466610318) (lf 7315628109) (lf 68726792364093) (lf 855771900466610318))) (node (node (lf 13221568645) (lf 483375) (lf 53332555816989) (lf 3162431)) (node (lf 10134659219) (lf 101167217803412) (lf 9445746397716005191888) (lf 123155503644696)) (node (lf 18143619751945) (lf 17114325179) (lf 62129856897103) (lf 123159664394326)) (node (lf 15100813469) (lf 7449731143) (lf 69826371108926) (lf 15100813469))) (node (node (lf 13355786375) (lf 15906218149) (lf 139103322218715) (lf 3342667)) (node (lf 46732801122309) (lf 101717107875993) (lf 1062977070777794724) (lf 131951865233436)) (node (lf 12550643867) (lf 125908377247941) (lf 1080995317645164718) (lf 138553766936676)) (node (lf 10773132750418941878276) (lf 12396644407632502292496) (lf 3252619) (lf 10773132750418941878276))) (node (node (lf 92919001325701) (lf 16040468655) (lf 53332690034775) (lf 3293535)) (node (lf 117110136316053) (lf 8389107771) (lf 62129454227497) (lf 123157382692916)) (node (lf 103914386186381) (lf 126458200121478) (lf 9445818464107209818288) (lf 103914386186381)) (node (lf 56628540153895) (lf 712723) (lf 3293461) (lf 56628540153895)))) (node (node (node (lf 1409359877) (lf 468396903785332744) (lf 136903762026649) (lf 3195179)) (node (lf 44533509398537) (lf 132503030833297) (lf 17114587343) (lf 117657408552976)) (node (lf 14429659287) (lf 1135011022429847708) (lf 13429788193594314162220) (lf 1966192)) (node (lf 999903581619536014) (lf 15906513101) (lf 68726725247036) (lf 999903581619536014))) (node (node (lf 13221666949) (lf 12483674284) (lf 68725987057749) (lf 3178821)) (node (lf 29138736029715) (lf 34638307581975) (lf 9445746397715736690848) (lf 136349643374616)) (node (lf 17593863929864) (lf 4228358193) (lf 69826438291503) (lf 136353804124246)) (node (lf 88521223381137) (lf 14027448519) (lf 141304358904033) (lf 88521223381137))) (node (node (lf 1122313) (lf 1433647) (lf 139103053766813) (lf 3260753)) (node (lf 83418980840616371454885892) (lf 136901614182553) (lf 60480119693382) (lf 98967321215016)) (node (lf 1286173) (lf 125358017388676) (lf 62129856716849) (lf 138553901154406)) (node (lf 125906229469349) (lf 123709085573265) (lf 3326211) (lf 125906229469349))) (node (node (lf 756688309946753156) (lf 1450033) (lf 69825498701903) (lf 3260781)) (node (lf 117110136283269) (lf 8389107765) (lf 128108608659625) (lf 139650057355316)) (node (lf 103914386137229) (lf 181425459019852) (lf 2040039) (lf 103914386137229)) (node (lf 10846928735012546469894) (lf 50583239688212) (lf 3277079) (lf 10846928735012546469894)))) (node (node (node (lf 2483134469) (lf 128104447385737) (lf 6376104027) (lf 3326251)) (node (lf 7674566190327676371080) (lf 4026966052) (lf 53332690051105) (lf 139647641436176)) (node (lf 12282159251) (lf 4228309039) (lf 139104396091565) (lf 117661971955796)) (node (lf 2214830097) (lf 15906611405) (lf 140754468700348) (lf 2214830097))) (node (node (lf 1543577607) (lf 7315267629) (lf 68725987057693) (lf 3342661)) (node (lf 15944596496389) (lf 34088551759894) (lf 59380608049188) (lf 98966515908636)) (node (lf 7969714099905612644488) (lf 4161241136) (lf 132507192058063) (lf 126458870415456)) (node (lf 1351717) (lf 16040714383) (lf 141303956250849) (lf 1351717))) (node (node (lf 22541666230281) (lf 4228243495) (lf 139103322218701) (lf 3277139)) (node (lf 99516339626131) (lf 4228358203) (lf 1908841) (lf 123156577386536)) (node (lf 51131384602653) (lf 1468220762757849094) (lf 508967238012370992) (lf 139654083887216)) (node (lf 125906229436549) (lf 132505178579089) (lf 3227913) (lf 125906229436549))) (node (node (lf 112710479126669) (lf 3288703017) (lf 12913288357382577635406) (lf 3285391)) (node (lf 30238247673863) (lf 68723570810925) (lf 136905372803241) (lf 123157516910646)) (node (lf 8117414157133615939724) (lf 14631420108) (lf 2089175) (lf 8117414157133615939724)) (node (lf 96218610196615) (lf 120960574849172) (lf 3293467) (lf 96218610196615))))) (node (node (node (node (lf 155653) (lf 1035923583082487942) (lf 51682885550102) (lf 3309861)) (node (lf 11745239183) (lf 7583703057) (lf 15101321431) (lf 3219847)) (node (lf 10256777027746147745798) (lf 139100906021021) (lf 62129722662957) (lf 138550679928886)) (node (lf 10403111055) (lf 5436448781) (lf 2039929) (lf 10403111055))) (node (node (lf 9463472261) (lf 8560118009301034107016) (lf 1810525) (lf 3277117)) (node (lf 1543675923) (lf 103916265447573) (lf 436900847076114464) (lf 1245208)) (node (lf 118209782145159) (lf 11732696719070832541742) (lf 1135037413527748780) (lf 136353669906516)) (node (lf 6509830161) (lf 6376005711) (lf 8523726942) (lf 6509830161))) (node (node (lf 4765048839) (lf 15906250925) (lf 105181121517887267174711324) (lf 3244363)) (node (lf 46732801155093) (lf 101717107974313) (lf 129757943210180) (lf 123155772080156)) (node (lf 50029725442067) (lf 1613893) (lf 140203773452463) (lf 126459138850916)) (node (lf 55528088969221) (lf 62128917192781) (lf 3187075) (lf 55528088969221))) (node (node (lf 92919001325703) (lf 4058562945784431820814) (lf 139103053717661) (lf 3293533)) (node (lf 117108525703317) (lf 1548349) (lf 62129454243881) (lf 100067638165556)) (node (lf 86322065875085) (lf 126458200178887) (lf 132507057660081) (lf 86322065875085)) (node (lf 30239724216359) (lf 745557) (lf 3326223) (lf 30239724216359)))) (node (node (node (lf 1204359) (lf 22542605918217) (lf 123709622509721) (lf 3309863)) (node (lf 13892968591) (lf 132503030849681) (lf 14967070935) (lf 100065222246416)) (node (lf 118207768879251) (lf 139100905906333) (lf 68726792429613) (lf 1835104)) (node (lf 999887088542466190) (lf 3984911095072614285324) (lf 8389492828) (lf 999887088542466190))) (node (node (lf 11074117765) (lf 163831125229612) (lf 68725718605909) (lf 3211583)) (node (lf 84672462880915) (lf 103366241058964) (lf 8302034753247350751392) (lf 125354526933016)) (node (lf 17593863946260) (lf 12819292335) (lf 69826572574799) (lf 125358687682646)) (node (lf 10805780625) (lf 7449862223) (lf 1153061708313116862) (lf 10805780625))) (node (node (lf 13355835527) (lf 12684992653) (lf 123709890977949) (lf 3178833)) (node (lf 83417800140907063963435012) (lf 101716973658265) (lf 1892455) (lf 136349911810076)) (node (lf 14698127515) (lf 117111747289221) (lf 1974385) (lf 139653278580836)) (node (lf 10773348923201055662084) (lf 12396716465226540220432) (lf 3260675) (lf 10773348923201055662084))) (node (node (lf 92919001391241) (lf 11745419407) (lf 69825498701915) (lf 3318163)) (node (lf 99516339626117) (lf 68723570860085) (lf 66527500738601) (lf 125356405981236)) (node (lf 121506572230797) (lf 647245) (lf 9445818464106941382832) (lf 121506572230797)) (node (lf 56627600613383) (lf 1522266157846528018) (lf 3326229) (lf 56627600613383)))) (node (node (node (lf 2483101701) (lf 468400752277372936) (lf 136904298930329) (lf 3244331)) (node (lf 1771031555610981269512) (lf 132503030800529) (lf 9371954918371161194702) (lf 123154966773776)) (node (lf 100615582834823) (lf 1564735) (lf 13429788191944442740780) (lf 2031736)) (node (lf 1318945) (lf 14832738501) (lf 141304224653501) (lf 1318945))) (node (node (lf 13221798021) (lf 1417261) (lf 53332555767837) (lf 3195205)) (node (lf 46730922074131) (lf 4161200166) (lf 9445746396616225063072) (lf 138548666662936)) (node (lf 119307280507017) (lf 4228358177) (lf 13503521126143398363182) (lf 138552827412566)) (node (lf 123705863938201) (lf 14966989007) (lf 141304224751857) (lf 123705863938201))) (node (node (lf 22541666164743) (lf 3288719399) (lf 123709890928845) (lf 3293521)) (node (lf 86321931657363) (lf 1116994424628740264) (lf 60480119693350) (lf 100066832859176)) (node (lf 51131384569883) (lf 125358554259588) (lf 62129722499121) (lf 139653412798566)) (node (lf 125905424130181) (lf 132505178595473) (lf 3350935) (lf 125905424130181))) (node (node (lf 9887797121270329483268) (lf 3288719401) (lf 69825364451415) (lf 3309933)) (node (lf 1237015) (lf 4094009373) (lf 132506789404841) (lf 1490998)) (node (lf 6936696433977169445004) (lf 1695949) (lf 2040023) (lf 6936696433977169445004)) (node (lf 10847144907794660253702) (lf 120960776315076) (lf 3293463) (lf 10847144907794660253702)))) (node (node (node (lf 4630618117) (lf 8560118009301034123428) (lf 778331) (lf 3178801)) (node (lf 7674638256168252850316) (lf 4026966036) (lf 53332689952801) (lf 85772107743256)) (node (lf 14429642899) (lf 8523341879) (lf 139104127590605) (lf 123159530176596)) (node (lf 6509830173) (lf 15906480269) (lf 139104060407996) (lf 6509830173))) (node (node (lf 2617319431) (lf 4094009381) (lf 68725718556749) (lf 3293511)) (node (lf 29139004497941) (lf 105015777091735) (lf 57181383196708) (lf 100066027552796)) (node (lf 7969822190145161576596) (lf 4161241120) (lf 132507192058031) (lf 131956428636256)) (node (lf 29140078370853) (lf 8781650092566125265038) (lf 1157564759124410608) (lf 29140078370853))) (node (node (lf 9739988966106397196292) (lf 3154436111) (lf 123709890863261) (lf 3342675)) (node (lf 117108525670547) (lf 12819341499) (lf 62129454243941) (lf 125355600674856)) (node (lf 51131384569877) (lf 1468229558850871302) (lf 508966138500743216) (lf 138555109113976)) (node (lf 810742502202318980) (lf 132506252353681) (lf 3326217) (lf 810742502202318980))) (node (node (lf 95118293049477) (lf 3288702993) (lf 123710025195735) (lf 3309935)) (node (lf 47830433718279) (lf 68723570810909) (lf 1117024664621465768) (lf 125356540198966)) (node (lf 8117414157133615890572) (lf 1679437) (lf 2089143) (lf 8117414157133615890572)) (node (lf 127005338443943) (lf 990910679573102740) (lf 3326235) (lf 127005338443943))))) (node (node (node (node (lf 155655) (lf 1035927981531652230) (lf 999917878962077846) (lf 3326245)) (node (lf 13892722831) (lf 91882494582086001678942224) (lf 140202833862863) (lf 83572547584016)) (node (lf 10256777044238822162438) (lf 103915996946589) (lf 68727060930637) (lf 139650191573046)) (node (lf 12819062927) (lf 6241755205) (lf 1153058409375531192) (lf 12819062927))) (node (node (lf 10000343173) (lf 385069) (lf 53332555817045) (lf 3309885)) (node (lf 172051) (lf 103366442524836) (lf 53332622835744) (lf 116558433779736)) (node (lf 1253401) (lf 12819325111) (lf 1957999) (lf 138552693194836)) (node (lf 10805813401) (lf 7449747535) (lf 8523726910) (lf 10805813401))) (node (node (lf 10134560903) (lf 12684992677) (lf 105181121531399715324264476) (lf 3260747)) (node (lf 29139004465157) (lf 101717107974297) (lf 129757943210148) (lf 125354795368476)) (node (lf 1270064576834265106) (lf 55531042086981) (lf 131407143362735) (lf 131956697071716)) (node (lf 55528894341157) (lf 53331750395921) (lf 3195139) (lf 55528894341157))) (node (node (lf 84122371432581) (lf 11879702695) (lf 139103053652125) (lf 3162463)) (node (lf 99516071190661) (lf 4094124085) (lf 66527500754985) (lf 1474612)) (node (lf 103914386186389) (lf 117661570228358) (lf 9445818464107210014928) (lf 103914386186389)) (node (lf 56628003282983) (lf 696339) (lf 3178773) (lf 56628003282983)))) (node (node (node (lf 9798992004) (lf 26940786647049) (lf 136904298930389) (lf 3326247)) (node (lf 927837190414786694) (lf 97318390276241) (lf 17114587355) (lf 1179664)) (node (lf 10268893319) (lf 851282596235411612) (lf 13429788193594314358828) (lf 1867876)) (node (lf 999903581619568790) (lf 14027432133) (lf 8389492796) (lf 999903581619568790))) (node (node (lf 13221601413) (lf 1433773) (lf 68725718605853) (lf 3326271)) (node (lf 1220629) (lf 846777897163456660) (lf 9445746397716005191840) (lf 126454038577176)) (node (lf 13745371906056) (lf 17114325175) (lf 69826572574767) (lf 126458199326806)) (node (lf 15100813465) (lf 7449731087) (lf 141304359002353) (lf 15100813465))) (node (node (lf 13356032135) (lf 15906349229) (lf 139103053766869) (lf 3211601)) (node (lf 83418980732527781374738436) (lf 136901614280873) (lf 61029942616103) (lf 138548935098396)) (node (lf 14698373275) (lf 125908377182341) (lf 62129856946257) (lf 131956831289446)) (node (lf 99517413531813) (lf 12396716473473078771728) (lf 3293443) (lf 99517413531813))) (node (node (lf 756688309476966532) (lf 12819226767) (lf 53332690001999) (lf 3178861)) (node (lf 117108525670533) (lf 4094074925) (lf 66528037642281) (lf 126455917625396)) (node (lf 121508719730843) (lf 745549) (lf 9445818463007429755056) (lf 121508719730843)) (node (lf 56628540203047) (lf 1744981) (lf 3211543) (lf 56628540203047)))) (node (node (node (lf 4630585349) (lf 468400752277356552) (lf 1117012018962530456) (lf 3260715)) (node (lf 2951623176328392572936) (lf 1080961229026328744) (lf 1843297) (lf 126453501706256)) (node (lf 118207768879239) (lf 4228341815) (lf 139104396091621) (lf 2064508)) (node (lf 2214830105) (lf 15906480325) (lf 140754468831452) (lf 2214830105))) (node (node (lf 7231862348606289805445) (lf 3288703013) (lf 68725987057741) (lf 3227973)) (node (lf 29139004465171) (lf 4161200150) (lf 1876069) (lf 139648178307096)) (node (lf 119309428007049) (lf 4228259873) (lf 13503584177088541343790) (lf 139652339056726)) (node (lf 123705863938193) (lf 16040730831) (lf 141304224751841) (lf 123705863938193))) (node (node (lf 13745036271621) (lf 4228259887) (lf 139103322218709) (lf 3342673)) (node (lf 99516071190675) (lf 1116994424628740248) (lf 57181517430822) (lf 1376296)) (node (lf 33537319477269) (lf 56630687948871) (lf 508967238281003088) (lf 136355548954736)) (node (lf 99517413499013) (lf 132506252353741) (lf 3178761) (lf 99517413499013))) (node (node (lf 86321394720901) (lf 3288719377) (lf 69825364418639) (lf 3342701)) (node (lf 30238247673875) (lf 8389107757) (lf 132506789388457) (lf 116560447045686)) (node (lf 8117288054694580748428) (lf 1794253) (lf 2039991) (lf 8117288054694580748428)) (node (lf 10847144912193109417990) (lf 120960776315028) (lf 3326231) (lf 10847144912193109417990)))) (node (node (node (lf 2483200005) (lf 8560081976655523119240) (lf 6376087579) (lf 3211569)) (node (lf 7674638256168252850312) (lf 3557064724) (lf 53332555735073) (lf 92369177608216)) (node (lf 12282159239) (lf 8523341871) (lf 139104127590573) (lf 125358553464916)) (node (lf 2214797329) (lf 8707854109071898083468) (lf 1153060608667254972) (lf 2214797329))) (node (node (lf 4764803079) (lf 7315234853) (lf 68725718491165) (lf 3342663)) (node (lf 46731190542357) (lf 12416639127) (lf 486445941139210276) (lf 1277980)) (node (lf 7969822186296669536392) (lf 34088887386144) (lf 140203907735759) (lf 136354475212896)) (node (lf 55528357437477) (lf 1712209) (lf 1157564759124410592) (lf 55528357437477))) (node (node (lf 9740061023700435124228) (lf 7449468967) (lf 139103322218653) (lf 3178845)) (node (lf 117110136283283) (lf 12685107355) (lf 66527500755045) (lf 126455112319016)) (node (lf 51131384569869) (lf 127008023109831) (lf 132507192107217) (lf 139654889193596)) (node (lf 1026915284316102788) (lf 1080987069898670284) (lf 3293453) (lf 1026915284316102788))) (node (node (lf 918828892453707908) (lf 7583703085) (lf 140202833862875) (lf 3342703)) (node (lf 47832447000599) (lf 95509714816837451367415836) (lf 1941613) (lf 126456051843126)) (node (lf 10805797015) (lf 5436448837) (lf 1892567) (lf 10805797015)) (node (lf 100616656707719) (lf 1761367) (lf 3178789) (lf 100616656707719))))) (node (node (node (node (lf 141838207991812) (lf 1384489) (lf 123709622509781) (lf 3211559)) (node (lf 11745222791) (lf 97318524493969) (lf 15101321423) (lf 85771570872336)) (node (lf 10268893331) (lf 139100905971885) (lf 68727060930605) (lf 1736788)) (node (lf 14966546575) (lf 7315497029) (lf 2072701) (lf 14966546575))) (node (node (lf 11074084997) (lf 483373) (lf 68725987057755) (lf 3326269)) (node (lf 1812127763) (lf 103366442524820) (lf 53332488618016) (lf 117657945423896)) (node (lf 18143619768341) (lf 140200551866551) (lf 69826572574823) (lf 139652204838996)) (node (lf 10805813393) (lf 6375989319) (lf 8523595838) (lf 10805813393))) (node (node (lf 11208302727) (lf 11611185293) (lf 123709890978005) (lf 3293515)) (node (lf 46732801187861) (lf 136901614297269) (lf 127558718357668) (lf 126454307012636)) (node (lf 10537361555) (lf 1459212463857246212) (lf 140203773255855) (lf 136354743648356)) (node (lf 55528894275589) (lf 62128917192721) (lf 3227907) (lf 55528894275589))) (node (node (lf 92918464454789) (lf 12819243183) (lf 1826911) (lf 3211615)) (node (lf 117108257235077) (lf 4094124061) (lf 66528037642341) (lf 116560312827956)) (node (lf 121506572230805) (lf 126457663250566) (lf 9445818464107210014896) (lf 121506572230805)) (node (lf 30239321546759) (lf 745559) (lf 3277077) (lf 30239321546759)))) (node (node (node (lf 1089541) (lf 468400752277372964) (lf 123709622493337) (lf 3162411)) (node (lf 44532435656713) (lf 132503030833321) (lf 14967038159) (lf 116557896908816)) (node (lf 12282175639) (lf 1135011022429913260) (lf 13429734148748914294828) (lf 1884262)) (node (lf 999903581619568782) (lf 14832771277) (lf 8389361724) (lf 999903581619568782))) (node (node (lf 11074183301) (lf 1532079) (lf 53332555767885) (lf 3350935)) (node (lf 15944596496403) (lf 1499191) (lf 9445746397716005126304) (lf 131951596797976)) (node (lf 17593863946248) (lf 17114325167) (lf 69826438291535) (lf 131955757547606)) (node (lf 15100813457) (lf 4058707078566841466894) (lf 141304359002337) (lf 15100813457))) (node (node (lf 7305658333200028598407) (lf 15906218125) (lf 121510733455517) (lf 3244369)) (node (lf 83418980840614172431630340) (lf 136901614280857) (lf 61029808136231) (lf 139648446742556)) (node (lf 981886983818403986) (lf 116561924366468) (lf 62129856946225) (lf 136354877866086)) (node (lf 99517145063557) (lf 132506252353743) (lf 3318163) (lf 99517145063557))) (node (node (lf 756688309946753158) (lf 8781505959783715618958) (lf 69825498701911) (lf 3244397)) (node (lf 117110136348821) (lf 4094074909) (lf 132506789404901) (lf 131953475846196)) (node (lf 103914654638229) (lf 745551) (lf 2089209) (lf 103914654638229)) (node (lf 56628540137479) (lf 51132995510293) (lf 3227927) (lf 56628540137479)))) (node (node (node (lf 1409392645) (lf 97318121808009) (lf 1117015867454570648) (lf 3309867)) (node (lf 6493974569610265067656) (lf 1482805) (lf 53332690051153) (lf 138548129792016)) (node (lf 118209782161559) (lf 8523341883) (lf 139104396091597) (lf 2080894)) (node (lf 53328528777241) (lf 13758931085) (lf 140754468831420) (lf 53328528777241))) (node (node (lf 1105927) (lf 4094042157) (lf 53332555702301) (lf 3293509)) (node (lf 46732801122323) (lf 3691298838) (lf 59380608049220) (lf 92369446043676)) (node (lf 6789122479188201341064) (lf 4094042145) (lf 13503584176538181550126) (lf 125359358771296)) (node (lf 123705863905425) (lf 13893165199) (lf 141304224686305) (lf 123705863905425))) (node (node (lf 22541666164741) (lf 7449485359) (lf 123709890928797) (lf 3162451)) (node (lf 117108257235091) (lf 1116994424628641944) (lf 1071984270166769830) (lf 117659019165736)) (node (lf 51129505521685) (lf 56630687883271) (lf 508967238281003056) (lf 138554572243056)) (node (lf 125906229502117) (lf 123709085556881) (lf 3211529) (lf 125906229502117))) (node (node (lf 95118293082253) (lf 7583703087) (lf 12913153249393756520526) (lf 3211631)) (node (lf 47830433718291) (lf 8389107741) (lf 136904835899561) (lf 117659958689846)) (node (lf 8117414157133615939732) (lf 1794255) (lf 2089191) (lf 8117414157133615939732)) (node (lf 100617059377319) (lf 118761551593620) (lf 3277083) (lf 100617059377319)))) (node (node (node (lf 4630683653) (lf 8560118005452542083208) (lf 14967070875) (lf 3309873)) (node (lf 7674638256168252833928) (lf 32988905898004) (lf 53332622934096) (lf 98966247473176)) (node (lf 14429642887) (lf 69823216705591) (lf 1080994217999302828) (lf 126458065109076)) (node (lf 53328528744465) (lf 1695823) (lf 2089087) (lf 53328528744465))) (node (node (lf 2617434119) (lf 7315365933) (lf 105180088500219139439820828) (lf 3162443)) (node (lf 29138736029701) (lf 12819292327) (lf 130307766132933) (lf 116558702215196)) (node (lf 7969822190145161576584) (lf 4161142816) (lf 140203907735727) (lf 138553498501216)) (node (lf 29139809902597) (lf 62128917192783) (lf 1157564758855909600) (lf 29139809902597))) (node (node (lf 84122371432583) (lf 4228243471) (lf 139103053717709) (lf 3244381)) (node (lf 86321931657349) (lf 12819325083) (lf 57731273498665) (lf 131952670539816)) (node (lf 2213753419977885646860) (lf 118211393151111) (lf 141303419347177) (lf 2213753419977885646860)) (node (lf 1026919682631049348) (lf 1080978823360118928) (lf 3326221) (lf 1026919682631049348))) (node (node (lf 1216014783430647814) (lf 3288670225) (lf 15101321435) (lf 3252619)) (node (lf 47832446984211) (lf 103916399665309) (lf 68727060930661) (lf 131953610063926)) (node (lf 10805797007) (lf 6241787981) (lf 1892535) (lf 10805797007)) (node (lf 127004935774343) (lf 6376054855) (lf 3195173) (lf 127004935774343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c3afc0650019 0x75418282ac8ec3 0x30c14d41d581d6 0x1d96061812a8ec7) (w 0x1d9e0298057000d 0x1da619081e30565 0x17f430981cb0456 0x17042e385c30b92)) (q (w 0x3f4095476b800e 0x1dbe29385a48edb 0xfd428a803106a1 0xde23b8c59507e6) (w 0x323b9c48708fe 0x394006477581b6 0x434006477781aa 0x1d43bdc1070ef3))) (q (q (w 0x1dfe15e82a68efb 0xbbc3c0c0bb0535 0x1e160d6813e8f07 0x1e1e38984110e0d) (w 0x3a41fa47898d46 0x1e362b787168f17 0x19c23c7c6830c81 0x103c38346718cf2)) (q (w 0x102c38447918e16 0xc6c2d347938e16 0x1e5e2d785988f2b 0x1afa3ccc4dd0e6d) (w 0xaca3cdc6b901d2 0x62a12dc25f04b6 0x13f42cd425f834a 0x3a4372479d8846)))) (q (q (q (w 0x128a3d0c7070f3f 0x14542ce44a388ce 0x173e2e785f28f47 0xdc430b866b0c8d) (w 0x15cc38445f38456 0xa9a3d3c7130f4b 0x37400647a981ba 0xeb61d685a28f57)) (q (w 0x108c3d6c2e30b31 0x18623d7c16102be 0xb0230cc22b0ba6 0xc242cc47b183fa) (w 0x17be33f85ee8f67 0x1e6c07080e30dcd 0x1e6e23183f48dcf 0x1ed6227846106f1))) (q (q (w 0x1b4636882c90dc5 0x1b4416582c50da5 0x17d62e985f48da3 0x16723dbc2410461) (w 0xa9a3dcc4650a2e 0x7dc16047bb8612 0x1ace21886b28f7b 0x10123dfc4fd0b39)) (q (w 0x116425447c18906 0x1f1622883788f87 0x12c230bc6170455 0x1eca3e3c1ad0912) (w 0x42400647c988ba 0xbbc14d41098226 0x10e417d858e8f97 0x1b9407887aa8f9b))))) (q (q (q (q (w 0x1f4606b800c8f9f 0xa0419f47d381ce 0x1d404b47d58636 0x1f660c983408faf) (w 0xaca3edc31b067d 0x34c00647dd8636 0x124a3f0c0df0fbf 0x1e3c33b441f883e)) (q (w 0x1f8e299849386e2 0x184c3f2c67f0b8d 0xc1c11847e7800e 0x1f9432147e98602) (w 0x323f2c371000e 0x114421047eb8232 0xc2c11847ed8296 0x11943e243038606))) (q (q (w 0x1f160e084ba8617 0x322e8c5d30ba1 0xa9a2e9c0eb01b2 0x70410747ef81b2) (w 0x1eea3f9c4e90fe3 0x68425047f581d6 0x1fe6178829a8fef 0xcea3fdc2f10b1d)) (q (w 0x1ffe17887fd8342 0x20061a082810da9 0xbc4401c5070b19 0x201e1388340900b) (w 0x1292404c54f0b19 0xef4253480b878e 0x17242e38006901b 0x15ac1c88522901f)))) (q (q (q (w 0x5240c645238ace 0x1c3427f87109023 0x205602c812e9027 0x19f20edc03303b5) (w 0xb3437248178c32 0x20661c3858a859b 0xa7240dc1fb0461 0x524118481d8186)) (q (w 0x1f9e3f3822a903f 0xd3a410c1d70549 0x10c43fd434f872a 0x184e309822a8ff7) (w 0x8c2321c64306e1 0x108217fc30505fe 0x209624688238296 0x1fca413c43307e1))) (q (q (w 0x91415347f38502 0x170c2ea805c9053 0xb82415c0070b82 0x171c3b3482d8292) (w 0xbbc1a045c78b92 0x170c2e080068b93 0x170e21984a08b83 0x4ba3b3c2f70b1d)) (q (w 0x52c1bc482f81f2 0x20ce21986ba9063 0x1c2241ac0bf0261 0x11341bc483788de) (w 0xd34263483988be 0xd0414087109077 0x20fe07e82b6907b 0x1632420c0330019)))))) (q (q (q (q (q (w 0x51c0bb484385e2 0x211e03b809a908b 0x26a424c2230da9 0x11bc370484b8522) (w 0x11bc38b46d78dae 0x213e0a380aa909b 0x1e41ee485181b6 0x214e0d88097013a)) (q (w 0x4da42ac2cf0dc9 0x19404c4857821e 0x216e0ed84c290b3 0xa6a42ec14b02ed) (w 0x13fc2c540c7818e 0x218640b853290bf 0x218e21c819b0941 0x199e1b8878f0ccd))) (q (q (w 0x1d442c478f88f2 0xc3e16e830e90b3 0x1a2a432c27f0681 0x91418848678506) (w 0x21ae237879490d3 0x155a436c3b10955 0x6541a0486f89fa 0x2f435d487185ee)) (q (w 0xa94017877e90e7 0x21d6041809c8eff 0x5ea43bc5270b45 0x1a0c319487980ee) (w 0x17ca43dc64d0c67 0x134a43ec52f0a62 0x13f42cb487f8a4e 0x220e1e784b09103)))) (q (q (q (w 0x12c2442c4830961 0x1632443c3cf0902 0x9409d488989fe 0xb6c434488b827e) (w 0xab2434c2a9054e 0x108c2cc488d81c2 0x9401382ac911f 0x224e0a481769123)) (q (w 0x165a44ac4e50e1d 0x99c3db48978a2a 0x226607483f68f6f 0x1a44dc3910965) (w 0x13ac3a245d18ba2 0x20c0c8489d89da 0xc461178310913f 0xaa20ecc1d90551))) (q (q (w 0x149c2ab48299052 0xb0413581909143 0xac0bd48a38656 0x229e22a83f4914b) (w 0x1aea454c02907ed 0x1b1a455c70305ee 0x1af2456c75105ee 0x1c42457c71505ee)) (q (w 0x91c0ee48b189da 0x102444c48b38056 0xaf615e877e916b 0x21fa3bfc1b110b1) (w 0x11d41d6485989b6 0x17362e68006875b 0x1a2e2c5c5000d 0x183c11540078b96))))) (q (q (q (q (w 0x183e308822a8b97 0xdc2115c6150455 0x19041b846118c7e 0x18fe32283708c2b) (w 0xdc2320c64706e1 0x19641f543718c92 0x191e32d83ea8c8b 0x18a21f5c65707d5)) (q (w 0x1a0433246298d02 0x172e34085ca8c93 0xfaa308c6810c21 0x1a0c2ff43eb8d02) (w 0x171634185c48bff 0x1852307c6830c1d 0x19fc2ec46158d06 0x180633f86008bb3))) (q (q (w 0x18d2304c67f0c11 0x19e432846358cfe 0x1e33c80068ca3 0x18fa115c6790455) (w 0x19ac2ee463f8cf2 0x178633585e08bbb 0x17e22f4c66b0bd1 0x19ac31b45f98cd6)) (q (w 0x18ee335863a8c6f 0x198a329c66b0ca5 0x19ac33446578cd6 0x173633585cc8cb3) (w 0x18b2320c66b0c81 0x18bc2f1462d8c5e 0x181631786048bc7 0x18322fdc62f0bf5)))) (q (q (q (w 0x18bc2ed460d8c5e 0x17ae31785ea8bb7 0x177a313c62f0c4d 0xdd43b845df8c5e) (w 0x196e0e0829c8c5f 0xa62331c1c10979 0xbc436646658382 0x13ac386466985de)) (q (w 0x20a401381dc8cd7 0x9342cc46798552 0xaa2340c51f0cff 0xe1c2f9468383a2) (w 0x1dc625c84bb0472 0x1c3243fc1cf0551 0x139c3a648b789ce 0x7f400648b989ba))) (q (q (w 0x1a0634085949177 0x1a0245ec3cf0951 0x11542ca83f3072a 0xbe01782a4917f) (w 0xd02460c631068d 0xf8c3f248c38502 0xf0c25348c587ca 0x232602988c4918f)) (q (w 0x232e27e85250aad 0x169a466c0f5101d 0xf0c1b848cf88d6 0x233c2e888d1877e) (w 0x5ec45982aa91a7 0x235e05c813091ab 0x41246cc1e909a5 0x156a46dc0070be2))))))) (q (q (q (q (q (q (w 0xc8a3cec4a70f3a 0x84a46ec60f0c56 0x1fb246fc12f0562 0x46c055448b8916) (w 0x1fb606c811b828e 0x2cc46dc03f11b5 0x4c409782130182 0x232602b88c891c3)) (q (w 0x144a471c0bd0262 0x1742472c6410ce6 0x4bc06080b301f2 0x2cc09548e78262) (w 0x14c2e848e981ea 0x23ae47488e700ae 0x1d1a476c0f50569 0x12823a3c4ed09d2))) (q (q (w 0x23c621288ef88d6 0x23261df88c911c1 0x108c3df48e18786 0x23423dfc4a70ab6) (w 0x23d647588f387c6 0x23d42bc857b0ded 0x1d1c38381a10f3a 0x23d447087be91ef)) (q (w 0x23dc2df81a10f7e 0x1c1c3a3854b092a 0xbf4115862291eb 0x231e21788c691ef) (w 0x1b3c23180ef11a9 0x23ee00385e691f3 0x23b400e80d101f2 0x237c098812f042a)))) (q (q (q (w 0x23be21488ee91fb 0x236a47fc24103b9 0x4bc10980af0172 0x70c1a348db8262) (w 0x23e2480c4b70972 0x2bc0b048f98fb6 0x173421480730286 0x15c02988d10bba)) (q (w 0x237c17986190c2e 0xcfc1a083150632 0x234a0a1c3c3078e 0x1b3a2eec31b11da) (w 0x23e42ee8699034e 0x50c47e805700a6 0xf1c1f68207052e 0xb6418e86188287))) (q (q (w 0x57e2ef807302be 0x29c0af82f30681 0x14c2e880af0256 0xf0c1e388db00ae) (w 0x57e19f88ef11a2 0x1c5a2eec4630b31 0x50c2ee86bd02be 0x152c24a85bf0f7e)) (q (w 0x50e47a87470342 0x57e07a80af0255 0xc6446f85c70c25 0xbcc19f83150b8f) (w 0x23da0afc15f0682 0x118c35e47bf847e 0x1c242bc814291a7 0x236e07783f48287))))) (q (q (q (q (w 0x2bc2e648f588c6 0x23f629384d091f3 0x10cc47183bf094d 0xb8c1a048e3918e) (w 0xada0a1c1430342 0x1dc04b490383ce 0x3e446649058102 0x50e1408142919b)) (q (w 0x129a483c431094d 0xeac25248f391e6 0x242646883710ab2 0x12e2464c8c9094d) (w 0x189c17e8503037a 0xa5c46484251212 0x23ca313c8e3118e 0x189c4758909084a))) (q (q (w 0xd0419f88c705b2 0x129a313c7490342 0x23a42e348c991c2 0xcfc17482f51192) (w 0x189c21881a10682 0x162c21389088b8f 0xbd41e182610c32 0xcfc2ad855705d2)) (q (w 0x1c7427f81a10682 0x50c14085c70e4a 0xb41a845c78e8e 0x3bc0bd83f9072e) (w 0x12f402b8346805b 0x18c44804397842a 0xf0c2c584270c22 0x189e27f855b077e)))) (q (q (q (w 0x1c32392c48f0809 0xfb414087150c4e 0x50e3a381430b8e 0x171e12a82570b49) (w 0x189e12a82570b51 0x1d1e1e586150c99 0x2326308866d0a21 0x1c5a470c2390702)) (q (w 0x8e446448e38af2 0x23ae00f84bc9193 0x18e2479c2390a21 0x242600f83470ba2) (w 0x1bca485c57d0df9 0xdf425b490d8b02 0xe8c0a1874711c2 0x128413f88e308d6))) (q (q (w 0xae2487c1a1094e 0x1642488c25504a6 0x24562858913846e 0x245e30b86530795) (w 0x162a48cc2e90b1d 0xe8c48b491b8a12 0x245e48c84a71236 0x245a43dc87b0795)) (q (w 0x24560d0891504e6 0x245247dc8fb01a1 0x243e487814304fe 0x1fda48ac1b90555) (w 0x10426a490f921e 0x95c12984d2922f 0x15c0608130923b 0xfc41a288c4923f)))))) (q (q (q (q (q (w 0xe9c1d584d0868b 0x245e01f89169243 0x23aa491c37d068d 0xdb41e548eb8386) (w 0xe2425e492586de 0x2bc2214927870a 0x18fc40786610166 0xfbc25b49298c86)) (q (w 0xe2446449019202 0x10dc2f380d09257 0xc5c2f9822b085e 0x28c15582e30676) (w 0x70c0978131015a 0x68414b81b9041a 0x11c420c827904e6 0x1064238892b0972))) (q (q (w 0x19d2115c90f0286 0x24022f3c8f30c32 0xc5c2f386190c72 0x2b415582e30676) (w 0x9cc0dc820d0262 0x684252837f04f2 0x24ac18b88ce91e7 0x168a2f3c4b90bce)) (q (w 0xdfc2f38901874a 0x50c11584a511e6 0x9e413981a1121e 0x179e18b85a68457) (w 0x110a479c3ef1211 0xd1c05786350cbe 0x242a32fc3ef11e6 0x16b438848f38b02)))) (q (q (q (w 0x24b6171833a9217 0x184a115c22b11c5 0x13f42ca492f862a 0x11c448084a49263) (w 0x142c11b858c9267 0x34430885e4926b 0x70c09781310146 0xc5c19d40d1841a)) (q (w 0x12e42f98589041b 0xa5c0d0893301a2 0x10e421384350862 0x23ea068c9350b8e) (w 0x34447149358146 0x346386890f0456 0x842115c053105d 0x15c2e6482f803a))) (q (q (w 0x244e11c8912921f 0x183c31589330645 0xd0419f82d90be6 0x1c9c07782aa926f) (w 0x83c0dc85790d9e 0x24dc49cc31d04b2 0xbd419f834105c6 0x10d421384390682)) (q (w 0x24ee11f84b8926f 0x18ac307893d837a 0x10dc49986408c57 0x185c31082fd0852) (w 0xb6431583230b96 0xd0449e833f0682 0x70c02b82148c57 0x106449284a4927f))))) (q (q (q (q (w 0xdfc23c84a49283 0x195c4a0844306d6 0x188c31286490ca2 0x1eba312c2fd0c42) (w 0x54c38a87170b5a 0x18940ae871102b6 0xc7412c821300b2 0xcfc16c8297044a)) (q (w 0xa5c49b862b0682 0x3d410582b682a7 0x185c31885cd072e 0x162417a893f0b96) (w 0x250432f415b886a 0xac4319812b0c9a 0x83c25e8927072e 0x8ac49f81bd047e))) (q (q (w 0x5740af862482bb 0xc6418d805902b6 0xa5c0a9822b11be 0x54e1a0833f05b2) (w 0x10c416c893d11ed 0x23ca0adc2970866 0x56c130825909a6 0x3440a98341067e)) (q (w 0xfbc095415b8286 0x8fc10784bd0562 0x1c31182fd037a 0x10cc0ad88e90456) (w 0xb6449f81530862 0x50c14b8341067e 0x2b448a415381a2 0xfe20adc131042a)))) (q (q (q (w 0x6840a9415d81de 0x2cc407864e82a7 0x14c02c83450796 0xdf41c084b682bf) (w 0x84c01f88c48563 0xe8c48f815f025e 0x57e25384a10562 0x169a049c07f0125)) (q (w 0x24e4307434588e2 0xcfc48c82e305ea 0xf2c32680d10682 0x129c25083a31236) (w 0xd021cbc14302a6 0x164068839705ee 0x184c2f78104872f 0xcfc48c88df04b2))) (q (q (w 0x4c40518213007e 0xe5c10a81bd025e 0x21ea1cbc15301a2 0x1efa1f7c92306fa) (w 0xb6410784bd04b2 0x11e418e88f68b13 0x188c3248651124a 0x16240de82fd0c42)) (q (w 0x195223cc2d90746 0xe0c03983cb0bbe 0x51400385f68b13 0x16240b080a7083a) (w 0x6e415580ad0256 0xfbc23c82f30976 0xb640ad805300b2 0xa5c1a0833f05c6)))))))) (q (q (q (q (q (q (q (w 0x129c25083a3127e 0xe5c0a980d10286 0x50e0a1815e814f 0xc1c0adc5190b2d) (w 0x54c068814282bf 0xf4c04d40a7814e 0xd741dd40d1810a 0x123c04283d30a72)) (q (w 0x1a1c23186968287 0x29e0d080a682a7 0x1c321cbc5ad0b31 0xe042c540a7814e) (w 0x10761c085f287df 0x29e384866b014d 0x83223cc1c30975 0x9e430b420d85d2))) (q (q (w 0xc24155448f84e6 0xc7419f453981de 0x57e2d6815e8b13 0xcfa053c0a70e25) (w 0x179c2f945f78632 0xfdc1c983508c47 0x15cc053462587ea 0x8c43f4815a814f)) (q (w 0x18ae0de84bc82b7 0x1902319c4390ecd 0x17da324c47108d6 0x11ac32145f784e6) (w 0x10c4250464f88e2 0x197e2ba86f28ca3 0xf7234bc4ff0ab5 0xf1425347678762)))) (q (q (q (w 0x21ee21887028f7f 0xcea46fc28b0135 0xbd41a048e985ee 0xbe01782a691e7) (w 0x5ea492c2e31101 0x117c2ca493780f2 0x20c04d49398a2e 0xbfc153493d8516)) (q (w 0x29c384494181de 0x1b6c16186fa814f 0x251648e833e9287 0xa3e14782890461) (w 0xaca490c9210949 0xada4a3c31903da 0x184c2e688cd03de 0xe8426849498c2e))) (q (q (w 0x2486490894b874a 0x253604e80230135 0xde24a7c27b0681 0x254e2298951888e) (w 0x25562e5866d0a1d 0x1f24abc10103e5 0x8e04d809d0046 0xb0203ec19b0b85)) (q (w 0x9b4046495981e6 0xddc23f818d0316 0x256e2db8594811b 0x16524aec45507f5) (w 0x51c006495f8a2a 0x1b6c27386de92c3 0x258e10082c08db7 0x1d7a4b2c05f0019))))) (q (q (q (q (w 0x4fa3afc107021a 0x259e02f81ab021a 0x7724b4c5270b51 0x5020eec0330982) (w 0x4ea4b5c13b008a 0x1dc04f496d8222 0x37c032813692df 0x25ce08e800c92e3)) (q (w 0x14ac2d149758232 0xeb61d683ae92ef 0xfd20eec82903b9 0x99410143af880e) (w 0x25ee22a859c92f3 0x12e2410c3051041 0x244c1a0497d89b6 0xc41fa497f85ea))) (q (q (w 0x2ec095498187e6 0x26160d0812a9307 0x1692413c0bd104d 0x14fc2d548099012) (w 0x2626207878a930f 0x16dc4c5c3db095d 0x263e0458190931b 0x12aa067c0cf02c1)) (q (w 0x12044364161877a 0x14f424285aa90db 0x263e243898e9323 0x264e29e84910b55) (w 0x4da4cac4630b35 0x229a4cbc1ab00d6 0xe4c1fb4999881a 0x9fc19f439387ea)))) (q (q (q (w 0x267618d85a49337 0x10124cfc45307f5 0x145426249a186be 0x269618d82b49347) (w 0x269e28a851706a1 0xfda4d4c1e90fb9 0x1e6a4d5c29b015a 0x26b6204879b81c6)) (q (w 0xcea44dc89b0b39 0x4544d049af832a 0x93c29049a18902 0x26ce0ca812a9363) (w 0xce24dac47b0841 0x11f421049b78636 0xecc1da85aa9373 0x200e17a88029377))) (q (q (w 0x14824dec0fd1349 0xa042ac4521849a 0x27061788590937f 0x270e1ec8079013d) (w 0xcea4e2c0ad0535 0x26ec2b449c78336 0x3a420483f49393 0x27360d9813a9397)) (q (w 0x166c4e7c4fd0ab5 0x1e8e2db87a293a3 0x274e28a85ad0b29 0xfca026c04d06cd) (w 0x16bc2ca49d588aa 0x3a415449d788aa 0x276e0d6813a93b3 0x4f601480310279)))))) (q (q (q (q (q (w 0x27760e880d50551 0x7d24efc1b3026d 0xb0c15349e18c12 0x1a0e161868293c7) (w 0x8c417f83291059 0x279e148828b13cb 0x27a622d807902e9 0x8824f5c1d10549)) (q (w 0x17ca4f6c1fb0512 0x76a4f7c31f0642 0x7c20edc4c3048a 0x91626884d504ba) (w 0x26a261c4310b1d 0x2aa121c243049e 0x11244da40ab81ba 0x53e16f814e936b))) (q (q (w 0x93416fc2db0461 0x62a4f8c5990b2a 0xbe42c7414f829e 0x40448181ca93e7) (w 0x185c30985cd0c02 0x27de23785a693eb 0xfe44fcc4230b1d 0x27f6078887e93f7)) (q (w 0xb02474c19511d1 0x28060fb89ff8656 0x272a501c0590261 0x81c16b4a0588aa) (w 0x13f4171859a940f 0x129c2ad83410846 0xa0c1e381a31413 0x283600483509417)))) (q (q (q (w 0x283e29284670b55 0x147a508c46f0b45 0x21d2509c39b049e 0x285e0358a15850e) (w 0x12ca50cc40f114d 0xdfc2214a1b8766 0x1fde23787f6943b 0x226a50fc11d0321)) (q (w 0x101c453489b88b2 0x288627e8564914f 0x21fa4d8c39b1361 0x137426a487f8586) (w 0x289626e84d29447 0x27b2513c4dd122d 0x6d44f449ed89e6 0x277616589dc93d3))) (q (q (w 0x23f2317c44d0c5d 0x137425c48fd89b6 0x154e2a988e09453 0x22fa470c43b1235) (w 0x2403848bf8b5e 0x137c46c406f80de 0x236621d83ee80e3 0x1096212842f06e1)) (q (w 0x177247cc0b911f1 0x225436a45dd8612 0x284e509817a9237 0x245c3f34a2b8b3a) (w 0xa6412a82d90146 0xacc15b820f053a 0x8dc14c4a2d83d2 0x28b60f48a2d041e))))) (q (q (q (q (w 0x28b651680110539 0x262a517c1c70539 0x11443d9498b8b62 0x22640ee89d888a3) (w 0x77620882cf01d2 0xaca3d9c4150959 0x95c269489985b2 0xcc26083509463)) (q (w 0x28ce07e812c8983 0x28d628c83070b39 0x1166224845906f1 0x4c409780a31211) (w 0x28de1aa87e49213 0x14da51cc0ff056d 0x17940654a3b84ba 0x35409d40cb8b82))) (q (q (w 0x22dc38840d58216 0x22de083800c8217 0x144251ec3c70e21 0x28fe25d84b7047a) (w 0x166a50dca1b0959 0x116c2574a4188ba 0x9742ac4a4387aa 0x101c4ea4a4584a6)) (q (w 0x191620d8644948f 0x253a524c2f50b1d 0x92c16f4a4b833a 0x97c0ba817704da) (w 0xfc081425f831a 0x101216fc2b50566 0x168a526c0450092 0x6bc0c54a4f88e6)))) (q (q (q (w 0xd6e31e835a94a3 0x18f623984750be5 0x294e1eb83d106f1 0x2956252837f0941) (w 0x7ca52bc9ad0d8d 0x1982305c5cd0c16 0x296e50e8a598c7e 0x29763a3827b0be5)) (q (w 0x144252fc4a514aa 0x7043e284b9070e 0x17562e085d48a23 0x72c530c5cd0c05) (w 0x184c30481f094c7 0xd0418a848e94cb 0x9340bd4a678676 0x206c26b424f849e))) (q (q (w 0x454526813894d3 0x184432e843e949b 0x15f41b3840494d7 0xa6c00e8a6294db) (w 0xe8c2aa4a638532 0xc32537c52b0b46 0xa92538c22d045e 0x28c0654a738586)) (q (w 0x11b423486428197 0x14ce12b853294eb 0x29de1cc83910955 0x27f2063c2ef018d) (w 0x3f415a49fd8586 0xd96024836494f3 0x2a609f80a90281 0x4b253dc1e90565))))))) (q (q (q (q (q (q (w 0x141c2f94a7d8186 0x29fe0f482128a0f 0xd6a540c0e70281 0x216c262435b8ba2) (w 0x1f961d187e490b7 0x17ca541c4551301 0x8ec49d4a858632 0xb9417686189277)) (q (w 0x2a2617a85f2950f 0x13522eac5d500b5 0x68419f4a8b86ae 0x25661898958951b) (w 0x21f2547c31b0edd 0x14042f94a91884e 0x12c1b34a938a06 0x2fc0588948952b))) (q (q (w 0x11c429785a2952f 0x120c20384aa9533 0x4644284a9b88ae 0x7ac1ab8a22953b) (w 0x2a7e18b85a483d7 0x203a487c90f0261 0x156a550c61303ce 0x10642c54aa38502)) (q (w 0x129421388d0954b 0x3ec2e84aa78942 0xbac2c64aa981ee 0x2ab61c085129557) (w 0xce2557c2370be5 0xada558c2f504fa 0x2ad607e8ab38076 0xcea55bc60f0c0d)))) (q (q (q (w 0xdfc2aa4ab98626 0x7ca1bfc5050b16 0xc5c30b4ab7956e 0x9fc2e44abb863a) (w 0x2afe21385f2957b 0x1efa560c4690be5 0x82415947bf886a 0x7bc5454ac38672)) (q (w 0x96413084d29517 0xb7c00385f0958b 0x17c611f855a800f 0x28b60e08a2d0421) (w 0x203a4cdc1a31335 0xe8c2ac4ac78192 0xbcc55d4ac98756 0x55419c4acb8682))) (q (q (w 0x16dc3e44155867e 0x1aec2bd86ce8f93 0x1be42bd8740959b 0x121c03c8378959f) (w 0x12244c54ad188fe 0x2b4e2bb86ce9317 0x235256ac57b0eb1 0x2b5e0d4830908ba)) (q (w 0x85256cc50b0b19 0xc243cb405980b2 0x1b8c2bd86f095b7 0x123c565833e8dc7) (w 0xbb40e2829e9597 0x2b6617a8ad895bb 0x2b7e379857f0e1d 0x1a82570c7970e2d))))) (q (q (q (q (w 0x15ec38b4ae38af6 0x1c3a573c6f315cb 0x2bae38b8ae98aee 0xde2576c57b0de5) (w 0x15ec37c4aef88fa 0x2bce174858c95e3 0x7961aa81e50be5 0x1bfa4f0c9e10c25)) (q (w 0x444174af58af6 0x4400e8214905f 0x20402f804e95ef 0x2bee03d800c95f3) (w 0x1daa57ec2390429 0x13a3b5c1c10376 0xb642d34aff8102 0xd6e1d4835a9603))) (q (q (w 0xa621d4c3890a25 0x6fc14e451385d6 0x15dc3a14b038192 0x2c1e28a895a960b) (w 0x19ba584c08506f1 0xe1c2ad4b0b901e 0x32586c8d106e2 0xa045044b0f8226)) (q (w 0x1be42db86fe9413 0x2c4e2bb874c9623 0x84258ac0ff0569 0x28e42e88021002a) (w 0x2c5e08e82c08423 0x147a58cc3190c2d 0xe5c2cd839b049e 0x215a127c30902f6)))) (q (q (q (w 0x261a1cdc2c50cf2 0x261e3f48857865e 0x53c0c84b1b854e 0xd2044c10d0112) (w 0xbb430b414f80ea 0x16b458d4b1d85ca 0x2c7e0d484ae9637 0x166c03b80790a3d)) (q (w 0x2bec1184b2182f6 0x5ec0bb8149028e 0x2c8e06386bc95f7 0x2c960d281ad0d85) (w 0x2c9e0d281ab0d0d 0xe5a594c3030b31 0xcea4c3c5ad130e 0x13fc25e4b2b85d2))) (q (q (w 0x2cbe0418096965b 0x2bea089c1130f61 0x1dc40f47b18606 0x2bee181817b02ee) (w 0x1b4a598c5fd0395 0x7445394b338af6 0xcac192823094e7 0x12342488378966b)) (q (w 0x202a59cc987166f 0x21cc350480b8346 0x97e0a3825e90e7 0xcf259dc7e90b31) (w 0x71414c433d923a 0x20c04c491d85da 0xc6413b833e967b 0xc0c4498230967f)))))) (q (q (q (q (q (w 0x2d0612c81f29127 0x97a5a1c1fd162d 0x3042e8425f820e 0x1fac3de4b458166) (w 0x1a0c3794b479686 0xc4c3de87e89693 0x7ec0ff87b09697 0x16942a783388f63)) (q (w 0xbc42c688051576 0x16942998338969b 0x2d461e784ae969f 0x20441184b538b6e) (w 0x171c19c4811966a 0x2d5e296855696ab 0x190a5acc0630019 0x72a0f8c1f10c12))) (q (q (w 0x190e14e829b0476 0x1cf24edc10f13b5 0x26c401a473d8aea 0x1fa443440358992) (w 0x121c5a944c9854e 0xe44257486986f2 0x16bc24486810b2a 0x241603089049363)) (q (w 0x27aa446c3091119 0x87c11182650fd2 0x13e42dc8584843f 0x4ec4b588b68447) (w 0x38417f82ac93d7 0x1c3c18d896896b7 0x12825aec46f0e22 0x74410f4b5f88de)))) (q (q (q (w 0x2d865478710843f 0x2d5a5b1c19d0d19 0x6543b64b578b8e 0xc41a74b658d7a) (w 0xc615484c7098a 0x169a1a7c2510461 0xa344824b67863a 0x2da655a812e920b)) (q (w 0xde2283c5050a0d 0x155a5b5c44b08b6 0x2d525b6c55b074a 0x2a3c3874b55863a) (w 0x2dc60d183ca96df 0x1352542c3151509 0x21ac38b4b738076 0x2dde0f082b696eb))) (q (q (w 0x5d25bcc3d50965 0xd5c51b4b7b8296 0x2df62e68aba946f 0xde258cc3151631) (w 0x15c43874b7f87aa 0x2e0e20984b09703 0xc5c18e827d14c9 0x1dae0df876a970b)) (q (w 0x20525c3c1c10971 0x67c5014815833e 0x280e0648a2e833f 0x1b5236dc89d0db5) (w 0x14540ef489d9162 0x2e260f4883e83bf 0x2e2e3a284e10e85 0x1c4a5c6c3290461))))) (q (q (q (q (w 0xa2c43a4b8f8ae2 0x2e4e41682309723 0x1bca5c3c4df170d 0x12e25cac70f1352) (w 0xc6c19d4b9789be 0x2e6e0d1805a9733 0x12925cec4ef0989 0x173458e4b9f8782)) (q (w 0x147459a8b929743 0x2bbc2564b938b36 0x2e8e3b5829895df 0x29ea5d2c053025d) (w 0xe443404ba78626 0xb6e16d830c8723 0x2c721c8c3910b29 0x6ec14c4ba984ee))) (q (q (w 0x2a0e2038a829757 0x1f12089c2c90225 0x6bc4c547c589be 0x2a6e0d48a9a9317) (w 0x29fa5d6c4e11141 0x2c0444a7f89ca 0x2260f68a308017 0x169226fc4df0a21)) (q (w 0xe8c4bb4511863e 0x2ebe18487ee9463 0x2ec618480ef054d 0x161425f898106a1) (w 0x165420683f3072a 0x241225fc5b508aa 0xddc0054905834e 0x97e069825e8017)))) (q (q (q (w 0x1c5a5c9c3031725 0xca40ad4bb38aee 0x2ede4d4870e976b 0x155a0e4ca610391) (w 0x227c4084a61847e 0x12244c3489f966a 0xb860a682e09773 0x14da271c4e3041d)) (q (w 0x68434d4bbb902e 0xc2446a4bbd8336 0x2efe032813891ab 0x16aa5e0c3d1095d) (w 0x213c006426784ce 0x9f413b86189787 0x2f1e3f482a6978b 0x1ce25e4c66b0da9))) (q (q (w 0x1c5a36cc6d909ca 0x76c5ce4bcb8b5a 0x2e7626e870e83b7 0x15b23ccc7990e71) (w 0x15b61a08271101a 0x1ab25e6c45d160d 0x1c325e7c6ab09ba 0xd945344b9d973a)) (q (w 0x27b6117853b13da 0x1c3a45cc8b91715 0xcfa534c71109c2 0x3dc0954b8b9576) (w 0x2f4e469859897a3 0x7d25eac2e305de 0x183c30381f58076 0x15fc3794bd7842a))))))))) (q (q (q (q (q (q (q (q (w 0x2f6e29d856a97b3 0x234233fc67f0b29 0x16225eec49f07ce 0x2ea419f4bdf84e6) (w 0x1c1a5d4cabb0676 0x11542cc4be187c2 0x1d4076817a97c7 0x60c529809897cb)) (q (w 0x2f9e0ba81838296 0x6425f4c1bf0b99 0x2725f5c487010a 0x2fb604281910766) (w 0x2fbe11e82350ab5 0x2c740a4807b069d 0x3b42e6817702f6 0x9f455d407b801e))) (q (q (w 0x74e0e9883a869f 0x20ee22a845d0d7d 0x60e03a81a90305 0xa6a5f8cb1d0535) (w 0xbcc30b4bf38666 0xd3c1a04bf585ce 0x5425d434f8676 0xd3c1128b1c97ef)) (q (w 0x18457f4ba99752 0xb8c19b89d095ff 0xad45f9812a93a3 0x36c4224bf981fa) (w 0xa7c11a834081b7 0x207c0c7484585da 0xed61da83b304de 0x40415b80430805)))) (q (q (q (w 0x26944ab87dc903f 0x2ca62318b2892af 0x27c25fdc57f0d75 0xd241bc4bfd8656) (w 0xde428b859497ff 0x168c029835a9803 0x2e921adc12f0806 0x300e47c8ba581f6)) (q (w 0x2f62411c4631045 0x6ec4fa4c05937a 0x13a438649f58382 0xa041798b8a980f) (w 0xc5c2474b8b869e 0x2c82604c3410676 0x9844374b2188c6 0x30166028bb290df))) (q (q (w 0xa1c041832f04dd 0x69c57d854303f6 0x1b4c55a882a9817 0x303e16e830c981b) (w 0x40414082770c15 0x30464d289b70fba 0x255a1c6c38d07f1 0x1a8a4abc6130c12)) (q (w 0x8240f94c05980a 0xbbc0aa82990b8e 0x17142f28607019a 0x304e3ee831b0b82) (w 0x30562e085e50199 0x305e60a801d0531 0x129447783bf0c81 0x30660cd8ba914aa))))) (q (q (q (q (w 0x305260dc1a715f5 0x118c6054c1d87d2 0x13f41de8aa29817 0x173260fc5950966) (w 0x20404c4c21816a 0x38c3e586bc9847 0x3012612cc05015a 0x30963728c251432)) (q (w 0x38c14d82ef0d85 0x3146084c27815a 0x269407f82ef0536 0xa6400e8c109853) (w 0x3fe4d280ff0536 0x30a436184630f5a 0x1d0439d84cb0b7e 0x240e08089029823))) (q (q (w 0x30943748c110df1 0xbbc5924c118afe 0x286c3178b7e984b 0x16dc20784550966) (w 0x30146088b7f835a 0x265412381de9853 0x13cc1478063043a 0xb4c3c8813a83bf)) (q (w 0x1ec0a4800d03be 0x118c0bb80db02f6 0xf8417182ef0d86 0xc6c58a8c05184e) (w 0x7844d2810101e6 0x1ee2bf86f90fba 0xa6c14c801d1825 0x77c612807a83bf)))) (q (q (q (w 0xc6c4d28b150202 0x301409284cb07c2 0x30a43a0857f0df2 0x2dfc602407b9822) (w 0x1ee608807b0dd2 0x1ea080c35113a9 0x77e5f0807b8ae2 0x226c41d8a1b06f1)) (q (w 0x28aa123c2e305de 0x285241dc0e308c6 0x1a2c0358c1b0722 0x38c231857f0da6) (w 0x3fc4058c1917f6 0x11bc24a85bf0996 0x1bfc48e89569137 0x20ec181857f04a2))) (q (q (w 0xc0e3a285e70996 0xcec18d857f0dfd 0x226c18186c90336 0xc0e24a85bf08de) (w 0xf743b3854509ad 0x1ac60d8a15071a 0x1b4c34584f10f62 0x2fec07184630afe)) (q (w 0x132c07f880b1832 0x1bfa07fc46f092a 0xc0c07f857f10d6 0x7760ee858481ff) (w 0x13d441c853d0acd 0x76a181c9d30a2a 0x6420edc51509de 0x20c5f68189083e)))))) (q (q (q (q (q (w 0x16ac49184a2871b 0x1c410885250c72 0x28a40e184b71516 0x264a1eec4dd03d2) (w 0xcbc4f843298652 0x2e1c4928664883f 0x104416781dc8947 0x13be3d6866483bb)) (q (w 0x124442b454588aa 0x1c5c22a8bb88ecf 0x103c3178c008f63 0x215c118480b88aa) (w 0x11f623e89b905ba 0x24e43cb867f06f2 0x202e22a880b0d6a 0x2c405f8ab50b99))) (q (q (w 0x19fc23e87969137 0x1c5c49c837908aa 0x107e20f85aa88fb 0x5bc1b48a0d07f1) (w 0x27c413682db0776 0x12142bb85ab16a6 0x11543cb853d0cfe 0x185a0b7c3cf06e6)) (q (w 0x4bc18c83151136 0x3f453c891d0256 0xff40b7871684db 0xda622a898882df) (w 0x11540b78bb90e2d 0x11544c0810082df 0xb7428c830c8203 0x1154210895b0b32)))) (q (q (q (w 0x1aac0e0897c8777 0x1e6c607489b8d3a 0x11543cb89b91312 0x262416d4925881e) (w 0x286c25481b31376 0x1f1a4abc485081e 0xe4622a8391081e 0x1f1e14d80ad07f1)) (q (w 0x29c416d85490b55 0x256e0f48a2c8a93 0x26e64c987671719 0x128e38684a30da9) (w 0xbbc2cc84630d8d 0x15dc36e866505c6 0x2ed2251c4a3160a 0x14944ddc5ab10ae))) (q (q (w 0x1b5403886e5166e 0xca41bc49d59272 0x261c42b844d02b6 0x24e43768329966e) (w 0x1baa4eac9d50aee 0xca649c89d50652 0xb824ddcb371375 0x1fa41bc86f3064e)) (q (w 0x26ec29f853d02b6 0x128c19489390dca 0xb8648e8a6482b7 0x13ba193c2ef0cc9) (w 0x1b5419386bd08c6 0x2fd453343298e1a 0x14fe21b84a68947 0x2b2a251c5f70945))))) (q (q (q (q (w 0xe6a2fbc8ef0c82 0x17da1cdc0e90356 0x66c52a89bb9266 0x177423785e70d7a) (w 0x56c36a86e50e2e 0xd020adc70b0652 0x118c566432997ea 0x264c3b38bb493ab)) (q (w 0x82451247679072 0x30724f8cb970413 0xbcc5254a0d95ee 0x23e45e8890e9437) (w 0x28ae2478328921f 0x40f580fb06b5 0x179c515890f000a 0x1684104877086b7))) (q (q (w 0x8261a0833b062e 0x28a4200820b1445 0x23e427e812b0262 0x8241718bf50b3a) (w 0xd6c239847503d6 0xfa418f8ba28413 0x8a105c5a71206 0x622125c09b0496)) (q (w 0x2ae44c9435b85ba 0x1b8441c86b70336 0x6ac35a490f88c6 0x1b3c34c824b0f02) (w 0x15a41bc853d0772 0x129c138827f077a 0x264a1dcc2e30682 0x20e436389d5174e)))) (q (q (q (w 0xee23c0c4630d9e 0x76c48787810336 0x1134231851505c6 0x257c211829708be) (w 0xd6a0edc5150b2e 0x1aec18682db021e 0xb8c125820b0522 0x54c0428897052e)) (q (w 0x68c35b88390d36 0x12841de81930336 0x76c23787f7093e 0x117c23184230b0e) (w 0xc4c4e441db92be 0x14f41a0833b04e2 0xb8c28a86f106f2 0xb6e2a087e88417))) (q (q (w 0xd04138880d0ad1 0x1454105837905b6 0xb8c22f844d0846 0x1ae2105c95f03b6) (w 0x118c0cd86cf0ece 0xb6c105859685b7 0x82e0ed895f0a2a 0x22c1e9828b0495)) (q (w 0x1ae441c81530fd2 0x2d7c0c9819b0346 0x117c23184230b0e 0x257c0ed820b112e) (w 0xa2c118408b82b6 0x22e045870a82b7 0x27c20edc1f5041d 0x16aa0facbad0a4e))))))) (q (q (q (q (q (q (w 0x20ec35b420b8a8e 0xc360cb876c8497 0xdf453a86351245 0xd6e32d866311d6) (w 0xa043a286650ddd 0x14f61a086d50773 0x10a43208b191665 0x1b8435b827d077e)) (q (w 0x295441e85dd0dbe 0xd0419d84a1094a 0x14f604582e30a7a 0x1a04369837b1509) (w 0x1b7c370827d0af6 0x14944f8874c8a83 0x16542d5857709fa 0x150414087450eb2))) (q (q (w 0x14f4233846d08d2 0x22c1a0833b0626 0x13bc377453d85c6 0x38c35e44ef8e8a) (w 0x93428f839507f2 0x1a7c44d86ac8a83 0x165427e8541180a 0x177435e44ef89de)) (q (w 0x6840cd86d509de 0x1b4a277c08b0a7a 0xf0c2bd85f3062a 0x95436f86e104fa) (w 0xde410587e88a7b 0x14f414083b90eb2 0xc4c233846d08d2 0xd0419d84a1094e)))) (q (q (q (w 0x1c4363420b85c6 0xc4c2d585770a4a 0x124456682810672 0x1adc36286cf0d92) (w 0x117c105819b1072 0x13bc2118463089a 0x1902038c2e30116 0xd041a78551149e)) (q (w 0x17dc2ee86c88417 0x24cc10586df0772 0x179c1a084a514aa 0x1774377420b88de) (w 0xd3e3a286c90cca 0x1b5437286650e19 0xe6c34343b985c6 0xee42ee86bb0d36))) (q (q (w 0x1b541a78281136e 0x82c0d0819b0346 0x1c604582e300e2 0xcfc19d827717e9) (w 0xf0c36986411632 0x1284253857b08d2 0x1adc1cf82330336 0x108c23188390a3e)) (q (w 0x1b7c2cb85990732 0xd3e44784a08417 0x6840cd824b0d39 0x82c36b834f0326) (w 0xf74589420b87fa 0x1ebc05682aa8497 0x17cc2fc8383028a 0x2c5413982e717ea))))) (q (q (q (q (w 0x92c189833f0676 0x2b541ad86ff0dde 0x8cc124839f08d2 0xde425084a70d92) (w 0x108c231844d0a3e 0x165c2cc84fd0732 0x1b6c1f087450eb2 0x22042ab42338416)) (q (w 0xf0c14085f304c2 0x155a124c46d08d2 0x23942f9824b84c2 0xb64179824886b7) (w 0x165c46585aa8493 0x118c25382490d9e 0xd3c23385990846 0xa041a0833f0626))) (q (q (w 0x8ce10586db0466 0x926357883b0d91 0x147c04283bd0485 0xe640a988391546) (w 0x9242cb859909fa 0x64c0d0819b0346 0x82c36d85870466 0x2e2c47786408417)) (q (w 0x11bc1a7423394aa 0x66c5e9420b8416 0x22c038820b0487 0x7a451c8c1480e3) (w 0xa6c41789031712 0x2fa414c420b83d2 0x92658c83e9103e 0x20021a7c08b0e21)))) (q (q (q (w 0x9221c1c34f05c6 0x2cdc2d542499756 0x13f428d85570a4a 0xa0438b83998b2a) (w 0xce4189824913aa 0xe621dcc28109da 0xee437886b908c6 0xa0427683390626)) (q (w 0x1b3c23185948733 0x156c29284fd0b56 0xe64233849b137e 0x13b419c83130336) (w 0x17521ccc2e30502 0x83c1dcca390026 0x1b1c0f48a7f1516 0x17743678acd0aee))) (q (q (w 0x6840d1819b0732 0x15621ccc4ed0502 0x2b7c2938bad155a 0xa640dd86190cea) (w 0x11bc2f384b50b0e 0x1c41cc831d136e 0x1b5414084ed0672 0x1b94171834f0706)) (q (w 0x15fc43b86c687bb 0x11bc1ee85dd0d76 0xa040388399136e 0xb8c1c1819b0daa) (w 0x9a41334383869e 0x2bc6064267852a 0x3f4186812f0172 0x99c01181ab0d3a)))))) (q (q (q (q (q (w 0x129c2bd83bd0da6 0x1adc0cd8491010a 0x108c23188390d12 0x1664505851d0a36) (w 0x1282134c6e10b2e 0x13f42118557141e 0xc4c38b85970b32 0x98446e42958502)) (q (w 0xa0414a833e861b 0x2a8c1de8022852b 0x124427e851d04ce 0x54c36780850b2e) (w 0x161c231845f1072 0x64c0cd81a30b32 0x1c40458269052a 0x22c44e834f0706))) (q (q (w 0x1c61f38a5a8047 0x295425283bf0466 0x11bc1f085870942 0xd3c01186d50486) (w 0x2eb2011c70b0706 0x9f458c408b9262 0x14fa119c3410676 0x1d841c642438786)) (q (w 0x118c077824e84cf 0xa5652c844284d3 0x11e451b434f924e 0x7a426a82111472) (w 0x17c09b41eb83d6 0x118c50989948423 0xfa440f85d08707 0x4bc02989288733)))) (q (q (q (w 0x235a1eecaa90256 0x15c41a447980ae 0x13be1aa84d08923 0x3bc46a45298a52) (w 0x20450f453d88c6 0x151e2f389ba8a83 0x8a2a8c19b14aa 0x15442b4c4951796)) (q (w 0x17ca2cbc7110daa 0xb9c19f859b10de 0xa041df82e305e6 0x10a42cb85ab9186) (w 0x295425084a50846 0x165e36a84eb0336 0x1fc410a803b1419 0x1aea2eac1c10cb6))) (q (q (w 0x1d1a1cdc6870736 0xa54250849f0346 0x165c2fbc3e10b0e 0xf4c1bc45f98a96) (w 0x17e61f385f887a7 0x1a261c48385096d 0x17e434482b1093d 0xb22fcc6d509d6)) (q (w 0x175435e86e50612 0x108c2218657091e 0x13ac1f08587093e 0xdbc1b581250daa) (w 0x1c5c49981930bce 0x165c24a80230b5a 0x17e438b89010bf2 0xb624a80230b5a))))) (q (q (q (q (w 0x1b9c372824f0d79 0xdae1f38294849f 0xdbe24f83e10b0e 0x198c36482690ddd) (w 0x64c1c483851546 0x13ac252849f06de 0x17561c186bc86df 0x17e61f0858700e1)) (q (w 0xb8c2ea80ad0cb5 0x93e1f0824f0cca 0x1c441e38b2711a6 0x8c2c185bf06de) (w 0x1b542cb802d092a 0x64c211824e86df 0x1c42127c4a5093e 0x16fc1b7824f077e))) (q (q (w 0x8c2c18597005a 0x15a2016c6d5092a 0x2bd2127c02d08de 0x10dc32084a31412) (w 0xdbe0cd84eb094e 0x1cc0028145019d 0x83c10981c300b6 0xbcc1738bf504b2)) (q (w 0x17ec2ed85eb0bbe 0x2344461833f0c82 0x1c4414083c70786 0x93c2df836f092e) (w 0x160c1f0819b064e 0x1b5427584950046 0xb4234846d024a 0x1ce2378bca80b7)))) (q (q (q (w 0x1fcc5228b1d0cc9 0xce411482fc819f 0x13ac0f58b190a6e 0x184431083710c82) (w 0x1ae20a2c6150cee 0x9a437241eb8736 0x140c067814503d6 0x1c4414089bf1546)) (q (w 0x190425381930346 0x11bc1f08587052a 0x160c2df846908da 0x13ac016805b00e6) (w 0x51636a84950046 0x1c440f5c5011545 0x13ac0168073028a 0x51624a80230daa))) (q (q (w 0x8a63f982591639 0xb8c11486e70ba9 0xf1c461833f164e 0xf8432087110502) (w 0x16c039846908da 0x126c24a80230daa 0x1c4202dc02d028a 0x1cc0a2805b0786)) (q (w 0xb624a8023005a 0x28fa02dc3dd06e1 0x2aa431c86751246 0x16c0a2c3a10806) (w 0x129435a842908f2 0x13ac2a88a550942 0x20541e5424f8336 0x16c3258aa9094e)))))))) (q (q (q (q (q (q (q (w 0x93a02dc61106e2 0x161c2a585ad109a 0x1b5424a802307c2 0x51402d424f805a) (w 0x295427586af08f2 0x129421184290b56 0xf842c38a550942 0x16a0a2c19b09d6)) (q (w 0x1742193c6af08f2 0x70c571805307d2 0x128c12c820f0426 0x11b432083710be6) (w 0xb9c179833f08d2 0x66c14084eb1186 0x11b40cd8587064e 0x1c42029c14508d2))) (q (q (w 0x93c2df80530486 0x125401185830336 0x127a029c02d0daa 0x17da0a2c4a116e2) (w 0x2c2a127c54b00a6 0x1f1426f8909002a 0x19941768c050ea6 0x162193c3e10b0e)) (q (w 0x5ec0d3869904fe 0x3bc15581b91166 0x1b3c19386f10612 0x93e1f3824e80b3) (w 0x100c07d80f700b1 0x24cc21183a10d6a 0x1b5427584a1094a 0x16b42a58053005a)))) (q (q (q (w 0x16612784950046 0x3014356852f09dd 0x93c02c81a10d6a 0x16b401686d509d6) (w 0x198a02cc4950046 0x127c34f838106fa 0x68434d86890a7a 0x13ac02c8a550326)) (q (w 0x166029802d0daa 0x24fc09888c911d5 0x16e275805b00ae 0x6e40e085390de1) (w 0xe041be84bc81f7 0x3ec1a7824f894e 0x1ad436781a100b6 0x164237846d08d2))) (q (q (w 0xf842c3854b0b5a 0x1b5427584950046 0x129202cc053005a 0x2b8a07dc4a10bf2) (w 0x301434f86ad12b6 0x64c0d0869b04d2 0x14c01684eb01f6 0x160c02c85bf0daa)) (q (w 0x1d3207dc4950046 0xe841d284d1180a 0xc9e35781a1094a 0x12940d08c050d59) (w 0xc9e19383bf0a52 0x1abc0f5c3c303d5 0xc9c07d8a550342 0x16401686d509d6))))) (q (q (q (q (w 0x1abc0d0805a81f7 0x14f4114869e80b7 0x1a6c3428641034e 0xbf4281862a864f) (w 0x18d431082291246 0x11b453a86110c82 0xc9c49f82d908d2 0xa04461833f094e)) (q (w 0xb402d8a0b052a 0x1b5402c846d09d6 0xf8407d846900a6 0x9a434f42298b0e) (w 0x68424d869b019e 0x16c32082290326 0x14c01684eb0b0e 0x160c02c85bf0daa))) (q (q (w 0x11a423684950046 0x14e4377405b81f6 0x93a067c1b90382 0x1abc0d080cf124e) (w 0x16402d81eb0d92 0x1b54275802d00a6 0x66c2378546805b 0xb6016870c80a7)) (q (w 0x16617982790681 0x16e23484290941 0xb9c30c88e50495 0x23441df833f05e6) (w 0x295425282811186 0x1c440298bca819f 0x16c2c38a55019e 0x19042518aec80a7)))) (q (q (q (w 0x1c5c2d687110486 0x1b54029846f08da 0xb425a84950046 0x242c011405380b6) (w 0x24cc03840cf892a 0x12842528a550e2e 0x33c02983e10b0e 0x1c2067c0cf109a)) (q (w 0x129452a80fb877e 0x14c1f085870942 0x1de40c84053819e 0x7ae0398710819f) (w 0x83c2ab81e91475 0x8fc316867b0646 0x234432082250476 0x1e741e182d906b6))) (q (q (w 0xa04461833f05c6 0x11b423486d503d6 0x8c2c3805308de 0x14e01684b5092a) (w 0x43c4288b3504cd 0x306c379822d0516 0x1a34435846301c6 0x64c1fe87170d7a)) (q (w 0x16b402981a30336 0x7ae38884950046 0x9241d482270645 0x198437286290ce2) (w 0x166c22183090cba 0x274427e83890672 0xf842c3849f1546 0x33a112c2810336)))))) (q (q (q (q (q (w 0x164c28d80db166e 0x3401b8a0c819f 0x1b943bd88510536 0x33c2cd82e30612) (w 0xcbc11283bd0efe 0x1a3460d82510106 0x68c0cd819307c2 0x16fc2cf82810342)) (q (w 0x12d42c184950a96 0x66c35e83e701c6 0x1b540f584950046 0x66c469802d00a6) (w 0x68435140cf80a6 0x68406786a283d7 0xc2442d40cf80a6 0x8b42bb899509f6))) (q (q (w 0x1a345518c1b09fa 0x118c07186d50e22 0x160c03985bf0d7a 0x66c01684950046) (w 0x14c067849b0346 0x1a7c10586ac805b 0x26543508309180a 0x2a8c4e884fd0af6)) (q (w 0x1ad423185ad0d5e 0x126c016869d0d36 0x6840cd80cf08de 0x125401183e100a6) (w 0x1c5c4358bd8805b 0x125401185ad1236 0x8e016889d005a 0x564016c1570535)))) (q (q (q (w 0x8d418a87e680a7 0xd0419d801d04aa 0x1eb4039c29b0532 0x128421183e9103e) (w 0x56659c86e4819f 0x108c06787171272 0xb2c5e340cf8942 0x33e5e580ce8417)) (q (w 0xa6400e819b1829 0xf842cc82e30536 0xfa40cd812511a6 0x8a640f80cf044b) (w 0x1c5c49c82db02b1 0x33e0678bcb0452 0x5660718a1715f5 0x2b9c067c86b019d))) (q (q (w 0xcec12a8a5c8453 0xdac47782ef0b92 0x1294499854b0bce 0xca2124ca550942) (w 0x3a45e3825114ba 0x152c47786410dca 0x1b442528a551266 0xf8412485e7040e)) (q (w 0x8a401180cf0b0e 0x24cc2508a5506d6 0x8a611483e10b0e 0x1a3435e80e3132d) (w 0x68c37982c9021e 0x33c11482498336 0x56435e40cf8046 0xf1c59381598d1a))))) (q (q (q (q (w 0x207c03982ef0e22 0x12941de80cf0046 0x1ce1f484a10846 0x1b940358a150415) (w 0x2cfc5fa420b8d1a 0xefc114c6410466 0x2954252805b0e22 0xf1c593820a8497)) (q (w 0x1cc12586e70e22 0xef4067802307c2 0x3ec3884073894a 0x3ee2508a55094a) (w 0x1a34164810f132d 0xbbc4e2820b8de6 0x93c3d0820a849f 0x1cc07d8711078e))) (q (q (w 0x8c1f08587094a 0x207c60b4073819e 0xb8c18486e50536 0xf8434686bd1642) (w 0x2f7207dc12507d2 0xacc5f88a45093a 0x28bc19983990b9a 0x34362829b006e)) (q (w 0x39c06b80e30dce 0x1c440d180fb015a 0x33c1f083e90336 0x1cc12480730326) (w 0x31414d40738046 0x274c5ba40cf85de 0x1284211824b01f7 0x562125c19b00e6)))) (q (q (q (w 0x3ec51e868d0362 0x12841de84230d7a 0xc0a127c023094a 0x2f2c4e981530526) (w 0x161c0d1886b0e2e 0x1cc125824f0046 0x4340fc8afe82a7 0xec403a825f001a)) (q (w 0xa1c42980970766 0x1a340358c1b0106 0x68c35e80e302b2 0x93c0c9815311a6) (w 0x1cc01184950496 0xbbc55c8112812f 0x39c06b87a1001a 0x190455d871682a7))) (q (q (w 0x28f41e0827b13a6 0x1724177833b0416 0x10a40a986830dca 0x25c3798a5507c2) (w 0x1cc25284a10846 0x28045c941538046 0x54c35e81f9821e 0x128421186f30592)) (q (w 0x92404b80730046 0x2d22039c023012e 0x108204bc6e50f42 0x264c1bc8823181e) (w 0x19fc171833b0626 0xa5c2d68939072e 0x82e5fa823282a7 0xb8c2b6424b8c82))))))) (q (q (q (q (q (q (w 0x274c2d688970846 0xc54307424f8a2a 0x9a627a824e84cf 0x9ee0cd8b290d8d) (w 0x9ea16dc2cb1761 0x9ee2d6857710ae 0x9bc17ec0f316ed 0xc5411a86188607)) (q (w 0xcec14c83710632 0xc8e2e482ef086e 0xc8c38686890529 0x11a423683e10b0e) (w 0x642193c4a700e6 0x2bec042832f0606 0x1494138868d06f2 0x15542ad80e31046))) (q (q (w 0xdec1c48b270d7a 0xc8c38882951416 0x129c211832704d2 0x119c01183e10b0e) (w 0x9a6039846908da 0xcec189899306f1 0x11345ea85ad1272 0x1cc23385ad02a6)) (q (w 0x190458e823282a7 0x54c38883c3167e 0x1cc234846d04d2 0x9ec545822482a7) (w 0x1cc23381530b5a 0x64417e83b4844b 0xcbc041828710a6 0x56457d806b045a)))) (q (q (q (w 0x1af423180e30d1a 0x64c0cd81a3044a 0x119c011849502a6 0xb2c58d415380e6) (w 0x5661f086e50f42 0x1af412882430495 0x1e841658bb1178e 0x8961f087110dca)) (q (w 0x892121c2430451 0x11b4233802302b2 0x5660a9807308d2 0x66c37282db0d79) (w 0x1c5c011815302b2 0x1c5c576807308de 0x260a039c07308de 0x2c42e8415381fa))) (q (q (w 0x10a44944159817e 0x128452a84030742 0xf1429f4225894a 0x175c02e822514ea) (w 0x44057880f0b8a 0x92e20b88f4844b 0xc5411a8a8b0fcd 0xa6435680b50632)) (q (w 0xbbc0a9829b0676 0x33e0cd85c9019e 0x28720a9c0730d45 0x9a625284a107ce) (w 0x14d413dc3ff09a1 0x9a4236882b1416 0x17142e086770cba 0x2c418c8ab50c16))))) (q (q (q (q (w 0x29e409782b7017e 0x161c0a980fd130a 0x167c011820707c2 0x7ac0398c05019e) (w 0xfa447d40cf80e6 0x44112c22504d3 0x3f44c2812f156a 0x81c1f0858702a6)) (q (w 0x1a6a14ac0cf0046 0x6840cd869f0496 0x160c1fe80cf052a 0x33e5ba8073092a) (w 0x1ef40fe87ab178d 0x92e4fe82c30582 0xb0c1258b430fd5 0x2d0c3d5424b93fa))) (q (q (w 0xb6e1618bb0852b 0x296a17ec0cf0de5 0xc0e1f387831242 0x892191c57b05f9) (w 0x4ac2018011007a 0x71c5fb4225825e 0x161c18141c7906a 0x12842528a5507c2)) (q (w 0x301438786e502a6 0x1ce191884d00e6 0xb0c1718b4b0ff9 0x158445d82208607) (w 0x166c02885bf0abe 0x2b406e81310b32 0xb0c4fe830313c6 0x3cc17e84950b06)))) (q (q (q (w 0xc8c25082250846 0x8c10383e10b0e 0x886039829702a6 0x166c27e89151451) (w 0x3459a8b42844b 0x278c15280dd039a 0x27f44ba830305fb 0x11bc19187050586)) (q (w 0x54c06780230442 0x5425e407380e6 0x68403940cf8026 0x93c5ce407382a6) (w 0x54e2bb807309b2 0x15dc110ca6900e5 0x2dd4379415382a6 0x2d6410f415382a6))) (q (q (w 0x136435182cb13ba 0x1af423180fa843f 0x1cc0a98b9d0336 0x68412486a081f7) (w 0x3ee0a9802301f6 0x3ec379886b1765 0x926605868c81f7 0x166417180ff0dc9)) (q (w 0x38c12487170b7e 0x74c10f86bd08c6 0x81c24a85830216 0x68c0cd819309b2) (w 0x3ec0a981a114d2 0x29a4602802300e6 0x2f6a07dc07301f6 0x1ca07fcb3b0512)))))) (q (q (q (q (q (w 0xf9c52f4153973a 0xbbc1a086270bce 0x152c0cd8933012e 0x7e204bc71708de) (w 0xf8404b86bd08c6 0x54c2bd82c9055e 0xa6204bc02301f6 0x190455d81f9846a)) (q (w 0x24cc52a83410676 0x11bc0cd82ef00b6 0x129452a8070843f 0x7ac23789330942) (w 0x25c2bd8717043e 0x3ec1f085870dca 0xa3c0fb821a80e3 0x74453983010fd2))) (q (q (w 0x8c0a980710586 0x15fc07d807309b2 0x3ec2bf822101f6 0x1b542a2870c8047) (w 0x1c2a038c6e50b6e 0x64c19d40738046 0x3ee22a8b06812f 0x123c47c8bd10b99)) (q (w 0x65419d8341062e 0x2c1c038807282a7 0x1a8a038c07308aa 0x7ae039807106d2) (w 0x2cec0ca82510411 0x1ec4387870d0d7a 0x177422a86d503d6 0x246c03980710b6e)))) (q (q (q (w 0x1c60398455160e 0x1e5c60f82e30fb1 0x22c38b41eb8502 0x1a8c140840f03d6) (w 0x115444e86d50e22 0x2e240458ae683d7 0x7ac36a87110502 0x22e039845500e2)) (q (w 0x134c5278a9f03c9 0x7d4281850111fa 0x1c4438687170a4e 0x16bc038889d0daa) (w 0x8520f2c0730116 0x8f41e48341011e 0x1854472864d047e 0x2eb44df83811462))) (q (q (w 0x1c5c2938281149e 0x79425a86d50e22 0x8c2c3808b0b5e 0x1c60398071113a) (w 0x1c3a045c8f917e9 0x14040f8407180e2 0x1c5a047c555148a 0x1dbc38841e58636)) (q (w 0x22fc0f2871703d7 0x796039840f16fe 0x7c62db816f1015 0x1a040d483730a91) (w 0x1e5c33f89b10912 0x7220fac4550b5e 0x12dc19c82350042 0x1e5c27e82e312fa))))) (q (q (q (q (w 0x1a8a0e4c45513ae 0x208c1dd41e583ca 0x2dfc35142098b6e 0x35c5ac421f80e6) (w 0x276c445813f01af 0x103c110c1ad021e 0x22fc38282498592 0x7940398071081e)) (q (w 0x4ea127c6a3043e 0xb24089888b0fa2 0x103c37981ad021e 0x58404741138626) (w 0x134c527835708ce 0x23f44b48529035a 0x44c12486ff0a4e 0x23e22a840f040e))) (q (q (w 0x23c37d82c90441 0x9f45d6408f881e 0x293c1ab8a651526 0x149c47e852909a6) (w 0x1a8a089c31d062e 0x79410f824f011e 0x2f3a047c07300e2 0x1cc04788b916fe)) (q (w 0x100c51382e0811f 0x168413d41e5899e 0x16dc0b7847c843f 0x24745be416f80e6) (w 0x79426a835707d2 0xc7418b89bd0b46 0x71c05f8bf283cb 0xcea0e3c21f03ca)))) (q (q (q (w 0x8241bc41e58f5a 0x64c5a984af07aa 0x11542d3846703ca 0x7960e382970b6e) (w 0xb0c4fe8b471675 0x28d43798b350de6 0x79422a85b70dca 0x1cc0b789bd040e)) (q (w 0x2e743868071011e 0x2c405f85cc82df 0xccc48e829b1632 0x2bc40f2ca8b04da) (w 0x23e410542098e82 0x892105c1951366 0x87e231830901de 0x88607e8a8b0415))) (q (q (w 0x1ba410f86c315e2 0x8c3a08ac50412 0x8c53c8ace8413 0x826011873b0412) (w 0x23c0b788b903c9 0x18c41f485c083cb 0x12dc1bd8021068e 0x16bc27e868112fa)) (w 0x2a2c22a83e113ae 0x44b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25994192765690842093502468),(5,8191286701821307068551),(17,1139527811834060887),(22,418867754251329565),(23,103366442524805),(24,8560320691076481851556),(26,5111761501465224958596606862622853),(38,126457663250599),(41,51130847731741),(44,24741763350557),(45,436899197472735261),(55,92369178460297),(56,9335088446320591970391),(57,1139533865322225751),(61,76776124638478873618284631),(62,53332622876701),(68,468430989786751023),(69,2250709958520020836358),(70,68010157747887788702957702),(71,626467181525704891136054321176),(73,5476443726140886613743508215889926),(75,10805035068),(83,8412530502476195242009),(84,7969822190145161552008),(85,959366236768223379),(99,5704687645),(101,15717068780757343856017412),(103,486445941138726917),(104,8892262985418631422092),(106,65289927187903518518485139),(107,7859074167859934470276),(109,8117526762517664342163),(125,1139543212245655765),(127,5192923329041046992433678455840937),(128,9335079445721628975308),(132,100615582834820),(133,131956697145449),(137,21103948884453466084759347764616675368),(141,118208037290131),(158,7969880750134456926341),(161,1085494518219399313),(162,101553901355202208690978892),(167,59243416400319521383055493),(169,314463066328857160383392169988),(170,34088081924117),(172,1842001386330562566),(173,1085469776657350801),(174,990909029164687517),(175,1148557009375109293),(176,8302034753247350358097),(183,626470506145563412234276495447),(193,68007870329103000978653317),(207,436871705521192977),(227,21103948862170243072317559274706632729),(228,23295503695518402599100829666306954829644160974854),(233,1044961021926908037),(234,828761848849604741),(236,1031425481885515909),(237,5963285945831363328468749115490313),(238,9445854479156642119833),(239,9372085527155850346583),(242,344403975253785330019404043364124861063221),(245,131949919002686),(248,626470506071762925140891590680),(250,631425893449107674148160315572),(252,32988906004525),(260,344405636707650424261459862251698744123417),(261,34154183753142909691674630),(262,69827377455136),(264,55616491349509745386070151),(271,76472417218838547907010661),(272,279805884750227045077150310425),(273,9187564039927108141225),(274,2843689418449443260345334930584453182537785399),(276,34155475169369097972744221),(277,247720521641435143),(281,1819516375891632160),(289,34155733477830424946540573),(290,88859885128351824077979654),(291,5192923324204827137554109807697973),(293,9335011872483550077097),(301,3691372559),(303,8191345248616529993875),(307,1769949291864244268),(308,26297235863825142949920772),(327,132503634845865),(330,527419887501229769366894190724),(344,57181383303245),(350,846777347407536261),(358,136901614182452),(365,9335011868635125063837),(367,10256777048639016206354),(382,64382236699013667242713220),(383,103915996954781),(389,139103053660317),(390,4649079440771954163756),(391,1135011022027194523),(392,1135011021691650204),(414,3837386672182093275168),(418,69825498570814),(434,117661570228361),(436,1139534415078531225),(440,224306412503116),(447,563012083211108429),(449,626470203840253964546456395924),(454,42207532655818064223487422742362464392),(456,633902378470248623925267964057),(457,118761551667348),(470,38387453479846891496267846),(471,1013430876867567764),(476,215418190967795064966951804934),(489,1085487370991141009),(501,1751949738842423314),(503,68725651415117),(526,32946549363266367393218604),(527,9445881522748464546012),(530,1837521980522930254),(552,1153060607526084765),(556,139103322218702),(572,184665178854596613),(581,139102919516317),(583,222105241526313),(584,238713322386694149),(585,201766424133708),(593,1819484488779169821),(607,1139547610023633080),(608,128106796458149),(609,68725986992188),(612,7047484998005965422740),(625,4169428057811008667684),(643,37783101318059662709833774),(648,69826370822199),(649,68723436593188),(656,1135039063399170237),(657,633901471333153050184327233708),(660,508963939410436175),(665,13503521126143398363185),(672,8191210153272293859463),(681,4575283472122811891761),(708,69822209974304),(737,436900846605959197),(738,216055242866692),(739,8523227183),(741,213858904293420),(742,222652312633348),(743,3318039),(744,224851335888900),(745,99516339626118),(748,3252489),(749,3350793),(750,1153060607123431581),(752,3318031),(753,3350799),(755,8523595835),(756,3318037),(759,3252503),(760,4169432579004164341805),(761,3320765255823988736044),(762,3350807),(767,3219749),(768,3252517),(770,3350821),(772,3252519),(773,30829305680793252013326340),(774,3350823),(775,216057927548972),(776,213861052039244),(777,217707194990636),(778,216060075294796),(779,222105241501740),(780,224854020571180),(785,38386863166017186210103340),(786,1026939476591673476),(787,69825296998447),(791,9445872508950864920789),(793,8389402653),(795,3318085),(797,3318087),(798,38386900045993434027507756),(799,220458121805900),(800,222657145061452),(801,10773348928148857847812),(802,1801492083522568210),(803,1837518131762462738),(804,1824027674583752780),(807,1783495277937418316),(808,563003286044188704),(809,3318097),(811,3318109),(812,3318111),(815,2039862),(818,55529364168745),(819,192970331111500),(820,138548934582325),(821,125352446599209),(828,8412544059460069523593),(833,1031424932129874068),(843,4612194982366664065072),(857,9297843613625530097688),(876,8486511172590022500448),(881,98964502659124),(883,689132662241525788),(914,972895730905170070),(926,123157584216160),(931,4132476041012858945552),(943,84122774151305),(944,84122438606985),(945,46733271146521),(946,382835107532316694),(948,69822679736361),(949,314454301432251563378183651334),(951,69826572509246),(952,257522056869069612493459275812),(953,15101321420),(954,959353042293014660),(955,99516071190662),(957,10268893316),(958,707149264271319181),(961,3557007385),(962,8302007711854148894856),(963,119307280253012),(964,119305065365528),(965,990910679572979865),(966,2039934),(967,4649007398023202455628),(968,119307280056404),(969,119307280056406),(970,8523595831),(971,1148557008301686972),(972,8486529217774857560160),(973,1139529467276009625),(975,117108257234996),(976,84122639433780),(977,9335137994716412084412),(978,2039894),(979,983126),(980,959370087072440467),(984,9335137992516583202942),(985,5192910944804581875748044407046296),(986,121510330744989),(987,105015844151461),(988,9445872508949925167261),(989,1139511872942481556),(990,7010591510958125162646),(991,563003284902903825),(992,1013428677844189334),(993,77380587521269540660576461),(995,990909029163696181),(996,1139543211976859805),(997,3557007380),(998,68725986730013),(999,117107988676660),(1001,117108257235078),(1002,572019278774345760),(1003,53198639728292136364343429),(1005,69822679744544),(1006,8523276326),(1007,707149264137011332),(1008,86321931657350),(1009,33854018585810625662386222),(1010,28715308994614063085436932),(1012,139100905971886),(1014,118209647976595),(1015,846777897163399315),(1018,1139511872942481541),(1019,572010485164728345),(1020,8389042196),(1021,68725986992181),(1022,53330475188249),(1023,563003283896442905),(1025,8389533741),(1026,68727060471853),(1027,11878760480),(1028,4686036006802215632945),(1031,218254266122244),(1032,67102135280663800793243798),(1033,131956697178221),(1034,436871705521209361),(1035,201764276387884),(1036,68725651382341),(1037,1040433780048076967),(1038,46732801245209),(1039,51682885427207),(1040,1031425481885720733),(1042,140202498285725),(1043,436895897662758937),(1044,101167217877140),(1045,1475820599486753849348),(1046,104466222637213),(1047,468396903785209861),(1048,113263389155483),(1049,6715317457704702353462),(1050,238708374114467845),(1051,117656267792479),(1052,139103053717710),(1055,47832447107097),(1056,108312969494662),(1057,8389492789),(1058,29140078297108),(1059,62870636653085369849487502),(1060,8560118009300698333224),(1061,72845455256526777146785932),(1063,86321730322579),(1066,136901614051380),(1068,572019281996062758),(1070,8117553784115428565140),(1071,68727060865116),(1072,33854018585804027250196524),(1073,68725987065885),(1074,32988100558865),(1075,819734304602374193),(1076,76473450434699700372865184),(1077,69825498636343),(1078,68010194893611054185111712),(1080,68722698199065),(1081,6715317487940734992405),(1082,7674638264415596716168),(1083,69826572509278),(1084,66497856833787026402869393),(1085,9297978721614351212598),(1086,38387490413869084560539692),(1087,824258248953725061),(1089,77380144799411771631329440),(1090,9445746394417134698656),(1091,77380144799408473029337248),(1092,68727060865084),(1093,7969822190145161576581),(1094,9334881263145278742681),(1095,140754468438109),(1096,846777897163235461),(1097,76472675441738631404036244),(1098,126451958226985),(1100,33539064520742),(1102,131952670613609),(1103,67102135271650004267352209),(1104,4685981960860727042096),(1105,8191183131675536392342),(1106,66497856797758229383905413),(1107,1139534415213011092),(1108,972894627433619589),(1109,1135007172124975158),(1110,1135033560404377661),(1111,16912711741),(1112,131949516365865),(1114,968391031027835033),(1115,84122774061188),(1116,1080990369707925609),(1118,77380144799411771899838671),(1120,1747442840008957956),(1121,62126433837088),(1122,382848854380298244),(1123,508960089911697440),(1125,1076490610653593648),(1126,1787959290313760772),(1127,69825498669118),(1128,1837530776884428881),(1132,68725181653069),(1133,990910679572979869),(1134,4648863265240792809516),(1135,72845455265533976401526924),(1136,68726255427661),(1137,1761406),(1139,15089819488501457166344),(1140,68723637723161),(1142,34088551653395),(1144,572010485097603104),(1145,68722698330144),(1147,37478951172067865758367772),(1148,1823973793681547270),(1149,25389360799403214108672004),(1150,572019281996062790),(1151,1026918033095172228),(1153,47832447131655),(1154,779215654804922503),(1155,563003285440167968),(1158,1761334),(1160,30239858483222),(1161,68725651152941),(1163,57181517045767),(1164,8389361723),(1166,6778429485),(1167,382828510462550021),(1168,468430992605569056),(1170,77078356066364233897836697),(1171,468429892825489444),(1173,37480832969669508069965873),(1174,12684083232),(1175,1783460090746355756),(1177,69825498570784),(1178,25389360799404313821626372),(1179,66498484090639526938181777),(1180,1153060609002741965),(1181,57181383139373),(1182,8892267488468502978700),(1183,3837377657284981891077),(1184,959367887847800989),(1185,8412548563055132721192),(1186,468430990256496672),(1187,6912663599),(1188,255033179546521786634096230404),(1189,57181517520975),(1190,7674638256168252850309),(1191,32988368994321),(1192,1013431426489106636),(1193,123709890928846),(1194,33853944789819433645621292),(1195,5192928275965058052566550930882713),(1196,828762947890700311),(1198,9335065929974743072916),(1200,86322065752196),(1201,7010591510958125006983),(1202,689131017068421252),(1203,972878684850626695),(1205,7969822190145161560199),(1206,7969961814928219381908),(1207,62870636653085369849487496),(1208,55616491367525793297211525),(1209,100615448576132),(1210,12282159236),(1211,69826572435535),(1212,1035925232349929606),(1213,9445872506202488479932),(1214,508966138433806372),(1215,68725651120160),(1216,120960776315013),(1218,53327991848980),(1219,9408979020803647176885),(1220,1013430876733087897),(1221,1148550411231920273),(1222,76473450434700800018350225),(1223,8301967182757513920662),(1224,9445881516150522241214),(1228,1139547610023633044),(1229,53330475032593),(1230,8523726903),(1231,8302007727800557535380),(1232,8302007728900203028615),(1233,1139543212447015076),(1234,8523276310),(1235,1139543212782297220),(1236,69825901027369),(1237,972894630654214197),(1238,1139528917520195737),(1239,34088887230489),(1240,77078356133923176916418720),(1241,15944596504596),(1242,1139534415481462938),(1243,69823015346224),(1244,1153061708514320556),(1246,69824827285529),(1247,508967238012370985),(1248,68726725247029),(1249,72845344589573134576918664),(1250,9999712309),(1251,53330475188253),(1253,990910129817165977),(1254,68010047175511386971357332),(1255,1067415241073754160),(1259,1148557009039925461),(1260,959367887847719065),(1261,8302007711856162185364),(1263,68008866462291280396451976),(1264,30829748465705265861550086),(1266,1148517422460141725),(1267,9408924944619749482641),(1268,8301958157414907936913),(1269,7969822190145161560196),(1270,4888635188481643205669913334481065),(1271,38386715538020300621275180),(1273,68725651185709),(1274,1764713253186938012756388855562244),(1275,69825498636350),(1276,14832083004),(1277,959374482702573628),(1278,959367338091946117),(1279,828762948495523990),(1280,828762948495548566),(1281,55531041890309),(1282,9335065929424987136153),(1283,1116994424628510761),(1288,69826371133527),(1292,1139534415078301844),(1293,24740957986833),(1296,9445818464106941382765),(1297,544992186539229222),(1298,544996034964398118),(1299,544992186538844167),(1300,544994935452770340),(1303,55528894136325),(1305,391843405828882440),(1306,9445872508950931742893),(1307,31133160660864922755940356),(1308,47832447107091),(1309,13503584176538181550119),(1312,1139540463197847709),(1313,77380144799411770892746909),(1315,1139534415213011140),(1316,8389361709),(1317,32988368936977),(1318,67103352950413652806238343),(1320,8302034716959037333646),(1321,123709689569425),(1322,53332622811168),(1323,76473044561290229835415580),(1326,277325772619590373231051546670),(1328,4169459613796068098093),(1329,30225359338369546704797702),(1330,17531416839961858464342022),(1331,1819487238497837088),(1332,131956831363177),(1333,29017651170518961356374044),(1334,8191327264457878585478),(1335,572019282331631695),(1337,1031427681043259561),(1338,1783478785128718412),(1339,8744770122914773704864),(1340,47832917008409),(1341,56629010030633),(1342,382835107062530056),(1343,4464575966839121977352),(1344,65289853400915678338285701),(1345,1139534415213011077),(1347,224854221955118),(1348,37782252628212985899728942),(1349,468430991934283783),(1350,53330475089945),(1351,69826572509239),(1352,2576175538225075449395465706487852),(1354,126457663250575),(1355,255033179546553312932274577429),(1356,69825901371471),(1357,1013428127954239645),(1358,117110270566547),(1359,8523726907),(1360,143617668984422448746939432964),(1362,68726725271643),(1363,15053106176229332729888),(1364,1842020078028251140),(1365,68726724976693),(1367,27203708975711765798461486),(1368,68727060545581),(1369,30238046232583),(1370,391843405828792327),(1371,30829748429675369062522886),(1373,222109872152620),(1374,238713322386726929),(1375,309514329703916443748513726508),(1376,240189082819664412155060797484),(1377,279256165937127461),(1378,57181517373487),(1379,14647097629632178044934),(1380,508963938873499696),(1382,85770363125788),(1384,1013432522242138253),(1385,127004063023132),(1387,76472970819332340091953300),(1388,8389435437),(1389,9408979012007419617437),(1390,55528894341140),(1391,835638),(1392,1139534415548350590),(1394,1499262),(1395,1032246),(1396,2089062),(1397,1032294),(1398,2089014),(1399,633902377437140877206640754848),(1401,8389492795),(1402,140203839586358),(1403,468400752277233669),(1404,7305658334849832984711),(1406,4021858607171692167176),(1407,7305671852795540676743),(1408,69825297096763),(1409,46732801286149),(1411,1139543212245655772),(1412,119860458823823),(1414,1010193228048634083570570797104),(1415,824242854582960260),(1416,9482765964655509372982),(1418,47832917008403),(1419,855785096552431751),(1420,222105577119788),(1422,222105442885678),(1423,9445746397716005126301),(1425,10469679157),(1426,88520954478620),(1427,88520953921552),(1429,68723637968928),(1430,4612194982366663966756),(1431,6494042131851214160008),(1432,14315123785353289572356),(1434,12819292332),(1437,1153060607593193646),(1438,7674633752568625463432),(1439,62126098341920),(1440,10847144917140509089798),(1441,855785096552456327),(1442,1842018978516606982),(1444,1031423831812767798),(1446,1819524076835577909),(1447,110621398472192530305237052),(1448,77380144799411771899764896),(1449,76473450434700800018735264),(1450,8523317295),(1451,572019282331631663),(1453,6789217066326187810969),(1454,8855473053120378626103),(1456,131949919002679),(1457,9663946777),(1458,702609374316797972),(1459,8523595823),(1460,3209981184398831304711),(1461,123709890871453),(1462,508966138500735024),(1463,126452360945719),(1465,468430990793056263),(1466,139644487000119),(1468,77380144799410672119685280),(1469,8117553768722064375948),(1472,2039910),(1473,77380439947316950446899353),(1474,314470924457423677706564067334),(1476,463918594066292761),(1479,1892472),(1480,8892267488468502978696),(1482,126456052047913),(1484,69823015346208),(1485,79792682911547807630409732),(1486,126459139006569),(1487,436900846203306001),(1488,2250741493062791380996),(1490,391835709717291015),(1492,1819524076029780000),(1493,32988905971753),(1495,1139511872942481555),(1496,1139527816062607517),(1497,1892478),(1499,126452360470569),(1501,38085258954455229361668140),(1502,85772108308513),(1503,65287897906426778783719557),(1504,77379554490089513927573649),(1505,707147614802460804),(1506,224857711657009),(1508,125355600846953),(1510,1139543212245655709),(1515,17282032894600845644896264636416188452),(1516,1892406),(1519,69822142816288),(1520,1736791),(1521,1153060607929000124),(1522,66498779238544706290983045),(1523,4564086902801737155058316266799240),(1525,8301967182756507205777),(1527,508963937866588197),(1528,222104905957396),(1530,222105442828317),(1532,391843407707971604),(1534,1153060607593275575),(1535,1031444175731146949),(1537,122406949154115208255578133),(1538,15503392855),(1539,125351909728297),(1540,1819524072472911904),(1546,25388475337673277540712452),(1549,9335043388883103547537),(1550,26297235755736552869773316),(1552,14942101406429315383300),(1553,7674566190327542120583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744923,get4 s2744923 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744923 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc4110821f0d9d 0x8240f28711044a 0x5bc45c808f158a 0xa5c0b781f483cb) (w 0x5bc45c82090e2e 0x6bc4334225811e 0x2b340ca89b10682 0xb8c371821f0af6)) (q (w 0x92622a879715ea 0x924382824b0de1 0x82418981e5044a 0x23c0b788b900e2) (w 0x2a2c0e4871083cb 0x2b320e4c71711da 0x87c171833b032a 0x7d622a879703ea))) (q (q (w 0x65419d82e305f9 0x27f416d86cf043f 0x7d438286f10586 0x8240f282250392) (w 0x22e40478071040e 0xb8c3e341c982de 0x1cdc22a874b0f2e 0x88437d41e58046)) (q (w 0x2cec2bd86c504a2 0xe540f286eb0bba 0x16bc3cb824d0a3e 0x1d143a5845513ae) (w 0x22e401181c90e6e 0x7aa0e4c08f02de 0x1c420e3c207038e 0x44e4de82070226)))) (q (q (q (w 0x27f416d821f0d91 0x79637f86ef0586 0x26f40e381130ede 0x5bc45c81c90e1a) (w 0x2572047c071011e 0x103c4ab892517fe 0x147422a87970b5e 0xa6c05686a313ae)) (q (w 0x44e22a879705c6 0x16bc4ab892506f1 0x147428d84550f2e 0x44c38b416f93ae) (w 0x1e12089c08f00e6 0xb2409d888b01ae 0x2d840d686f3021e 0x1cc07d8113081e))) (q (q (w 0x35e3518071011e 0x35c089c9890dc9 0x35e351807308aa 0x122420f827d1195) (w 0x1c5c30989d70b5e 0x2c405f880f0e22 0x2fe45458947062a 0x3ec573845514f2)) (q (w 0x71e04780d700e6 0x149c26883ff0b45 0x1cc07d81c70e22 0x2b6c35e41c7811e) (w 0x7b411086e50e2e 0x115407d8711056e 0x1b920e4c07301fa 0x72457341eb9692))))) (q (q (q (q (w 0xb0c14a86828393 0x1bfc377831313fa 0x3bc35e41e583ca 0x7d605689b30dca) (w 0x7d4268840110ed 0x26f40f2852703d6 0x1cc07d81c70392 0x29a406b8071011e)) (q (w 0x1c6047807301f6 0x1c3a047c5af0721 0x6a41c140d780e2 0x71e5b4820a81f7) (w 0x4942cf81f1011d 0x301401181df00e6 0x1cc1b4808f81ae 0x7963d880728393))) (q (q (w 0x1a8c0f8c1950d79 0xb8c0f2831b0676 0x17740e484550b32 0x79604780730b6e) (w 0x35a0fac1c90d45 0x7960f286f30afe 0x299a104c5770dc1 0x2bc05c822b0b9a)) (q (w 0x82456981951366 0x2e41718ae08173 0x3f44de8bb108aa 0x35c15782d703ea) (w 0x160c03981c9011e 0x230a104cae70173 0x82e35e8711032a 0x83a10fc2e30612)))) (q (q (q (w 0xbcc1738bdf17ae 0x1c4410581950502 0xaac0dc8ad70d7a 0x7d410486d5043e) (w 0x23c06b84cb0172 0x2f6205cc1e500e6 0x3bc35181e596ca 0x23c06b80b9015a)) (q (w 0x8bc59d40b98392 0xd94150821c8393 0x14ec1e784d713da 0x166459d80ff051e) (w 0x28d40e4881b09e6 0x35c1fe85b708aa 0x2e407fc08f00e6 0x25e17180968173))) (q (q (w 0x71a0e4c0b90e21 0x71e07e86cf032a 0x1b3a104c3190aee 0xcec0c981951362) (w 0x87e17183090412 0x8244d9827702a9 0x1e5c07d86cf038e 0x115406b81c9043e)) (q (w 0x3f405c808f00e6 0x2f640fa89bd03ea 0x3bc0f240b981ae 0x35c0fa80b9015a) (w 0x3fc085408f811e 0x3052047c08f1792 0x5bc03d40b98146 0x23c06b8023180a)))))) (q (q (q (q (q (w 0xb8c583820a8047 0x1f5438b407b8daa 0x1ec3d187970e22 0xb5c5d886bd032a) (w 0x1b5422a8583055e 0x8c5ec83690d46 0x1ee039808f01ae 0x7aa011c02300e5)) (q (w 0xa5c1b486a3137a 0x8c03985770e2e 0x3ee06b808f00f6 0xb8c15188070435) (w 0x3fe07786bd032a 0x3fc53989bd0de5 0x3ec06e800d03fe 0xda435185770e2e))) (q (q (w 0x13c40e9802303a2 0x35c047807300f6 0x186a039c7130047 0x3203dc2850b96) (w 0x1c4a047c11d00ea 0x21ac32f40d78aea 0x66c0d1868681f7 0x55603288b681ff)) (q (w 0x155a0b7c1e31541 0xada0e3c4ff09d2 0x2c405f816f119a 0xddc31783de8393) (w 0x1e941f0870706ea 0x12b40d784a90e26 0x8c38341d38892 0x8c20f5c3e103cb)))) (q (q (q (w 0x10142be804d04de 0x158c2ae870906ee 0x5f40c0817f07be 0x7ac1ba8377029a) (w 0x12a425681af03a6 0x11242ca8599049a 0x1344da8708809b 0x2af2026c1d303d6)) (q (w 0x120c257414d8332 0x5fe1d8837882fb 0x16a2026c47b0099 0x20920c0c4710a56) (w 0x4409541d3889e 0x7bc41f4011825e 0xbd4174863c83eb 0x25fc48c861283ff))) (q (q (w 0x25ac0aa868c8413 0x2eaa0aac1410276 0x109c1b8420b85f2 0xe400a88c4843f) (w 0x886095813107e2 0x4bc01d803d09a9 0x9dc3a34225944e 0x2464544422f84ea)) (q (w 0x3bc1d742498b1e 0x936488833e8497 0x1bdc127c3e10de9 0xbdc37382a684db) (w 0xce213ac29705c6 0x8c38d427b85e2 0xbc414c427d87c2 0xa3e1c48a6a8513))))) (q (q (q (q (w 0x14bc14ac66708ed 0x2dc06480068543 0xb5e1d385f28193 0xd9a05bc0b7158d) (w 0x109c2c542db8762 0xbf622b83fa85c3 0x2282180c38f0959 0xc8e27f830389b6)) (q (w 0xc9e23d84470959 0xca6141819d0681 0x26da125c4570495 0x10fa1a7c31b1012) (w 0x195c06180bb07ce 0xd96090889e86b7 0xd9e20581110f81 0x2ce05980c10b99))) (q (q (w 0xbf2060c07702e5 0x6b400542fd881e 0x2b244bb400b890e 0x3a607482a686d3) (w 0xcf21b5c0e113bd 0x2b144a2433d958a 0xe4c26083f686df 0xdd60d1886486e7)) (q (w 0x138a1bbc435094d 0xa0413d43818502 0xe3e2298b7884f7 0x8fe11f82390681) (w 0xf2a12cc25911b9 0xe4625384a10746 0x5ea12fc1a504bd 0xd02187c175061e)))) (q (q (q (w 0x1d721cbc2f70332 0xbc417786cf0f36 0x53e1a6814e8733 0x2e6217ec0e305f9) (w 0x120c536439b85ee 0xe9e22b83f48743 0xea621888d9094d 0x108c21c86e707e9)) (q (w 0xd244cf43af87da 0x12b41e789508763 0x104c1c787731706 0x10121d9c5b9035a) (w 0x27e425742db85b6 0x13fc26d84b6876b 0x25400b81308777 0x6841a0401780aa))) (q (q (w 0xd960d38364812b 0x1dd2073c0e71151 0x2c0454443cb81da 0xf762d385a304c2) (w 0x2dea1fdc31b0ff9 0x16b449c43ff889e 0x100e18d899a8803 0x1b9435e80e10d45)) (q (w 0x10a6009829c883f 0xd1a21bc835017e 0x19b42864443802a 0xdb422044498b96) (w 0xbdc35f436d888a 0x11161f087088883 0x11360a5847f14a1 0x114e0eb83070555))))))) (q (q (q (q (q (q (w 0x1c2223ec45f0b35 0x2274389449b8046 0x1c8c1f087308953 0xeac20c87e2897b) (w 0x169c2d282570a9e 0x163c42183890672 0x9fc1cb44c185e2 0x164412a841c872f)) (q (w 0x25fc48c83410676 0x2d3c1c48492883b 0x163c20c858f0b1a 0x124e2d285a70756) (w 0xcea086c10d0421 0x2d0415b4127824e 0x171c40b4211856a 0x8e42c642b78a66))) (q (q (w 0x1c2267c2f50672 0x6bc5f540718996 0x135e2da8be289ab 0x227a0a7c0ed029d) (w 0xc6412644df834e 0x8be1178a5c849b 0x90a112c4dd0449 0x11fc58f42438336)) (q (w 0xbd452544e38896 0xb2e16586e489d3 0x163a116c22d0621 0xf8438e43118832) (w 0x8d425c44198e56 0x1174184817a8973 0x7745f087a689df 0x104c2c182230b72)))) (q (q (q (w 0x15c43878b61059e 0x15bc38b85750de6 0x16dc4bd41dd8dca 0xb3e5c7870e8447) (w 0x1c4a209c1e90571 0xc0444244f18f1a 0x1241d043018906 0xd9c20581ad027e)) (q (w 0xf6c46f40498222 0xf84011871e8743 0x140620d829489e7 0x140e1d283a30b45) (w 0x1c635f80710d99 0x2212286c1a11735 0x10820bfc30102fe 0x2aca180c14b0896))) (q (q (w 0x111c4c444218072 0x4360d5810c888f 0x173447c80f50255 0x14760ca84790946) (w 0x15414281810485 0x173447c861b0262 0x233c2e38bf50b96 0xbcc07c80f50fb6)) (q (w 0x6841fd89a505ce 0x10dc5d042438636 0x14d62be87508a3f 0x1cca121c51d0485) (w 0x90a28ec86b0a6a 0x129a121c9a501f2 0x152c46885bf111e 0x7cc306867d0a66))))) (q (q (q (q (w 0x23dc44c8a9f068a 0x167c2c184950a3a 0x147c11b88cf05c6 0x1f6c2e389a501f2) (w 0x6841fd831b11da 0x162a29ac4cb0486 0xadc2f98507086a 0xade2d282e9068a)) (q (w 0x233c2e384cb0a6a 0x6843ed82370636 0x171c15b453587f6 0xade11b831b119e) (w 0xa0c1af8aff0d29 0x19f41bd853306f2 0x181c306800d0c2a 0x78430581f3001e))) (q (q (w 0x122c44c8a9f068a 0x1fb415b851d11ee 0x1cb437686c70dba 0x3cc11b88cf10d6) (w 0x171c4d280f90a3e 0xfec18d88ed0fb6 0x3e29a82430342 0x12da0aec46302b9)) (q (w 0x17d416f428389ba 0xf8c1f2837113de 0xd7e13c88f2856f 0x11a41b888d106ed) (w 0x16321bbcaa708da 0x2d9a1fdc50b1276 0x1844460450b88de 0x147e0d089068a3b)))) (q (q (q (w 0x14d627f82e111a1 0x19020adc29102b5 0xc6c4e34539886a 0x14f611f858c8a77) (w 0x2efa29fc0771095 0x1074253454581be 0x10d41f7849e883b 0x127e18c85ca87df)) (q (w 0x8122a3c46b0a0d 0x28842c54205808e 0xedc54a45498a4a 0x153e2428882876f) (w 0xa6a2a8c48516a1 0xe1440c455585f6 0x33e067850c870b 0x23ea286c0f51291))) (q (q (w 0x101c193455d905e 0x63c0b4893c864f 0x1f0a0b4c083034e 0x1ac169455f8b6e) (w 0x24ba2b1c1390276 0x17a40668b150632 0x740e586030c02 0x15b640f8c1c8ad3)) (q (w 0xa62227c44f10b9 0x145c1ce45779586 0x4cc073439d87b2 0x4ce16289d881cf) (w 0x98a180c47f0601 0x96c29881ed0112 0xf8439040898642 0x3e43f241ed8046)))))) (q (q (q (q (q (w 0xf941f1801506fa 0x170c09584a70262 0x65c21980bd104e 0x2f61d184a6802b) (w 0x16320cbc1ed0ead 0xf8439341ed85f6 0xf8435f425b8e6a 0x11416042638d82)) (q (w 0xf8438f4045808e 0x8f414f43d98e5a 0x10c421c86be853f 0x13ce279872c8a2f) (w 0x110a13ec27d0e51 0x12ee51484bb070e 0x1d8a2c8c4351521 0x2c74604459385ca))) (q (q (w 0x3014384459597be 0x16660d4830e8b2f 0x36e5f280db0019 0x12ca2d0c6491751) (w 0x77435145a987ae 0x16be17a86188b57 0x2602053c0a70dc9 0x174c35f45c18f6a)) (q (w 0x71e14081c68b93 0x259206ec0dd0555 0x18922a2c1390a8a 0xc5459545c18b82) (w 0x32601f80c88bab 0xc6c4d287dd053a 0xad406482b28baf 0x177617885768193)))) (q (q (q (w 0x1c5a2efc1110e49 0xd742ef45e98f2a 0x177e201868e86bb 0x1af22f5c7db0e2d) (w 0xcbc0c745f78336 0xbfc06045f98106 0x3640a385f913ca 0x17e614088708183)) (q (w 0x16a22fdc2f70d81 0x1d41ef45a9836a 0xa521efc83102ea 0x14ac28342958756) (w 0x17e62fc86bc8c07 0x1c2207ac0f51309 0x724309460b8afa 0x163a0e4c20b0536))) (q (q (w 0xb617b839b005a 0x2e121cdc90d0e11 0x7a41c0435786ae 0x127e18a849e8703) (w 0xfca0adc15b1299 0xbc372460d97fe 0x12cc2428952805f 0x23e430b44858962)) (q (w 0xf3c4a98aee8967 0x2aea242c38f090a 0xffc1bc453d8a7a 0x1ed403a83f90696) (w 0x92c37243ff834e 0x3be07786e48497 0x157a242c1ad0909 0x384372455f87aa))))) (q (q (q (q (w 0x18460d58bbe81c3 0x156230ac4270941 0x210a2acc52d0b8e 0x204423423f847e) (w 0x1b922e4c6bf0b92 0x7343724305860a 0xa9615286e4839b 0x1b92154c2a90dc9)) (q (w 0xa9c37241d583aa 0xb1e16386e4854f 0x1b92155c2ab0dc9 0x3ac37242ad855a) (w 0x36606c86e481d7 0x1b92072c0e50dc9 0x3c437242a38546 0x73e0e786e481e3))) (q (q (w 0x1b92161c2c30dc9 0x74437242c5858a 0x75e0eb86e483a3 0xb4a16ac29705a9) (w 0xc2437242d3852e 0xc1e18386e48613 0x1b92310c78b0dc9 0x1fd437246298f76)) (q (w 0xbfe17f86e48c57 0x1b9215ec2bd0dc9 0x22d4372462d9122 0x18c641486e48c5f) (w 0x1b9231ac7e90dc9 0x1fb437241d983b2 0x193643f86e48c97 0x1b9232dc6790dc9)))) (q (q (q (w 0x2504372415f82be 0x19864a186e48cbb 0x1b92331c8210dc9 0x1ddc3724667940a) (w 0x2ae05586e48cdb 0x1b92338c9cb0dc9 0x1144372467593ce 0x35606a86e488a3)) (q (w 0x1b9233bc7c90dc9 0x27943724679930e 0x132626486e48cfb 0x1b9233fc7ef0dc9) (w 0x2d6c372468194e6 0xc601886e48d07 0x1b92343c88d0dc9 0x2ebc37246899762))) (q (q (w 0x77e14b81de8d2b 0x1b9213ac2750dc9 0x3a4372436b86d6 0xc3e14b830e81d3) (w 0x1b9234ec7a90dc9 0x174c372445388a6 0x111e22386e48ba7 0x1b92277c4ef0dc9)) (q (w 0x4cc372415d82ba 0x158e14b85628267 0x166206ec0dd0dc9 0x3043724297852e) (w 0x166646d86e48183 0x20722e4c5c90dc9 0xa542d3469f8026 0x2143eb42958b4a)))))))) (q (q (q (q (q (q (q (w 0xb642e38aae8d6f 0x16345378557154a 0xb661bf85a30b4a 0x1ae617f88790cf9) (w 0x6d4132826b0139 0x101c306426b85fe 0x1b4620783a68c1b 0x188a2d7c2e90b5d)) (q (w 0x19a414d46d394aa 0x169c21682a08daf 0x163a150c58f0b4a 0xa8617b82a1087a) (w 0x12e236dc1a91485 0x269c52344b98472 0x2bf2111c2231506 0xe1c15b41bb8376))) (q (q (w 0xf1400b42b787e2 0xe0a00bc28500fe 0x143a03fc30901de 0x163c42183838712) (w 0x24cc2f9438785e2 0xdcc42a82a88a1f 0x1b7e24f8b308dbb 0x2b407185550d81)) (q (w 0xc6c53d88608aab 0x2aac0e083828dc3 0x1cfa0e0c2270a26 0x89e178866908ae) (w 0x29d21c1c3ef07b9 0xf7640784a50f7e 0x1fda334c46f10ed 0x14f419d46e38b22)))) (q (q (q (w 0xe3e1c783788a7b 0xaaa372c5b11321 0x1d406841d783ae 0x83428746e98cea) (w 0xd0421a84270472 0x163c42181a116aa 0x11ac30a423985e2 0x118623089368a1f)) (q (w 0xa6a021c04314c9 0x3ac0bd46eb85ca 0x30c064417b80ea 0xede1db81908193) (w 0xfe159803f0569 0x8861f8837d0441 0x1bb62db83090b39 0x2ada377c4871781))) (q (q (w 0xc6413346f1807e 0x28c10882b50c0e 0x17342ca4005800a 0xbc00640a38922) (w 0x2d0c50082ff0cfe 0x3ac32642118586 0x32108c21112ea 0x99e36a806700c2)) (q (w 0x1dba076c0ed07fd 0x11d432088031576 0x149c43b837f08e6 0x14bc23a83ac86ff) (w 0x941fb43ad8a06 0xfde34086d4804b 0x1bd21ffc31b0981 0x20cc37a449190f6))))) (q (q (q (q (w 0x165602b81308a07 0x14f42d785c70b11 0x1efc287864106e2 0x74436a453d8346) (w 0x1c1c21986bc83a3 0x19d44b7867c8b13 0x18c36a47259722 0x1b4607186d080c7)) (q (w 0x258239bc9c306f1 0x6460c8818d0102 0x26743a2c3ab10c1 0x76e0ed82148ecf) (w 0xfc05cc01d0171 0xc340e3476d856a 0xf84347477595e6 0x98c0cc87778d22))) (q (q (w 0x11419584c90f3e 0xb14005804900be 0x12541f087928017 0x4dc09f87a10093) (w 0x43c16281930016 0x103c02487068017 0xb14005866d13b6 0x1143188b348017)) (q (w 0x66601382a88093 0xdac4278049001a 0x2c07082c5021e 0x3940cc81368017) (w 0x66608782c50326 0x1c2a024c0491785 0x49420f400b8016 0x17dc005436b8336)))) (q (q (q (w 0x2c1b581370092 0x66408782c50326 0x210408e89628017 0x2a741fc82a90656) (w 0x12622b80ef0cba 0x294c03a80271679 0xf840ce800d0d1e 0x47400581930d46)) (q (w 0x2f9c3bb41998232 0x340ce80270056 0x47408c81990d4e 0x83a013c00b0326) (w 0x78427285a7066a 0x228c16086d508ce 0x9a0ccc1930f7a 0x6e459a819913f2))) (q (q (w 0x18c438a82e305fe 0xc0431482a70552 0x12412d857f07b2 0x308a013c5810af6) (w 0x6241bc816307ae 0xc0415f804709aa 0x294c2e440478102 0x1c2415283e10f6e)) (q (w 0xb0459a8325060a 0x1a8c0ce8777008e 0x3ac06c8975001a 0x16041808049004e) (w 0x9e0a8800b0326 0x1d4316818302e5 0x1a140d086928093 0x6740d186a882a3)))))) (q (q (q (q (q (w 0xcc4fd871a82c7 0xaf415483e105c6 0xe320b9c97501d6 0xbfc32d82c104ca) (w 0x754017864d166a 0xe320c1c0eb03b2 0xa2c195800d008a 0x1c6c39d865d153a)) (q (w 0x15fc39c83e106fe 0x9f439f81730306 0x1a8c0d087290e82 0x2c0b181510b02) (w 0x5460c9857b004e 0x1b6450082ff0d01 0x15fc0b981510f32 0x684394827d0e7e))) (q (q (w 0x2c01385810d46 0x6842ba86b0804f 0x9e00580270e7a 0xf441eb8b6b07bd) (w 0x3ac03a894d0742 0x2620a8c00d0106 0x3ac0ec80750cb6 0xc044ba8a530422)) (q (w 0x12203ac32b0106 0x1d417f897501d6 0x1a8a024c0270326 0x58e5b180758016) (w 0x19fc00640498092 0xcac59a82ff03aa 0x25e4427815082e7 0x15fc16082110406)))) (q (q (q (w 0xa9a0a8c5d302e6 0xb04022804704d6 0x211c47f82a4808b 0x2cd417f8663120a) (w 0x113452980450656 0x58c0a880090102 0x260c980270092 0x9e36581950d61)) (q (w 0x2c351800903e1 0x1160f880748013 0x11e22e85190dd9 0x126077845300fd) (w 0x16040a8c4450e0d 0x1140c980470092 0xde428d859a808f 0x1ddc26a84df08fe))) (q (q (w 0x11f2024cb3508ba 0x224c4c783790a36 0xc2402480ef089e 0x12659a811d08ba) (w 0x126024807f02a1 0xaac0bb802b12c1 0x117418485d309de 0xac2c080488057)) (q (w 0x6740c980470cee 0x5d2015c04500ea 0x234075836500ee 0x484225814b001a) (w 0x5ea023c4830c96 0x344040806d16d6 0xa44182853f013e 0x120c1b2807707b6))))) (q (q (q (q (w 0x1140ce800b0d1a 0x1d400482c30326 0x6145b581788093 0x1dc148853f01a2) (w 0xf6c1958b3505fe 0x1e449e823080db 0x2043b9853f105a 0x5ec00689750322)) (q (w 0xe82036c06d07b6 0x1fe0b4808315a2 0x1b40a380d902ed 0x47426a837880db) (w 0xbfc59a807e811b 0x62a03fc3db060a 0x32068c18f0576 0x51c0a4808d02b6))) (q (q (w 0x21429f80d1166a 0xccc2d3846706f2 0x115c38a825b0b1e 0x1b4211844b08b6) (w 0x11401583db00fe 0x15ec02481930012 0x24fc386404982c6 0x1d4a036cabb0b9a)) (q (w 0x1d743ac874b0776 0xce41f4806d00ff 0x1d22046c215047a 0xfa42c6806d037a) (w 0x1fc19c8215011a 0x2ffc00680370e12 0x1441fc83430696 0x15fc04d809904e2)))) (q (q (q (w 0x27a4230818705c6 0x12bc271837900f2 0x1bbc54e80ef0daa 0x1d4125819308ae) (w 0xac2dd80450952 0x2416182c70af6 0x20406840378092 0xde4006814b08fe)) (q (w 0x1bbc01b83d707be 0x64c22b80ef153a 0xb1c02485bb008a 0xde2bd802b0012) (w 0x1ecc0688081008d 0x11e163814b08fe 0x16a41eb817d0829 0xb1c5b5804706f2))) (q (q (w 0xd9412082aa808f 0x5ac0b384150136 0xf4406884b102da 0x11c24380850dde) (w 0x16ec022800b0326 0xb1c01580490af6 0x67434680370012 0x15342d2400980ea)) (q (w 0xed421183330b16 0x2e0c983bd095e 0x1c2a015c3530739 0x2603a81a10012) (w 0xde37b802304d9 0x188a022c3110c29 0x14a2023c9330a1e 0xf84038404989b6))))))) (q (q (q (q (q (q (w 0x1c60d8897080db 0x213a03ac5b10aa1 0xbc413a407f8232 0x2360d380da810b) (w 0x1ae204cc52d0c05 0xd541d6409b834e 0x3660df89f481a3 0x161406dc2d10da9)) (q (w 0x48627c86d48233 0x1b520adc28d0da9 0x13dc36a4163839a 0x5a627a86d482cf) (w 0x1b520b5c2930da9 0x85c36a416d850e 0x1ae03586d482e7 0x1b52034c0690da9))) (q (q (w 0x18436a406780ce 0x5d60e786d480c3 0x1b520bcc2c90da9 0x7dc36a417d8586) (w 0x6160fd86d48307 0x1b520c3c2190da9 0xb2c36a418983fa 0x64616686d4831f)) (q (w 0x1b520ccc21b0da9 0x81c03741bd843a 0x73610384fa80df 0x16320e7c20705a5) (w 0x19920ddc2f90376 0x10e460a41d585e2 0x3a2052c0a50b1e 0x2e9405140e9858a)))) (q (q (q (w 0x1ee2e3807a8147 0x129c1d183110839 0x2fc214812c83b3 0x289c01d8a7c83e3) (w 0x7ee0c4800c83ef 0x129c25284710849 0x125c2ac85f283fb 0x72a101c43508e2)) (q (w 0x172c08185fd0006 0x2c7417282ed0b9e 0xad40f7829b053a 0x141a081c2b30192) (w 0x2c3c09f41ef885a 0x18c00640a98152 0x84600e81ca840f 0x183c17585130536))) (q (q (w 0x48c16042158bfe 0x10409641238312 0x5d4099403d807a 0x85e1db84048083) (w 0x39210cc34d0c5d 0x39609c813f039e 0x1612054ca810151 0x86e42a879f0dba)) (q (w 0x4662d981210231 0xaa2012c0290049 0x18c3e9402983a2 0x4fc03187e08243) (w 0xd3c249421d8276 0x7c14e423d8636 0xbac14d401f8042 0x9e458c82b28483))))) (q (q (q (q (w 0x9ae1c4895484cb 0x2416280851185 0xc7429885a484eb 0x168c56282d684f3) (w 0x9f643e85a509a2 0x268a143c4811179 0xe3a145c16903a2 0xa362038887064e)) (q (w 0x18e03180690019 0x5f418381630549 0xa465e2837080d3 0x542149c2370be1) (w 0x15e438442b38af2 0xaf60b186828577 0xbc421881d90941 0x72c300866e83b3))) (q (q (w 0xafe10381368397 0xe1a161c8450a19 0xaf433e41cb8396 0x255442142bd831e) (w 0x72c28942c78482 0x1efc16380bf11ba 0x95410a861d050a 0x68411f80950676)) (q (w 0x12644f941cb85e2 0x14244e04215847e 0x15a410a856c8593 0x8563fc8289003a) (w 0x18a02dc19b00b5 0x162a083c141020e 0x8a2165c4c509fa 0x231c219807d017a)))) (q (q (q (w 0x2c64048833e817b 0xf041b8864111ce 0x56c04f40918342 0x24203bc1a700ee) (w 0x127c2f24091878a 0x27e00e80cd0eda 0x144c12084ff0421 0x9dc302861915e6)) (q (w 0x68404a8377047e 0x1404f40cd85e2 0xa243fc8215038a 0xbc444440058f9a) (w 0x9ba0adc2890dbe 0x614197808302da 0x160437f40838a86 0x7160d88936830b))) (q (q (w 0x3ae07588a50555 0x18420ebc30503ad 0xee453f42118222 0xa040f48a8b0702) (w 0xf1c1ee422989da 0x8a451c80130346 0x7a4545838114fe 0x4e2009c4ed0502)) (q (w 0x8a610980510f22 0x15e02b8af71465 0x200c18a83e902dd 0x84c21085cc82df) (w 0x200c58c816f1472 0xad4276828100ae 0x2419f405781fa 0xea41c8416f84f6)))))) (q (q (q (q (q (w 0x185c32984c3066e 0x163a137c4311232 0x2cc07a427785d6 0x9cc13740f58b9a) (w 0x9be218891304fe 0xc6418a82f10391 0x1ba403287368393 0x19042368b9e80cb)) (q (w 0x266c3df8b1907ce 0x11f2139c1a306be 0x2b41ca829b05c6 0xb3622f839307e6) (w 0x2612168c76d0511 0xb0e0d089470586 0xb0a168c2d10ff1 0x68421b829b05ca))) (q (q (w 0x7440b481bc8587 0x19e03386b6837b 0x1c2a169c6330d79 0x177216bc6bd0c66) (w 0x6c44e141c98392 0x10243cf83928363 0x1cfc4d686c285d7 0x2a1a17fc2f105de)) (q (w 0x2aec19d833f0b8e 0x168438b4305908a 0x1c52183c7110af2 0xc1c25084310916) (w 0xc1e38888c706f2 0xe7c188c6411751 0x23c438888c7060e 0x170a183c5790e2e)))) (q (q (q (w 0x231c18386bd0b42 0x15e438387170e22 0x1c441bd85a0860f 0xc42192c5790e2e) (w 0x23c419284a5077e 0x15e438387170e22 0x4da183c30706f6 0xcfa08bc179022e)) (q (w 0x19043118abb0c4e 0x83429e807a8623 0x270c584809c80f7 0x2b4182409d834e) (w 0x15e438b81a5022e 0xcec2e38b1c860b 0xc14379831b067e 0x10bc12f864900c6))) (q (q (w 0x119c25381fd0846 0x1fa0fec5790e2e 0x1fe182806301a6 0x1fc379831b05bd) (w 0x193c32483710bde 0x1c5c23886a307fa 0x5ac04e407f8af2 0xf14346806b04bf)) (q (w 0x76438a848b00fe 0x7f41f283bd11e2 0x1fe2bc87170d46 0xc4411782ed0681) (w 0x7662f384a514aa 0x1a34035816b0361 0x7641cf83c106f2 0x128421887150916))))) (q (q (q (q (w 0x152c351807f094a 0x1fe2bc871711e2 0x11c4253842f1189 0x125c11041fd8e2e) (w 0x30c38b847103fa 0x122c12f868c83fb 0xef42a581d90782 0x1c542bc8717094a)) (q (w 0x1a7c01c81fd0ca2 0x30c3b2813100a2 0x1c1c38b88f100fe 0x1c1a03fc3070af2) (w 0x27203fc07f1646 0x2760b589c307a6 0xb8c19b89cf0b39 0x5e45fe812283b3))) (q (q (w 0x1c43ef81168247 0x18a08bc17900d6 0x45a0a3c18d028e 0xa6a08bc1110246) (w 0x45c379831b0192 0xff4211849d03b2 0x122c04e85bf0e22 0x1ac38b87fb0e2a)) (q (w 0x15e40c981a30d1a 0x2c3208bc4950b06 0xfc414d85f5066e 0x233c064818105be) (w 0xf942c086f30636 0x122c04e8711022e 0x1fec346871500d6 0x1a8c0c983fd0346)))) (q (q (q (w 0x171208bc5790e2e 0x3242f683f1003e 0x48e1f2803f05be 0x1fc0d0811700fd) (w 0x1fe03f85f70e0e 0x1c5208bc57d14d1 0x60626c8b9d1346 0x97419f84990b45)) (q (w 0x6042658ab70b8e 0x6e411d82e5022e 0x48c06485d70536 0xc6c3fd87dd007e) (w 0x243403f83fd11c6 0x212413885ea822f 0xb5409881b900a2 0x49406181a1103a))) (q (q (w 0x13642bc8583022e 0x1c1c48682af00fe 0x26fc186827a80ff 0x15dc01f8ba0822f) (w 0x48e1f287690636 0x243458185790e2e 0x19944aa418180fe 0x15cc389418d8416)) (q (w 0x2760d3809c83b3 0x320fec25710c1 0x243212bc10d00e2 0x15e43a0425d9352) (w 0x1b6c5a9837884bf 0xb562db84830352 0x1d42d886db06f1 0xa1c1bc40758352))))))))) (q (q (q (q (q (q (q (q (w 0xa1e2db855f009a 0x1c82182c16d165d 0x1a92183c7570862 0x1204306430d8d66) (w 0x101c22a828708f6 0x2d40628006850f 0x31620589a0800f 0x5fe0d6817f06cd)) (q (w 0x2122188c2ef0a75 0x1d20ccc199040a 0x263a03ac45703a6 0xa3c2c642058656) (w 0x1542e6428f8b1e 0x2a740318136864b 0x38c0bc810f034a 0xcae2318c1a864f))) (q (q (w 0x2a20a3c1470271 0x5e40d689db0242 0x20dc38b40a9881e 0x5e62b787128243) (w 0x1c3c3798a8f0f19 0x1c4406b87130ae2 0x3ee07d870a81af 0x8760d281070439)) (q (w 0x1e9a197c435157d 0x15d437984f1137a 0x21ac37943338e26 0x1aec071821c866b) (w 0x4860ec8120843b 0xccc35181190e29 0x1a8a08cc71301ae 0x4842f443398666)))) (q (q (q (w 0x15d4431821c8697 0x4641a586a301b6 0xccc38987890242 0x36e389856f0e0e) (w 0xb3c06d89a90e2d 0x1e3206dc7130cbe 0x36e38980db0b3e 0x35c38983b30671)) (q (w 0x35e38380db0e16 0x35e06b81d90889 0x298206dc1270535 0x11c42d14119846e) (w 0x60439341218a56 0x13cc3a8412781ae 0x1b3401186c0843b 0xcce61183ca859f))) (q (q (w 0x10e268804309a5 0x122419685410119 0x2042046c1b508ae 0x294c03b830f011e) (w 0x12240d4808304ce 0xe241ad86728107 0xd6a0dacaab0382 0x6ec2c68abb0712)) (q (w 0x6ee17884c10b1e 0x1cd20e0c48b05a9 0xacc39387410302 0x15e438242d581ae) (w 0x60438f430f8dee 0x97c394432d81ae 0xfc5d080da84bf 0x2fc044831b134a))))) (q (q (q (q (w 0x251c28640db8162 0xde01b87028673 0xa7e17c829f1085 0x26da17cc31b0191) (w 0x4020fcc2ed03f2 0x4061438407059a 0xa6401f82f90171 0xc6c4d2802d0ff2)) (q (w 0xe4098402d85e2 0x1bc43ee42cd8256 0x182c38742f98636 0xd4e47187088697) (w 0xd2c1fe85970439 0xfa4051435581ae 0xb9419c40a38342 0xc6c4d281f90676))) (q (q (w 0x15e40d084370e2e 0x35a19cc355121a 0xce619c81510936 0x251c17682e5152d) (w 0x8d418a8a9686b7 0xd6c1a0833b0532 0x8d64a381a10586 0x288a0b6c16d10e9)) (q (w 0x35c061803d03ee 0xdc420d879483ef 0xb0e29783cd0716 0x1124161819d086d) (w 0x641b6899d0a4e 0x194c32b801f145e 0x1bac58e8a870b9a 0xa6c04488ed007e)))) (q (q (q (w 0xc6c0fc80db053a 0x91429783588033 0x4140f8401f8086 0x185c2e780030002) (w 0x172c2fe86430dd6 0xbb414d40038dd6 0x18ec00f40038006 0x7e30786070c2e)) (q (w 0xff43c180190005 0x1c2c45387068087 0x10e02180db815a 0xf4096803b1445) (w 0x1bac56e801f122e 0x10c06d80d707fa 0xd5419c87830032 0xf8c23b85a68033))) (q (q (w 0x267430b852f0cb2 0x164c13c831b03f2 0x7e56e801e8077 0x164c01d800303ee) (w 0xff413c80190186 0x7a00cc3550672 0x3dc192401f8dd6 0xf60958131059a)) (q (w 0x35c021c1e50e11 0xc0fb801e81b7 0xf84061803b04f2 0xd5419c801901b6) (w 0x1c345e687108007 0xce43c1870b0d7a 0x35c00184e109ba 0x974021400386aa)))))) (q (q (q (q (q (w 0xc12e844501ae 0x238c021400386aa 0xacc38b401981ae 0xc00c83ed003f) (w 0x80c2c540038e2a 0x16942d388cf0132 0xee11c80028033 0x36e36785790d81)) (q (w 0x1c9a07bc03b06a5 0xec57541058566 0x4b621a821e8077 0x796236894b0949) (w 0x5645548b73025d 0x10d4213812d146e 0x2c60f280b1017e 0x33405884dd0395))) (q (q (w 0x9dc06b82350342 0x8d412a88dd0482 0x6843ff8095047e 0xec07b823905e2) (w 0x142425b403b8006 0x1d8c21f4095870a 0x1e0c282865707ce 0xbc42c7858d169a)) (q (w 0x20c0b883328163 0x115c046826714a6 0x1a340e981a9153a 0x1c3c38b86bd0de6) (w 0x41417883290b0e 0x2ec3fc408387c2 0x20e058870b0106 0x23606b84e106fd)))) (q (q (q (w 0x1dc14b808f09bd 0x2a7422b826714a6 0x1bcc346848903a6 0x2b42c387170d7a) (w 0x4143fc870b0176 0xca404183e1011a 0x20140ad407785e2 0x1dc53c80fd03e2)) (q (w 0x2bac4de8ade80ef 0x2ec1f3828e8107 0x1fe41f082f101a2 0x1d62448074811f) (w 0x2ec38b87110d7a 0x1c2c3fc83e1020a 0xec03b8083011e 0x101c1d340778006))) (q (q (w 0x2b438486bd0e0e 0x1c2c03b80c30176 0xee00187f90076 0xec38481c91219) (w 0xa7c16340778006 0x230c09481ba8107 0x35c27682f1011a 0x23e23a8976811b)) (q (w 0x2d540da83890319 0x8e4178858f1086 0x2343fc40b18ff2 0xc03b80a30162) (w 0x72457640778076 0xc01d80770e2e 0xffc37940038d46 0x1de026817e8077))))) (q (q (q (q (w 0x1c3e5408d8b6e 0xc6c01f8003024a 0xc05486f2800f 0x15fc13640a38e16) (w 0x2c61a583fd0146 0xd2c1ff81df0e29 0x2c657580b10b3e 0xc05680e30dad)) (q (w 0x2c6058870e8177 0x1205fc1ab0ac5 0x160588003024a 0xfb426580230e2a) (w 0x30e1a98bd901ae 0x49414c80b90535 0x38c19540b98006 0xc06b82cf0d22))) (q (q (w 0xcfc0d1857d0e66 0xb9417c825104a6 0x7e43ee803f0172 0x132c05882b50622) (w 0x30c5ec831b07da 0x30c18d84cb0982 0x2c4061886b17b2 0x15b2061cbd90996)) (q (w 0xa6400e8003024a 0xacc5ba40cd8536 0x1fc061815081ef 0x35c26580b10186) (w 0x190409682c88187 0x2c6423684690c32 0xbc416880cd062a 0x4944a38215123a)))) (q (q (q (w 0xfb400287cd0006 0x1606b80230e2a 0x2fbc53180b50ad1 0xef42d887111112) (w 0xfb409284ab095a 0x6b43fc82f1081e 0x185a066c4890006 0x27cc48c86bd1842)) (q (w 0x2a2c066842308ae 0xa243fc801d128e 0x153c4a984ac803b 0x122400e8a690b62) (w 0x2c40618717035a 0x1c5406b8003081e 0x121200ec0d70046 0x1c2a058c5b1081e))) (q (q (w 0x161a98005003a 0x1bcc00ec3270d79 0x28c00280030c66 0x2a43854005800a) (w 0x8c00287148147 0xcd4002c70901ae 0x11cc0298a6a8153 0x169c19d838908ea)) (q (w 0xc6c178858d0b1e 0x1405486f307da 0x1606b80230e2a 0x28c00186330039) (w 0x8c38a8003000a 0x160a8870901ae 0x1200ec3ff0df9 0x158c345405391c6))))))) (q (q (q (q (q (q (w 0x14f408881a501c6 0x743198a990d76 0x4942048583005a 0xff402980c30006) (w 0x18a051c0d7000a 0x1b340d281390236 0x1c00184090176 0x144d280f307fa)) (q (w 0x26b435e406380a6 0x14c001800700c6 0x1bcc051800507fa 0x49401686f280c7) (w 0x28e00283fd0006 0xc4d681010d91 0x2ec11383f48153 0xfc05c82ff0152))) (q (q (w 0xc6c00389a5151e 0xd2c001840907da 0x18c379800507fa 0x1fc002405380a6) (w 0x91a031c0d700a6 0x2e439085b7009a 0x1c6c20581b3151e 0x1732026c0030d7e)) (q (w 0x40c5018bf107ca 0xfc38a804d0192 0xc6c00389a50112 0xd2c0298003024a) (w 0xfe00283fd00c6 0xc4c3b78b1100ed 0x4440d68483042e 0xfc38186f90816)))) (q (q (q (w 0x18c1a580c30006 0xff41a9800507fa 0x136051803f800a 0x4442418313028d) (w 0x36c05681b30192 0x97c06387f90816 0xfc0268727061e 0xff4001805300c6)) (q (w 0x1c5201fc0050af2 0x35c03f86bd135a 0x13618880050006 0x1c54534808d0e15) (w 0xc06b804d0f26 0xfc00283fd0186 0x13342d2404d8de6 0x30c3ee801d0636))) (q (q (w 0xa5200ec04d007e 0x1bca01fc43b0856 0x142bc8717003a 0x1b1a002c0050b02) (w 0x7600286bb1352 0x1bd2026c5df0de9 0x1bd2029c6bf0622 0x1419681811352)) (q (w 0x295c3a8406381ae 0x4944d4802d000e 0x1bcc1fe80050006 0x2fa003c57d00c6) (w 0xdd405686990222 0x1c16a83990536 0x15e41fe85830006 0x48a003c0d7000a))))) (q (q (q (q (w 0x15dc17f871b1606 0xc37c825f0636 0x2be203fc00507fa 0xb7c050800d06c2) (w 0x7842bb8b1d0b9e 0x1da418d811100e2 0x1bd402680530fba 0x10240c0812700c6)) (q (w 0x160c0e7807f000e 0xff40028003024a 0x1e2c080d70af2 0x142c181cf12d9) (w 0x1c0d9840b01ae 0xf542dd404d8006 0x21b425684ab06f2 0x102c06b85790b06))) (q (q (w 0x14e241800306ce 0x14a026c5810099 0x116c53b81651482 0xc0402583790316) (w 0x31408a83670906 0x13406980df001a 0xc003840b0366 0x1360a680048097)) (q (w 0x4ec00e80ad0f95 0x102c2c181cf0afa 0xc0d681110096 0x160406b8005000e) (w 0x73c4e2813a803b 0x1406b85830006 0x7406d82ef0b02 0xff40258111035a)))) (q (q (q (w 0x1e00180070816 0x761f680430e29 0xb2025c0d7000e 0x12c4358003024a) (w 0x1d840a7800c805b 0x18cc06d809f0142 0x1a4439581b9021a 0x1fe41ba86650532)) (q (w 0xc092855505e2 0x1410583ed000e 0xa240df80a480a7 0xc09282f10ff2) (w 0xb402980051206 0x142c181cf07da 0x632016c0d70096 0xfbc18b84270132))) (q (q (w 0x2844237858f0b1a 0xbc4002850b13ee 0xb601686f280a7 0x26ac0d6834d13d5) (w 0x155417881d50e56 0xc2078005000e 0x504454800c80c7 0x28405a8b2512d6)) (q (w 0xc6418a829901b2 0x177417887f90176 0x1c2c2078587000a 0x160c0e780630006) (w 0x1c2c06b804b000a 0x1d7c0a04063805a 0x6dc4b387d30ac6 0x1b4435d804d0d16)))))) (q (q (q (q (q (w 0xb4385840f00c6 0x142c18003039e 0x108c1fa402d81ae 0x103c1208277015a) (w 0x1c38440638006 0xa741f2876a80e3 0x15dc1728613016e 0x7e43ee831b03ce)) (q (w 0xacc12d87690e32 0x14003802d04da 0xde2016c02d17c2 0x1c5203fc44f08c2) (w 0x14c57240898046 0x12c038870b005a 0x1af400186d100a7 0x1641068954811b))) (q (q (w 0x2d5421e808302ae 0xbec00281ed0b1e 0x20c05887168107 0x12c17d80530cca) (w 0x1c440018005011a 0xda418b81ee8107 0xbec0f6858f16aa 0x27e002828104f6)) (q (w 0x135408b895302c1 0x1c5c244868d00c6 0xc4c0c9810f013e 0xabc026827b1186) (w 0xc029840f005a 0x12c17d80831006 0x10a001c005011a 0x2f84038402d800e)))) (q (q (q (w 0xb406b40038006 0x139401d402d87da 0x14001802d0e2a 0x35c44a857f01ae) (w 0x22545d98003000a 0x54400280d70006 0x2e5438b4003800e 0x63c15440058af2)) (q (w 0xc3cf81d1000f 0x16042be8005005b 0x86a01dc01d000b 0xfb43c387130b66) (w 0x104410d404b8006 0x197a026c0030b66 0x12c389857116ba 0x1c2a025c70909e2))) (q (q (w 0xc3cf804b1432 0x1638a80050076 0xcec095818912b1 0xa417180ad0f9e) (w 0xa6004817d07ee 0x1c5201dc0050d45 0x2dba025c0030516 0x8c1a980538afa)) (q (w 0x243438a804b0e22 0x1af2031c7150936 0x160c1218a070d12 0x1c5c3858003055e) (w 0x1c42038c579050e 0xec03888e300a6 0x24340318715000a 0x760ec8005803a))))) (q (q (q (q (w 0x135a002c0050e25 0xc4cc84bf0546 0x18e19a870a8077 0xec00e80fb0e11) (w 0x143c68715000a 0x1a8c3cf8006800b 0x32003c00303a2 0xb8c5938a4d01ba)) (q (w 0x169c2c7899b08ce 0x18cc20483af0f3e 0x15f416d401d8006 0xdcc52681110aca) (w 0x119c29284fd164e 0x16942c5899b003a 0x8643cf86330b4e 0xc0028409075e))) (q (q (w 0x2643a6401d8636 0x11ac174857d1352 0x169c2d2858b0b1e 0x1420483af0636) (w 0x1c384801d0006 0x161c2cf84950b7a 0x92c456401d800a 0x161c2c789a90e72)) (q (w 0x19c4211857d0006 0x1c3848003000a 0x6e4155401d803a 0x7f443081e3041e) (w 0x124c26782e305d2 0xc18d85a51352 0x121c4fc84aa8077 0xf3c36888af035a)))) (q (q (q (w 0xec422383790b0e 0xc002840f0f3e 0xba4283855a80e3 0xa0419f89b70016) (w 0xec23384730a5a 0x16ec45885a70b4a 0xe7c2cf858700e2 0x1e7c1d8844706f2)) (q (w 0x14435870b081e 0x7438980030636 0xf4a003c6a3000e 0x3402f87250362) (w 0x19d4032877b109e 0xc0e981a50f3e 0x2c139868c8017 0x7600286330d7a))) (q (q (w 0x74388801315d1 0x1c01683530e2e 0xd3401a401d800a 0x1440d681390ef6) (w 0xe0453f81cd0372 0x103c3cf85870996 0xc00287110502 0x1c2c38b80b115d2)) (q (w 0x1c4c003802d003a 0x99c0b640078d46 0x3bc22b80c10136 0x7600181af0912) (w 0x2a340d084cf00f5 0x15f43878a990636 0x1438483530e16 0xb640908546805b)))))))) (q (q (q (q (q (q (q (w 0x21dc18f83210e16 0xd6002876f0a4e 0xb401a800f0e15 0xd4270834a806b) (w 0x2a32016c353005a 0x684267834500f6 0xb400340358636 0x4455a8268805b)) (q (w 0x6843198985025e 0x141f6800301fa 0xb63858007005a 0xc6c35e88af135d) (w 0x161c38483530496 0xb402fc003000a 0x13a44154065800e 0x2bc55a85cd0c2e))) (q (q (w 0x4bc00885d5049a 0x1d435e81951366 0x1407e89bd0e2e 0xb400380650e22) (w 0x74c529801c80cb 0xca417182aa803b 0x1af4077801d0d1a 0x23e200ec0030e2e)) (q (w 0x26cc119812f156a 0x3f400e82f7032a 0x17c0e889bd003b 0xb40328003000a) (w 0xd4a016c713000e 0x1d9c3ca405f976e 0xd4c032cbdf041a 0x1402f84cb06be)))) (q (q (q (w 0x1af41ed8a9a80e3 0x674384868d0e16 0x1b2203dc1950342 0x1ec397873b0496) (w 0xc03881a1032a 0xa043ed835280e3 0x92c384407b80e2 0x20e00186bd0e16)) (q (w 0xa04438807b0342 0x1c016800500e2 0x184c1f4880e80e3 0x17540088ba506be) (w 0x1407e807b849a 0x1d44de8716811b 0x6540d0870b0d7a 0x15c388408d811a))) (q (q (w 0x1c0388005011a 0x10f42c54007805a 0xc2ae402d8a0a 0x1e003871280e3) (w 0x74437981330d45 0x1604384408d8006 0x188445589f88133 0x26e00185870d42)) (q (w 0x1bca04fc0070735 0xb8c4fc40a1800e 0xc00280e90226 0x2aec29c841c8147) (w 0x794022833b0e2e 0x242bd82e306be 0x15fc074870f112a 0x2343518003000a))))) (q (q (q (q (w 0x27c00380a10e16 0x11405186a2808b 0xc01440458142 0x284410686e28053) (w 0xd7c2bf870f15ca 0xa404f80050012 0x23600180450142 0xd8c03f806f009d)) (q (w 0x8c41028201010e 0x115c07781770292 0x13e001811d0352 0x1be2c7826b0b19) (w 0xb8c075804f0019 0x83454e81a900de 0x15fc09284b517be 0xd7c07781d707fa))) (q (q (w 0xc22b80050012 0x13e2a5870b15ca 0x1be387837f0e21 0xaac0dc8259041d) (w 0x230c0b782e305d2 0x13c03787110502 0x15fc004835f011a 0x11400380a10052)) (q (w 0xc0778005013e 0x13e1698004800f 0x1c5c37289531315 0x11e4189868d02a6) (w 0x22bc38588e9072e 0x13c5d285870d7a 0x242fc8711000a 0x1c00180050052)))) (q (q (q (w 0x225404f80450142 0x114050857f0052 0x2a3c35740078e26 0x1a014c6a10d5a) (w 0x15840cc40458ae6 0x3bc1a4822d0a42 0x161415484c7098a 0x7440c88167054a)) (q (w 0x1c2b880050b0e 0x11438440058006 0x13e3c68006808b 0x14206804500c6) (w 0x115c2cc4005800e 0x86c351406f8006 0xc435870b0b72 0x1c3c07e841280ff))) (q (q (w 0x15c4022807f010f 0x1fe003831b000a 0x1c03f840d00c5 0x7740144063808a) (w 0x1c2b8886b0e16 0xa60018063008a 0xc6c0038571010d 0x13c00280450052)) (q (w 0xa600185aa800b 0x1a002c0050de5 0xb2a002c0050aea 0x63c4d18715061a) (w 0xc0b481d1000a 0x116001828a800f 0xc2027c8af0b1d 0xc0b481d1000a)))))) (q (q (q (q (q (w 0x63c3514007800e 0x66c05e40318006 0xc6c46787110d7a 0xd4c00287070de6) (w 0xc40e887150d0e 0xc1a031c003000e 0x161c2c78491069e 0x38415682e306a6)) (q (w 0x13a03fc003000a 0x1403f85170b0e 0x1c01881d100c6 0x1c1a003c6a30006) (w 0xf4c5c8404f800a 0x3840d58c1b038a 0x17a031c0030612 0x1a5412b405f8afa))) (q (q (w 0x1bca03fc00301c2 0x1692003c00700be 0x1c542de84310a92 0x1c3844087892a) (w 0x11c437085a4800f 0x2f7c2e1805905ce 0xc6c5de869b0676 0x2362be874c80b3)) (q (w 0xff404fc00502a1 0x239c2124007800e 0x6f41de8051094e 0x24cc29281e10ad6) (w 0x16f447b85111132 0x171c11b8015006a 0x1f6c19d89a304e2 0x68415984950636)))) (q (q (q (w 0x13c0b481d10a96 0x1e3a028c003000a 0x19441d483a307c6 0x144022875d0a3e) (w 0x68400282b3009e 0x14022849080a3 0xb2c02287028143 0x74400380510142)) (q (w 0x93a022c00302d2 0x24cc299405181ee 0x123c132851103d2 0x28633d81a10fb6) (w 0x3d40508005003d 0x684027822b123e 0x1402880450a96 0x14542cd40a3800e))) (q (q (w 0x108c28184910612 0x922052c003000a 0x23c45ef87030752 0x18a40d084a108e2) (w 0x11c411080ad10e6 0xc3c05284a1094e 0x11450380a30dea 0x1c02881250342)) (q (w 0xa12022c003000a 0x239c0f980550a4e 0x1094304880f0c3e 0x2264499864f0c92) (w 0x10bc47b87950a22 0x14600182370862 0x2cc468861f0509 0x11c41108091168a))))) (q (q (q (q (w 0x3e402884a1094e 0x23b400a85c7046e 0x1f6c47882b50676 0x1c5c00ac1a10636) (w 0x146002804f0566 0x6843ed82810141 0xe941c085368123 0x2c6408c82930476)) (q (w 0x2cfc2768281151a 0x19ec53380910eb2 0x144115891f01ea 0x68400282b3009e) (w 0x1c4c00380450de6 0x1c2b9809e800f 0x11600182a4800f 0xa9a028c0030551))) (q (q (w 0xc15540918006 0x28e00182ac8143 0xa8a052c00301dd 0xc07840a98006) (w 0x2ce0018308815f 0x18aa05ac0030dcd 0xc31740b78006 0x2ee00186308173)) (q (w 0x192a05ec0030c69 0xc0af40bf8006 0x30e00189348183 0x1972053c003014d) (w 0xc33040c58006 0xbe001802e818f 0x1142055c0030155 0xc06a40c98006)))) (q (q (q (w 0x32e00180ca819b 0x1322069c0030cf1 0xc34340d58006 0x366001869481af) (w 0x1a7206dc0030495 0xc0ee40dd8006 0x38e001815c81bf 0x199a075c0030d11)) (q (w 0xc16240ef8006 0x38600180e081e3 0x1ba207ac0030f3d 0xc0bd40f78006) (w 0x40e00181908203 0x63a086c00303a1 0xc0ba41158006 0x260018008822f))) (q (q (w 0x5f2089c0030225 0xc0b141198006 0x3a600180e88237 0x9d208ec0030579) (w 0xc03441238006 0x106001804080d3 0x1da001c00305d5 0x1ad203bc5b70816)) (q (w 0x3842a241278af2 0xacc3ee825a8253 0xbd43a2412b83d2 0x124c2d385a505d2) (w 0x1c1c01f82ca8267 0x12c18d8007000a 0x238c1fe810d02d2 0x1c1fe805e800f))))))) (q (q (q (q (q (w 0x2a3c3798711013e 0x1c4a003c57d0e1e 0x27a01fc6a301be 0xf841a98007800e) (w 0x1bcc0028007020a 0x1602784450b02 0x11bc499805b0da5 0x62c0a5809c800f)) (q (w 0x69c08f808100c2 0x3403380ec8097 0x1a140b581a70096 0x1e541a284670a7a) (w 0x454357869b017e 0x12e38a831b0c66 0x1c3c35e835d0b81 0x13e002840901ea))) (q (q (w 0x266c0128b2701c9 0xc204811106a2 0x18cc0258a070172 0x96002831b0e2a) (w 0x84407f892d0141 0x10244d683510066 0xc6c07a80b90006 0x943518003800a)) (q (w 0x44409e8624804b 0x1407a80b90812 0x1bcc01286a30067 0x69408b82be804b) (w 0x44406b80bf01c2 0x94383404b822a 0xd438a40258e12 0x1c3201ac005014e)))) (q (q (q (w 0x154c253405f800a 0x68402f84b71256 0x1842be8b9c80c3 0x6843ed88cf068a) (w 0x38c00283430636 0x15409840618b0e 0x233430d808b050a 0xad430985cb01f2)) (q (w 0xcec2e3823705ce 0x1af402ac31b0fb6 0x684053803500c2 0x9438986f3000a) (w 0x174400b863e806b 0x191c322861b0bc6 0x140d080a707d6 0xd601a8706802f))) (q (q (w 0x8dc3ca8933002d 0x23b42e388cf01f2 0xc6c54682b50676 0x940d080350dee) (w 0xbc00640178e16 0x45c028402581ba 0x160400b402f815e 0x62405e8024802f)) (q (w 0x1a459a82c10306 0x5c38440258232 0x2ac45798018802f 0x2a3c027401989fe) (w 0x1bcc00187150c66 0x3a001c0170d46 0x1bcc00280a7151e 0x1c1c38980170006))))) (q (q (w 0x1604001c70b0e12 0xd60848024801f 0x230c44480410e2a 0x2435380e905c6) (w 0xcba027c0050e56 0x200c1068121063a 0x94399801910be 0x29c08c802f12ea)) (q (w 0x1ca400484e7009e 0x3c38c87310e56 0xe00280170006 0xcfc23882b1045d) (w 0x14ec173807d094e 0x1af42c4800f8336 0x17c18d88cf07da 0xbc7150096)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1117015861413724244),(2,229),(3,38386973832953235251658781),(4,1499169),(5,9408924962210593317009),(7,172882053697398420249170056715245845930013),(8,17593863946245),(9,2535600816101920735309386653966360),(10,4685909890619016544281),(11,35726105909863223601298422207479210024),(14,37388857940778755392337438338552496153),(15,1736830),(17,139102516093015),(18,1139527815995244584),(19,1116978479696379937),(20,16711950360),(21,5132046385739697410853281790525572),(22,68727060668445),(23,117110337478696),(24,12415467544),(25,118211795681433),(26,9335011868633245712424),(27,963870384137904182),(29,366468639635435804611930677289),(30,14942254530466181971985),(31,15100477464),(32,959367336212602920),(33,139102583201876),(34,12617973924),(35,314474552489441277435242184736),(36,508963389520404559),(37,1139528913762066472),(38,1139547611097374873),(41,118206023737399),(42,38387527091156959122137113),(43,37783396483977589761056793),(44,3164432270329130622072224561307672),(45,53332421566493),(47,100),(49,626470505776583463979634008200),(50,314474553042879616898541363232),(52,139100503253032),(53,84122371432488),(54,5755942663878540451868),(55,123709555384477),(56,257516917126375170616282202118),(57,139104865656919),(58,1148550411231862941),(59,1139543211977138329),(61,37782141844146508812984342),(62,53332622876701),(63,9334881249950400954513),(65,117104431513628),(66,828746452464992317),(67,42208100647482305012049175378190311486),(68,117106310848599),(69,2250709958520020836358),(70,131955824656486),(71,69826572378191),(72,12617973908),(73,5476443726140886613743508215889926),(74,68726456885325),(75,12684894270),(76,1499222),(77,65289853391906278180569112),(80,12617810068),(81,103366442385556),(82,14295474325),(83,1026874047126118425),(84,12685090965),(85,117108324352147),(88,1148550411231862937),(89,16980091037),(90,84122639433756),(91,139100570230917),(93,12349448340),(95,14429692051),(96,140204713058477),(97,3099179117818564100100),(98,117110337814685),(99,1026922426577371176),(100,140754468692125),(101,1033125767164584837124),(102,7969961814928219381907),(103,653664985577188064356934426630),(104,69825901289551),(105,1148557009375445212),(106,860288695575740564),(108,139100570230931),(109,123709488275613),(112,10537345173),(115,959350843404001413),(116,117110606323865),(117,139102516609181),(119,1139534415213011097),(120,12416639129),(122,14295441557),(123,77077913263409232224592005),(125,136904231084119),(128,8117414157133615865989),(129,16711622696),(130,14228111444),(131,65288783381669163702583336),(132,100615582834820),(133,131956697145449),(137,123709823819929),(138,12416393256),(140,12416639016),(141,11611185192),(142,1148513573028438056),(145,6752197450447744303145),(147,118207701565464),(148,65287897924442826694869137),(149,963886875402493993),(150,1837537373954220110),(153,4686036006255144189998),(161,1085494518219399313),(162,101553901355202208690978892),(169,314463066328857160383392169988),(170,7969822190145161560080),(185,97317853143080),(188,2089080),(193,100617059360808),(194,131955824656438),(195,128104178720808),(196,100616522227752),(203,1080932088410931287),(207,436871705521192977),(224,9335137992517053243549),(227,563012083211083817),(237,727940178934492593807220351012),(242,3837386691425358962720),(245,16979533911),(250,463918594066161671),(253,824250550828695592),(254,33854018585804027250221100),(255,38388006886672702141603886),(259,689131016531509288),(260,1783494178089844768),(262,69827377455136),(270,1035945570361876582),(273,9335137992516717682876),(274,4464575992126815543303),(276,26587663495794422041945987962779279398),(286,572025878998384695),(305,117661972529180),(310,117661972742198),(311,4612190474917672001577),(313,4612122915423689973777),(316,8523669551),(318,38387232159452052626817068),(321,544994935452770372),(326,9445818456958974992544),(328,4169369527510876241969),(336,38388006922706447633989661),(345,2089172),(347,21103705443539299784353635982117109780),(349,2089046),(361,10470006881),(363,15033663613),(368,68726725288027),(382,1013427027301343385),(385,4685981960860659916848),(386,6457081081462711713832),(389,139103053660317),(401,4686036006804967432240),(414,468430990122278944),(418,69825498570814),(425,1032278),(427,21103786600412696970192212868498522151),(431,68722496970784),(439,57181517242400),(447,4686036006805034557527),(449,38388006895683750626705469),(450,8389238853),(477,563012082741321796),(492,126458200227942),(503,68725987065933),(509,68726456885293),(512,1148557009375371469),(513,572010482681323537),(524,125358688600164),(528,3691061255),(544,954848891298807869),(545,1459212463857246217),(556,139103322218702),(572,184665178854596613),(581,139102919516317),(585,4686036006255144190012),(589,139102583955577),(593,1819484488779169821),(601,17531121683041232512786438),(604,57181383041069),(605,802221719300356454291347898377),(606,136353804877944),(607,1139547610023633080),(640,432397796801888332),(645,69825498636335),(654,3320792278522472734724),(657,633901471333153050184327233708),(666,15053106176229601189969),(669,572010483016982557),(670,572025878662987793),(712,314474553005990655443782287404),(714,184665178586120197),(727,224858516987950),(736,8412688192242881634452),(742,222652312633348),(746,68723436609568),(748,3252489),(749,3350793),(752,3318031),(761,3320765255823988736044),(765,963856090553565245),(772,3252519),(775,216057927548972),(777,217707194990636),(779,222105241501740),(786,1026939476591673476),(793,8389402653),(795,3318085),(798,38386900045993434027507756),(800,222657145061452),(809,3318097),(820,572019281996030039),(821,125352446599209),(843,4612194982366664065072),(872,123709353599129),(931,4132476041012858945552),(948,69822679736361),(951,69826572509246),(952,257522056869069612493459275812),(954,2555893129226071174217474496626729),(958,707149264271319181),(968,119307280056404),(969,119307280056406),(970,8523595831),(988,9445872508949925167261),(991,563003284902903825),(1005,69822679744544),(1019,572010485164728345),(1025,8389533741),(1031,218254266122244),(1033,131956697178221),(1034,436871705521209361),(1052,139103053717710),(1068,572019281996062758),(1076,76473450434699700372865184),(1077,69825498636343),(1080,68722698199065),(1083,69826572509278),(1086,38387490413869084560539692),(1092,68727060865084),(1093,7969822190145161576581),(1110,1135033560404377661),(1111,16912711741),(1121,62126433837088),(1127,69825498669118),(1136,68726255427661),(1137,1761406),(1148,1823973793681547270),(1150,572019281996062790),(1158,1761334),(1168,468430992605569056),(1171,468429892825489444),(1177,69825498570784),(1183,3837377657284981891077),(1191,32988368994321),(1209,100615448576132),(1210,12282159236),(1214,508966138433806372),(1215,68725651120160),(1222,76473450434700800018350225),(1228,1139547610023633044),(1230,8523726903),(1234,8523276310),(1236,69825901027369),(1239,34088887230489),(1241,15944596504596),(1244,1153061708514320556),(1246,69824827285529),(1254,68010047175511386971357332),(1264,30829748465705265861550086),(1276,14832083004),(1279,828762948495523990),(1283,1116994424628510761),(1293,24740957986833),(1298,544996034964398118),(1309,13503584176538181550119),(1316,8389361709),(1322,53332622811168),(1335,572019282331631695),(1351,69826572509239),(1358,117110270566547),(1373,222109872152620),(1376,240189082819664412155060797484),(1388,8389435437),(1391,835638),(1394,1499262),(1397,1032294),(1403,468400752277233669),(1419,855785096552431751),(1427,88520953921552),(1430,4612194982366663966756),(1434,12819292332),(1439,62126098341920),(1451,572019282331631663),(1462,508966138500735024),(1472,2039910),(1476,463918594066292761),(1490,391835709717291015),(1501,38085258954455229361668140),(1519,69822142816288),(1520,1736791),(1521,1153060607929000124),(1530,222105442828317),(1537,122406949154115208255578133),(1539,125351909728297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744923 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x46c0b981870a45 0x2b459380a3026e 0xadc17185250a7a 0x163c2d285bd068a) (w 0x10c43198a490b16 0xc6c2cf80170b0e 0x1408a80030222 0x233c219800e802f)) (q (w 0x5c388400f8636 0x32a00bc6f30d46 0x2bdc15c82130072 0x4cc1a282b703c6) (w 0x18cc524858b04de 0x664d4831b0862 0x4d41bc846500c5 0x1c3c03f81290286))) (q (q (w 0x2fc59381110d1a 0x1af420187150916 0x14007870c8073 0x3c01c8710801f) (w 0x1e4080802a801f 0x69c0a183790616 0x1a1435680b30916 0x1c5400786af00b2)) (q (w 0xfb420189a90032 0x1bcc00280170006 0x5e02586bc801f 0x159c0c98173026d) (w 0x149425380ad0146 0xd1427e82b705c6 0x162c2c785a5077a 0x16f404384311492)))) (q (q (q (w 0xc6c001859f0e2a 0x7f42d24019822a 0xcfc17982e708e2 0x66c29d807d09ba) (w 0x136400c801700be 0xc007831b0222 0x1a8c002800f0216 0x1bcc002800f0cd6)) (q (w 0x3e37980530e16 0x1405380150de5 0x1c4c001800f0e16 0x3e07886a28007) (w 0x32001c5810005 0x1c22006c0d9016e 0xe38485730006 0x7ac38a401590d6))) (q (q (w 0x1c040208034802f 0xf8400b86b10e46 0x6600a80030e2a 0x2aec2c886530289) (w 0xc5c29783fb07de 0x11bc26e85a70b46 0x169a015cadf00be 0x11bc0c182c10626)) (q (w 0x2ac0fd4035822a 0x31406a82dd0582 0x2ec08480350462 0x45407a804101d2) (w 0xd41f08722806b 0x6401587010d62 0x27fa00cc0150006 0x1d1a015c1190306))))) (q (q (q (q (w 0x1e02d80071436 0xd608c8189162d 0xd4006800704c5 0x7941b78a55094a) (w 0x1a426e81a1166a 0xff404487150832 0x1e002811908de 0x1c006c57f0439)) (q (w 0x12f2003c3fd006e 0x25d400183fd004a 0xff425e8119005e 0x1c3ad87010006) (w 0x1e0018019002a 0x129429e84270e8d 0x6841f789330fee 0x1c00c800308de))) (q (q (w 0x6607d8002800f 0x1cc38a4007800e 0xc5f080258006 0x142c1af8046806b) (w 0x1bca01cc46f07de 0xc43580390012 0x1a8a003c035000e 0xd638a8711009a)) (q (w 0x1c02003c019000d 0x65c3aa4019806e 0xff443b800c8073 0x5400c80250e46) (w 0xc23783fd07c2 0xb841c14019800e 0x11bc2738a6f1112 0x15fc3a1402589fe)))) (q (q (q (w 0x1423786fb10ee 0x21dc2bf874e8083 0x5402080250e02 0x64003800308de) (w 0x1aac09186fa802b 0x19a43874019800a 0xc00380150ae2 0xf9c3b840038e16)) (q (w 0x1e2e681c3127e 0x15200ac0770005 0x41c09d4025832a 0x103c08a81ad0083) (w 0x1435580f50006 0x2a744b9802a808f 0x1bec063802f018a 0x25c146402b800a))) (q (q (w 0xbe2db87090446 0xbc39780ef0d5d 0x12e26e8094805f 0x136363857d0d81) (w 0x1a8c08a80330e11 0x13e05280a08067 0x78c107804d0372 0x4cc19b82e305ee)) (q (w 0x2b644d480650926 0xbc38a803309d6 0xbe02f80030636 0x1c2407785810d41) (w 0x101c04d40338e2a 0x13637b80db0dee 0x3c4089808513f1 0xcc02685810d4e)))))) (q (q (q (q (q (w 0xbe00183ed005e 0x33409f888b040d 0x102c08a81ad0222 0x13635180338006) (w 0xc4d480770119 0x15622e81c080a3 0x6bc0a184591319 0x13402886a280b3)) (q (w 0x612026c7090e2a 0x1c2402686a3002a 0xcc38440158e2a 0x1363b481328067) (w 0x243400a831b1352 0x4ac02640518066 0x14401980150636 0x3840aa404d805e))) (q (q (w 0xcfc2fd827f0f26 0xc0d684950676 0x28941f1887c80b7 0x15fc160872d03c2) (w 0x43c470805b0626 0x9b400480f1041a 0x2b640288719009a 0x54017805f0066)) (q (w 0xfc00140158d46 0xce07089cc805f 0x1af200ac015005d 0xc012871500aa) (w 0x9fc3ed4025802a 0x120c02c404d833a 0x1c3c02687150d1a 0x5400180251352)))) (q (q (q (w 0x12544708500802b 0x16942d383ab0006 0x20a012c31b00be 0x1c1c18d84950542) (w 0x22b2026c003004a 0x36c02684930afa 0xc6c00180250e0e 0x5648680150b0e)) (q (w 0x16dc22e80c910d1 0x1c4400a8708804b 0x103c07a8040802b 0x9f41ec4041835a) (w 0x163c21e842d0afe 0xf840208706809b 0x5401886a30006 0xff44de80368063))) (q (q (w 0x1464de8014806f 0xc408c80558de6 0x4c40dc84ba80b3 0x2fd404580450c6e) (w 0x16e26e800905c6 0x187447c803d0509 0xc5c25c860f0c2e 0x17c00a833b0682)) (q (w 0xdbc11283e100b6 0x17c00a84dd0012 0x2cc3dc8024807b 0x1b40d487150b6e) (w 0xdc2bf821d007a 0x9600a800307fa 0x9e406883e70be5 0x541068ad90096))))) (q (q (q (q (w 0x242bf870f00be 0xc402c802500aa 0x29436540258e26 0xc617182f70122) (w 0xea01bc0170029 0x17c275879508ea 0x281c07a86f3002a 0x3e0128037001e)) (q (w 0x50409d80e70c49 0x1420780f5035a 0x3e001800f0d46 0x3cc0f180b50451) (w 0x11d417b82e903fa 0x8f44ce89a50266 0x12544d4831b0f2a 0x13ac56c800307c2))) (q (q (w 0xca01dc05f002a 0xc1f084950f22 0x11040264033802a 0x43c106803304c6) (w 0xec13680f10012 0xff400786a5035a 0xdc56c800307c2 0x5402f802509d6)) (q (w 0x3441f48006801f 0x185c00a805f09d6 0xbdc23c8152800f 0x1c42ca4033974a) (w 0x184c4f083e9101e 0xcc003803b974a 0x245d28bdf041a 0x17c2758ad907c2)))) (q (q (q (w 0x1443798051002a 0x1c4c0128037001e 0x1c0148002800f 0x3c2ba8054801f) (w 0x4540204007800e 0x560548be2801f 0x2a3c003c0070e21 0x1c240298006804b)) (q (w 0x2222014c0990de6 0xce0038025115a 0x1c7200bc0170051 0x1401483e1008e) (w 0x18f41c284b6806f 0x169c17482f50a5a 0x13fc273858d0b4a 0xc6c00b80070052))) (q (q (w 0xf637980050e1a 0xb42c7842d0521 0x83404782f710e2 0x1c7401b802b0d8a) (w 0x5c01483e1000e 0x1401e8009055e 0x400d80928057 0x156c1e483470886)) (q (w 0x19542f085a70662 0x16bc30b81ff0c72 0xf8424a8b2d124e 0x2d5c17a82e90006) (w 0x139c014801709fe 0x6e40224001800e 0x163453782e30002 0xac27f84e70b16))))))) (q (q (q (q (q (q (w 0x2400b80070232 0x13c34d4001807a 0x6e402280f10d4a 0x184c01d860903b6) (w 0xbdc1748bdf06fe 0xa04401834105c6 0xabc004800109da 0xa41f08007007a)) (q (w 0x40c3894001802e 0x12fc38940178002 0x5e0008003002e 0x1c4a00dc001005d) (w 0x1034037402b8002 0x22b44d7402d8006 0x9618d80250d8e 0xc8c47e83570edd))) (q (q (w 0xb401286fd10b2 0x1c5400d802b0ae2 0x17c0148007002e 0x26642da8014802f) (w 0x1f6a00ac003140e 0x12fc0758701004e 0xa040018001002a 0x6c0928007002e)) (q (w 0x1c540378032802b 0xe001840d0ae2 0x15c400183030df9 0x5438a805f09fe) (w 0xe00b80070502 0xc50380311111 0x6c09280150e2a 0x4003805f002e)))) (q (q (q (w 0x45f080288003 0x42ba802a8003 0x409386a68003 0x1e00083528007) (w 0x20e41bc848d01a5 0x10042d680c11372 0x5e1be851c802b 0x400f8089000d)) (q (w 0x16bc4a7401b8e26 0x7e213812d0be6 0x7c250897f1581 0x17541b789210f7e) (w 0x4da00fc1a309ba 0x1a3403583050efa 0x1c2c0d2811d003e 0x1a8c38b81150da2))) (q (q (w 0xf8408280a50036 0x96000800700be 0xb4c385800f0d45 0xf84082801b004a) (w 0x3e3798001000e 0x176c2ec812d0411 0x4bc008801f00ba 0x3f40d0892106de)) (q (w 0x72008c4dd03ea 0x1c44409897d0372 0x4438b870b00ea 0x12ca008c0050002) (w 0x26cc19e85d50972 0x137417b819510e2 0x3f40fa80110d7a 0xf84082800f0de6))))) (q (q (q (q (w 0x4003805f0036 0x4572400f8e26 0x438b400f801e 0x6e0008aea8023) (w 0x15bc008400f801e 0x54397400f801e 0x7400a8038803b 0xd400887150af2)) (q (w 0x2e005868c802b 0xaec0058273001d 0xb5c38886a30e0e 0x1c2c0088707002a) (w 0x2e008857b0de6 0x4400580b10e21 0x1ea005c7070d46 0x3c05380fd0342))) (q (q (w 0x2bdc0614015800a 0x3c0cf881504fe 0x128c60189b2803b 0x1405285c0803f) (w 0x9407b8624804b 0x2e9400e868d034e 0xb4c0048633014a 0x105c38a80150de6)) (q (w 0x15e402183530cd6 0x4400581250b06 0x3c002870b0e22 0x2e2437940158002) (w 0x2e04385800b014e 0x1400780150e26 0x5600a87130aea 0x1d435e8195003d)))) (q (q (q (w 0x3c379835301fa 0x44388800b0002 0x1c1c008857b002a 0x5600081048017) (w 0x2cfc1098421019d 0x176c33d85371476 0x2db41e185350c82 0x204c34b81c705c2)) (q (w 0xa042a580130e1a 0x1c2c00380230e2a 0x14000800f09da 0x440bc800b0de6) (w 0x14603800e800f 0x442bc80428027 0xb840108016803b 0x13fc1dd897d0d2e))) (q (q (w 0x3a435580030092 0x7438a834105c6 0x2400582810026 0x32001c00f000a) (w 0x9845dd400d8af2 0x13fc174855716da 0x64461835f067e 0x4c3858003001a)) (q (w 0x24157800b0502 0x3c00080070022 0xe383801102f2 0x22bc141834305f9) (w 0x10c38a88891026 0x2c2a5870d0d46 0x4002800311c6 0x54001803f0036)))))) (q (q (w 0x1c4c2bc849a8007 0x438b856f0e2a 0x243ba833e800f 0xd4c02b86f31006) (w 0x1c342b788130e26 0xa042a580070e2e 0x3c00080030016 0x61f68707000a)) (w 0x82b30021 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h41 h44 h58 h59 h64 h79 h100 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2744923 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z979,Z2188,Z3491⟩,⟨(R u79 Z331 79),(R u32 Z1200 32),Z2413,Z3866⟩,⟨Z532,Z1533,Z2765,Z4062⟩,⟨(R u79 Z753 79),(R u37 Z1908 37),(R u123 (R u121 Z3041 121) 123),(R u79 Z753 79)⟩⟩,⟨⟨(R u1 Z45 1),Z1040,(R (R Z2325 u105 105) u125 125),Z3598⟩,⟨Z406,Z1325,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3924⟩,⟨(R u79 Z557 79),Z1571,(R Z2803 u117 117),Z4120⟩,⟨(R u32 Z796 32),(R u37 Z1959 37),Z3231,(R u32 Z796 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1103 85),Z2352,Z3663⟩,⟨Z474,(R Z1388 u89 89),Z2583,Z3951⟩,⟨Z617,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2842,Z4140⟩,⟨Z898,Z2020,Z3317,Z898⟩⟩,⟨⟨Z173,(R u21 Z1144 21),Z2373,Z3746⟩,⟨Z497,(R (R Z1496 u89 89) u125 125),Z2652,Z4033⟩,⟨(R Z693 u142 142),Z1811,Z2900,(R Z693 u142 142)⟩,⟨Z936,(R u57 (R u41 Z2067 41) 57),Z3388,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z990,Z2253,Z3501⟩,⟨(R u79 Z344 79),Z1215,(R u79 Z2418 79),Z3900⟩,⟨Z541,Z1545,Z2770,(R (R Z4104 u36 36) u100 100)⟩,⟨(R u79 Z771 79),(R u37 Z1913 37),Z3178,(R u79 Z771 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1050 21),Z2333,Z3606⟩,⟨(R u65 Z434 65),(R (R Z1338 u89 89) u122 122),Z2482,Z3931⟩,⟨Z576,(R u79 Z1595 79),Z2812,Z4124⟩,⟨(R u79 Z807 79),(R u37 Z1970 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z807 79)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1109 85),Z2358,Z3670⟩,⟨Z479,Z1428,(R Z2593 u122 122),Z3957⟩,⟨(R u79 Z647 79),Z1755,(R Z2855 u117 117),Z4146⟩,⟨(R Z904 u17 17),(R Z2033 u36 36),Z3322,(R Z904 u17 17)⟩⟩,⟨⟨Z181,(R u85 Z1159 85),Z2383,Z3755⟩,⟨Z501,(R u32 Z1504 32),Z2660,Z4041⟩,⟨Z705,(R (R Z1815 u97 97) u100 100),Z2909,Z705⟩,⟨Z945,(R u57 (R u41 Z2080 41) 57),Z3418,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1013 u28 28) u148 148),Z2265,Z3519⟩,⟨Z372,Z1224,(R u79 Z2428 79),Z3908⟩,⟨(R u79 Z545 79),(R Z1550 u96 96),(R Z2777 u53 53),(R (R Z4110 u36 36) u100 100)⟩,⟨(R u79 Z775 79),(R u101 Z1934 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z775 79)⟩⟩,⟨⟨(R u65 Z70 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2341,Z3632⟩,⟨Z462,Z1358,Z2486,Z3937⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1608 32),Z2824,Z4130⟩,⟨Z814,(R u101 Z1985 101),Z3298,Z814⟩⟩,⟨⟨Z141,Z1129,Z2365,Z3692⟩,⟨Z484,Z1440,(R (R (R Z2615 u49 49) u59 59) u179 179),Z4017⟩,⟨Z671,(R (R Z1761 u97 97) u100 100),Z2869,Z4152⟩,⟨Z924,Z2046,Z3327,Z924⟩⟩,⟨⟨(R Z193 u100 100),Z1182,Z2390,Z3814⟩,⟨Z505,(R u32 Z1513 32),Z2677,Z4049⟩,⟨Z714,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u123 (R u121 Z3027 121) 123),Z714⟩,⟨(R Z957 u17 17),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3427,(R Z957 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1031,(R u37 Z2278 37),Z3525⟩,⟨Z401,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2439,Z3917⟩,⟨(R u79 Z550 79),(R u32 Z1558 32),Z2794,Z4114⟩,⟨(R u32 Z791 32),(R u101 Z1939 101),(R (R Z3207 u122 122) u125 125),(R u32 Z791 32)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1080 21),Z2345,Z3641⟩,⟨Z470,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3944⟩,⟨Z613,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2838,Z4134⟩,⟨Z883,(R u101 Z2000 101),Z3307,Z883⟩⟩,⟨⟨Z158,(R u21 Z1140 21),Z2369,Z3703⟩,⟨Z491,(R u21 Z1449 21),Z2647,Z4025⟩,⟨Z687,(R (R Z1787 u33 33) u36 36),(R (R Z2884 u64 64) u184 184),Z4164⟩,⟨Z929,Z2053,Z3353,Z929⟩⟩,⟨⟨Z288,(R u32 Z1193 32),(R Z2408 u15 15),Z3823⟩,⟨Z520,Z1518,Z2691,Z4056⟩,⟨Z721,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u123 (R u121 Z3037 121) 123),Z721⟩,⟨Z968,(R (R Z2168 u105 105) u122 122),Z3447,Z968⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z985 u81 81),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3495⟩,⟨(R u79 Z334 79),(R u32 Z1202 32),(R u79 Z2415 79),Z3868⟩,⟨(R Z534 u15 15),Z1536,Z2766,Z4063⟩,⟨(R u79 Z761 79),(R u37 Z1909 37),Z3052,(R u79 Z761 79)⟩⟩,⟨⟨(R u65 Z62 65),Z1041,Z2329,Z3602⟩,⟨(R u1 Z408 1),Z1326,(R (R Z2459 u64 64) u176 176),(R (R Z3928 u36 36) u100 100)⟩,⟨Z558,(R Z1579 u15 15),(R Z2804 u117 117),Z4121⟩,⟨(R u32 Z797 32),(R u37 Z1960 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u32 Z797 32)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1106 85),Z2354,Z3665⟩,⟨Z475,Z1422,(R (R Z2588 u113 113) u122 122),Z3952⟩,⟨Z625,Z1712,Z2850,Z4141⟩,⟨Z899,Z2025,Z3318,Z899⟩⟩,⟨⟨Z175,(R Z1154 u151 151),Z2374,Z3747⟩,⟨Z498,Z1500,Z2654,Z4034⟩,⟨Z702,(R (R Z1812 u97 97) u100 100),Z2901,Z702⟩,⟨Z941,(R u57 (R u41 Z2070 41) 57),Z3390,Z941⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z992,Z2256,Z3505⟩,⟨(R u79 Z346 79),Z1218,(R u79 Z2421 79),Z3902⟩,⟨Z542,Z1546,Z2771,(R (R Z4105 u36 36) u100 100)⟩,⟨(R u79 Z772 79),(R Z1931 u166 166),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u79 Z772 79)⟩⟩,⟨⟨(R u65 Z67 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2335,Z3608⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1339 u89 89) u122 122),Z2483,Z3932⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1596 79),Z2814,Z4125⟩,⟨(R u79 Z808 79),(R u37 Z1972 37),(R Z3261 u125 125),(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1110 85),Z2359,Z3689⟩,⟨Z480,Z1434,Z2594,Z3958⟩,⟨(R u79 Z648 79),Z1756,Z2859,Z4147⟩,⟨(R Z906 u17 17),(R Z2034 u36 36),Z3323,(R Z906 u17 17)⟩⟩,⟨⟨Z184,(R u85 Z1167 85),Z2385,Z3756⟩,⟨Z502,Z1507,Z2662,Z4042⟩,⟨Z706,(R u37 Z1873 37),Z2910,Z706⟩,⟨Z946,(R u41 (R Z2086 u33 33) 41),Z3420,Z946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1014 u28 28) u148 148),Z2268,Z3521⟩,⟨(R Z374 u136 136),Z1227,Z2429,Z3909⟩,⟨Z546,Z1553,(R Z2778 u53 53),(R (R Z4111 u36 36) u100 100)⟩,⟨Z777,(R u101 Z1936 101),Z3199,Z777⟩⟩,⟨⟨(R u65 Z71 65),Z1076,Z2342,Z3633⟩,⟨Z463,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2487,Z3938⟩,⟨Z600,(R u32 Z1609 32),(R Z2829 u53 53),Z4131⟩,⟨Z816,(R u101 Z1986 101),Z3301,Z816⟩⟩,⟨⟨Z149,(R u21 Z1130 21),Z2366,Z3694⟩,⟨Z486,(R Z1442 u96 96),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4018⟩,⟨Z681,(R (R Z1762 u97 97) u100 100),Z2875,Z4153⟩,⟨Z925,Z2047,Z3328,Z925⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1187 32),Z2394,Z3816⟩,⟨Z512,(R u32 Z1514 32),Z2680,(R (R Z4053 u36 36) u100 100)⟩,⟨Z718,(R u101 Z1889 101),(R u123 (R u121 Z3028 121) 123),Z718⟩,⟨(R Z959 u17 17),(R (R Z2164 u105 105) u122 122),Z3428,(R Z959 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1037,(R u41 (R u37 Z2287 37) 41),Z3545⟩,⟨Z403,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2444,Z3918⟩,⟨(R u79 Z551 79),(R u32 Z1560 32),Z2796,Z4115⟩,⟨(R u32 Z793 32),(R u101 Z1941 101),(R (R Z3209 u122 122) u125 125),(R u32 Z793 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1081 21),Z2346,Z3649⟩,⟨Z471,Z1373,(R (R (R Z2565 u49 49) u58 58) u178 178),Z3945⟩,⟨Z614,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2839,Z4137⟩,⟨Z894,Z2009,(R Z3312 u96 96),Z894⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1141 21),Z2370,Z3706⟩,⟨Z492,(R u85 Z1475 85),Z2648,Z4026⟩,⟨Z690,(R (R Z1788 u33 33) u36 36),(R (R Z2885 u64 64) u184 184),Z4165⟩,⟨(R Z930 u81 81),Z2057,Z3359,(R Z930 u81 81)⟩⟩,⟨⟨Z290,(R u32 Z1196 32),Z2409,Z3824⟩,⟨Z521,Z1519,(R Z2698 u100 100),Z4057⟩,⟨Z723,Z1905,(R u123 (R u121 Z3038 121) 123),Z723⟩,⟨Z969,(R Z2169 u122 122),Z3449,Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z988 u81 81),(R Z2218 u105 105),Z3496⟩,⟨(R u79 Z335 79),Z1205,Z2416,Z3895⟩,⟨(R Z538 u15 15),Z1543,Z2767,Z4064⟩,⟨(R u79 Z764 79),(R u37 Z1910 37),(R Z3104 u122 122),(R u79 Z764 79)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1044 21),Z2330,Z3603⟩,⟨(R u41 (R u1 Z415 1) 41),(R (R Z1336 u89 89) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3929⟩,⟨Z565,(R u79 Z1591 79),Z2806,Z4122⟩,⟨(R u79 Z804 79),(R u37 Z1961 37),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u79 Z804 79)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1107 85),Z2355,Z3666⟩,⟨Z476,Z1423,(R (R Z2589 u113 113) u122 122),Z3953⟩,⟨(R (R Z644 u5 5) u15 15),Z1729,Z2851,Z4144⟩,⟨Z901,Z2026,Z3319,Z901⟩⟩,⟨⟨Z178,(R u85 Z1156 85),Z2375,Z3750⟩,⟨Z499,(R u32 Z1501 32),Z2656,(R (R Z4038 u36 36) u100 100)⟩,⟨Z703,(R (R Z1813 u97 97) u100 100),Z2906,Z703⟩,⟨Z943,(R u57 (R u41 Z2074 41) 57),Z3412,Z943⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1001,Z2261,Z3506⟩,⟨(R Z349 u69 69),Z1220,(R u79 Z2424 79),(R (R Z3906 u36 36) u100 100)⟩,⟨(R u79 Z543 79),(R Z1547 u96 96),(R Z2775 u53 53),(R (R Z4106 u36 36) u100 100)⟩,⟨(R u79 Z773 79),(R u101 Z1932 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u79 Z773 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1060 85),Z2339,Z3612⟩,⟨Z459,(R Z1340 u122 122),Z2484,Z3933⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u79 Z1598 79),Z2815,Z4126⟩,⟨(R u79 Z810 79),(R u37 Z1974 37),Z3292,(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1111 85),Z2361,Z3690⟩,⟨Z481,Z1435,Z2601,Z3959⟩,⟨(R u79 Z660 79),Z1758,Z2862,Z4150⟩,⟨Z920,(R Z2036 u36 36),Z3325,Z920⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1169 85),Z2387,Z3810⟩,⟨Z503,(R u32 Z1511 32),Z2665,Z4043⟩,⟨Z707,(R u37 Z1875 37),Z2911,Z707⟩,⟨Z954,Z2117,Z3424,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1015 u28 28) u148 148),(R Z2273 u100 100),Z3522⟩,⟨(R Z375 u136 136),(R Z1230 u96 96),Z2435,Z3911⟩,⟨Z547,(R u32 Z1554 32),Z2790,(R (R Z4112 u36 36) u100 100)⟩,⟨(R u32 Z789 32),(R u101 Z1937 101),(R (R Z3205 u122 122) u125 125),(R u32 Z789 32)⟩⟩,⟨⟨Z87,(R u21 Z1077 21),Z2343,Z3635⟩,⟨Z465,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2541,Z3939⟩,⟨Z611,(R u32 Z1614 32),(R Z2830 u53 53),Z4132⟩,⟨Z818,(R u101 Z1987 101),Z3302,Z818⟩⟩,⟨⟨Z152,(R u21 Z1131 21),Z2367,Z3696⟩,⟨Z488,(R Z1443 u96 96),(R (R (R Z2618 u49 49) u59 59) u179 179),(R (R Z4022 u36 36) u100 100)⟩,⟨Z683,Z1782,(R (R Z2880 u64 64) u184 184),Z4162⟩,⟨Z926,Z2051,Z3351,Z926⟩⟩,⟨⟨Z284,(R u32 Z1190 32),Z2399,Z3817⟩,⟨Z515,(R u32 Z1515 32),Z2686,Z4054⟩,⟨Z719,(R u101 Z1891 101),(R u123 (R u121 Z3029 121) 123),Z719⟩,⟨(R Z962 u17 17),(R (R Z2166 u105 105) u122 122),Z3430,(R Z962 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1038,(R u37 Z2291 37),Z3546⟩,⟨Z404,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2450,Z3922⟩,⟨(R u79 Z555 79),(R u32 Z1562 32),Z2797,Z4116⟩,⟨(R u32 Z794 32),Z1957,(R Z3210 u122 122),(R u32 Z794 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1083 21),Z2349,Z3651⟩,⟨Z472,(R u123 Z1377 123),(R (R Z2567 u58 58) u178 178),(R (R Z3949 u36 36) u100 100)⟩,⟨Z615,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2840,Z4138⟩,⟨Z896,Z2011,(R Z3313 u96 96),Z896⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1142 21),Z2371,Z3742⟩,⟨Z495,(R u85 Z1481 85),Z2649,Z4027⟩,⟨Z691,Z1808,Z2888,Z4167⟩,⟨(R Z932 u81 81),(R Z2058 u100 100),Z3378,(R Z932 u81 81)⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1197 32),Z2411,Z3825⟩,⟨Z522,Z1525,Z2753,Z4058⟩,⟨(R u79 Z751 79),(R u37 Z1906 37),(R u123 (R u121 Z3039 121) 123),(R u79 Z751 79)⟩,⟨Z970,Z2170,Z3488,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z989,Z2250,Z3500⟩,⟨(R u79 Z343 79),Z1214,(R u79 Z2417 79),Z3896⟩,⟨(R u79 Z539 79),Z1544,Z2768,(R (R Z4103 u36 36) u100 100)⟩,⟨(R u79 Z765 79),(R u37 Z1911 37),Z3158,(R u79 Z765 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1046 21),Z2332,Z3604⟩,⟨(R u1 Z417 1),(R (R Z1337 u89 89) u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3930⟩,⟨Z566,Z1592,Z2811,Z4123⟩,⟨(R u79 Z805 79),(R u37 Z1969 37),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u79 Z805 79)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1108 85),Z2356,Z3668⟩,⟨Z478,Z1424,(R (R Z2591 u113 113) u122 122),Z3954⟩,⟨(R u79 Z645 79),(R (R Z1734 u33 33) u36 36),Z2852,Z4145⟩,⟨Z903,Z2031,Z3321,Z903⟩⟩,⟨⟨Z179,(R u85 Z1157 85),Z2382,Z3752⟩,⟨Z500,(R u32 Z1503 32),Z2658,Z4039⟩,⟨Z704,(R (R Z1814 u97 97) u100 100),Z2907,Z704⟩,⟨Z944,(R u57 (R u41 Z2076 41) 57),Z3417,Z944⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1011 u28 28) u148 148),Z2262,Z3517⟩,⟨Z371,Z1221,(R u79 Z2426 79),Z3907⟩,⟨(R u79 Z544 79),(R Z1548 u96 96),(R Z2776 u53 53),(R (R Z4107 u36 36) u100 100)⟩,⟨(R u79 Z774 79),(R u101 Z1933 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u79 Z774 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1066 85),Z2340,Z3613⟩,⟨Z460,Z1341,Z2485,Z3936⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2823,Z4129⟩,⟨(R u79 Z812 79),(R Z1983 u167 167),Z3293,(R u79 Z812 79)⟩⟩,⟨⟨Z139,(R u85 Z1112 85),Z2362,Z3691⟩,⟨Z483,Z1436,Z2613,Z3960⟩,⟨(R Z669 u69 69),(R (R Z1760 u97 97) u100 100),Z2863,Z4151⟩,⟨Z923,Z2045,Z3326,Z923⟩⟩,⟨⟨(R Z192 u100 100),Z1180,Z2388,Z3813⟩,⟨Z504,(R u32 Z1512 32),Z2674,Z4046⟩,⟨Z709,(R u37 Z1879 37),(R u123 (R u121 Z3026 121) 123),Z709⟩,⟨Z956,Z2135,Z3425,Z956⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1027,(R Z2274 u100 100),Z3524⟩,⟨Z400,Z1288,Z2437,Z3916⟩,⟨Z548,(R u32 Z1557 32),Z2793,(R (R Z4113 u36 36) u100 100)⟩,⟨Z790,(R u101 Z1938 101),(R (R Z3206 u122 122) u125 125),Z790⟩⟩,⟨⟨Z88,(R u21 Z1078 21),Z2344,Z3639⟩,⟨Z469,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3943⟩,⟨Z612,(R u32 Z1620 32),(R Z2832 u53 53),Z4133⟩,⟨Z821,(R u101 Z1997 101),Z3304,Z821⟩⟩,⟨⟨Z155,(R u21 Z1133 21),Z2368,Z3697⟩,⟨Z489,(R Z1445 u96 96),(R Z2643 u113 113),Z4024⟩,⟨Z684,Z1785,(R (R Z2881 u64 64) u184 184),Z4163⟩,⟨Z927,Z2052,Z3352,Z927⟩⟩,⟨⟨Z287,(R u32 Z1191 32),(R Z2404 u15 15),Z3820⟩,⟨Z516,(R u32 Z1516 32),Z2688,Z4055⟩,⟨Z720,(R u101 Z1895 101),(R u123 (R u121 Z3036 121) 123),Z720⟩,⟨Z967,(R (R Z2167 u105 105) u122 122),Z3446,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1039,(R u101 Z2317 101),Z3550⟩,⟨Z405,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3923⟩,⟨(R u79 Z556 79),Z1566,(R Z2802 u117 117),Z4117⟩,⟨Z795,Z1958,Z3211,Z795⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1085 21),Z2351,Z3661⟩,⟨Z473,(R u123 Z1385 123),Z2579,Z3950⟩,⟨Z616,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2841,Z4139⟩,⟨Z897,Z2019,(R Z3315 u96 96),Z897⟩⟩,⟨⟨Z172,(R u21 Z1143 21),Z2372,Z3745⟩,⟨Z496,(R u85 Z1487 85),Z2651,Z4030⟩,⟨(R Z692 u142 142),Z1809,Z2896,(R Z692 u142 142)⟩,⟨(R Z934 u81 81),(R Z2060 u100 100),Z3380,(R Z934 u81 81)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u32 Z1199 32),(R u79 Z2412 79),Z3854⟩,⟨Z528,Z1532,Z2764,Z4061⟩,⟨(R u79 Z752 79),(R u37 Z1907 37),(R u123 (R u121 Z3040 121) 123),(R u79 Z752 79)⟩,⟨Z972,(R u41 Z2181 41),Z3489,Z972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
