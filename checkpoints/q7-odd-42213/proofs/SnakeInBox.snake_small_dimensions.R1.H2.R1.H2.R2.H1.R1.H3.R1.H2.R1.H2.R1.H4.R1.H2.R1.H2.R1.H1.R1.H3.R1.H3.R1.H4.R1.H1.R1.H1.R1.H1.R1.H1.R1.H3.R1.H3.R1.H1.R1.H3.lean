import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 1859747) (lf 15772336214) (lf 1859747) (lf 1859747)) (lf 69823350956063) (lf 1144036915530088654)) (node (node (lf 110510650499207) (lf 3506557) (lf 110510650499207) (lf 110510650499207)) (lf 1433773) (lf 127008023060679) (lf 9298226494919463764140)) (node (node (lf 15944596496389) (lf 12214255646) (lf 15944596496389) (lf 15944596496389)) (lf 1466419) (lf 14027448463) (lf 68726792364093)) (node (node (lf 101715094446217) (lf 123157382692916) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280857) (lf 6376087579) (lf 3293455))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 139653278580836) (lf 125906229436549) (lf 125906229436549)) (lf 1144019871287689398) (lf 1876069)) (node (node (lf 1155085) (lf 125353990062096) (lf 1155085) (lf 1155085)) (lf 7315365933) (lf 114912455614601) (lf 1958097)) (node (node (lf 12147957909) (lf 12080021539) (lf 12147957909) (lf 12147957909)) (lf 1387141674136125460) (lf 14027448521) (lf 1720444884026638398)) (node (node (lf 102265051635858) (lf 12214689846) (lf 102265051635858) (lf 102265051635858)) (lf 16845873339) (lf 68725718605853) (lf 3293467))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 565315) (lf 131407143297191)) (node (node (lf 113809185431687) (lf 117657945423896) (lf 113809185431687) (lf 113809185431687)) (lf 7449468967) (lf 1695939) (lf 2056403)) (node (node (lf 47830836371475) (lf 15301640227) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 1794259) (lf 2072825)) (node (node (lf 8117288054694580748428) (lf 139650862661696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311917) (lf 16980353229) (lf 3244331))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (lf 101716168335525) (lf 15369609413) (lf 1958123)) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (lf 11215841098488869093392) (lf 15906513101) (lf 16712130745)) (node (node (lf 963853893275631750) (lf 109962437656616) (lf 963853893275631750) (lf 963853893275631750)) (lf 9076653868811560468630) (lf 1540278906820018198) (lf 3260675)) (node (node (lf 123705863938193) (lf 16913031292) (lf 123705863938193) (lf 123705863938193)) (lf 139100905971885) (lf 52232909938719) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 125359358771296) (lf 55528894308389) (lf 55528894308389)) (lf 34638307647519) (lf 193520556818524)) (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (lf 1433763) (lf 118211393151111) (lf 69826438094895)) (node (node (lf 10182728842672787832836) (lf 13422362654) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3959873587) (lf 16040845519) (lf 14020088513050138345532)) (node (node (lf 828746454143238280) (lf 15772057652) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614182553) (lf 14832853203) (lf 3178773))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 139653412798566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356260913) (lf 130307497435301)) (node (node (lf 95117487743109) (lf 139647641436176) (lf 95117487743109) (lf 95117487743109)) (lf 12684992677) (lf 936859236700815496) (lf 1712305)) (node (node (lf 6641530511650192507012) (lf 12885426211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916265447603) (lf 14027432137) (lf 17114816703)) (node (node (lf 33537051025429) (lf 139650191573046) (lf 33537051025429) (lf 33537051025429)) (lf 16845856923) (lf 68725718491165) (lf 3490077))) (node (node (node (lf 4764803079) (lf 3391845) (lf 4764803079) (lf 4764803079)) (lf 127005875298439) (lf 1614019) (lf 1108012517094375590)) (node (node (lf 44533509398537) (lf 10201423896) (lf 44533509398537) (lf 44533509398537)) (lf 11879702695) (lf 1925339) (lf 1728691)) (node (node (lf 47832447049751) (lf 1925283) (lf 47832447049751) (lf 47832447049751)) (lf 1396146124410372118) (lf 14698569875) (lf 2072769)) (node (node (lf 34636696870935) (lf 14362894422) (lf 34636696870935) (lf 34636696870935)) (lf 68723570810909) (lf 9298167940976811278492) (lf 3178801))) (node (node (node (lf 13745036271623) (lf 3359091) (lf 13745036271623) (lf 13745036271623)) (lf 97318121808009) (lf 1630279) (lf 68726792429645)) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 15906480269) (lf 8389615707)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 122609976533143) (lf 3416479)) (node (node (lf 864779649611399312) (lf 123158724870216) (lf 864779649611399312) (lf 864779649611399312)) (lf 9298023808194401697948) (lf 69825364353055) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 16644833376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96111964126363120197550110) (lf 15101321437)) (node (node (lf 110511187370117) (lf 83572547584016) (lf 110511187370117) (lf 110511187370117)) (lf 1925307) (lf 8486430125394151096454) (lf 16040911055)) (node (node (lf 10268876947) (lf 15435874334) (lf 10268876947) (lf 10268876947)) (lf 12550840499) (lf 1712209) (lf 16980484317)) (node (node (lf 32437673631771) (lf 105565330604086) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405299277976) (lf 16846151899) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3277149) (lf 11074084997) (lf 11074084997)) (node (lf 56628540153895) (lf 16913358972) (lf 56628540153895) (lf 56628540153895)) (lf 175926223028272) (lf 129757741613220)) (node (node (lf 95118293049477) (lf 10939990040) (lf 95118293049477) (lf 95118293049477)) (lf 15906218125) (lf 647245) (lf 811091)) (node (node (lf 47830433718291) (lf 1335363) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447589) (lf 15101206729) (lf 9408965512754617893054)) (node (node (lf 51131384569877) (lf 117660629778496) (lf 51131384569877) (lf 51131384569877)) (lf 35738222026781) (lf 123709890977949) (lf 3490079))) (node (node (node (lf 4765048839) (lf 3539301) (lf 4765048839) (lf 4765048839)) (lf 8486322024707295297670) (lf 1613893) (lf 6913040425)) (node (node (lf 97317584773261) (lf 139648178307096) (lf 97317584773261) (lf 97317584773261)) (lf 16040452263) (lf 6241787981) (lf 16712130775)) (node (node (lf 100615582834835) (lf 16912769148) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 14765670596) (lf 16711950529)) (node (node (lf 10551960965571011592206) (lf 15302418532) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 103916399665309) (lf 53332690034719) (lf 3375413))) (node (node (node (lf 22541666164741) (lf 3449251) (lf 22541666164741) (lf 22541666164741)) (lf 828759099802173604) (lf 56630687948871) (lf 16980484325)) (node (node (lf 10403111059) (lf 15771861020) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 7449747535) (lf 17114833147)) (node (node (lf 153933305790484) (lf 138549740404776) (lf 153933305790484) (lf 153933305790484)) (lf 101717107875993) (lf 1108007568553951382) (lf 3547567)) (node (node (lf 1335331) (lf 15772221512) (lf 1335331) (lf 1335331)) (lf 35738356244535) (lf 140202833862871) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 15301697636) (lf 99517145063557) (lf 99517145063557)) (lf 106115691372719) (lf 1013431976714698912)) (node (node (lf 110512261177481) (lf 100065222246416) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 5436416071) (lf 140203773452463)) (node (node (lf 99516339658901) (lf 16912449566) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 53331750395921) (lf 2089087)) (node (node (lf 10404369013426501148690) (lf 117659958689846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254873627) (lf 9224371956933029675162) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 17047683198) (lf 100617059377319) (lf 100617059377319)) (lf 106115557105825) (lf 61029808136231)) (node (node (lf 43432789811215) (lf 105563317338136) (lf 43432789811215) (lf 43432789811215)) (lf 4228259887) (lf 12175328519692063703106) (lf 2023651)) (node (node (lf 30238247673863) (lf 14362001443) (lf 30238247673863) (lf 30238247673863)) (lf 846777897163571348) (lf 6107619411) (lf 2089209)) (node (node (lf 121508719730843) (lf 12885778496) (lf 121508719730843) (lf 121508719730843)) (lf 35738221977645) (lf 15101305037) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 112713432342661) (lf 893035)) (node (node (lf 7674638256168252850316) (lf 92369446043676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622097) (lf 7315628109) (lf 17114783927)) (node (node (lf 118209782161559) (lf 100066832859176) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651925158) (lf 14765555860) (lf 3187075)) (node (node (lf 88521223381137) (lf 1925187) (lf 88521223381137) (lf 88521223381137)) (lf 106115557138589) (lf 69825498701903) (lf 3522869))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (lf 828759099802157192) (lf 98531217785703672605851654) (lf 16980484269)) (node (node (lf 1220629) (lf 286750) (lf 1220629) (lf 1220629)) (lf 12953460905) (lf 7449731087) (lf 17114816699)) (node (node (lf 101715094462613) (lf 12080144436) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703129) (lf 1794139) (lf 3244301)) (node (node (lf 811043) (lf 123159664394326) (lf 811043) (lf 811043)) (lf 35738356211743) (lf 1008928926708973774) (lf 3506497))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 16644751446) (lf 1351717) (lf 1351717)) (lf 34638576148511) (lf 1843297)) (node (node (lf 92919001325703) (lf 3539325) (lf 92919001325703) (lf 92919001325703)) (lf 1417379) (lf 118210990497927) (lf 1957999)) (node (node (lf 29139004497941) (lf 12885426206) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 14966972615) (lf 1711436586065690716)) (node (node (lf 6789122479188201341064) (lf 125356405981236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 8255135771) (lf 3326223))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 15772467302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019871287689390) (lf 13134568224772871192612)) (node (node (lf 9887797121270329483268) (lf 126453501706256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234829) (lf 114912455598217) (lf 1958065)) (node (node (lf 10537312389) (lf 12080930868) (lf 10537312389) (lf 10537312389)) (lf 1387137825643986964) (lf 15101206735) (lf 14093884496544365527102)) (node (node (lf 119859250954395) (lf 15772074038) (lf 119859250954395) (lf 119859250954395)) (lf 12819325107) (lf 68725987057741) (lf 3326235))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (lf 127004935774343) (lf 581699) (lf 1108016365720846534)) (node (node (lf 113811198713999) (lf 123155503644696) (lf 113811198713999) (lf 113811198713999)) (lf 4228243471) (lf 1794255) (lf 2056371)) (node (node (lf 47832446984211) (lf 15302156388) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579116744491030) (lf 1728659) (lf 16980582625)) (node (node (lf 8117414157133615939732) (lf 13422362691) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311901) (lf 14832738461) (lf 3260715))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 92919941079177) (lf 13758931077) (lf 1925347)) (node (node (lf 1812111379) (lf 13087506460) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 14832738501) (lf 16712122552)) (node (node (lf 963870386017198226) (lf 117659019165736) (lf 963870386017198226) (lf 963870386017198226)) (lf 106115288719541) (lf 1540282755446259734) (lf 3293443)) (node (node (lf 106113677861009) (lf 17046683715) (lf 106113677861009) (lf 106113677861009)) (lf 139100905971869) (lf 69825364451359) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 1585320401457348688)) (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (lf 1532079) (lf 127007486173319) (lf 13503516619794991923246)) (node (node (lf 10182836931262867980292) (lf 14362001438) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3691405331) (lf 14966972559) (lf 14020088513050138345532)) (node (node (lf 828750302635278472) (lf 16644472884) (lf 828750302635278472) (lf 828750302635278472)) (lf 7084382990303170461848) (lf 16846135515) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 2031723) (lf 1368103) (lf 1368103)) (lf 1441187619047702576) (lf 129757741859012)) (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 11611185293) (lf 110514207752328) (lf 130857723101360)) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (lf 101716973740197) (lf 114912724066449) (lf 17114783983)) (node (node (lf 51129237069845) (lf 12885450816) (lf 51129237069845) (lf 51129237069845)) (lf 9224227824150620029082) (lf 12839366271999406604316) (lf 3522845))) (node (node (node (lf 1543626759) (lf 3424613) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 1630403) (lf 1108016365720617126)) (node (node (lf 10035389073414974177288) (lf 15771828248) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12819243183) (lf 1053962173398220994) (lf 1126035161941164210)) (node (node (lf 47832446984199) (lf 2031651) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036613654) (lf 14832787653) (lf 16980385985)) (node (node (lf 34636696838159) (lf 15033172035) (lf 34636696838159) (lf 34636696838159)) (lf 68723570745373) (lf 1826911) (lf 3211569))) (node (node (node (lf 22541666164743) (lf 3391859) (lf 22541666164743) (lf 22541666164743)) (lf 101716168319113) (lf 47834058006599) (lf 68726792429613)) (node (node (lf 10403094675) (lf 125354795368476) (lf 10403094675) (lf 10403094675)) (lf 11879702673) (lf 1695823) (lf 8389615675)) (node (node (lf 13745439023113) (lf 11275165736) (lf 13745439023113) (lf 13745439023113)) (lf 106115288719529) (lf 135804653068439) (lf 3449251)) (node (node (lf 1008911880453062808) (lf 125357748158536) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 9298023808194401632412) (lf 105784551419033653416149022) (lf 3211583)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 138553498501216) (lf 99517413531813) (lf 99517413531813)) (lf 96114251527134608856825886) (lf 15101321377)) (node (node (lf 110512261111941) (lf 85771570872336) (lf 110512261111941) (lf 110512261111941)) (lf 1053944579064430754) (lf 8486466154191170060422) (lf 16040911023)) (node (node (lf 10537312403) (lf 876574) (lf 10537312403) (lf 10537312403)) (lf 12148170899) (lf 53331750412361) (lf 16980484285)) (node (node (lf 50029859676187) (lf 12214362166) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 14967070875) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3293533) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 17046683755) (lf 56628540203047) (lf 56628540203047)) (lf 175926223011888) (lf 1892455)) (node (node (lf 918820095555379332) (lf 92369177608216) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709976289488437388) (lf 745549) (lf 679987)) (node (node (lf 17044108140551) (lf 1597603) (lf 17044108140551) (lf 17044108140551)) (lf 101716973625493) (lf 14027399313) (lf 17114833145)) (node (node (lf 10478164998020038606868) (lf 123158187999296) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 68723839311931) (lf 16980353243) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3359079) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 11953832472922519257092) (lf 6912811049)) (node (node (lf 97317584773257) (lf 10469228572) (lf 97317584773257) (lf 97317584773257)) (lf 16040583343) (lf 7315529805) (lf 16712130743)) (node (node (lf 118207768879251) (lf 17046683683) (lf 118207768879251) (lf 118207768879251)) (lf 101717107859607) (lf 14765670548) (lf 1843393)) (node (node (lf 10551960982613777399830) (lf 15435874371) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 139100906021045) (lf 53332690001999) (lf 3391797))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (lf 792726454291169416) (lf 47834057990151) (lf 15906676941)) (node (node (lf 12013723795) (lf 16644276252) (lf 12013723795) (lf 12013723795)) (lf 12953460909) (lf 5436465167) (lf 16980599003)) (node (node (lf 1261021641035644936) (lf 139649252048936) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614297257) (lf 1108003719927611542) (lf 3383707)) (node (node (lf 303139) (lf 16644636744) (lf 303139) (lf 303139)) (lf 35738356244511) (lf 140202699612375) (lf 3408193)))) (node (node (node (node (lf 873787397950718084) (lf 3342673) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 15772450916) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117047) (lf 6913040483)) (node (node (lf 110512261243017) (lf 105562780467216) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 5436416009) (lf 9372022478413690945710)) (node (node (lf 10537345173) (lf 17046683678) (lf 10537345173) (lf 10537345173)) (lf 6863008549520194945170) (lf 53331750363153) (lf 1720444884832075870)) (node (node (lf 102814874558611) (lf 123157516910646) (lf 102814874558611) (lf 102814874558611)) (lf 94905178124558541550665754) (lf 1810525) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 139654889193596) (lf 96218610196615) (lf 96218610196615)) (lf 12953559217) (lf 13208364209366475784230)) (node (node (lf 43432789794823) (lf 10201096216) (lf 43432789794823) (lf 43432789794823)) (lf 3288719375) (lf 1695949) (lf 2023635)) (node (node (lf 47830433718279) (lf 14362632278) (lf 47830433718279) (lf 47830433718279)) (lf 828761849185206420) (lf 5839151123) (lf 17114800321)) (node (node (lf 121508719763613) (lf 15772155968) (lf 121508719763613) (lf 121508719763613)) (lf 35738221977629) (lf 16980386013) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (lf 26940786647049) (lf 15369576645) (lf 909419)) (node (node (lf 7674638256168252850312) (lf 98966515908636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605737) (lf 7315496973) (lf 16577781975)) (node (node (lf 118209782145171) (lf 105564391079976) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651925142) (lf 1761367) (lf 3195139)) (node (node (lf 106113677893785) (lf 2031683) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472885) (lf 53332689936415) (lf 3359031))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 385069) (lf 118211393167559) (lf 139104127590605)) (node (node (lf 15944596496403) (lf 1335326) (lf 15944596496403) (lf 15944596496403)) (lf 11879653521) (lf 14027448519) (lf 16846119099)) (node (node (lf 88520954929289) (lf 13087703092) (lf 88520954929289) (lf 88520954929289)) (lf 136902151184565) (lf 6376104027) (lf 3293453)) (node (node (lf 1351843) (lf 125358687682646) (lf 1351843) (lf 1351843)) (lf 69823350956087) (lf 1144037465621479638) (lf 3522881))))) (node (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 138552827412566) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 53332690051153)) (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (lf 1532077) (lf 127007083520135) (lf 69826438291535)) (node (node (lf 29138736029701) (lf 548894) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 16040714439) (lf 1711436586065690684)) (node (node (lf 720660063086346376) (lf 126455917625396) (lf 720660063086346376) (lf 720660063086346376)) (lf 136902151184553) (lf 104576584825608357357961242) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 16644882534) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019871287656622) (lf 130307497681093)) (node (node (lf 9887797121271134789636) (lf 16644177936) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686309) (lf 114362699792580) (lf 1941713)) (node (node (lf 12147990677) (lf 12214255651) (lf 12147990677) (lf 12147990677)) (lf 11363464594523139899412) (lf 14027448465) (lf 17114816751)) (node (node (lf 119859250946194) (lf 16644489270) (lf 119859250946194) (lf 119859250946194)) (lf 16845889723) (lf 53332555702301) (lf 3391773))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (lf 100617059360903) (lf 680003) (lf 1108016365720846502)) (node (node (lf 113261375774854) (lf 125354526933016) (lf 113261375774854) (lf 113261375774854)) (lf 7449600047) (lf 1925327) (lf 1859795)) (node (node (lf 30238650327047) (lf 15435874339) (lf 30238650327047) (lf 30238650327047)) (lf 1396149973036711974) (lf 14698602707) (lf 16980582593)) (node (node (lf 8117414155484147122316) (lf 13423370312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33538661785629) (lf 16980353181) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716705222823) (lf 15369543813) (lf 2056427)) (node (node (lf 5570207763) (lf 109961632350236) (lf 5570207763) (lf 5570207763)) (lf 11879702697) (lf 15906480325) (lf 2056315)) (node (node (lf 963870386017198214) (lf 123156577386536) (lf 963870386017198214) (lf 963870386017198214)) (lf 101717107974313) (lf 12617996332616565440534) (lf 3326211)) (node (node (lf 123705863905425) (lf 17047249022) (lf 123705863905425) (lf 123705863905425)) (lf 139100905906333) (lf 69825364418639) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 15033262176) (lf 55528894275589) (lf 55528894275589)) (lf 69823216672799) (lf 193520556818512)) (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (lf 1925295) (lf 127008023044231) (lf 13503584176538449985582)) (node (node (lf 86321931657363) (lf 15033171998) (lf 86321931657363) (lf 86321931657363)) (lf 92484965266054652776169490) (lf 16040714383) (lf 1711436585126035516)) (node (node (lf 828750302635262088) (lf 138550545711156) (lf 828750302635262088) (lf 828750302635262088)) (lf 9150449853405433594024) (lf 14832853147) (lf 3293461))) (node (node (node (lf 78582687194285503361908741) (lf 3391835) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 30239724216359) (lf 2031851) (lf 30239724216359) (lf 30239724216359)) (lf 175926223028284) (lf 129757741858980)) (node (node (lf 112710479126669) (lf 10200793112) (lf 112710479126669) (lf 112710479126669)) (lf 15906218149) (lf 114362699792520) (lf 1007699)) (node (node (lf 17044108140563) (lf 548899) (lf 17044108140563) (lf 17044108140563)) (lf 101716973740181) (lf 15101206733) (lf 17114718431)) (node (node (lf 51131384569883) (lf 13087801408) (lf 51131384569883) (lf 51131384569883)) (lf 1548349) (lf 12839492372788972978204) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3457381) (lf 2617368583) (lf 2617368583)) (lf 8486322024707362447522) (lf 1728707) (lf 9076870067985174806694)) (node (node (lf 10035389090457605750796) (lf 16644243480) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12819226791) (lf 1679437) (lf 17114800375)) (node (node (lf 84022336846697872777953286) (lf 2031779) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437260579116744491030) (lf 14161584277) (lf 2040033)) (node (node (lf 52231030431767) (lf 15033983072) (lf 52231030431767) (lf 52231030431767)) (lf 106115557187765) (lf 53332690034775) (lf 3326257))) (node (node (node (lf 40133852209159) (lf 3539315) (lf 40133852209159) (lf 40133852209159)) (lf 101716705222793) (lf 56630687899719) (lf 68726792233005)) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (lf 106114751766697) (lf 5436465223) (lf 8523833435)) (node (node (lf 1261021641035644936) (lf 15771959336) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288719513) (lf 1108007568553951430) (lf 3457285)) (node (node (lf 1008911880453062800) (lf 126457259802696) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 9298023808193998979228) (lf 123710025195735) (lf 3277119)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 139653010145376) (lf 95119098552453) (lf 95119098552453)) (lf 96114251522628260181950494) (lf 15101305041)) (node (node (lf 92919001391241) (lf 9663922192) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 8486466157489704943750) (lf 16040714415)) (node (node (lf 12147925139) (lf 1925150) (lf 12147925139) (lf 12147925139)) (lf 12550856883) (lf 53331750412305) (lf 16980353213)) (node (node (lf 10404224882845128286226) (lf 13087719478) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228341811) (lf 14698569883) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3342685) (lf 11074117765) (lf 11074117765)) (node (lf 56628540137479) (lf 17047576702) (lf 56628540137479) (lf 56628540137479)) (lf 12953575585) (lf 6912794663)) (node (node (lf 918828892453707908) (lf 98966247473176) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 647235) (lf 1666398938913718322)) (node (node (lf 30238650343447) (lf 13422362659) (lf 30238650343447) (lf 30238650343447)) (lf 103915996881045) (lf 15101206673) (lf 2089213)) (node (node (lf 10478164998020038606860) (lf 125357211287616) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 68723570860085) (lf 14832853149) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3424615) (lf 11208302727) (lf 11208302727)) (lf 26940786663461) (lf 13758963909) (lf 6778593321)) (node (node (lf 6493974569610265067656) (lf 10469269532) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 5436448781) (lf 17114783975)) (node (node (lf 100615582834823) (lf 17046986878) (lf 100615582834823) (lf 100615582834823)) (lf 105015642742935) (lf 14094467220) (lf 1144052860462039232)) (node (node (lf 10551960982613777399822) (lf 15436636262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 139100906021021) (lf 69825498701911) (lf 3424565))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (lf 828755251310133384) (lf 56630687883271) (lf 15906676909)) (node (node (lf 14161207443) (lf 138548935098396) (lf 14161207443) (lf 14161207443)) (lf 11879686289) (lf 7449731143) (lf 16980598971)) (node (node (lf 153933305790472) (lf 100067638165556) (lf 153933305790472) (lf 153933305790472)) (lf 136901614297241) (lf 1108007568553853078) (lf 3178761)) (node (node (lf 319523) (lf 138551887888456) (lf 319523) (lf 319523)) (lf 69823350956091) (lf 140202699579599) (lf 3440961)))) (node (node (node (node (lf 1089541) (lf 3277139) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 16644866148) (lf 125905424130181) (lf 125905424130181)) (lf 140200551866551) (lf 15504023779)) (node (node (lf 6198790635083801870468) (lf 117657408552976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3020201997) (lf 12101424440460528091144) (lf 1958125)) (node (node (lf 99516071190661) (lf 11274616867) (lf 99516071190661) (lf 99516071190661)) (lf 1482805) (lf 12396576851988690042896) (lf 1720444884832075838)) (node (node (lf 120407060603027) (lf 125356540198966) (lf 120407060603027) (lf 120407060603027)) (lf 12819341499) (lf 68725987057755) (lf 3244315))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 12953559201) (lf 131407143526599)) (node (node (lf 9961593105863934074886) (lf 13087473688) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449485359) (lf 1679555) (lf 2023603)) (node (node (lf 47832447000599) (lf 15033172003) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 12470404365078690807826) (lf 2089185)) (node (node (lf 121508719730829) (lf 16644571200) (lf 121508719730829) (lf 121508719730829)) (lf 68723839311925) (lf 15101304989) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (lf 3288670245) (lf 13490495621) (lf 1007723)) (node (node (lf 7674638256168252833928) (lf 100066027552796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 14027432133) (lf 16577781943)) (node (node (lf 118209782145159) (lf 11274838056) (lf 118209782145159) (lf 118209782145159)) (lf 9076626847213796245654) (lf 1540282755446358086) (lf 3227907)) (node (node (lf 123705863938201) (lf 2031811) (lf 123705863938201) (lf 123705863938201)) (lf 106115557073053) (lf 69825498701855) (lf 3408183))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 876591) (lf 127007486189767) (lf 139104127590573)) (node (node (lf 29138736029715) (lf 11274616862) (lf 29138736029715) (lf 29138736029715)) (lf 12953460881) (lf 14966989007) (lf 9372081034554964132026)) (node (node (lf 101715631349911) (lf 109963242962996) (lf 101715631349911) (lf 101715631349911)) (lf 101716973658265) (lf 6241869851) (lf 3326221)) (node (node (lf 1368227) (lf 126458199326806) (lf 1368227) (lf 1368227)) (lf 35738356146207) (lf 1144037465621479630) (lf 3547567))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424585) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902597) (lf 139652339056726) (lf 29139809902597) (lf 29139809902597)) (lf 69823216705567) (lf 1585320401457348688)) (node (node (lf 110512261111943) (lf 3383707) (lf 110512261111943) (lf 110512261111943)) (lf 1925293) (lf 127008023109831) (lf 69826438291503)) (node (node (lf 29139004465157) (lf 1597470) (lf 29139004465157) (lf 29139004465157)) (lf 3557187603) (lf 13893165199) (lf 1711436586065559612)) (node (node (lf 828750302635278484) (lf 12080472116) (lf 828750302635278484) (lf 828750302635278484)) (lf 136902151184537) (lf 14967087323) (lf 3522833))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 138553901154406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1581121) (lf 125909316706469)) (node (node (lf 86321394720901) (lf 138548129792016) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 936859236700815496) (lf 1941681)) (node (node (lf 12147925125) (lf 12215148598) (lf 12147925125) (lf 12147925125)) (lf 1387141674136010772) (lf 123709085556937) (lf 17114816735)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 12550824091) (lf 68725987057693) (lf 3440925))) (node (node (node (lf 2617319431) (lf 3375461) (lf 2617319431) (lf 2617319431)) (lf 127005875364007) (lf 811075) (lf 1071983720075411622)) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (lf 7449468943) (lf 1794243) (lf 1859763)) (node (node (lf 47830836371463) (lf 15436374118) (lf 47830836371463) (lf 47830836371463)) (lf 1396149973036711958) (lf 14430134419) (lf 2072801)) (node (node (lf 8117414157133615890572) (lf 14362001475) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570810925) (lf 139103053652125) (lf 3326251))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 101716168335497) (lf 8412634141899923931268) (lf 1941613)) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (lf 106114751783057) (lf 15906611405) (lf 8523849851)) (node (node (lf 963870385950048390) (lf 125355600674856) (lf 963870385950048390) (lf 963870385950048390)) (lf 101717107974297) (lf 135804653068487) (lf 3350935)) (node (node (lf 123708011454617) (lf 117661166649416) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697964) (lf 69825364418591) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 15772418144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216607263) (lf 193520556802128)) (node (node (lf 92919001325701) (lf 3539327) (lf 92919001325701) (lf 92919001325701)) (lf 1532067) (lf 7896134315035445444742) (lf 17114718439)) (node (node (lf 99516071190675) (lf 15301640222) (lf 99516071190675) (lf 99516071190675)) (lf 12282405043) (lf 8781650092566125265038) (lf 16980599005)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (lf 9150449853405433495704) (lf 14967070931) (lf 3211543))) (node (node (node (lf 10000343173) (lf 3178845) (lf 10000343173) (lf 10000343173)) (node (lf 30239321546759) (lf 16912449643) (lf 30239321546759) (lf 30239321546759)) (lf 1441187619047702576) (lf 125909249589412)) (node (node (lf 112711552868493) (lf 10200834072) (lf 112711552868493) (lf 112711552868493)) (lf 15906349229) (lf 114362699776136) (lf 1007667)) (node (node (lf 30238247673875) (lf 1597475) (lf 30238247673875) (lf 30238247673875)) (lf 103915996995749) (lf 14027432081) (lf 17114587327)) (node (node (lf 33537050976269) (lf 109964048269376) (lf 33537050976269) (lf 33537050976269)) (lf 35738222026805) (lf 15101305051) (lf 3408159))) (node (node (node (lf 2617434119) (lf 3506533) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 1859779) (lf 6913040457)) (node (node (lf 10035389090457605734408) (lf 138548666662936) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 11745419407) (lf 5436448837) (lf 16712130791)) (node (node (lf 84023517438318590189256710) (lf 16912449571) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107957927) (lf 14832672917) (lf 2040001)) (node (node (lf 10551816850382935736334) (lf 15301640259) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 106115557187741) (lf 69825498701915) (lf 3227955))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (lf 6789194545579406164104) (lf 47833655336967) (lf 13429720636300764741676)) (node (node (lf 14161191059) (lf 10469859356) (lf 14161191059) (lf 14161191059)) (lf 11879686313) (lf 6376005711) (lf 8523833403)) (node (node (lf 1261021641035644936) (lf 16644374568) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136902151184567) (lf 999917328870719638) (lf 3514795)) (node (node (lf 1008911880453030032) (lf 13422649416) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 1564735) (lf 123710025162959) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 126459138850916) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405495) (lf 15101304993)) (node (node (lf 110511187435657) (lf 98965710602256) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 1646665) (lf 140203773452495)) (node (node (lf 86321931657349) (lf 2031646) (lf 86321931657349) (lf 86321931657349)) (lf 12282388627) (lf 53331750395977) (lf 1139548160517701820)) (node (node (lf 10404369013426366930962) (lf 109963377180726) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341787) (lf 16846119067) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3211615) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 16913465468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12953559225) (lf 61029808365607)) (node (node (lf 25840603766799) (lf 100065759117336) (lf 25840603766799) (lf 25840603766799)) (lf 3288719399) (lf 745551) (lf 2056439)) (node (node (lf 47830836387863) (lf 13423108168) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163571364) (lf 1728595) (lf 17114833089)) (node (node (lf 10478164998020038557708) (lf 126456722931776) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 68723570860061) (lf 139103053766813) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3457383) (lf 13355786375) (lf 13355786375)) (lf 26940786663433) (lf 125907840344261) (lf 1925227)) (node (node (lf 7674638247921714299016) (lf 10940022812) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 5167947789) (lf 17114783959)) (node (node (lf 118207768879239) (lf 98967321215016) (lf 118207768879239) (lf 118207768879239)) (lf 7010591510958326464662) (lf 120960373522580) (lf 3162371)) (node (node (lf 10551960982613777367054) (lf 876611) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115557138605) (lf 53332690001951) (lf 3506485))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 40133852274697) (lf 40133852274697)) (lf 828759099802173576) (lf 98530627489893313900199942) (lf 16980484301)) (node (node (lf 7748434236364146507923) (lf 139648446742556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 7449862223) (lf 17114816731)) (node (node (lf 153933305774088) (lf 105565196386356) (lf 153933305774088) (lf 153933305774088)) (lf 106115288703145) (lf 9076798001593970114710) (lf 3178765)) (node (node (lf 417827) (lf 139651399532616) (lf 417827) (lf 417827)) (lf 35738356211759) (lf 9371954918371161194702) (lf 3473729)))) (node (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833775) (lf 8634112179769926238370)) (node (node (lf 7379454313395251101828) (lf 123154966773776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234853) (lf 110514274869385) (lf 16040960209)) (node (node (lf 10268876933) (lf 11275624488) (lf 10268876933) (lf 10268876933)) (lf 1387141674136125476) (lf 123709085573321) (lf 1720444884831944766)) (node (node (lf 120409073885339) (lf 126456051843126) (lf 120409073885339) (lf 120409073885339)) (lf 12685107355) (lf 53332555816989) (lf 3277083))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707719) (lf 7121298999747529801888) (lf 127008828350631)) (node (node (lf 9961593105864873598982) (lf 109961363914776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228243495) (lf 1794253) (lf 2056419)) (node (node (lf 30238650327059) (lf 15033720928) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163456660) (lf 1761491) (lf 2089153)) (node (node (lf 6936696433977169445004) (lf 138551351017536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221912093) (lf 123709890863261) (lf 3195179))) (node (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 125907571875973) (lf 1941739)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 14832771277) (lf 16577650871)) (node (node (lf 819738705199775878) (lf 13087604776) (lf 819738705199775878) (lf 819738705199775878)) (lf 9076653869361651826838) (lf 1540282755446358038) (lf 3252619)) (node (node (lf 106113677893777) (lf 16912449603) (lf 106113677893777) (lf 106113677893777)) (lf 103915996946589) (lf 69825364451415) (lf 3424567))) (node (node (node (lf 84122371432583) (lf 3473789) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380318609442) (lf 113812943986823) (lf 130307497500845)) (node (node (lf 29139004465171) (lf 12080021534) (lf 29139004465171) (lf 29139004465171)) (lf 7084346957107568115856) (lf 16040730831) (lf 2072701)) (node (node (lf 101715094462601) (lf 117659824472116) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280873) (lf 6376087635) (lf 3211535)) (node (node (lf 1466531) (lf 14362173526) (lf 1466531) (lf 1466531)) (lf 69823350956079) (lf 1144037465621446862) (lf 3227973))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157251ec3f90859 0x174c2ae4a3f88da 0x17144794a4188e2 0x290e1d683bb0e2e) (w 0xd5e1ab86bd06bd 0xd7e3cb8871107d 0xc3c1ad4a458c12 0x2926373871e948f)) (q (w 0x1ab438f4a4b881a 0x212643d8848949b 0x1e4c3b9881f0ac5 0x175c528c175149f) (w 0x29562eb856294a7 0x295e36b85f50ad9 0x1f6a52cc887103d 0x29763c98a5b910e))) (q (q (w 0x297e1818171068e 0x21e2530c5dd1495 0x299641e8a6390f6 0x29a63048a678e06) (w 0x1a535c6690b46 0xd12536c06b00e2 0x84413f840b045a 0x1d643af87b50f82)) (q (w 0x29be00387570eba 0x29c635e86c70c89 0x132c05a80c101ad 0x71c1cf81a4816b) (w 0x29643c940c18382 0x1abc1a341c18abe 0x222c3f18a738e3e 0x208c413876b0ede)))) (q (q (q (w 0x29de359855e94eb 0x154c01d81130035 0x1b042a94a798aa2 0x29f6181834694f7) (w 0x1b5c2b84a7f8292 0x15c436d84909503 0x221c4424a838ade 0x1c1c38f8877150b)) (q (w 0x15d2543c6e70bce 0x11ec2b7c56f0d76 0x11742aa45758bde 0xc82545c1271513) (w 0x1acc1dd8a8d8206 0x2a4609b8a54951f 0x2a4e4de838912b5 0x154a3d2c87b0f49))) (q (q (w 0x21ec3f94a958242 0x2a661c38a92952f 0x2a6e39d8733137d 0x2a6c51d87451381) (w 0x2a7643a880a9537 0x2a4c54c838312dd 0x2a66443883a9527 0x2a863068a9f910a)) (q (w 0x21a63b988690d69 0x2a8e1be838112dd 0x192552c8710fa9 0x1cdc4de4aa78906) (w 0x2a6e54d8a371472 0x18aa554ca5b0fa1 0x207a555c45b0ce2 0x2ab62ae8a999532))))) (q (q (q (q (w 0x1fe4557c8431081 0x10bc559c60d1563 0x2ade54b87d2956b 0xe662c183990331) (w 0x15ca2c1c83d0c15 0xe144664ab98902 0x2aee54988b31172 0x20f255ec6ad0e35)) (q (w 0x11542a84abf90f6 0x255c1c4898a9583 0xfec38f4aa39546 0x2b1644387f09587) (w 0x1fc20a6c78f0299 0x48446d478f94b6 0x2b2635e8338958f 0x1562565c2ed0525))) (q (q (w 0x1b445034acd88aa 0x4844ab4acf8d9a 0x2b4e36986e295a3 0x1ea256ac1211315) (w 0x4844c74ad78ede 0x1f1441c881095b3 0x6a56dc27f0972 0xc4c19c4add81da)) (q (w 0x45400d4adf822a 0x2b8e241801a95c3 0x1f1a572c3ef06b5 0x154a3e3c27f0ece) (w 0x1b641ad4ae78a7e 0x2bae526855c95d3 0x154a563c11b158d 0x170c2654aed8b8a)))) (q (q (q (w 0x13742564aef8b6a 0xa941494af18956 0x2bd643d87d295e7 0x27764a689dd0035) (w 0x156257bc8430fad 0x2be622a85c30226 0x221257dc41d0525 0x2bfe2188afd958a)) (q (w 0x2b8a580cab70865 0x7f413a4ae38896 0x221c4294b0383f6 0x2c16376871e90a7) (w 0x2c1e35d86c906b9 0x28423e2c7c504fd 0x1a6a584c9650712 0x138c2654b0b8a0a))) (q (q (w 0x6742cc4b0d8b0e 0x29342af4b0f8a92 0x55c0a9801a9623 0x23ec483801a9627) (w 0x242c0ab8153120f 0x2c5e2d381b6962b 0x9da58cc6df06b9 0x11f44f34b1b85f2)) (q (w 0xa2c18d4b1d890e 0x7f41c2837b0496 0x1f6c1fd834a963f 0x1f44398877313ee) (w 0xc6c08183210746 0x2c86180899712fa 0xd24591c78f0859 0xb3439889f707f6)))))) (q (q (q (q (q (w 0xf0c590837f0496 0xc040798b1f135e 0x162c47289f50d96 0x138c26585b50b66) (w 0x8ac0fe85530aaa 0xd4c4cb812b13e2 0x1dcc3ed83489643 0xeec19087d1164b)) (q (w 0x162c37e4b278606 0x2c7c12586cb0516 0x26bc1c2873b0e8a 0x23942a8897d164e) (w 0x6c091803b024e 0x265c59080f901d2 0x7f4541812b06a6 0x1b8c29f89f10456))) (q (q (w 0x2c9e552887c9643 0x169c1e487070642 0x2bbc53c4b298206 0x24241fc834495df) (w 0x1dcc39d87db135e 0xc8437387d113ee 0x2cae1e483031652 0xc9c596cb270e0d)) (q (w 0x1b2c10486e5165f 0x265c1b9834f12c2 0x2cae11583c91656 0x25f4570c12715c1) (w 0x15544f580f91656 0x139c27189f50c56 0x166c2c384cb0b82 0x14fc57788e50dc6)))) (q (q (q (w 0x2caa598c1fd13e2 0x1d044fa4b2b8b4e 0x11844f58b2b1667 0x25f436585910996) (w 0xec00d811501da 0x2cc42a9855101f2 0x1b8c5908aef11ca 0x112c4f8848f0a7e)) (q (w 0x190403181fd0d9e 0x1ce45034b218c7e 0x2cc621683fb1657 0xc843e987690fe6) (w 0xe144cc89b10606 0x169c3834b358482 0x281c50286e7166f 0x1dac43e87390e82))) (q (q (w 0x258c10483270faa 0x1d144d84b35966a 0x2ce61e483bb140a 0x15642a084e70995) (w 0xab411180390aaa 0x116c315862f04c2 0x40c59c8b3513f6 0x1b8c50081fd12fe)) (q (w 0xc419e4b358d9e 0x170426f83eb095e 0x132c00d84550ab2 0x2ce636485410a86) (w 0xc4c59dc58b0d95 0x117422a801b0996 0x2b8459c85550aa6 0x2cf609185589673))))) (q (q (q (q (w 0x132c00d85c308aa 0x2cfe57785410a86 0x132c566c5c31599 0x1a043554b418a82) (w 0x47c088801a9687 0x118c2c585c8968b 0x2d1e2aa855315de 0x2d26589831b0d96)) (q (w 0x2d225a5c53f0ae1 0x154a5a4c17902a6 0x2d14586c555161a 0x164439386fc968b) (w 0x1b2a393c28d0516 0xa343938b0d065a 0x28f43c78342969b 0x296c43b434387f2))) (q (q (w 0x4ac1a188ac969f 0x2d344558a830786 0xe2c467853f15de 0xd0e1468341084e) (w 0x2d3629f8b450ae1 0xfec3838b4f0689 0x2d1c5894b4f8dce 0x2342589c53f02f2)) (q (w 0xda445b4b478e72 0xe044ba4b51916a 0x2d225a8cb5106ea 0x268c1258b4d0516) (w 0x2d4e29f81fd06ea 0x82435586731189 0x182c19382d50a22 0x1fcc41e87d50866)))) (q (q (q (w 0x21e443e87690ed6 0x1b9438380f90996 0x169c2e58b0d0b22 0xd3c4558a830d96) (w 0x22dc57783bd06a6 0x14fc5a988cb119e 0xc7412981fd0c06 0x1c3c3654b5396a2)) (q (w 0x5e40a985530636 0xd120bcc53f169a 0x1fc4216470f87f6 0x2d5e5868a8296ab) (w 0xfec5accb230689 0xeec1818b4716b7 0xdfc45588b7116a 0x232c4598aef0482))) (q (q (w 0x2aec29f822b03fa 0x21e25aec6cf0dc6 0x2d7e2168a97952e 0x18ba5b0c1170319) (w 0x8244628b6388b6 0x139459e4b658406 0x150c38b84cb0036 0x1bd457785c50a82)) (q (w 0xef41dd88cf1156 0x1b2a59ec8cb075a 0x2cb44674b678df6 0x3e42cd85c1064e) (w 0x12ba5b4c5550aa2 0x2db622a8b6b8a52 0x2ce457781251681 0x2ce612582810516))))))) (q (q (q (q (q (q (w 0xf242d38b2d063d 0x1cec37388d0965b 0x94c5b2838b165a 0x2d0645a83030682) (w 0x2d04459826716d9 0x2dc61dd8b5a96df 0x1d1439988b911a2 0x8ac1818b6f119e)) (q (w 0x1b9c5a34b6f916a 0x233c5b28b2d16e7 0x1cc44684b758e82 0x172c5bcc5d516ef) (w 0x21dc3b9881f0aba 0x169c5ba86af0e0e 0x22cc1dd8741119e 0xdbc1b983511172))) (q (q (w 0x1b8c45a8b6f116e 0xdfc1b48b3896f7 0x2ce637181fd06f6 0x1acc5b486c116f5) (w 0xeec22a8b750d5e 0x22cc5b2836f1172 0x1b8c5b788b706e6 0xc825b2c469116a)) (q (w 0x207c3ea855d0d66 0x21dc43e87730ed6 0x169c07c85d50e0e 0x233c2a988d10792) (w 0x1b94379858b0dee 0xfbc5ac4b698a82 0x2aec5a788d10e62 0x16cc46783c91682)))) (q (q (q (w 0x232c58685530b36 0x1b2c18088b50dc6 0x2d6c5bb4b418a82 0xe8c59e85510b0e) (w 0x2c7c18d845d1172 0x22dc5a080ed0036 0x2da43658301069e 0x22d45b284cb0a82)) (q (w 0x1b8c59f88ab1672 0x112c240847d1182 0x8ac0fe86cf08d2 0x232c31f864100c6) (w 0x22e45ad88d08747 0x2b7259ec7450e66 0x17242a885530076 0xc041a788b7167a))) (q (q (w 0x8ac0fe86030d96 0xfbc5bc4add834e 0x1f6c40f83450aba 0x21dc5b987069683) (w 0x233c2d38b410ee6 0x1d044674b41967a 0x20ec30485a716cb 0x17542ae881f0ee6)) (q (w 0x2da61a8873111a2 0x2da445b83031681 0x11a42258add0a6e 0x2b7637180630456) (w 0xf2445c8745119d 0x175c4564b418776 0x1f5419086b30aba 0x21f43b9876b103e))))) (q (q (q (q (w 0x154c38380f910ee 0x1d0446785c90b4e 0x140c56e86c10dca 0x112c2ad848f0986) (w 0x69c031860308d2 0x3a400d4add9682 0x15442a985710076 0x2da629f858b0b22)) (q (w 0x2c7c07980ed16ad 0x1b2c58fc34f0716 0x2d74265825316d2 0x2b7446084870a7e) (w 0x190403181fd0896 0x1b8c1d188cb0c7e 0x2c7a56ec8b50d9e 0x2cf43934b1f8a7e))) (q (q (w 0x7f445b824b0606 0x2d4a393cb410456 0xd041b788b90e82 0x94c25d86e30e4e) (w 0x1cec14586fc8e4f 0x92c1818b3d16a7 0x15c41a988b70716 0x94c58f86cb0e4e)) (q (w 0x12fc2478b5d0a7e 0x112c5a08add0976 0x1904031822b03fa 0x1b8c1d188cb0c7e) (w 0x92a393c8b50d9e 0x2b760fe838b16a6 0x2aec1de8b4f168d 0x22dc1818add04a6)))) (q (q (q (w 0x22d446788cb0456 0x23442ea8608967b 0x21e43b4883d0e72 0xdbc45c83bd0e0e) (w 0x171446088cf167a 0x29e426184870b36 0x112c36086e515de 0x1b8c465806303fa)) (q (w 0x1c9c45588b50d9e 0x12e454e885c967b 0x2d4e1ff8b418d16 0x292438d85a30b3a) (w 0x1dac43b888b0e0e 0x157440f88230ee6 0x1cc446885d50dce 0x230424784eb0a06))) (q (q (w 0xd3c36585370a7e 0x109c1de838b06a2 0x232403184690896 0x2d5e45a88cf1176) (w 0x112c247853f15dd 0xe2a5aec06303fa 0x1b3c3718b6f8e9e 0x1d045ab4b7384a6)) (q (w 0x94c5b9836f1172 0x1b8c31f86410c66 0x2cf61d18b3d0d9e 0x1dbc445882715d5) (w 0xd143ef87e30ed6 0x2d1c3b7c3fb0baa 0x22cc12088b70606 0x121c4608b3d1576)))))) (q (q (q (q (q (w 0x22d439388ab16ba 0xe8c465822b08d2 0x208a393c6cf0dc6 0x2bae445882390e2) (w 0x1abc3598ac30aba 0x1bf23b7c5d50ede 0xd0c18086cb16d2 0x2304243853f0e82)) (q (w 0xa2c39c88d10ede 0xda45a888b90496 0x1c9c18e837b06fe 0x1b3c234844b0dc6) (w 0x18fc031822b03fa 0x10c21a1c3a31196 0x21c440343a38802 0x201e43887de8e4f))) (q (q (w 0x1c7c1a28b3d9116 0x2d5e437875c968f 0xa4a5b9c0070f82 0x20325bac3d307c2) (w 0xffc3454b5796ae 0x2dde3738a490e36 0x1c1a533ca670c0d 0x1c1a5bcc76910f2)) (q (w 0x2df63078b7b94ca 0x12e25bfc303063d 0xc3c19d4b5796ae 0x2e0e2ea855c9703) (w 0x10c233dc67b0c55 0xc0c1a24b8587f6 0xf541f28292970f 0xf9654f871e87ab)))) (q (q (q (w 0x2e2620085dd0c1a 0x3da3b2c7670ec9 0x1a9c13c47678626 0x2e2e1bf821b0c5a) (w 0x18225c6caaf0c0d 0x210c4134b8f907a 0xa4a5c8c7e3104f 0xfec5c34b93862a)) (q (w 0x2e5e1fd8b46972b 0x2d1a5ccc6e70e0d 0x2e6e37385dd081a 0xc8a55fcabf0fa5) (w 0x29943074b9d8406 0x2e8643b8706973f 0x2e8e3048ab10859 0x1c1a556caad0c11))) (q (q (w 0x2adc2164ba596be 0x18225d4c321174f 0x2a643044bab96f6 0x2ebe5c88562975b) (w 0x99616482650495 0x1c125d8c6f90525 0xef42198bb3952e 0xc0c1de8b5a976b)) (q (w 0x2ee65c88348976f 0x2eee09e83030ac6 0x4dc5294bbd8baa 0x23fc5dfc07b14a7) (w 0x1dc43cd4bc192ae 0x1a5e1c1770f37 0x1d7e3af875d8eba 0x5da5e2c79502ed))))) (q (q (q (q (w 0x1d40ba4a45948a 0x2d9e2a28b66978f 0x1aaa5e4c7c710c9 0x2f362888bcb8cce) (w 0x23925e7c5110d55 0xd6a5e8c8d900f6 0x2e4e0fe82471726 0x1b2a5e9c30f066d)) (q (w 0xa4c5c98315074a 0x1f925eac24703fa 0x8f414947e58ee2 0x1dc63b887d897af) (w 0x2e025b9cb7304fd 0x1f0413f4bd986d2 0x2f6e40684b88f83 0xa4a5eec3cd0525))) (q (q (w 0x1c321efc3df07a2 0x1ce451a4bdf952e 0x1ce43a08a3a97c3 0x2f96033817697c7) (w 0x2f9e3e9887b0f29 0x2b0a5f4c2a90671 0x29c0e34beb8d5e 0x2fbe1b48bd297db)) (q (w 0x183a5f8c7f50861 0xda45234bf386be 0x2fde09a834a97eb 0x5d25fcc6af0e3d) (w 0x1d5c0034bfb94ba 0x10345fb47578eb2 0x8243178a1e8eb3 0x2ee42b04bfd8406)))) (q (q (q (w 0x2ffe09e83031773 0x2ec2600c12b0ac5 0x172c5c74bb18cca 0x4e40ba4b8f8ed2) (w 0x301643887969807 0x30260b88c078fea 0xd2a605c3150755 0x2eb45c14c0d87f2)) (q (w 0x7f41324c0f8baa 0x281c548891a84cb 0x26c41b789989823 0x305609b89009827) (w 0xb1434583f51791 0xc8a5e4c71b0e3e 0x5da60bc17717ce 0x2b1440f4c1980e6))) (q (q (w 0x306e0338174958b 0x3e460ec59b0aa5 0x2f5614a8bd4983f 0x26444bb8bbd1361) (w 0x112c23e8b389843 0x2ce631f80630d9e 0x92c611c3690dc5 0x1b3c1bf86e2984b)) (q (w 0x30a641d8608984f 0xd22615c6cf0dc5 0x1bf2616c5610d66 0x130c3a08c2f8e72) (w 0x30c6031844b091e 0x2d0c619c4650c5d 0x1b2c2a18c358036 0x1b3c19483311862)))))))) (q (q (q (q (q (q (q (w 0x1d040fe863f0c82 0x12ec164828b0502 0x2ce4225848f09f6 0x30d2194c063051a) (w 0x2b8419d8c318626 0x112c24784fb0976 0x2d0e1108b42986b 0x1b2c2a18c378036)) (q (w 0x112c24784fb0976 0x2ce41948c35065e 0x1d04140828d0592 0x7f403186410c7e) (w 0x1acc2b043298d9e 0x1f6c40f8c2c986b 0x1d046178328985b 0x112c24784c30516))) (q (q (w 0xca6031828d1672 0x2bbc371837b07d5 0x112c19484870a7e 0x1d0403181fd0d9e) (w 0xca6146828b0502 0x162c365831302bd 0x15542b884e30996 0x121c29f8b0d0aa6)) (q (w 0x18c570863f0d9e 0xa34123844b03fa 0xcfc1898c36985f 0xcac6184c378672) (w 0x18a631486aa9863 0x6c11285430aaa 0x30dc618833d1686 0x7f4570863f0c82)))) (q (q (q (w 0xb241408741184e 0x123c27d84bb0652 0xa3459c844b185e 0x301c0ba432980c6) (w 0x2d0e03d8b398866 0x3092617c07b02e9 0x7f43678c270652 0xfec5d2432980c6)) (q (w 0x4140bb4c258dce 0x1c1416a8bcc9863 0x20ec43b84330c1a 0x2c8c5c34bcd8fe2) (w 0x26ec57788de986f 0x7f4225874f1873 0x1d3c4df4c3b80c6 0x30ee1818c3b1652))) (q (q (w 0x2c7c3658b6915b9 0x268c4c88add870a 0x18c0fe844b1876 0x172c2b84c3b8a7e) (w 0x5c461ec6090256 0x21e43b48795107a 0x237408185a70e0e 0x269c4d183bd15de)) (q (w 0x2bbc47a4c3f8a7e 0x2edc5ad8a310776 0x112c61d8c3f0606 0x14fc031822b03fa) (w 0x23d45b889be9877 0x269c58f8aef070a 0x1b9437386cb1462 0x14fc3718c3b0d5e))))) (q (q (q (q (w 0x1b3c2258481090e 0x18fc031822b03fa 0x2bbe19487410686 0x2c7e5028bbd134d) (w 0x7f42258b3f091d 0x1d3c4d84b3f80c6 0x2c7c5de8bb716e3 0x8ac1a1874115de)) (q (w 0x2a444804bbd88d2 0xef45e68773103e 0x26642ea874f1842 0x2bbc58f86e7177a) (w 0xd0c320822b08d2 0x1c1a577c3290e82 0x2ef61908b1f8d5e 0x30863b487d310f2))) (q (q (w 0xfbc5d44c3b907a 0x1bdc36587310602 0x1fcc2164c3f8a82 0x1f4c398876907de) (w 0xef459483210dca 0x2e3c3e94c418206 0x40c1de83211882 0x12045ae4b8f8b4e)) (q (w 0x1ce44d44b5d967e 0x2d72621caef1883 0xef461b4c4597c2 0x311e16a8bca986f) (w 0x1fc443b84330e0a 0x4f43568c2d0ee6 0x121c39c8a0717fe 0x8ac2348c4509f6)))) (q (q (q (w 0xd0c6218aef0c82 0x1ce447b4c45877a 0x31166228aef1893 0x20f429f8c3d0691) (w 0x1dcc3b48a070fb6 0x1ab43e887d317fe 0x169c5c78b290642 0x11a41de8c450206)) (q (w 0x2bbc320822b0d9e 0x2e3e1a18c430606 0x2bde3cc8af70641 0x2e3e5778b8f17c5) (w 0x2e3c5ffc7391381 0x1832577c74f15de 0x303a5c7c5631532 0x1b9c2d38b290d66))) (q (q (w 0x310e1b786e2987b 0x312e5778c458d9e 0x26bc03d8a531205 0x30f446f8b5d08fa) (w 0x256c4dd834308d2 0x26c44e08aef0482 0x2de2626c7391896 0x5dc36587950dca)) (q (w 0xd3c08185a70792 0x26bc3718c3900f6 0x313424084870a7e 0x1b3c2258c4b12b6) (w 0xd0c31f806303fa 0x26fa61ccaef0482 0x1d043678c391886 0x11942ac4c3995de)))))) (q (q (q (q (q (w 0x312e52989189887 0x11a423e89f500f6 0x2bbc12089710686 0x2e0a626c741140a) (w 0x1da440f87d3151e 0x313e3c987950ee6 0x1fcc628c25f0865 0x82419387d30ed2)) (q (w 0x14cc257845b143e 0x5dc0338075114e 0x40c1dd8be3189e 0x31345ae848f11ea) (w 0x18c234844b140a 0x25c451883431872 0x31363a08aef0482 0x19545fe8461143d))) (q (q (w 0x132c3b487d3064e 0x1b2c0bb8b690f2a 0x23d41a783bb0206 0x27d45ae86e300f6) (w 0x313424084870a7e 0x1b3c2258a3112e2 0x1d0431f806303fa 0xd0c61c8aef0482)) (q (w 0x118432a88ea97fb 0x166c2d3855111b2 0x2da45ae84cb1756 0x1b2c2e586650dca) (w 0x1b8c1a9834f0ae2 0x1204243853f1642 0x18c0fe86cf0896 0xd0c57782410c7e)))) (q (q (q (w 0x313661c8bfd077a 0x21e403387691789 0x137c07c8707095e 0x11542a885550b36) (w 0x18325e2c6e50d82 0x1f4c2788769107a 0x22141938bc90e36 0x2f3447587730412)) (q (w 0x175414a80f908b6 0x23dc14985530aa2 0x132c37b86fb0b16 0x235447788d9178a) (w 0x112c59f848f11ce 0x19941de806303fa 0x234a475c6e50d82 0x239446c807b14a6))) (q (q (w 0x11a42258a7911ce 0x23f2477c06303fa 0x10cc19381cd04b6 0x1f540b88177085a) (w 0x1da43b587950fe6 0x1c1c5d5887910fa 0x1b0447783bd0b36 0x3134475847d0dca)) (q (w 0x9041238c3917fa 0x18cc320834315de 0x10cc16a86aa84b7 0x1dae3cb876b0fea) (w 0x2f440e280d10385 0xa141d483a105fe 0x5d439c86ab0dfa 0x1c142cd86670ed6))))) (q (q (q (q (w 0x1b9433284270e0e 0x1ec47e40d18256 0x1ce4608476b9212 0x1a023cbc76b0802) (w 0x1ce435586fd050a 0x1e5c21647d58cca 0x207c3ca87f302ea 0x21dc43c87730ed2)) (q (w 0xef4234812b01a2 0xea407b801a81a3 0x1ce43ea86fd08ca 0x1e5e36186c10cca) (w 0x1da43f9843305aa 0x15542cd870710f2 0x96c07c80d10aa6 0x12ec26184fb08fa))) (q (q (w 0x112c36086e511d6 0x190403181fd0c66 0x2bbc12382410e82 0x30e45fe83bd0686) (w 0x177452440d1989a 0x2f5212dc90b0802 0x4ac3658bc9069e 0x158c29b891311f2)) (q (w 0x96c2ea8b831522 0x207c4428c110dce 0x131431f863308d2 0x2efc4fb425b89d6) (w 0x1b9c48d8973140e 0xb5435586670e0a 0x1dcc3f888770866 0x904320846904b6)))) (q (q (q (w 0x96e23e84fb077a 0x80c104862f1441 0x1abc373831f12e6 0xb5435586670e0a) (w 0x1f443f888770866 0x207c60844c5877a 0x279a3b4c4c5110e 0x40c61e817700f6)) (q (w 0xc8407c85568ee7 0x1acc29b859b0fab 0x20f42ea8b830c12 0x1ff43ec887910f6) (w 0x34412d48eb9106 0x121c23486cf0ee6 0x1e54577834308fa 0x199c382887910f6))) (q (q (w 0x190427d82d50d56 0x258c5fe86e7077a 0x1aac333870511d6 0x207c1de843305aa) (w 0x1da437384c5110e 0x19041a184fb090e 0x96e5fe84690c7e 0x259c2ea866b1791)) (q (w 0x1964373891d12c6 0x1acc29b87d48ee7 0x23ae32a89fa8fab 0x1dcc3ea8b8313ce) (w 0x1c1c333859b0c56 0x21ec3e988790e0a 0x1da4373825b0fe6 0x1314443881f110a))))))) (q (q (q (q (q (q (w 0x190431f84690c66 0x11f424384fb09d6 0x1ce45fe83bd0686 0x258c2ea897284b7) (w 0x2c742ea89f6898b 0x35c450476988fa 0x6c2328033006e 0xc7c18086cb0a86)) (q (w 0x4ac07c825d0f2e 0x1ec32a817502ee 0x1f6426282df0ed2 0x199c38688830ffa) (w 0x182416a87390d56 0x1fcc3ca883d0866 0x18c22586cf03fa 0x12ec3a086410c7e))) (q (q (w 0x121c28384fb0986 0x96c5fe83bd0686 0x1dce32a8a208a0f 0x1f564b9879793ee) (w 0xc7c10187390c5a 0x1c3435786e70cce 0x21ec3e988790e0e 0xef423e863f0a0e)) (q (w 0xc5c365450797fa 0x4ec3ae47d38a86 0x2034528886f0262 0x28644fd84b90baa) (w 0x19545108941139e 0x22145bb475d80f6 0x2f3443a888710ba 0x1f6625c86e71016)))) (q (q (q (w 0x270c4f789f70ed2 0x1da623e84eb0c66 0x25ac4b984c50fb1 0x743b4875d12ba) (w 0x1ce43e9801b08ca 0x169c2d1859d01a2 0x2ff41de825b0a0e 0x1b3c31981fd15de)) (q (w 0x18fc031844b08d2 0xd0c24384eb0c82 0x25fc5e0897c84b7 0xca41a1846904b6) (w 0x25da12dc47d090e 0xca412d8c390e9e 0x141e39c898e84b7 0x1d3c3aec9770ede))) (q (q (w 0x904577897f12ea 0xca4234822b04b6 0x2f0c422425b890e 0x2c343b4c60901f2) (w 0x255c541807b0b96 0x123c29f837306a6 0x1f664c480630896 0x169c1e18c250a0d)) (q (w 0x25da40fc98d101b 0x1f644ba881f15ba 0x26245ae88db0b4e 0x1b8c5908c4d131a) (w 0x112c0fe848f0a7e 0xca43a083430c7e 0x1f66367806304b6 0x182440fc5d50a0d))))) (q (q (q (q (w 0x236c44385a71076 0x262409e8b5d185a 0x2bbc4ba897f131a 0x1d041a184690456) (w 0x1f64240825b0652 0x199c373870890f3 0x14cc39c86ab131e 0x10cc16a82df112e)) (q (w 0x210442187f91102 0x169c1e1881f0c12 0x255c4bb8b5d11b6 0xca4320897f1312) (w 0xdbc1b9848104b6 0x1b3c3ec86e310f2 0x22043eb8bbc8e13 0x278c5ab8a6c903f))) (q (q (w 0x30fc2628a3312a6 0x174c25784550996 0x160426a85110b96 0x183c30480670262) (w 0x5dc0b881b3036e 0x210c3cc87a91082 0x169c59a8c3d103e 0x18fc22584690206)) (q (w 0xdcc24083290c82 0x30e41de834310f2 0x1b3c3ec86e304b6 0x303c62443438e12) (w 0x15640178b6a898b 0x117426584c50b36 0x1b2c00d85370a82 0xd0c06888e70fa6)))) (q (q (q (w 0x112c23481fd16ba 0x21e41a784810c7e 0x1f64371806304b6 0x2f82068c7090d9e) (w 0x48c478425b981e 0x96c2cd85a70ab2 0x1b2c00d853708ba 0x3443328a010fa6)) (q (w 0x18fc225846903fa 0x21e41a7848100c6 0x34636787d90dc6 0xca40688bfd1319) (w 0x121c0bc40d18e82 0xa2c4c7876f12fe 0x262412589770e66 0xe041c48387131a))) (q (q (w 0x8ac371837516a2 0x112c23486cf03fa 0x3440b4863f00c6 0x96e1ba86e282f3) (w 0xd0e06883298d9e 0x1b8a262c303172d 0x1c2636785818712 0x1a2a3d4c3870dc5)) (q (w 0x1774390860d09e2 0x1efc43a885d1232 0x2d6c16d83af04fe 0xc0c517894f0862) (w 0x221c41d87f107f6 0x1f7c438888b0fb6 0x25c415a822b172a 0x26fc37183890496)))))) (q (q (q (q (q (w 0x269c03181fd0f52 0x344367863317c6 0x5e61a1874102f2 0x2eaa3eccba7063d) (w 0x131448147db8792 0x1b8c1c384c59202 0x34436783430456 0x28021a1c1790dce)) (q (w 0x121c5a647df9696 0x7f448588418896 0x1f7c06880630d9e 0x1b3c1a185cb0baa) (w 0x8ac2ea84c48687 0x2edc4d844c58dce 0x131611584c51332 0x1314243853f1691))) (q (q (w 0xe241c3824b0516 0x1b3c0fe86e306ea 0x180c31f80630896 0xc740bc86ff01a2) (w 0xe9c36543438686 0x24541a143a78752 0xea61818b9a8687 0x100438f8a851799)) (q (w 0xe1c1d48991077a 0x8ac37185dd0dce 0x5e406886410d9e 0x145c30343438686) (w 0x1b3c12d8342898b 0xfe45ac434381a2 0x21e61de87df8606 0xe1c4d489c11236)))) (q (q (q (w 0x5e4068822b06ea 0xd0e36786e30686 0x20de25c8a9d106d 0x10ca442c09b0319) (w 0x2e442b048ef85be 0x1ce41a14941869a 0x2d1458987308687 0x92c14682cd1082)) (q (w 0x1b8c29f83750712 0x18c22586cf03fa 0x5e437f86030c82 0x1b8a536c48701a2) (w 0xc045cd4a798702 0x263c58988ff0d96 0x14fc536884116a2 0x121c53c89890dc6))) (q (q (w 0x112c36781fd0456 0x5a4301863f00c6 0xd0c0bc86ff01a2 0xe1c3ae897e82f3) (w 0x11a41158b510702 0x5e41a180d102d2 0x5e61eb8bdc81a3 0x1b8a1a1c2a907d5)) (q (w 0xfb2068c6cf01a2 0xc821f4c3e9050a 0x1e3c1a543ed9552 0x1d3450a463f8862) (w 0x10ca420c0d10ebb 0x14fc2aa4a6d9812 0x210639c88409507 0x1c7a54ec3c30865))))) (q (q (q (q (w 0x2fda56ec5e70802 0x312577c13517f6 0x179c2b14b0d859e 0x64c56d4b1388da) (w 0xa1421141918322 0x187432441938502 0x240b04b1d8d9e 0x17bc2b64b218016)) (q (w 0x15142f6856c966b 0x2d162a38572967f 0x15ca5a4c6df02b6 0x56c4ee4b4d8a7e) (w 0xf3c1ee829296af 0x184031835c879f 0x1a143438ada96b3 0x2b862258ae096bb))) (q (q (w 0xcea5bbc61d0c89 0x2ef608e818d0062 0xcea5dfc5e71495 0x21c44254bc18242) (w 0x215e43388569097 0x6425b0c09116c1 0x11a43264bc3816e 0x2136433884c978b)) (q (w 0x2f360c5802f030d 0x15625e8c0330aa9 0xcc2ac4bd58b36 0xce41ce834297bb) (w 0x91c1ac43438676 0x1b6420d835897ef 0xd5402f824a97fb 0xb2c5794c09859a)))) (q (q (q (w 0x303e02b864895e7 0xcea608c1210aa9 0x14fc6084c2d8d8e 0x1d963b280069873) (w 0x191261ec2311449 0x17b42b74c3f8daa 0x313636d86489893 0xe742114c4f8c3a)) (q (w 0x31562008a8698a7 0xfaa57dc41f15f5 0x88419d4c578516 0x291c166835c98b3) (w 0x2bf43904c5b861e 0x1bd462d829298bb 0x1b745fb4c5f8d6e 0x291c62d8c5297ef))) (q (q (w 0x2fa65f4833a98a7 0x316e005800902cd 0x1fea630c6170319 0x223c21787fb8ffa) (w 0x318e57d8a46885f 0x179c56e8aeb0abd 0x314c19c4c658dce 0x1b646314c53861e)) (q (w 0x106c36c8a4698c7 0x155422d8224948f 0x14c42564c678676 0x594008816298d3) (w 0x59602f835882c7 0x2f0242ac87110a9 0x154a438c1fb03fe 0x115c3154c6b8b76))))))))) (q (q (q (q (q (q (q (q (w 0x18743214c6d8ce6 0x1b9c2178adc98df 0x1ff43d9442f8802 0x31c6373871c8f67) (w 0x2b72639c48518d1 0xf0c4764c758dce 0x100457f4c77944e 0xc4c0b34aff98ea)) (q (w 0xaac1124167861e 0x16c5864035806a 0x2c360fe8c0880b7 0x93201ac1fb0069) (w 0x7fc18d424d83fa 0x1bf633286fc8637 0x125234dc6610d35 0x112c24844958896))) (q (q (w 0x187e227861e8923 0x119a247c44b091d 0x7f412544678892 0x9460fe82508497) (w 0x124a127c1fd049d 0x197c34044938896 0x8960fd82248d03 0x89a111c1fb0445)) (q (w 0x7ec114422783f6 0x2c2e3308b0a8453 0x1b8a5fac6d317e9 0xd8c5234c098da2) (w 0x2bce0fd8af2948f 0x8da337c6590cdd 0x7dc186423783ea 0x14f6222853c861b)))) (q (q (q (w 0x11e223bc44308ed 0x7cc10744798886 0x1a3632d868c841f 0x1a2a229c44108a5) (w 0x7cc108468b8cb6 0x31e61b98ad28423 0x3032589c1371625 0x1b745c94c7b8292)) (q (w 0x2da62638b689727 0x2d723edc5a70fb5 0x5405a4b5d8cb6 0x29be0f98a6e816b) (w 0x1a3b1c763000d 0x1d84003475b8eb6 0xb63b6802c800f 0x9fa3b0c7bd04fd))) (q (q (w 0x1f0c13f476d8f7e 0xc363e7830c84ff 0xe6a3dec7e70735 0x202425c439b8fd2) (w 0x1f0e40584b88f7f 0x12e23e7c80f0971 0x204c25c47e79022 0x14f640e853c8973)) (q (w 0x16123f4c82b0b09 0x21ac35a4585905a 0x1ad643686b49013 0x1ef23d6c8870f59) (w 0x221c3f447bd910e 0xe6e43d839a8fd3 0x20222c2c87b0b09 0x219c3c2480990f6))))) (q (q (q (q (w 0xb6433802c8f0b 0x1ec23ccc8430f31 0x1ff43d547b19086 0x1e1e3fe87868f57) (w 0x1efa3b0c8730ec1 0x21d43ad47bf90e6 0x1db643a876c8eb7 0x1ffa3e1c8750f85)) (q (w 0x21bc40147fd90de 0xc36437830c8fff 0x9fa003c861000d 0x21843e7427f90c2) (w 0x1dee41c877a8f9f 0x1e323c0c8390f01 0x20e43d0478d9072 0x200e41c88188f43))) (q (q (w 0x1d8a405c8391065 0x20e43f347639072 0x1e0e3f787828fcf 0x1df23d1c7ef0f45) (w 0x1fbc3e6477d8fde 0x1306260801a8f9b 0x6a226c44d0035 0x24bc00d44498892)) (q (w 0x112e225801a8fdf 0x6a227c44f0035 0x131c00d44bd897a 0x203e4af801a898f) (w 0x6a408c9d10035 0x26b400d4813938a 0x20764f0801a9033 0x6a415c9e50035)))) (q (q (q (w 0x265400d482d9392 0x20e64ea801a9067 0x6a421c8bd0035 0x25ec00d4861939a) (w 0x6e471801a90cf 0x132a00cc0190995 0x3c265486b9266 0x5600a84ca801f)) (q (w 0x187a265c94910d5 0x7c43f7461f8402 0x113e100844e83e3 0x20423f7c91f101d) (w 0x24dc409480f9286 0x204e49588189023 0x20aa40cc9511039 0x24ec416481d92aa))) (q (q (w 0x20b649388329057 0x210a419c9471071 0x24fc43048399162 0x218649188669087) (w 0xd5a00dc8d70035 0x1adc5b448679726 0x2d600480b490d7 0x23d2436c08518e5)) (q (w 0x2dca437c3bb077a 0x12ba439c307060a 0x21ee298887588b6 0xcec5f480310449) (w 0x5400c89dc910f 0x112245eca2d001e 0x277246bc15502a2 0xd1a471c15502a2)))))) (q (q (q (q (q (w 0x1922497c3f90292 0x1f941a349338dba 0x19d41f54949911e 0xcfc19d862d0622) (w 0xce24afc21b185a 0x1b0c37c8be907d6 0x86c189833a92f7 0x26b657d8ae8932b)) (q (w 0x27164be846d1309 0x158c29d846f0ebd 0xfe44d449c98abe 0xc0c49749cd8802) (w 0x275610c833a93a3 0xf0c46d49e1861e 0x150c22449e5877a 0x265a574c559152a))) (q (q (w 0x75a5b4c90907f2 0x75c05c81d31786 0xc0c1f68a7e96e7 0x54443043ed87f2) (w 0x2c0418f4b9382aa 0x2f0e28880dc9603 0xa4a639c039066d 0x1d7a173c2f105ce)) (q (w 0x173c5824c7d825e 0x31fe0808176960b 0x1822640c5d10c11 0xc2c1a34c83953e) (w 0x1822643c12f190b 0x17cc45e4c898b9e 0x323635983469917 0x32223c5c0070f15)))) (q (q (q (w 0x4942a94c898b3e 0x1c82648c5c5191f 0x29ca649c40d0bba 0x15b42b985cb0256) (w 0x325e27188bc992b 0x2b0252bc47b14ad 0x49c2a94c998b82 0x327607d87629937)) (q (w 0x3c00a80191025 0x3c00a881c993f 0x23406e4ca1946a 0xd8c1ad4ca3814e) (w 0x101e203871e994b 0x23b263ec13918f9 0xd1a653c8e50902 0x177448b4ca9826a))) (q (q (w 0x32b612b81749957 0x74c64984f90321 0x201c3d8888b03ae 0x201e2ee840d0fc6) (w 0x5b438f8a850f25 0x1d641a382570d5e 0x16942a980f9100e 0x177420681350b36)) (q (w 0x223c3d981d2900f 0x1f945428a72995f 0x28ba539c8451076 0x32c632c865d0e0a) (w 0xe4c209827f0fd9 0x32ce32e87028827 0xedc65ac6eb0e0d 0x32de6558a38876f))))) (q (q (q (q (w 0x295c2da85c31179 0x32e6092853f0aa6 0x20525abc15d16ad 0x15b265dc51d0f7e) (w 0x200265ec6db0902 0x110401584530eca 0xc3c1b183388057 0x20060958b4a8883)) (q (w 0xc361ca830d0f81 0xe560ae815b1031 0xd2a3e6c7cd0971 0x32ca65fc2b9056e) (w 0x186c4044cb38cb2 0x330e14c870c9983 0x42a65ac3b31969 0x1204626478b8f16))) (q (q (w 0x33160cb81d4989b 0x1472663c51317b5 0x1c6a259c4b70966 0x1c7a25bc65d0cb6) (w 0x75a664c3f50dde 0x190a665c2b90576 0x155a666c68f0902 0x13c438d4ccf8a7e)) (q (w 0x10b2668c5d90c1a 0x14fc6474cd387ea 0x32961878ca499ab 0x183266bc0e10f15) (w 0xf42244cd989e6 0x337666a88d299b7 0x337e1d983f30859 0x73a662c2bb1989)))) (q (q (q (w 0x300a0e7c2b90576 0xa6c6614c0380d6 0x338634787309987 0x2372671c53f1571) (w 0x335447b4ce599aa 0x33a63cc817099cf 0x192a675c1271031 0x1c7a676c6d70d1e)) (q (w 0x7ec66d4cef87de 0x327e4dd8c9e99b7 0x1c7a42fc85f0d15 0xff42184cf18bb2) (w 0x14743be881a99e7 0x1c723bec4d50146 0x138c2e4481b8dde 0x642254cf58aaa))) (q (q (w 0x1f9c42d866e99ef 0x33ee432868a99f3 0x191267ec35f02e9 0xecc6694cff8d1e) (w 0xb5c16d87c499a7 0x1a4c12386449a03 0x3c00a882a9a07 0x334a682ca010032)) (q (w 0x2a1438f4d078ff6 0x1052685c7f11a13 0x1b1432144158fda 0x1fb6240868f0aee) (w 0x17cc45e852f0d55 0x1b2c30f868f0e62 0x19a456d84eb0a7e 0x1b9437483ef0cce))))))) (q (q (q (q (q (q (w 0x28b45d5842d0e1a 0x269418786df13b6 0xb5442287fb1472 0x32d416b82df114a) (w 0x2874304883d14c6 0x343616d894b1456 0x32e61e18cb911e5 0x166c2d38cd511e5)) (q (w 0x344635f87309a1f 0x33b43f68643161a 0x1fb624086db0d1e 0x2c3612985cb196e) (w 0x28e46878cb91a19 0x343465c84329a1b 0x182442287fb1472 0x100448b4cb99a1e))) (q (q (w 0x32e438c87549a1b 0x26f437f8603161a 0x19544f98651144a 0x1f941a54b0d943a) (w 0x245c42283f9026a 0x1fb411585cb0c12 0x2c343aa848119da 0x195451289f31a1e)) (q (w 0x280c12986030ca2 0x2c364de8a1d0dfe 0x32e636f8b570ae1 0xc4c08a8be918cd) (w 0x1b5c65b4c679516 0x319c4ee84830ada 0x25342e58cb9071e 0x15ca65bc53f1516)))) (q (q (q (w 0x33b636f848302ba 0x15542c9847b192d 0x45407b8b490aa6 0x32e467689dd02b6) (w 0x325e29f8a8b061e 0x17cc0298af11179 0x1b5c52b856d0ae6 0x10b2687c4830a7e)) (q (w 0x1cd451b4d138ff6 0x345e685842c9a2b 0x332456d4d198762 0x30143fa842c9993) (w 0x347632a89f29a37 0x301c0bb4d1f943a 0x34865428720980f 0x22f262ecc5d0861))) (q (q (w 0x1c5a2e3c5c70b6e 0x325c4d24d238dea 0x349668f8a03192f 0x32de1298169196d) (w 0x1fd40e981ad0859 0x5c43c98c050f5a 0x154c07c8917026a 0x1c3a693c53f0b36)) (q (w 0x325435786db187a 0x20ec3f28a851586 0x120c6938609108a 0x2a2c64889dd11e6) (w 0x2534129853f18ce 0xd041c78cb707f6 0x28e451b8d1f1a4a 0x94c5018b0d1a2a))))) (q (q (q (q (w 0x201a586c9bd02d2 0xd1a403c2d705b6 0x2fae52d8a8517d6 0x11061ec81250881) (w 0x1a2a61ec5c11179 0x2f4391878110c6 0x134118822d0d5e 0x2a140eb8759068e)) (q (w 0x5d43c987ad14b6 0xd2a026c40d026a 0x19445124bfb97f6 0x280c1298a390fda) (w 0x347c50e8cab0b96 0x325639f8a388fdb 0x14fc65e4b0d961a 0x32f6341871a996f))) (q (q (w 0x4d40ba8a5d0eb1 0x349e24084ac9a4b 0x22942998651144a 0x2874694c06700ea) (w 0x1c8a695ca031a3e 0xd1c32586af0d06 0x349452d8a850456 0x5d448b8793081a)) (q (w 0x1b6c29f85730256 0x14a445e4d2d8902 0x349448b4d2f8a42 0x34ac6968a250462) (w 0x280c68f87ed192e 0x2cf453047ed961a 0x154a64bc759161b 0x5b42fe80f90b0e)))) (q (q (q (w 0x223c325879b0d22 0x180c64b8a610456 0xda46044d258e32 0x155427184669a57) (w 0x2c08a8d2d8aa6 0x2d7e5af8b989a63 0x1f9421882570eb1 0x320c52442578ff6)) (q (w 0x298412b888e9907 0x2ccc03d873913ee 0x94c3b58b6900f6 0x1fb4695807b132e) (w 0x265a3b5c07b135e 0x177451d4b339a56 0x301c2184d339232 0x34d632a899c980f))) (q (q (w 0x2cce3f68b331a56 0x177469bc6e71755 0x1da62cd87689a73 0x10c269dc65513ed) (w 0x9661fd834b04b2 0x1fd43c98a5b1a76 0x15c40958175180a 0x288269ec53f0da2)) (q (w 0x1e4c52d8d3d04b2 0x4ac0ba8c050fea 0x1ce429f86d10ae2 0x169c1e18ba484b3) (w 0x2ece5d9842c974b 0x2f6a52eca5d0695 0x1fb269ec5d90b9e 0x19544d7425984b2)))))) (q (q (q (q (q (w 0x1dac12c8d3f936a 0x33640eb42599666 0x1e4c60287ad107e 0x2fc266cc13502ea) (w 0x5d40268c0505be 0x3282026c13519b2 0x20ea5f8ca350032 0x19545b44ca19a42)) (q (w 0x1ce469d4cd98682 0x35062cd8ae69a43 0xfe44874d4381f2 0x1ce45104cd999b2) (w 0x1b9c5d24d219a42 0x351e32a89089a8b 0x351a6a4c6830e41 0x1fb466c8d21009a))) (q (q (w 0x2a145244d478b96 0x1346a3890e9a97 0x1fb466c85cb1a42 0x964599876b1a7e) (w 0x9661fc8aee809b 0x1cc23b5cab10c11 0x30140b64aef8a0a 0x336628c860e9667)) (q (w 0xa4a690c5a70c11 0xcda174c2f305d2 0x3022179c1ff03f6 0xd7c3064d3f86f6) (w 0x1326a6c1771a8f 0x6a026c7ed1a7e 0x33da69fc125024e 0x1a0267bc47b0906)))) (q (q (q (w 0x34c355833d055a 0x311c38140d38376 0x22243fd8a630862 0x17f45618509111e) (w 0x16d467b856d0b96 0x33742aa859b09c6 0x245429f8a8b024a 0xfec37388d311f6)) (q (w 0x1ce429989191236 0x23ee36886030e82 0x311e37383fb1749 0x1d0439c89191236) (w 0x240c44a890111f6 0xd40df48fb86d2 0xbac06c4035867a 0x34c01a83df037a))) (q (q (w 0x207401ac31301e2 0x12b4284850b0102 0x2fc467b856d0ae6 0x339c2aa84e30b6a) (w 0x23dc29f8a8b024a 0x22a42998a3512aa 0x1d0402686d104a6 0x20b2069c7ed0e72)) (q (w 0x14242858081006a 0x15b42b984ad0bfa 0x4942da85c319ee 0x23744d18ce5124e) (w 0x366299853f1516 0x13cc28e88030f89 0x182c18486690cd6 0xd1c0eb8cb30e06))))) (q (q (q (q (w 0x1f943d98a63155e 0x8b44478889111a 0x1b9c64b8a4b03ea 0x6f620681350bba) (w 0x142c04080351031 0x15cc25685fd0a12 0x25445188cf70ada 0x11542cd85b5037a)) (q (w 0x180c092855515ce 0x2a2c24b86d104a6 0x32da01ac5330a7e 0x23b465382571a4a) (w 0x325c5258231111e 0x177424b88df11ea 0xbae20681350a7e 0x15b450b82571a49))) (q (q (w 0x292c67b8231111e 0x287c22a85b5192e 0x2b9c4a18a1b136a 0xbac09280350aaa) (w 0x180c06c8135081a 0x2a2c2ee86d104a6 0x166c0de40358a7e 0x226444988a719aa)) (q (w 0x34c24b80351142 0x23ec1b487410e72 0x112201ac7ed009a 0x1554069c019002a) (w 0x249c09285b50b86 0x14fc46e89a319ca 0x11542da80d281b3 0x28c4092855515ce)))) (q (q (q (w 0x14fc545895111ea 0x1fc452d834681a7 0x224e21686af1007 0x4d4450c3c3174a) (w 0x26a45f18ca787f2 0x3512692c7391382 0x35164c889a7139a 0x5b20dec5a70379)) (q (w 0x1ecc12b81d30352 0x1a2a0d4c40d026a 0x182c43284f10ca2 0x253c4ef88070f8e) (w 0xec441d81bd145e 0x324c21882d7077e 0x1fc451e81a9111e 0x4d42068beb0f26))) (q (q (w 0xf0c50f41a98bba 0x2fac3f88a3d0352 0x6a620681350bba 0x6a44da81bd137d) (w 0x1d0439c8d251a8a 0xfe42ee8bea8353 0x125c29f81a8837b 0x13401a88fb06d2)) (q (w 0x14fc54540358fda 0x95e5ef84328353 0x1fb2403ca970865 0x20425648fb8e72) (w 0x324e08a8d3e952f 0x6c22585b50995 0x207462388189a4b 0xfec5f54d3f9026)))))))) (q (q (q (q (q (q (q (w 0x353e04684ac97d7 0x192432182d10495 0x20429984ac85a3 0x12b4029809c9aa3) (w 0x36423d85210ae6 0x14fc368825302d2 0x1d046a240d98352 0x240447d89a901b2)) (q (w 0x31c3f68369009a 0x194448840d9806a 0x19444db4d45921e 0x14842fe4d53936a) (w 0x35562b684ad0b0e 0x23b451185b50031 0x288464b890e9aaf 0x34c6ab82310ca2))) (q (q (w 0x3554240847b1a4a 0x2742aa8ae708aa 0x94c30181691926 0x6a429f80c70da2) (w 0x339c09282ea81a7 0x14c6aa8ae719ba 0x180c06984830ae6 0x1b2a069c53f0da2)) (q (w 0x132443582eb8c3e 0x11546aa85c90902 0xc4c08a855515ce 0x180c04e8d3f002e) (w 0x69c0d4853f0da2 0x13242c882ea90d7 0x2b9c2fe864b065a 0x12b46aa85210d42)))) (q (q (q (w 0x15b42b9805300be 0x1d04069886b0906 0x1b44129860302d2 0x31e39c853f018e) (w 0x1292069c6630c3d 0x362175c4ad0066 0xd43f6804d018e 0x2fac3f88430806b)) (q (w 0x8c431f404d87f6 0x36608a8554818f 0x1fb436880350dc5 0x187e6398338806b) (w 0x1132435c58b0df9 0x2a7c38d4c738a8e 0xdec3714cdd8c12 0x1fb4368803519cf))) (q (q (w 0x3496288860a806b 0x71a69fc6e70e35 0xf7c19c4d55815a 0xda45694d57824a) (w 0xd43f689991ab3 0x1343c98cac9ab7 0x4d42ee8c97037a 0x32b632889fc837b)) (q (w 0x26c46ad81bd1215 0x281447d8a07006a 0x1d043f641bd806a 0x6f63f6874f037a) (w 0xd1a3f6c2d919e5 0x75a47dc13507f2 0xd12679c13507f2 0xd226adc3f70466))))) (q (q (q (q (w 0x1d8c63e8d5d846a 0x10ca6afc7c50f82 0x176c3064d6185ba 0x35962f9856c9ac7) (w 0x3032666c6d71999 0x21043224c0d826a 0x1b3438c86431083 0x35a61de87049acf)) (q (w 0x1842818569091d 0x1ca41d286fc8ad3 0x35ae22d82248e53 0x182a6b6c51b0c19) (w 0x47c0c64d6f8a32 0x35ce40488889ae3 0x1086210828b0849 0x1096048811d0319))) (q (q (w 0x3042543c59b150d 0x2ef40198d758d92 0x35e60ac81869aef 0x182a607c055181d) (w 0x169c4b84a6594ca 0x35f6356855e9af7 0x35fe3048a990abd 0x36062ee86e70fb5)) (q (w 0x2de63738b791111 0x360e2d383c91492 0x15ca6c2c6ad1755 0x1132583c159160e) (w 0x140c2484d87810a 0x362e2b985711b13 0x35fa6c6c1570315 0x14c0c64d8f8b36)))) (q (q (q (w 0x10f419f4d91830e 0x364e019803d031a 0x2eac6cac6ad1afd 0x35ae22e8d6a9b2f) (w 0x8925cfcb9f0e19 0x366e19d8d9997d2 0x367633a821f0c59 0x367e32180d10c89)) (q (w 0x18b26d0c5d70c19 0x29642af4da38c3a 0x369e30e862a9b4b 0x2fd26d4cd6b0ab1) (w 0x59618786d302ca 0x2e2441d86ad1b49 0x11b42b14bf58c1a 0x36ae02f824e9b4b))) (q (q (w 0x367a1f2c3e50c11 0x12926d6c6cf0c3a 0x14fc2a84daf8902 0x36ce22d85509b63) (w 0x2d320d6c1ad03a5 0x14e46bf4db582ba 0x36e62ce85cd1b6f 0xf046ddccc30865)) (q (w 0x36fe09e85609b7b 0x154a6e0c61d0d95 0x336a6e1c5510076 0x371619f83390626) (w 0x29d26e3c10302e1 0x36b26e4c5d507f6 0x175c6bf4dcb8d06 0x15626e7c1491b9b)))))) (q (q (q (q (q (w 0x2d526e8c12308ba 0x1b546704b5590d2 0x374e044818499c3 0x374a6eac47d0c85) (w 0x21a45d04dd3822e 0x111c2228303077a 0x375e1e18b989743 0x88a6ecc6db0ae5)) (q (w 0x26c0c44ddb855a 0x2ae636d8ab89bbb 0x12aa6efc45b0aa9 0x171438b4de18902) (w 0x379630e8b629bc7 0xc826f3c45b0c61 0x140c2b94de98ee2 0x29cc3044deb8ae2))) (q (q (w 0x37be1fc81351bdb 0x1552654c3031951 0x154a6f8c55309c6 0x1ce44f14cf599ea) (w 0x37d6401842c9be7 0x2bc26fbc2df0861 0x1b9c5614df98902 0x35ce3738d731bf7)) (q (w 0x15b26fec40d1951 0x1842b84dff8a7e 0x12242b74e018ada 0x1b4429f8e009c07) (w 0x381e3d887e29c0b 0x4d447d83f903a6 0x38263a789aa91f7 0x52705c74113bd)))) (q (q (q (w 0x15cc2b784fd0a8a 0x17c36884ad15e2 0x19c43164e0d80aa 0x384602f85729c1f) (w 0x5d233fc67f0445 0x110c6df4e1380ee 0x17546fd4e15888a 0x1d3c4f189ab1c2f)) (q (w 0x277c5c18aeb0e72 0x110c39c874113c6 0xc0c1904e19888a 0x20c1c182769c37) (w 0x326629f8c989c3b 0x14fc70fc11b15d9 0x388e29084ae9c43 0x16562ca858d0aa5))) (q (q (w 0x12aa712c59b0c11 0x1b047004e27890a 0x381c1a34e298d6e 0x90c6274e2b83a6) (w 0x116c2ac4c4f891a 0xc4c2a380f69c5b 0x154a717c153021e 0x55c7014e318a86)) (q (w 0x38ce2a18dde9c07 0x2e8271ac61d0c5d 0x12043254ba18dce 0x1b4453c4e378db6) (w 0xc0c1fd83469c73 0x2e865d089e29c77 0x380271ec74d13b5 0xef418f4e3f8a8a))))) (q (q (q (q (w 0x2c7470682d09c83 0xdfc4ae80350c3a 0x1b4471e89cb13b2 0x2ae201ac9c70902) (w 0x38343244e438a8e 0x383624086d105a2 0xd1a722caa10e41 0x350c6f44e478256)) (q (w 0x8c464b89049bd3 0x278c4ae89d313be 0x22ec1bf80350e82 0x264c53c86e30e72) (w 0x1b442ad8e3d1396 0x1ce45d089aa806b 0x37a435a4ba18e9e 0x277c37383bd1742))) (q (q (w 0x1d3c3a089e31356 0xd44bc83030e72 0xd64c98447088a 0x111c22285d51ae5) (w 0x264c1818e3d1396 0x1ad601a89c71be6 0x377c6b9c09b110d 0x4840c486bb0d7a)) (q (w 0x22ec0958a790702 0x222c4118e150aca 0x1ce44f185d51bf6 0x111422186b512f2) (w 0xd44e38e3d1396 0xd67048e0b1326 0x238435ac11b15cd 0x25e45d0859b0b4e)))) (q (q (q (w 0x272c4c986d114f2 0x23863a089df1c7a 0x264c4708e19138d 0x1dba470ce3d1396) (w 0x2b406e4ba18462 0x272c70c8992815b 0xe2c6044de99c7a 0x1d3c6f489c711c2)) (q (w 0x34043c6810a9c13 0x10b421881770786 0x24b43fd879b19a6 0xe002800313ae) (w 0x194c38e8dcb13a5 0xfec01a89c3111e 0x277c373874f1356 0x6f439c89e30e82))) (q (q (w 0x38f44e582531c12 0x264c47088bb1bd2 0xfec704831d0006 0x1ce44d589df13c6) (w 0x1ec129874f0e82 0x238445d80351386 0xef45aa40039326 0x25e41fd86e70606)) (q (w 0xdfc4d589df13c6 0x30243a787410e72 0x271c4c98447088a 0xe001895d1bd2) (w 0x276a002c3031519 0x116c25240038006 0x42e23d8521006b 0x15b2223c5d70c11))))))) (q (q (q (q (q (q (w 0x130c2c3878d8922 0x2b9a470cdf10b92 0x116c6d8492d8242 0x272e2a285709327) (w 0x275e36f81591695 0x18aa5aac6c50c55 0x1b146e5c62f1bb6 0x37a629884ae9bb7)) (q (w 0xd82704c1111c65 0xdd45694e0b8dbe 0x38664ed80031c2b 0x1b7c02a8057160d) (w 0x38f625f85fc9c67 0x111422185d70ab9 0x86c087833a9c93 0x35ce6b981889c97))) (q (q (w 0x6762a4819d01ed 0x10b2555c61d1555 0x29dc1a44e4d877a 0x15c42468c729c9f) (w 0x96a639c6db0ade 0xb8c565425b8dbe 0x394636e83589597 0x12bc28280570929)) (q (w 0x1b543214e53894a 0x13642bd84b89cab 0x338e36d8ce29caf 0x396634786d50c95) (w 0x396e202840b15b5 0xcea72ec03d0445 0x397e1878369024a 0x348a730c6e719b9)))) (q (q (q (w 0x20e2691c29307aa 0x232c00780150032 0x150c08a87669cc7 0x4f453b83469ccb) (w 0xc6a733ca5914b6 0x395a18dc0ed065a 0xc8438280290eca 0xc82196c31f0e0e)) (q (w 0x15146b2487390e6 0xf2459b4d658dae 0xf1c3834b378dce 0x39ae0ac856e9cd3) (w 0x1c32736c5b91581 0x2bd41e3831f053e 0xa2c1f34e6f94c6 0x175458843e78502))) (q (q (w 0x7dc7204e7187f6 0xef45d38e4183e6 0x1b445a54ba79242 0x29626d80a49ce7) (w 0x39d62d383c31755 0x294a68dcd1b02e1 0x301a73bc07b08da 0x1822603c07505be)) (q (w 0x5642b94e798bba 0x275609389d49cf7 0x2dda73ec533095d 0x35644a54b77848e) (w 0x2af655e855e9ab3 0x62a73fc07502ed 0x16ec4964e819c66 0x3a163388da29d07))))) (q (q (q (q (w 0x23e2743c6c90675 0x4f41a44e898292 0x3a3629f8dde9d17 0x14f2747c6c516c5) (w 0x1d044a54e918f9e 0x254c64b88f89d27 0x356449281f50e72 0x1d3449e8e93129e)) (q (w 0x1c7247cc381115e 0x3a5e1fd8e95967a 0x2f0247cc8f91811 0x1c6a74cc6e30d7a) (w 0x2e5a74dc6e70baa 0x1ce44a986e70baa 0x356449281f703ea 0x1d3449e88f91272))) (q (q (w 0x24a247cce93129e 0x23e647c8b978e9e 0x183a6acc5a70c1d 0x4844424e938a36) (w 0x3a241a44e9d83ce 0x319e2a18c669d13 0x1ea247cc8f91295 0x14142474e9f8d9e)) (q (w 0x4ac0c34ea18c8a 0x24a43a7894a9d47 0x23e44908af51c82 0x3a9e1b7894a9d4b) (w 0x3e4219825f02ed 0x21a42cd85370aa6 0x1ce44a986e71732 0x1e543f981f903ee)))) (q (q (q (w 0x1dc444187d1077a 0x2484752894b1c82 0x252c1b9891d11f2 0x24920fccea71252) (w 0x7dc0fa81f91d16 0x24920fccea50fba 0x1f740fb81f51d12 0xdd44a548699d4a)) (q (w 0x7e60fc88af10d2 0x24944a98b95172d 0x252c37186d30d9a 0x7d475287dd03f2) (w 0x359a0fcc8f91242 0xdcc37148698d1e 0x7e43a0894e915f 0x24a6200842c83f3))) (q (q (w 0x252a744c4d10b59 0x1ab45c141f983f2 0x2dda745ccd109da 0x23e45d34b778dba) (w 0x24d43298944974f 0x7c46da8ced091a 0x166c5738dc30226 0x249444188d51732)) (q (w 0x1b9c5ad8771165a 0x24f44a983bd1c82 0x1d043a68739129e 0x1b440f981f703ea) (w 0x24840fc89390a7e 0x2e9c4a741f191f2 0x24943a0895307f6 0x7c448e8c790e72)))))) (q (q (q (q (w 0x54c72141f1972e 0x7d63418bce83e7 0x7de0c5843506ad 0x22ea0f8c1f11295) (w 0xda40b241f99c32 0x10d61b289e082cb 0x370245dc6cf1b3d 0x1b7c6da48d58d9e)) (q (w 0x24761b88ad291f3 0x392a490c6591cad 0xe0474c492586fa 0x1bc6378897a926b) (w 0x2c1a49cc01718cd 0x484574493d8dbe 0x252e01d8d92928b 0x17fa4a7c5d517e9))) (q (q (w 0x192a2fdc5fb0986 0x24922ffc6470d72 0x150c69846478626 0x24961bc894a8c97) (w 0x252e4b7808713b9 0x32724a9c0e91689 0x393a4bdc1f10202 0x11324f0ca5b14b2)) (q (w 0x1b2401888870106 0x4f40b94ae983f6 0x5d4070802a960f 0x157a015c1f102ee) (w 0x54c40e4b458262 0x8ec13b4b9782ae 0x2f3e5708552974f 0x2fd60908d991781)))) (q (q (q (w 0x2382633c1e70319 0x316c1378179047a 0x62467a84390992 0x24006818d1b86) (w 0xf6c18786bd011e 0x48410c833f07b2 0xde44ea86c91516 0x11242e4855691c3)) (q (w 0x281a64ec4bd098e 0x246a698c5dd0bae 0x34c44858d938baa 0x4845748c9c9a63) (w 0x1c943654ae983f6 0x2a642b147258e56 0x2a6611d826e8e57 0xde413b8e1d15d1))) (w 0x86c1ec83db11c2 0x10e4134818c95d3 0x873 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,11363464595622852796441),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,84627611602420354080899078),(22,128450877253388956818538501),(26,125908041670854),(38,4685896368825018220566),(45,13825794191),(82,9887945740058838016004),(86,62871706577752443885592712),(90,38884340957047103400135936313234882695),(96,66498963579883003948712076),(99,31132238211059700178690070),(104,1121523314164293729),(105,15436906723),(108,115461875736723),(133,125908511482057),(166,118476722705714804257079302),(177,117659959230615),(178,1121500773102297223),(179,963869838073323654),(188,8633945525140149616802),(200,17613853160286055090968586459025743899),(201,139650863194285),(206,8080475631340185878675),(212,118210990350469),(214,708130115659372115451963482134),(222,8412530502476195242009),(224,1265563178176757782),(231,10551758312384208519190),(248,35),(249,1040449724912705683),(250,129754184147025),(251,58337460022474984337358984),(252,548888),(263,10773132750418941878276),(264,10773348923201055662084),(273,810742502202318980),(274,1026915284316102788),(275,1026919682362613892),(276,1026919682631049348),(283,10847144907794660253702),(293,819750800968704134),(294,1035927981531660455),(295,1035923583082487942),(296,1035927981531652230),(299,4612172457769041362992),(300,2398324448454548594696),(301,136903627563161),(306,833265998501306502),(319,14794766160564486242338),(360,74357461319984127709347974),(371,8633945523490613641361),(372,1053948428160475298),(373,114362699792517),(377,103366442524835),(390,2150091414754444278743078294274066),(397,837771247731761301),(404,136904701304985),(406,284377893859581741964303672503540174658025827975970822),(417,623979815286658158755778363540),(427,855785096552431766),(431,2892057),(458,9298127387684947132540),(460,1270082716897075218),(461,126035017979635242799349786),(465,1441221704109391903),(467,1108009767241474203),(468,38388006895662307666608159),(475,1711436584052023325),(487,8633945525139679756445),(490,9335106447525364908189),(495,8633927506343123763357),(498,4686022487209388245054),(499,1135012671898681519),(500,1135012671898681500),(502,26296534923593984560586772),(515,14093884496543291498527),(521,2555846072693576652367855465283614),(522,120897230824728158263427102),(528,139650863194294),(530,7416419879479216906373),(535,38388006850631809420886047),(538,824258248953725061),(540,477901983698332626518533152916),(544,106115154485405),(547,1585320401323089951),(548,887298196832829572),(549,896305396087570564),(550,950348591616016516),(551,124804368744580),(553,1459208065542299652),(563,1026932878649892996),(571,12027664488512367419398),(572,12027736546106405347334),(583,963883583378350214),(584,1035941177416278150),(585,1035945575462789254),(586,1035945575865442438),(601,1513259508011958288),(603,210015244607582),(604,15053020595190753755202),(606,923326993851793540),(608,932334193106534532),(610,12986944728738600427593),(611,986377388634980484),(613,119860593524899),(643,136901278285876),(670,1801489334743490578),(692,122608969900183),(695,122060220711062),(698,1013428127551529110),(704,136905707823257),(705,1873550777609060432),(706,126035018123768025208995866),(714,14698111124),(739,1139547059999326365),(765,139653010940118),(767,130857387475110),(783,846777897163571333),(788,8781681617762845589669),(799,2398355982998929981462),(803,1031423831812808851),(805,125357748822163),(823,1639370194458083372),(829,1139536614974398660),(831,71637304344289428509073540),(832,1135037413527748780),(837,1648378493358686254),(838,1648386740299874350),(845,1144045712428351662),(858,120960708747417),(888,77078282130749907755303060),(894,1144052860663316666),(900,136904701190297),(903,11437553318590417354790),(914,1148549311787319474),(915,3449161),(916,138555311210687),(917,1589822351347335190),(939,14351864145614343290884),(940,11437553313091718209561),(941,14499438098204019703812),(942,139654687866976),(943,14647012050793696116740),(944,14352044302795457003554),(945,14942159955973048942596),(946,15089733908562725355524),(947,7748447747163028619411),(948,8154131970256722403336),(949,176478126587996),(950,14499618255385133416482),(951,38386973832966430800666662),(952,3547445),(953,1144039658133987369),(957,3318029),(958,24483625863555102978187268),(960,3318031),(961,3350799),(962,3481873),(963,3547409),(965,163423802475829895813851561988),(966,609136020754357694537387278470),(967,2629943),(971,1144039663100477481),(972,3514649),(973,3547417),(976,3318043),(977,3350811),(978,3416349),(980,136905708019865),(981,3547421),(982,3383583),(984,3514655),(985,3547423),(990,124826092160020613624643610),(991,14352044320389790793794),(992,14610298719827390726178),(993,14499618272979467206722),(994,14905446625006743552034),(995,15089914065743839068194),(998,11252991316006586122306),(999,14794766178158820032578),(1001,1126035161940942995),(1002,1144039663100821630),(1004,2398355985748044693540),(1005,4612235510914549719069),(1007,2398346975800010784799),(1010,3547447),(1011,14942340130748496445506),(1012,124826092304153396034289690),(1014,1441187618040832017),(1015,756685010740740136),(1021,3547457),(1022,3252549),(1023,3252551),(1024,135254830145559),(1025,1445689568937787414),(1027,209461327659056),(1028,1878068121400131634),(1029,3318109),(1030,616548545838124938541687799837),(1031,1026900988382969956),(1032,900800198816596040),(1033,864771401797632064),(1036,1134987379439861884),(1037,1720444884026376251),(1038,1143994578694602878),(1039,15790975927630359339028),(1041,3449175),(1043,3514711),(1045,963850593599782998),(1046,819735405523927094),(1049,1035908187637710950),(1051,12950091770787864870978),(1052,684627416702812184),(1056,75264709141078651300274302),(1057,1008886589873487968),(1060,3416421),(1061,3449189),(1062,3481957),(1065,3383655),(1066,3449191),(1067,3481959),(1071,1783486482179801134),(1072,810728206269186100),(1075,70730683699002957085638806),(1076,140204444541154),(1077,1144052860663341242),(1078,1040455222470844551),(1079,1134992872366907445),(1080,101167217795225),(1081,419245489656327939787882393938688118669316),(1082,125908041670792),(1084,4611978782643293831199),(1085,125909182521480),(1090,7416419872882147139732),(1091,68915560935102388437680265),(1097,4538191810197216223254),(1104,37782510824075525693349910),(1111,136905707937961),(1117,1121527164602957921),(1118,136354073264332),(1130,9224493560170953719986),(1131,7268841412844082880644),(1136,8265010639267106594949),(1137,1116993323170717828),(1141,1026938368556605481),(1143,1441187618913329169),(1148,118210789040263),(1149,28412155085398837223964697),(1155,80273342496798),(1166,136901479964825),(1168,15053034108739421585474),(1170,887315241612025989),(1172,1441221704109490207),(1174,120960708944025),(1175,11437373174605322534943),(1177,1040455772025577638),(1178,136901345706137),(1180,905324692319305875),(1182,7932991765588678590617),(1184,215426352397781691466688806934),(1186,8117382633035467374724),(1188,1724912745834758166),(1189,9150490364358582894632),(1191,38386973832971928358608918),(1193,1108003719121903763),(1199,623990997887383082222459519124),(1213,14942159953224739758086),(1225,125908847091913),(1226,8449437547607555735699),(1238,631420148985217471730276384918),(1250,8486403092793753395252),(1252,8052963392049551181626759792738308),(1253,1108007568822427798),(1254,1144014365272825887),(1256,11437373174605322559519),(1258,828761849185247365),(1259,122060220588185),(1262,136349240836228),(1264,15237433991081509568534),(1266,810733703222796349),(1310,1441187618913443871),(1311,12618036868861838114889),(1312,12618036870511105556559),(1313,76473782579684604398510133),(1314,3579091739243838603272),(1315,1148524020133961878),(1316,1720444885033271358),(1317,14093884498192558907423),(1318,1720444882952806462),(1319,1265563178176659478),(1320,3468379737509561810952),(1321,3579060201952221798408),(1322,12618009843414641926166),(1323,1148536116574019785),(1324,3383639),(1325,3383607),(1326,1265545583842869270),(1327,2287643992258225815572),(1328,14093884498192760234015),(1329,3416445),(1330,1715924790651093072),(1331,37783433354953239219109968),(1332,4612235516962065334364),(1333,4612235513113774637133),(1334,2398346971949840908308),(1335,28318010464902690997973752619012672195767316824068),(1336,130857387319462),(1337,13023973324872827199510),(1338,12655038443398636167190),(1339,1540282755446104086),(1340,136905707921561),(1341,16846127252),(1342,1396149973036736534),(1343,11437373172956055117855),(1344,1148539965200285846),(1345,14430011540),(1346,3383679),(1347,66797837569700770466988063),(1348,115462211010693),(1349,115462211281029),(1350,11363464594523139842073),(1351,11363568183911840456729),(1352,12618009843414641926169),(1353,101715093749800),(1354,120960373399705),(1355,936859236700397703),(1356,55617081744409742328004743),(1357,8456732736),(1358,1441220604597764125),(1359,3137889),(1360,210562987049040),(1361,101715093651496),(1362,3449141),(1363,64987179143083960426365063),(1364,2548021),(1365,139103724937417),(1366,3579091739247999860806),(1367,3514721),(1368,2892097),(1369,176478126587984),(1370,29319919473864323361112112),(1371,2629941),(1372,1040449725517078678),(1373,101709120864280),(1374,115465033918161135642271766),(1375,2892085),(1376,120960373596361),(1377,14093884496543291547703),(1378,2810177),(1379,84122639171612),(1380,1112492474403037332),(1381,8633945523490613698722),(1382,112713432014996),(1383,136905774579798),(1384,756688860037414952),(1385,16711614647),(1386,136349710721076),(1387,3514653),(1388,1143998427991883828),(1389,2150158270771006118241827568320546),(1390,14093884496542821785631),(1391,103366442524819),(1392,896315842521899142),(1393,7933005284632488460420),(1394,9076626847213796114495),(1395,14765711508),(1396,37222298855027194450924838942699364498),(1397,3137879),(1398,139102315061396),(1399,77078245480477032680317118),(1400,112713432350856),(1401,1053947328648847525),(1402,3416373),(1403,1265544484197122068),(1404,112713432014995),(1405,9408893424920318804130),(1406,3137857),(1407,4686035992508765700127),(1408,2398346974700297912356),(1409,101166412488840),(1410,1720444883154198590),(1411,10330568524683177787400),(1412,1008908031625003048),(1413,1144045712428294318),(1414,11474446839726003904543),(1415,9224371956933029240979),(1416,115465033918152339079282710),(1417,103367843513964111937658905),(1418,689133764974657566),(1419,85838345315539249942134796),(1420,7932928714643804045462),(1421,869295894495019144),(1422,1121523316177813670),(1423,1711436584052031539),(1424,117657945956485),(1425,170978420703292),(1426,1860016886029533206),(1427,3121461),(1428,37783433305389451108917273),(1429,136903559987286),(1430,37783433305389451108974621),(1431,37783433282875301464145940),(1432,96723253011536644953047095),(1433,1896029188494884872),(1434,9076811512392852299974),(1435,14020097521897922011165),(1436,2398346971949840908296),(1437,9076816019291618558130),(1438,3137847),(1439,1108009218089869510),(1440,274854729019115366590001463342),(1441,22065294554938933353062422),(1442,12617996332616565071891),(1443,38387896201690914952200230),(1444,118210789040275),(1445,135254830145686),(1446,135254360244374),(1447,314474552304843223513463930918),(1448,1121498015665127448),(1449,21103746043025664075431042373938323519),(1450,129757741736132),(1451,1117010917370028164),(1452,9076694401758298259591),(1453,4685765761687045423142),(1454,2576140873485644109582156943425570),(1455,4686035995257544884284),(1456,7416419867934143488133),(1457,125909249630372),(1458,136899399221272),(1459,9076816018191838306482),(1460,900819985864597567),(1461,112713432334472),(1462,13758963848),(1463,9187311814706059346072),(1464,136903559659584),(1465,3189150858733424164177580376735060671508693009),(1466,9335106447525834768546),(1467,1071983720276615343),(1468,1724948484660625468),(1469,1589839396126556220),(1470,4612235510914415722556),(1471,1387141674270367780),(1472,828762948898160788),(1473,12618144956902162448454),(1474,1441221704109449264),(1475,1396149973036736550),(1476,4686022487208448499743),(1477,9187509997278986576008),(1478,1932097572764876880),(1479,3579091736498750930966),(1480,2810167),(1481,6752319063033396625460),(1482,11437553318590417379366),(1483,9371914347487110922366),(1484,1711437685778513980),(1485,38388006895662307465281567),(1486,1387199398496583700),(1487,4612172460519632535612),(1488,314467903397401868480129982505),(1489,3579091739246523301948),(1490,4612235510912603635741),(1491,6789194548878142144647),(1492,2398355985748044693524),(1493,4612235510914550038588),(1494,188572754493532),(1495,1400671166997774358),(1496,1148555905367113890),(1497,4612235516959917588540),(1498,4612235516959917514800),(1499,4686035980413466746918),(1500,26297162157928486757777430),(1501,28412966809694825110355993),(1502,6789217068524942598277),(1503,14093884498192089145375),(1504,828761849185206425),(1505,6493974569610130817105),(1506,9076870067985174544455),(1507,1261030437330010129),(1508,63473212966838806576712375464853078050),(1509,130855843790957),(1510,828750302635278469),(1511,8117513257767505510534),(1512,115458654150789),(1513,846777897297813668),(1514,13154549853),(1515,70730683680981960566825122),(1516,1121496924677243028),(1517,14610298737421724516418),(1518,120956212289669),(1519,1445724207111176252),(1520,16712032382),(1521,16711139452),(1522,153940822007828),(1523,2531609),(1524,828761849185280148),(1525,15237582613718174720022),(1526,66497856775238581375606917),(1527,1121499673590669476),(1528,1144034165945630846),(1529,154487894016080),(1530,68915560935102388437721220),(1531,8523251547150365376687),(1532,1720444882952634419),(1533,2287643984011888607240),(1534,9408708773487305965734),(1535,136902083592256),(1536,1540314091997552710),(1537,1261038134985170951),(1538,3449113),(1539,2398355975300804935697),(1540,16711868600),(1541,9224227824150620070042),(1542,11437274089914821238809),(1543,1108012517093875847),(1544,115461875736729),(1545,9187442420738211446838),(1546,819702964561322007),(1547,1955580071587468181512),(1548,1261048029516038149),(1549,153940822007830),(1550,14094073949),(1551,14093623317),(1552,15385147558008749203476),(1553,136905707937973),(1554,4686035995257544867895),(1555,136904701288617),(1556,226505905651804),(1557,16711999672),(1558,1022418282630906004),(1559,1261048030589820950),(1560,1261037034399662085),(1561,125909249327237),(1562,1540278906014556182),(1563,4611978786491718869030),(1564,118210654806169),(1565,13023964316573926596628),(1566,1139547059999424718),(1567,1148548762367180966),(1568,136901412503606),(1569,125908846542981),(1570,136904701386935),(1571,4686035998006323896349),(1572,1013430327111630998),(1573,76166901865148915283861512),(1574,1040455773166575782),(1575,1040457422433755271),(1576,1441187618913329161),(1577,628947895979257966596365402260),(1578,38388006873161902521286687),(1579,9298023808193663434908),(1580,8449437547608159715461),(1581,117659959222405),(1582,4685968442362645954608),(1583,5132071146352543551689834926194838),(1584,8302030229852285730952),(1585,631420148985217473379543826582),(1586,38388006850641155605127190),(1587,8301904129062719357064),(1588,123708548628616),(1589,139103322128532),(1590,125909249663177),(1591,1108016365720871110),(1592,1720444885033402430),(1593,8523395679379461947524),(1594,14093884498192089227295),(1595,9298194926832661831741),(1596,16711606441),(1597,11437373174605322436639),(1598,119988322814686348131360772),(1599,1261023840260128773),(1600,1585320401323122719),(1601,4686035998008270356542),(1602,1396149973036482579),(1603,1396149973036507155),(1604,1585336894333083677),(1605,9408956492909435797708),(1606,1396161518378606614),(1607,120960373399709),(1608,139102315258013),(1609,99515802632220),(1610,16644579454),(1611,38388006895662306659917849),(1612,139102650998985),(1613,120960373399685),(1614,5111721880732403774688691227771012),(1615,981897982156210240),(1616,1589840494832894014),(1617,62871559003799854209179781),(1618,9076667383459068944534),(1619,37782510824071675792039961),(1620,11437260579116945760281),(1621,136347965464671),(1622,1035945568818085929),(1623,14130629332913430413334),(1624,208924121587772),(1625,208915598762076),(1626,1711436584052072507),(1627,127008492937417),(1628,9150584977888808198276),(1629,262470492148165809933201719312),(1630,1720506457818873950),(1631,1396146124343336982),(1632,15385134053259932745778),(1633,1711436584051941421),(1634,389329884951174371177439045442866040242194),(1635,980480551227314684194674253890),(1636,4259615213975922570278424086425014243451830306),(1637,10551960975468025602070),(1638,1148544913740849353),(1639,120960709066900),(1640,14094897809210108289103),(1641,1441221708136063035),(1642,120960708944029),(1643,163423802475829896913564516356),(1644,1585320401323008017),(1645,108312969494662),(1646,4686022494356415168604),(1647,1441220604597854239),(1648,1148555359436914878),(1649,127008023060630),(1650,8117535766419792642076),(1651,136905708019893),(1652,235846922059796),(1653,9297974246605583335548),(1654,968389382095954055),(1655,1720480069539807326),(1656,14093884496543492988990),(1657,86441664383096057816621070),(1658,9298167939327006572692),(1659,579421832775745762476176982148),(1660,269902968788186869195566759980),(1661,1837529677708247086),(1662,194065480204296),(1663,1148553160413692070),(1664,122105418783587037975224354),(1665,1108012517094252719),(1666,981902380337037398),(1667,1950128466028929083),(1668,1860056473280430142),(1669,1445725307562344510),(1670,136347965202495),(1671,1148554258851373191),(1672,9408947493957323702462),(1673,238048629997628),(1674,17114792060),(1675,4686022485558174400572),(1676,38387896201692564689477661),(1677,2398355985746165415956),(1678,136352864444457),(1679,136354744303657),(1680,1585335794821480477),(1681,626468995135826796303411855517),(1682,1585381974309847132),(1683,1040449725382860936),(1684,74961333821337757129318409),(1685,136903627563189),(1686,1026936177184374916),(1687,136354073288905),(1688,139652338819167),(1689,1144052852139499615),(1690,1026920775497990185),(1691,4686035998008270356540),(1692,4686035998008135876639),(1693,1144024264971427881),(1694,119688342092277903713206338),(1695,1720444885033402462),(1696,14429618269),(1697,14429167637),(1698,126459138351134),(1699,154487894032464),(1700,1720506457818644542),(1701,1860056473481756734),(1702,3579091732646768836616),(1703,936859236700397701),(1704,110514207334535),(1705,1035953271506206761),(1706,66498484090639526938181777),(1707,70728949664524332602507421),(1708,1585335794821365789),(1709,11437445232199360462895),(1710,11437445226701466550279),(1711,28317776302989068642130713059196548773031746617348),(1712,1441187618913361937),(1713,1585320400517718047),(1714,140202431144134),(1715,1148554810150936802),(1716,14020088513050138124341),(1717,905331838540906661),(1718,1585320401457192977),(1719,12986944728738600427537),(1720,828750302635163781),(1721,564561413225786108994502443156),(1722,107764287692953),(1723,6789217058628868055173),(1724,7932928714642595979412),(1725,9297915671219567656989),(1726,1540298698834763798),(1727,3579091739247999860758),(1728,4686035998005518393373),(1729,38388006895683748747452445),(1730,4612122919274464043068),(1731,63778253305456582278062212),(1732,1035950523265114246),(1733,74357424376962982666748038),(1734,7932928701997742358663),(1735,8153897781426362400790),(1736,828750302635262087),(1737,1143967638042107934),(1738,4538335942979625869334),(1739,37782510954696409709248534),(1741,68915560935102388437680260),(1742,125909249466541),(1744,1585320400987488287),(1745,129757876101284),(1746,12618036868861838041110),(1747,129757876101316),(1748,8117472710526579810452),(1749,1035923583082487959),(1750,1121527164602982497),(1751,1040449725382860996),(1752,14765711556),(1753,125908847050953),(1755,3579091739248268337174),(1756,563003285842878486),(1757,114859759342597481028878381),(1758,14020966716625669070893),(1759,12617964804669589348377),(1760,9224480049372071608498),(1761,14765670533),(1762,7268863942938726662278),(1763,1261037034668236822),(1764,103670074941846170930438166),(1765,8449626707038980866180),(1766,3579082729299630088214),(1767,3579082729299630284831),(1768,120959769223301),(1769,5903665252851260727429),(1770,9076870067985174880457),(1771,14020097521897586565149),(1772,1040449725517054102),(1773,8449559153044570308740),(1774,7416419872881677353108),(1775,125908175888532),(1776,1040449724913057928),(1777,1139548160517439645),(1778,127008962584740),(1779,129757741654180),(1780,123708548612232),(1781,1108003719927685270),(1782,38386973864503722618839062),(1783,314466089898014497342797111321),(1784,14094540948),(1785,16711139395),(1786,2398355985748178911254),(1787,1441187619047546897),(1788,1040449725181534344),(1789,14093884498192558989367),(1790,11437553313092724842521),(1791,135254830145734),(1792,1108007568553951367),(1793,999917328669024391),(1794,136904097587335),(1795,2547999),(1796,125907571515539),(1797,7932955736241568268438),(1798,616564870247980526487073112232),(1799,139103590695076),(1800,9076766473646993891463),(1801,1261048029516054545),(1802,16711606425),(1803,115457101809195093984813111),(1805,1387141674270367764),(1807,139102315061401),(1808,139102650605721),(1809,113812943962248),(1810,193528878342238),(1811,1040442027995627655),(1812,138003609215111),(1813,28412044404934394966654998),(1814,125908846977172),(1815,968373436022988947),(1816,14765162643),(1817,7932928714642126086279),(1818,127008962543780),(1819,1071983719337238694),(1820,136903627546777),(1821,11437553318590417379350),(1822,1144037465621381325),(1823,1108007568822427783),(1826,4685968444013859700798),(1827,1396198901773951026),(1828,1540284404713676831),(1830,1441220604597878837),(1832,8523251547150365376678),(1833,8818579612809165349060),(1834,1148548762367180998),(1836,140203236311206),(1837,21103644591356310488466181658901839906),(1838,887308094182588581),(1839,1121496924677243037),(1840,4686036005155297280092),(1841,981897982155882520),(1842,99516138307731),(1843,15237433991081979469849),(1844,14020088513049064284205),(1845,999917328065290393),(1846,123709152665801),(1847,15385147558008279416877),(1848,945889557857517472536567668758),(1849,136904097587350),(1850,4612235510914549817373),(1851,31133418915280303409061913),(1852,1585336894333091871),(1853,9076766473646994022553),(1854,110514073116808),(1855,1261030437329993745),(1856,64986552030352146263359623),(1857,1139534415212748953),(1858,139103724937380),(1859,950360688592978068),(1860,12839492372788973019164),(1861,945892588104301574292467490895),(1862,125908511432852),(1863,125908242997412),(1864,262470492332655769768214151186),(1865,1585320401322975249),(1866,1400689311288770622),(1867,11474446838077608960055),(1869,14093884498193632993367),(1870,68009493813736417617322137),(1871,136904701386905),(1872,609136323133382041686701817990),(1873,828750302635261975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9dc574809b0c95 0x4841bc84390436 0x2b2c54c82928873 0x33d464e84c90106) (w 0xf640ff86c90626 0xcec1eb83db079a 0x23841bc8121067e 0x98c21e818c8993)) (q (w 0x2a661bc81210992 0xce46e28c3902cd 0x98c0c4805f1532 0x2a6626483790242) (w 0x155422480831635 0x48419c86c90626 0x13240fd88e106f2 0x132454c84391532))) (q (q (w 0xc0c401842a8873 0x13c0a744c987f6 0x192a0a7c347068a 0x15ba1a2c115132a) (w 0x2cfa401c05300ae 0xd2a470c6db0902 0x1c6a4cac40d0292 0x157a54cc6ed0bbe)) (q (w 0x11e22f0c1370bc2 0x1b142ab4479900a 0x2b2e09b8174900b 0x2ba630684d10c11) (w 0x6425e4c1f11791 0x7c45ae419183e2 0x1d5e0f8875696bb 0x1d6a003c1f1000d)))) (q (q (q (w 0x7c43b2475b83e2 0x1d7e0f8875e8ecb 0x1f123b1c1f10ec5 0x7c45b947c583e2) (w 0x1f1e0f887c696e7 0x1d823e0c1f10f81 0x7c43b6476183e2 0x9fe0f8827e8edb)) (q (w 0x33224e4c1f11391 0x7c456d4c9d83e2 0xc360f8830c95b7 0x1e2a664c1f11a01) (w 0x7c466b478b83e2 0x104e0f8841299af 0x357a63ec1f118f9 0x7c472d4d0183e2))) (q (q (w 0x21ce0f888729abf 0x17e20f8c1f10659 0x144c56d432d8b0e 0x1b8c367899e8bf3) (w 0x45c4ee4d9998f2 0x11742554d9f821a 0x17745fc8ba89b6b 0x2ba425c4e198802)) (q (w 0x1d8c3dd82369c3b 0x20c63e788308f77 0x12c3b24e419d12 0x6ac07f81d303aa) (w 0x12c0ea4e43820e 0x390c744404b83a6 0x13c425c87bf105e 0x196c304860d15d2))))) (q (q (q (q (w 0x1fe455787f10f5a 0x392e2c385fc9c87 0x2b6a727c7630f89 0x271a72bccbb05ba) (w 0x2abc72486091a82 0x1fc43fc8e4314b2 0x2c1470c80f9085a 0x177420087211492)) (q (w 0x3866538835c9a83 0x338c24083530bfd 0x344c4474e439856 0x35062008d411a27) (w 0x392615682a50d55 0x1f603e87570ee9 0x84610887630f6d 0x1d7c3e2879d1989))) (q (q (w 0x1b3c51447758ec6 0x54421479d8d9a 0x1ede5078019001e 0x3322662c7650971) (w 0x396e216843307e2 0x2e1a74cc651118d 0x8cc343840b1d2a 0x1b7c0ad85709d2b)) (q (w 0x8241914ea58a8e 0x3aa626f84a69d4f 0x16aa5ebc1fd17ad 0x8422d5c7bf105e) (w 0x84618f83210052 0x22417380a901a9 0x5363ad814c85cf 0x19223dfc36517a5)))) (q (q (q (w 0x3aae36d8243091a 0x3ab62e985cd17b5 0x3abe08e836718b1 0xd1c758c78f1479) (w 0x47c2ac4eb387f2 0x1b1c1d54eb588ba 0x4f41a34eb78d7e 0x37146ba4eb98606)) (q (w 0x35d60908d910672 0x3aee32280630c85 0x63275ec15906b9 0x2e1a75fc18b01d2) (w 0x178c5ae4ec18462 0x28b2761c71d1492 0x14fc3c64ec58e9e 0x25b23c6c6d11c0a))) (q (q (w 0x54c0c34ec78ca2 0x36ac1ad4ec98222 0x36ac1ac4ecb86b2 0x2fd2652c30f194a) (w 0x47c6334bf59516 0x36ae74e843898cf 0x158a74ec13d13c1 0x1d9423c4ecd827a)) (q (w 0xd842348c0088f3 0x28c46f188f09803 0x3b3e101862c91e3 0x3b461a486b31b7d) (w 0x18aa769c8bb0f6d 0xa1c72ec62d1cba 0x202276ac6630cbe 0x119401f4ed78a76)))))) (q (q (q (q (q (w 0x50c2af403f814e 0x3b6e02f824a9db3 0x6226bcc36d1af1 0x283a76ec1530222) (w 0x198445d8edf8e9a 0x5640c54ee18cc6 0x3b867708a2c9dc7 0x3b9601d80eb0895)) (q (w 0x1362ea813d0099 0x3b9e2ea8dc90ac5 0x61408b810d0895 0xd9c5e04ee983b2) (w 0x32346df4eeb861e 0xef41dd88f0991b 0x23c61d6865f0cca 0x83a6dfc0610929))) (q (q (w 0xb1456d420f8052 0x3bbe39c8a2c9ddb 0x1f1a778c3731811 0x28fa779c3af0772) (w 0x3bd652c8a85149a 0x245255bcab70855 0x262447884c9026a 0x3b144dd89a305aa)) (q (w 0x28040268ede922b 0x268c48a837f1812 0x28d44dd82d518f2 0x24567628a2d1dde) (w 0xce438a81bb07d5 0x48454a8269031a 0x3b141488287126a 0xe2437186bd0d76)))) (q (q (q (w 0x37ec2f281f09def 0xc0c4ec86570dce 0x7c43a08a3083e3 0x52c5428af514c6) (w 0x13243f887f30286 0x3bdc4c488f10856 0x31e450089a307f6 0x3b144dd82d51812)) (q (w 0x28b448a88cb0712 0x268a0f8ceef146a 0x2802264c3fb18f2 0x283c02686578a7e) (w 0x12b2478c6cb0e9a 0x232c4f88915812e 0x1dbc026846908da 0x1aa43688a0f1402))) (q (q (w 0x26ec16a86e30e9a 0x1dbe7708a231d8a 0x288c4ecc6511435 0x23c24f8c96d1dc2) (w 0xcac1c088cb0dc2 0x27c43168ed50ede 0x198c32f86650462 0x3b8451189bb05aa)) (q (w 0x3b1414382ff12da 0x3b544ec4287851a 0xda44b68ee11446 0x1b4c37182871346) (w 0x7c60f882871346 0x2b6a143c207063d 0xbfe1d9828d8782 0x28d20f8c1f11459))))) (q (q (q (q (w 0xcda0f8c1f11dde 0x18c708476f8d7a 0x2766031849091e3 0x27c6331865f0c59) (w 0x1c82507cb231d71 0xfec6e48a771292 0x2e32591c5d5027a 0x37ec2a9888d0b36)) (q (w 0x1b8c09089a30d76 0x144451889bb1c2a 0x7c43a787410d56 0x28042ea865f0cc2) (w 0x197e39c8a351812 0x25b418f820304e1 0x223c11582310ee2 0x7c46fd8303176e))) (q (q (w 0x38544d141f1877a 0x302450085d503e2 0x1d04518874f1376 0x198c33088bb1446) (w 0x197c4c48739146a 0x8c45db8be083e3 0xe044d1896d1312 0x288c0f883750712)) (q (w 0x26ec33186611176 0x3b7c3a08a310e9e 0x29dc31c8b4683e3 0x2c8c2ea8dc91dce) (w 0x3b7c32fc13d07f6 0x1b4451189a31402 0x1b9c37186cf0da6 0x1d3c4dd8739146a)))) (q (q (q (w 0x7c446587411462 0x25b432f81bc968f 0x26ec1b4837f1346 0x2d1c0f888cb0e9e) (w 0x288c3a08a310dce 0x28d433186611176 0xdcc763496d8e72 0x2d1c32f89a3171b)) (q (w 0x288c0f888cb0dce 0x1ce451a86631176 0x26ec3a08a310cc2 0x30746124be18e9e) (w 0xa4614889a30636 0xa4218dc59d16b9 0x280429f86cb171a 0x25b44c483bd17c2))) (q (q (w 0x2d1c37086650c42 0x22ec51189bb1462 0x1ce43a08a350cc6 0x195a148c6610e9e) (w 0xcac4d186cb0cbe 0x1d3c4dd866506d2 0x2d1c37081f11196 0x288c3a08a310dce)) (q (w 0x1ce451a86611176 0xa4450d89f10cc6 0x132418187d883e3 0x3b541de83731346) (w 0x27c410181f11312 0x1d3c4dd82911436 0x28d45a387411462 0x15420f8cedf0e72))))))) (q (q (q (q (q (q (w 0x46c2e4429188ce 0x61a264c5510aaa 0x1dac21946578236 0x198e53b89488cc3) (w 0x4f46fd866594ea 0x1fc0c546e187f6 0x232e104831e8ed7 0x32924a4c5d51d99)) (q (w 0xc1418f496d86c6 0x1764342871a9313 0x26ee3b088589347 0x1f2a4f8ccc90865) (w 0xb84039806d0eb6 0x206e1fa881a9403 0x1d7a50dc0710ec5 0x1d92511c7c1045e))) (q (q (w 0x123a518c1310276 0xc141cd4a3580c2 0x1240238ed08737 0xfd43e24b47827a) (w 0x48c6214b8d87fe 0x3076115834a97c3 0x175c0a48a77125d 0x32962d18cd89887)) (q (w 0x42266cc14b0ebd 0xc7a084c7570f12 0x1dc42158b8704aa 0x1e423c4c7fb0fca) (w 0x2b6a0a7c14f000e 0x195a3c8c7ed0a2a 0x7c45164e1183b6 0x157427a8d3e83e3)))) (q (q (q (w 0x19ac38245e58bca 0x1b7436c8a28945b 0xeec1934ec586ba 0x82c1934ec78412) (w 0xf045164ecd8772 0x3b5629884a49da3 0x17fa76fc0851031 0x7c462f4d499a92)) (q (w 0x3b86124864898bf 0x1adc3728cef06b5 0x10640fe829299df 0x7c41ad835d082e) (w 0x233c1b389a69ddf 0x8141dc83269def 0x101e37784069df3 0x29ba77dc6ed0971))) (q (q (w 0x29be1048303040a 0x3bf6347861d1ca9 0x18c277fc36d030d 0xed44c44f018ce2) (w 0xfcc1fe87c09313 0x2fe16180be9e07 0xd62782c379067d 0xc9a783c1ff03fa)) (q (w 0x1d921e2c205078a 0x187467f4f09860e 0x55440c4cff8daa 0x32160a18c849e17) (w 0x10b2786c67d0445 0x7c414941b18362 0x2d60f880b48527 0xf52433c1f110cd))))) (q (q (q (q (w 0x7c41ef43d583e2 0x5e60f8817887bf 0x2bca1e7c1f1079d 0x7c457d4af383e2) (w 0x2dd60f88b7495f7 0x26b2631c1f118c5 0x7c400749ad83e2 0x560f88014801f)) (q (w 0x355a00cc1f10031 0x7c41744d5783e2 0x33de0f88cf685d3 0x348a706c1f11c19) (w 0x7c41734d2383e2 0x7c60f88bd685cf 0x5360fc80e10299 0x1f125ebc00f10c1))) (q (q (w 0x1a3c72a4f0f87ee 0x3c00c882c9cab 0x3c4e00c88189e23 0x3c00c80151065) (w 0x6400a8bd69e2b 0x3c5e33a862c97af 0x643f74f19842e 0xef43864f1b801e)) (q (w 0x3c7e357831e9e3b 0x3c4e00780151e25 0xc7c10882970855 0xebc1dc87c48423) (w 0x3c8e1e188d89e43 0x158278fcf1f0e0d 0x7ec19d4f2588de 0x76444a4f2783fe)))) (q (q (q (w 0xbec13b4f2991a6 0x3cb607881c29e57 0xa4a797c06902e9 0x3cc613982e505de) (w 0x3c92799c1371b8d 0x86c3df4f25828e 0x6400a801a8f7f 0x1ba42c24f35801e)) (q (w 0x3c2e78589a68b0b 0x3cde1dc820b063d 0x3c4278dc0151e35 0x105c1494f11802a) (w 0xafe15f82369e73 0xc7a79cc4191e71 0x3a843244f3b853e 0x318e4718c629d43))) (q (q (w 0xc3c5f48eef18a5 0x319609b8c649e7b 0xd0a79fc6a904ed 0x3caa7a0c33916ea) (w 0x1a4c3224f2b8132 0x16c62d888bc9e87 0x5c25d3c2e5174d 0x1544ee4f45827a)) (q (w 0x3d260ef843e9e8f 0x3d2e3a783c31381 0x3d3604780831031 0x46608c83df067d) (w 0xcfc18882130525 0x2e3a7a7c3df0672 0x16fc2d84f5188e2 0x19cc22b86308b63)))))) (q (q (q (q (q (w 0xa4c0f88f428b7f 0x12bc27d849483e3 0x1a0c2ff4f538956 0x3d5e34b848e9eab) (w 0x3d6610e845f0c61 0x3d6e3fd87710421 0x10ca7aec6b90c5d 0x5c2558c60f1562)) (q (w 0x2d642254f5f97ce 0x3d8e16482509ec3 0x3c0a4ddc9bb0cdd 0x7f41384f658ebe) (w 0x11c46624f6783f6 0x11a47aa4f6988ea 0x3dae16c8c5c9eab 0x245a787c3f11e1d))) (q (q (w 0x4dc0b84f6d8bae 0x32f665e88ba9edf 0x2ee2537c20714dd 0x1914321822b08d2) (w 0x3dc634885fe9773 0x2602537ca6f0645 0x3c343174f738e9a 0x52448b4f0d8c56)) (q (w 0x3dde32a8a1c9eeb 0x18ba7bcc08513b9 0x19227bdc45f0442 0x26c5814f7d80be) (w 0x18c450e4937926e 0x3dfe23e85fe9607 0x30527c0c137122d 0x2f9c1934c15827a)))) (q (q (q (w 0x3dc623e8f709f07 0x2fc233dc4570cf5 0x38627c2c68f0d22 0x2447bc4e198dba) (w 0x37563488dd49ef3 0x10b47c3cafd17f1 0x18b27c4c3fb16b6 0x1c5a152ce5d054a)) (q (w 0x3d522dbc6f30b6e 0xfd45ae4f558456 0x2e827c5c71f0e36 0x8ac2ff4ba188da) (w 0x1bd468182929f1b 0x19445144f8f8d7e 0x1afc3728cbc9f23 0x3e4e3f38b8c997b))) (q (q (w 0x35327cac06b02e9 0x399c3c94f9780f6 0x1a6634c8b769f33 0x2fb27cdc205063d) (w 0x3e1c5d44117822e 0x3abe1878eae97db 0x340a6d5c3791b55 0x14e42f04d038dba)) (q (w 0x11e622184788bc3 0xb9a7a7cf271e9d 0x110c7b442e7801a 0x33be3618cee9ed3) (w 0x2f227a0cf271e81 0x1b242a94bc9896e 0xf8c09285c50672 0xb9e0f182e69f0f))))) (q (q (q (q (w 0x2c1a6e6c1371b99 0x2cf453f4b0780f6 0x1adc36183609f3b 0x28d62828a348d87) (w 0x3a7cfc0850959 0x1e4a28fc5270a3e 0x81c1914527964a 0x2fb65f6842c964b)) (q (w 0xc3c7578be918c5 0x359a631c94d06ce 0xd2a757c61d0d2e 0x2d1c0ba4fa1967a) (w 0x1fd452d8a59180a 0x1b1c1ad4b478fe2 0xfbc3904fa38d72 0x17fc363868306c2))) (q (q (w 0x157c234812b0c92 0x1b7452c8a851706 0x1a3c61f4fa58baa 0x30fe0fe820112aa) (w 0x5400c800f089d 0x3ea65f18a389f4f 0x4dc7d5c741122d 0x3eaa7d6c5d50abe)) (q (w 0x3eb4414879b1ede 0x3eb63a08a109f57 0x39fc5748cbb0c19 0x2a143cc8aaf19a2) (w 0x82419187d10fae 0x28ac4c5896f143a 0x1ab422285390e82 0x3eae2ea8fab0d66)))) (q (q (q (w 0xeec7d7cd41122d 0x3ea424b8faa9f63 0x3eb27d5c6ff0e6a 0x3eae7d58fad8e8e) (w 0x23327d9c7411299 0x4dc0e04fb58e82 0x3eac7da4fb79ede 0x1c6c6688b529f57)) (q (w 0x223c57484b7149a 0x2d4e22286ad108a 0x3ee63a08d1f12dd 0x305a7ddc6551411) (w 0x284260bc07b0412 0x3eac7dc4fbd8e8e 0x3efe32a88be9f57 0x5c27e0c7411349))) (q (q (w 0x3d7c1914fc38382 0x3f1618381311ebf 0x3f0a7e3ccd11791 0x5c27e1c53b0262) (w 0x8344394a4f949e 0x10b2439cecd064e 0xe46d44ecd971a 0x18ac78682ad0e22)) (q (w 0x3e4a6d4c45b16c6 0x3e5c3908ae90a26 0x1e4c54285d51532 0x1ec0bb879b108a) (w 0x2a640fa8f969533 0x1cd41528a390baa 0x276c515861d0ce2 0x5dc3ca8af51df2)))))))) (q (q (q (q (q (q (q (w 0x3ef455589f300f6 0x25ba0facfab0e82 0x262a0fac1f50e82 0x3ed40fa82a58e82) (w 0x2a6622a8c9e83eb 0x2aae089854315d9 0x5c2786c6551369 0x4dc3068f9386be)) (q (w 0xe42ac4fab8bae 0x3f262328c331f6b 0x7d47e5c7491379 0x7f41ae41f58e82) (w 0x3a2c3064fcd83fe 0x110c2228b829d17 0x3bb627a8eec9f9f 0x3f460538123038d))) (q (q (w 0x3f4e56e85e71af9 0x2d4a457c6dd115d 0x28e42ea855f0a72 0x9fc20a4b53937a) (w 0x296439a8b5284ff 0x3e040b887930f36 0x30f220ac6330e82 0xb2c1494c3d8b66)) (q (w 0x105463c8a108597 0x2fb220acfc103ea 0x123c2ff4fc18802 0x1d243a384149fab) (w 0x187410e8c32882b 0x17fc5388c009faf 0x293438d83ef0d06 0x1b742ea8fa50d5a)))) (q (q (q (w 0x21ca600ca8514b2 0xefc3e24fa59e42 0x11547884fd98762 0x3f7618283209fb7) (w 0xfbc32686c71ca1 0x2af452684690d06 0x2964542855f0ac6 0x2f142ae4fdf8dba)) (q (w 0x2f163908a4d0d06 0x105445b8c791199 0x14ec3dd41f583ea 0x27847aa8abc882b) (w 0x44c4304f559292 0x3f8e08989dc9fc3 0x10527f2c7431379 0x399c4f0855f0816))) (q (q (w 0x4f41a0800314b2 0x3f9e39a8a38882b 0xee419382970865 0x3fae7a281f49fd3) (w 0x1e4c52d8e3b1fcd 0x3fb60fa813d1fd6 0x38ec7d4c6ff1f51 0x296c7f68733027a)) (q (w 0x3fae0fa8feb0f26 0x4f452c8a851ea9 0x1e4c0b84f558baa 0x3f944d98a9b1eaa) (w 0x7d409e86ff1fd6 0x1f94447871e9fcb 0x3d147aa87929fd7 0x1d1454d874b1422))))) (q (q (q (q (w 0x7d437f8fe5084e 0x1d2e1fc8a0e8e8b 0x1e4c7aa8733131d 0x262c3a1898102e2) (w 0x7d60fa813d0e8a 0x10142af853b14dd 0x8bc1a080030baa 0x2332117c3030692)) (q (w 0x1442b141f583ea 0x7d63a081f480a3 0x245a3a1c6551189 0x1b142a947458bce) (w 0x5400c844894df 0x3f9623284610996 0x111622184450ab9 0x2af44e484f510bd))) (q (q (w 0x11bc528485f8ac6 0x2a147e94fed80da 0x1a7438b4fef94b2 0x1b147a1864507aa) (w 0x23cc2e28aed0d82 0x3fc636e8241129a 0x2692024c04908f1 0x3fc608180f91fe2)) (q (w 0x245c09b81c11595 0x27cc2a9807b0a6e 0x1ac23c41c18b8a 0x2af43cd84f502ea) (w 0x29645428b530ac6 0x3a2223cc5d50e32 0x1d5c40a882f0966 0x2f1c304860d00d6)))) (q (q (q (w 0x11e43c9883b02ea 0x3e044ed85d50dfe 0x23cc4b781c1092e 0x41408180f90c66) (w 0x3ef47f885d501fa 0x3e520e0c74903ea 0x4ec7f641f58276 0x157c1628a4c88f3)) (q (w 0x262a417c85f157a 0x4f473841c18382 0x1f94413888f1f7a 0x4f44de8e3b0fc6) (w 0x7063a481c11316 0x4f44f080510829 0x1754614405194b2 0x1504265844a882b))) (q (q (w 0x121422e84550a86 0x12b4257855308fa 0x303c0fe844c90bf 0x127c36285430c92) (w 0x217c2a985590066 0x2cf458840338d9e 0x17541fd8e3b1b92 0x2964542882e90bf)) (q (w 0x7063a081c0905f 0x10cc21683f51991 0x15842e98048949b 0x7047f340498abe) (w 0x351c0ba41c18e82 0x30a629c855e96a7 0x7e40844d478bbe 0x1d7c0a389c88213)))))) (q (q (q (q (q (w 0x3a2629d8ed89ce3 0x2ba43068c89198d 0x3b660e088cc998f 0x4240a6853b0abd) (w 0x3b663a08ed8829b 0x192060c0370181 0x196245864d0a1a 0x190a286c3bb1d65)) (q (w 0x13fc00a4f9589fe 0x1f1c67d44dd89ba 0x219e79c886689ff 0x232a67dc31706c1) (w 0x1af45fa4ab7956e 0x2d546ef4bf58d76 0x25da5aac67108b6 0x15427f6c3870702))) (q (q (w 0x3fce2d98ff18a82 0x3edc3ca8af5151d 0x386a547c1031e66 0x158a799c17117ce) (w 0x18d652c89e10c6a 0x2bde0818af702e1 0xc827dbc303027a 0x1e4c57a8a5914ee)) (q (w 0x194c4f94ff58f2a 0x3fe63288a1c9fef 0x40c7facff502e1 0x5245d78a7e9ff7) (w 0x2ebc4974ffd881a 0x2f1a497c3030292 0x29646214baf827a 0x1dc4f94c4394b6)))) (q (q (q (w 0xeec46e4fff914a 0x38c47d50019322 0x1f44753430b8616 0x40163598b82a007) (w 0x296c52c822f1ccd 0x8be3ca879315ea 0x40c7c1cf8302ed 0xeec57b50078776)) (q (w 0x8bc5834af78606 0x22a2117c13d0baa 0x21a44a34b0780ee 0x1ec56550098402) (w 0x1484256500b93e6 0x3cce09e8f32a01b 0x3fd27fec5e71ff9 0x3a4094500f826e))) (q (q (w 0x6960d281c4a023 0x404e73387931595 0x113280ac209200d 0x3e647b750178996) (w 0x179c8094f9987f2 0x11a4646501387f6 0x1e4c2ff8a5b14b2 0x4f45fd81750456)) (q (w 0x182428b8eac991b 0x406e3f38cc8a033 0x183a80ecfd91cb5 0x10c280fc5170b4a) (w 0x40741fb902185ae 0x408e09288aaa03b 0x52453a86631621 0x20ec2234663881a))))) (q (q (q (q (w 0x40861ff90209623 0x3c00c844f0c55 0x40963388fe5002a 0x12ba744ce890211) (w 0xbcc4915027812e 0x198e2f3866285e7 0x39c64e481411ce1 0x35d2418c8310b59)) (q (w 0x1c4518502986f2 0x31fe0388c7ea057 0x3a2a816c0711861 0x28ca745ca8514b2) (w 0x208c5c1502f896e 0x183466884ed1116 0xb6c21950318baa 0x376c2a85033877e))) (q (q (w 0x1c6c162868aa06b 0x40de28b84b88d17 0x42281cc40f0e41 0x50c66c503b8052) (w 0x40f6023875e99b3 0x1d926e3c13d1b8d 0x12a281fc10501fa 0x30c43b144a988b6)) (q (w 0x150c08a8552a083 0x7ec1008b62a087 0x179c3568a3ea08b 0x28fe5428a5915ba) (w 0x12927ecc97b1fb1 0x10b2823c4af00ae 0x33646ae50498776 0xfc478787c10ec6)))) (q (q (q (w 0x3576093883899b3 0x412e2908529001d 0x413609d84750ac5 0x12ba5a2c53b1689) (w 0x105c605504f84d6 0x25ec60c8762882f 0x30663a08fca9817 0x2882828c6511369)) (q (w 0x1f62829ca290ca2 0x194c4cb50558776 0x416609e885ea0af 0xb843e4c7610f91) (w 0x194c32a8a16a0b7 0x41763278a1c942f 0x154a82fc13d1dcd 0x29e435d8ac90e2a))) (q (q (w 0x35f2830c1210702 0x175409e865f1b92 0x27a432a89648cbf 0xfec4ac4d7d9412) (w 0x1adc7c7506392e6 0x1bbc202871e9f1f 0x1db41d7831ea0cb 0x8dc3dd87b9041a)) (q (w 0x32141a3814b1e6e 0xc0c3f28771170e 0x419e0ac8ab8846f 0x2eca834c5f11695) (w 0x1ce4519506b877a 0x41be6b2904aa0db 0x3162838c3691855 0x41b45154c59824e))))))) (q (q (q (q (q (q (w 0x261c6b489b8a0db 0x41d63488c6ea0e7 0x1122835c40120d5 0x1d34515507785d6) (w 0x41ee2ee8912a0f3 0x34ae5158d2b13fd 0x35a44dc836f1811 0x28bc25b888914c6)) (q (w 0x261c32e86590e82 0x34ac83dca2b20f6 0x27fc8369079141a 0x3a9424a4d2b9342) (w 0xbc2618587098e 0x129425785c900ae 0x1b143528ddf0aa2 0x2d8c2df86310402))) (q (q (w 0x1722836c45b1bca 0x1b142a0862b0ce6 0x41e622d8ddf0ab2 0x12ec294869b1c91) (w 0x64c1b0507d8502 0xa0433a8da7049e 0x88c008831701d2 0xe2c83680390252)) (q (w 0x41e422d87390dc6 0xe433a8222a0db 0x1ae47ae907f8c56 0x41b683c845b20da) (w 0x162c73988d50929 0x15442e484c30b0e 0x112c2a180e901da 0x1294257809300ae)))) (q (q (q (w 0x41e422d86a50ce6 0x15c2840d0450e9a 0x14a400c84950b0e 0x3a425584af09f6) (w 0x1544094826b0022 0x1b1410d86e30b02 0x369c31586310d72 0x41e422d90811eb2)) (q (w 0x29844814f598e9a 0x21bc80089bf1382 0x2efc4bf5001864e 0x263c4c68b5111fe) (w 0x20ec3b88a852002 0x2efe698860b108a 0x8c4181886f169d 0x266c50a89b31302))) (q (q (w 0x2efc5848a0b1426 0x12ac25784830a22 0xdd40888181089e 0xccc2cd906d02d2) (w 0x80c01c86e30aa2 0x18ac31886b90d8a 0x116c3a787391b4e 0x3d643a6907901f2)) (q (w 0x24644378d409613 0x2d425dfc9bf17c6 0x5a41c38977101a 0x236c4c68f730702) (w 0x8b4511480d8702 0x2e1e3758b871447 0x1d7c5ed85a10211 0x1d344744f5983f2))))) (q (q (q (q (w 0x1d5c0a2834aa003 0x19bc3de88591446 0x35a438384d90356 0x296c07f8107170e) (w 0x81410490490fe2 0x2ea465883030fb2 0x41243f98a630606 0x21663a68a128eaf)) (q (w 0x2d6c3de82051445 0x6ac0d887f10fb2 0x309408380ff0606 0x1ce450a8ba90dce) (w 0x400442c874d141a 0xc0c437816903f2 0x1d344b247bd901a 0x1d723dec3890f7a))) (q (q (w 0x1ef41fd8b878e72 0x1ef43a6899a8f7b 0x350462047bd86ea 0x1d5a800c86f1202) (w 0x309448d897307f2 0x350447b47578b4e 0x1ce45df875711a6 0xe1c0b481f92002)) (q (w 0x203443783750712 0x136c05147578f7a 0x288c63e83488147 0x136e18180fd020a) (w 0x191432180630495 0x68614781a08f7b 0x288e0ff82010d95 0xd820d0c0170341)))) (q (q (q (w 0x193c4f94bbf80c6 0x17bc23d856ca003 0x112467b8ed4a0db 0x3b5600a8019001e) (w 0x193273dc6df1cf5 0x193636d856d0d8a 0x41e627d80150921 0x6dc1e183cb0825)) (q (w 0x183c22385d509aa 0x1e6c3d288450c12 0x104e2d281710f2a 0x15bc2b9858f0bf9) (w 0x163e1e48fb689ab 0x1e960ae815b0891 0x5c2002c3c90009 0x1d94010c1750042))) (q (q (w 0x1fd452d8c05190e 0x381c63d4fb78fe2 0x33ce021804719e6 0xc2c01081750f16) (w 0x175c6218f990f26 0x3243064e07827a 0x399c3c9883b02ea 0x40f40ba5081827a)) (q (w 0x1e6c643834b0042 0x12e465288450fca 0x1f043e390810ba6 0x10c41e083b305b2) (w 0x40f609e8db9085a 0x5d465280471989 0x321c1a585d30042 0x296c7338c05155e)))))) (q (q (q (q (q (w 0x40f43f887f50ff2 0x1f02662c13d1b72 0xbd406e503d996a 0x1b3c63742f58a66) (w 0x15542c485c898df 0x25c44a50818ab2 0x33fa44ac18d1212 0x1542841cefd00c6)) (q (w 0x3e6a842cfe50b72 0x1b246f84f9b878e 0x536744814ca10f 0x3a261108c2d1865) (w 0x32ea844c59d0971 0x56c07b508b85b2 0x15b2846c547062e 0x2072847c6bd0d92))) (q (q (w 0x4246341868f0e3a 0xeb41e18ac70671 0xeec6a05093863a 0x425e1de8d40a12b) (w 0x42662eb85a71745 0x192284dc1bd12c5 0x120484ec1fd0402 0x2f5a84fc93b0db6)) (q (w 0x41da850c5f50be6 0x1b6c0f984a511e2 0xef43ec50778902 0x428e18182090fb3) (w 0xbe47b350a587f6 0x429e3a089509ecf 0x24fa854c651101d 0x25544838d410e9a)))) (q (q (q (w 0x29e443083bd0e72 0x3400b88130da2 0xa43dd50ab8026 0x95415b804f01c2) (w 0x10ac71d8b7f0642 0x223c3fd87e50ee2 0xfec1818bb72122 0x24c4009800d002e)) (q (w 0x9564a383bd0dce 0x429a3ddc3811781 0x108c7835091a156 0x5c41686d306ea) (w 0xa3c1448013001a 0x1fbc85289508513 0x3400b89370e82 0x19443f744238026))) (q (q (w 0x5c32784230712 0x1eea211c013001a 0xa223ddc1fb03fe 0x218440989550846) (w 0x5c00680130f76 0x9544a844238e72 0x191480489551f66 0x7f4100894d0d9e)) (q (w 0x108c8048289128e 0x25343dd88611026 0x95600b800d0026 0x1b3c211c69d0c89) (w 0x8040fd862d03fa 0xc0c1188b5a926f 0x1ce441687ef12aa 0x3400b8e150b02))))) (q (q (q (q (w 0x19c44a883bd0026 0x251e10081fb0c5a 0x321476082350421 0x1fec3f28771172a) (w 0x1b9c18187051106 0x1b344aa828907f6 0xef449b8833128e 0x18b4333867112a2)) (q (w 0x8040fd82551286 0x424449d88131262 0x4c4a687bb10c2 0x8464588017001a) (w 0x8040fe80131d41 0xa2641b85ea84ab 0x17ae10081fb0c59 0x5644eb8d890ae5))) (q (q (w 0x119a3ddc53f0dbe 0xfe45d448379be2 0x24c65938b369163 0x24de108874f1299) (w 0x21c24a1c4fb0921 0x181a438c92306f2 0x4941f549478bb6 0xcf2179c2f30676)) (q (w 0x10c2593c9231926 0x15623c7c3470f1e 0x17bc6ff4c858b7a 0x7fc14182f29927) (w 0xa0e491828f03f6 0xeb41de83c3164d 0x7fe0fd801303fe 0x37d2179c5bd19a9)))) (q (q (q (w 0x2b6a593c303077a 0x36262d1859d0ba6 0x3802750c6cf05a1 0x17b47004f078bde) (w 0x42463568560a013 0x1552852c6631471 0x17c5fe50a7823e 0x42ae1878363148e)) (q (w 0x42b6087811d1055 0x42be0a881551055 0x20aa858c1210671 0x1d6a859c083011e) (w 0x1414355475b81fa 0x298c58f88caa16b 0x298c78f4b1f95ea 0xfc46c44f1f95ea))) (q (q (w 0x10b4307860d0572 0x8247e24d898866 0x17ec28750b781fa 0x42e656486e28bf7) (w 0x1aec37150bb8702 0xf485fc555217b 0xcbc1c08d9b2183 0x194c4fb4d9ba176)) (q (w 0x28a485e8ddf2177 0x25cc1c08d9b1856 0x42f685e85529b37 0x3cac145805f04a1) (w 0x185c0dd83eb03da 0x119c4428ddd1b56 0x2b2454a8c111be2 0x30ac3718e150d76))))))))) (q (q (q (q (q (q (q (q (w 0x20dc60846178702 0x8641098616906f 0x2b648308d9b0436 0x19a472b4617931e) (w 0x174c3868cb507ee 0x36f421684331b12 0x1fec31a8aaf10fe 0x2144423884f109a)) (q (w 0xd2c11a8fb6908f 0x1f9c25c8f0f085a 0x4f452d86350ba6 0xfdc2778e56909b) (w 0x10cc6c48cb50c12 0x1fc443b883b085a 0x188c3358669109a 0x28544e08db9108e))) (q (q (w 0x125c51d874d0e9e 0x4f42cd871508a2 0x154c2aa8d2d075a 0x1aec5678ac91352) (w 0x278c51986e318f2 0xdfc6158a290c36 0x330c42648479442 0x1e4c15c841314c6)) (q (w 0x36e45368d1b0f2a 0x27042d381710786 0x1d343a7813d142a 0x31e45f18acf1352) (w 0x28a44f18a330dc6 0x3e409288f71856 0x8641bf8203108e 0x193c51044138436)))) (q (q (q (w 0x21363a789c0908f 0x185c4688413131d 0x30ac51c44139472 0x19544b9484f8662) (w 0x42fc6b590ba90a3 0xaa4198833512e6 0xcc651c884f1452 0xcd62e9846b14a1)) (q (w 0x213e28b85a30c1d 0x407243fc07b16a5 0x300c010878b0ec6 0x3e643f887930616) (w 0x278c51985d71cce 0x121c83a4ad9826a 0x8c47f28a2916a7 0x1ec3658bfb0b16))) (q (q (w 0x3a342aa89f70c4e 0x2b3c0de8ae70a7e 0x4d44e68ad9140e 0xcac4b9861711a2) (w 0x26a41bd89c10666 0x12b2313c98f06d2 0x1bfc5f14ad980ce 0x189e313891a9807)) (q (w 0x1c1a661c79d0dc5 0x2f8c35785a71e96 0x296c66182310692 0x23dc3ca879314c6) (w 0x42e407c812502e2 0x25cc51c898f027a 0x366e6048a069987 0x366c6618ad31351))))) (q (q (q (q (w 0x104c198862711a2 0xcc651c898f0c2e 0x1d72209c6530f39 0x89a198ca390662) (w 0x185e2ac8e2d007a 0x89c22d8ddb1b65 0x28a30bc6170072 0x2c243bb8227003a)) (q (w 0x199c16b83970ec2 0x10cc819842d0dfe 0x28cc5f18f1d11de 0x2bd43f98973063a) (w 0x6dc0d987711106 0x80c19387d715ae 0x234447b81030776 0x189e223891a872f))) (q (q (w 0x11ec0858d4f044d 0x22a42998627140e 0x3c7c3f9883d11de 0x170c51d8bf1077a) (w 0x21341cb85c50b6a 0x28544b9831d0406 0x2fc21cbc59b0e9a 0x170c2b98e730a06)) (q (w 0x5d447b812b0b6a 0x2134313c53f200e 0x1dde369807b0f2a 0x3c7a661c84d1471) (w 0x23dc2e28a3b077a 0x1ddc6618d9ba00e 0x25cc03d859b0406 0x28e4468839713ee)))) (q (q (q (w 0x366e2cd8d9a8eef 0x25cc03d82031986 0x28e4468839713ee 0x1d7c80c860e9987) (w 0x5d461880fd0276 0x330c3ca883d02ee 0x278c5198777140e 0x27dc4b9807b0b36)) (q (w 0x1d3450a88d1072e 0x4f450347779472 0x366c3ca862702ea 0x1ddc4d48413109a) (w 0x80c1cb89f700f6 0xe5e51c88d112e6 0x376a209c03d1f69 0x69447b462788b6))) (q (q (w 0x15343a789c1200e 0x69646885430a82 0x21343bbc3bd1f05 0x40d40d2855301f2) (w 0x27dc03d87411476 0x185c14282a90556 0xe5c20982270446 0x23444b9831d0406)) (q (w 0x140406a41a59472 0x20f206ac1df01ba 0x2f9c0ba43979e3e 0x18aa4f1c13d16fe) (w 0x47c8604be78ce6 0x189e3138dde9987 0x1ae4315845b2175 0x28a411182ad0dc6)))))) (q (q (q (q (q (w 0x25cc66182271856 0x1f645f14cc3863a 0x246c4d48303139a 0xdd43a789c10406) (w 0x412c2574cc39986 0x36ae70a89a89b37 0x69651c8cc30349 0x26a418189cd0fb1)) (q (w 0x38b648d891d1987 0x387c0a4850d11ed 0x160418186bb159e 0x28ec70a891b1352) (w 0x28e442682031c5a 0x3e47af450d834a 0x220c84887029c5b 0x3cae3e8877114b2))) (q (q (w 0x3d2e2e98513171d 0x1b411a852702e9 0x215c15e863a8a4f 0x25043f0878f0d62) (w 0x4f41198d5b07ee 0xf401c85548f1f 0x38b42a947e18a7e 0x182431a883a9283)) (q (w 0x38b42cd89409c5b 0x34c44d48c150606 0x1b443698acf0f3a 0x285437188d10d76) (w 0x250610183850ea2 0x246c1018c791985 0x3ea451d89411382 0xcc428681a51472)))) (q (q (q (w 0x3bbc18a8292834b 0x161c2818fe48663 0x1b6c29f8c730ae6 0x190c284856c8a1b) (w 0x16d447b49418db6 0x1b40278174982b 0x38b67be82d09987 0x170c2da80d5001d)) (q (w 0x170c2da800e81ab 0x1b6c2438b349ebf 0x3a407881be966b 0x40c1e48326837f) (w 0x3662a180d89efb 0x1f2617083f10f91 0x1f2c09d8f2f05c1 0xae43e2876d0ec6))) (q (q (w 0x18623e5c433085a 0x18220f0c5bd03c2 0x3ea65578f2f9a62 0x272a740c36d1d01) (w 0x11748534fb58bda 0x406608d88f69f6f 0x28ea80ec5b50aa5 0xef41dd88f71c3e)) (q (w 0x377c362862ea06b 0x46c642506188b6 0x1e744208c6e990b 0x3b422548418c3a) (w 0x40c5d450918072 0x13dc38e50a78606 0x13c5428f591bf6 0x16a43f8802901fe))))) (q (q (q (q (w 0x10b43ec8ba91bea 0x1b9c1818b5b184a 0x42fe1e183fb214e 0x1722860c1530ae5) (w 0x34da861c4bb0986 0x365466e4d378baa 0x33dc23d800ea18b 0x13f426f8bd699ef)) (q (w 0x2b1c2a950c78b0e 0x37ea864c59b0b4e 0x2d445bcc9e516f2 0x2d7a865c1691fda) (w 0x43361e18b5f8802 0x2bfa449c8931765 0x54c4304aff85be 0x18443050cf82ae))) (q (q (w 0x434636285431c5a 0x20362d985b51019 0x20345eb847d2019 0x43446f88d2d0aa6) (w 0x1c2436786e302fe 0x377c51a480d9726 0x36b430e90d11c5a 0x26045c990cf101a)) (q (w 0x203638486cf0e9a 0x11744c1865512f9 0x1c244ab855508ca 0x137c2574a35901a) (w 0x2f5c24784631d6a 0x150471688bb0a0a 0x5fc51a86c50a7e 0x1d344c086e31c2a)))) (q (q (q (w 0x203400487090d9e 0x28d6539860a901b 0x26125c9c4951d51 0x399c5884ea98c9e) (w 0x399e3a0898c9623 0x43464bf866311fd 0x2f5a869c0090251 0x23e2296c5230a5a)) (q (w 0x2dec30350d5891a 0x435e3a7898a96f7 0x4f4332c6651491 0x165c37e50d98baa) (w 0x3da2cbc3a70d96 0x69c56350db8632 0x15c42c886caa1bb 0x1b2a86fc0e901da))) (q (q (w 0x15542c5850d01e6 0x1b6c29f90df0aa6 0x1b6c5a940f38c3a 0x2d4e3398da68a1b) (w 0x431c25250e19fca 0x183a863ccb70902 0x3ad486750e39f26 0x439e00580f2a1cb)) (q (w 0x12466b28e3f0921 0x43a6039806d0ebd 0x2f5a296c5af0a59 0x14b44c050eb8b6a) (w 0x43b61fd871c8a5b 0x10043058d4b1075 0x37fa6a5c8ff0bba 0x19d46d350ef8da2))))))) (q (q (q (q (q (q (w 0x29065208adaa1e3 0x352a879cc7912ad 0x1ce44c78e670b36 0x262c28890d712ee) (w 0x1b444c5452d8a5a 0x439487ac5731a97 0x1c82872c53f0a5a 0x2f5a87bc5dd0802)) (q (w 0x40364918cf7201a 0x15ba87cc5dd0c19 0x2446c350fb99ee 0x38f625d8e3c9b0f) (w 0x3a42345c68b0e3d 0x3762072c57f01ca 0x56c1ae457f891a 0x12a26ecc6df062e))) (q (q (w 0x43d2254c08708fe 0x1d8a748c53f0906 0xf0466587c50042 0x10b42188cd3190e) (w 0x1fc43c987e50f66 0x25dc6fd8beb111e 0x261c4bc840d21ae 0x25d402082a5131a)) (q (w 0x23fc09588b519da 0x352c70085cb1d22 0x4282152c53f12fa 0x3804152898f15e2) (w 0x120c74880531a96 0x3e7a152c53f12fa 0x25f424182a521ca 0x263608f8bd0854b)))) (q (q (q (w 0x3aa25e8c11f17b9 0x25f42328983101a 0x47c4c58a8308ba 0x174456d480da19e) (w 0x332e283898a97bb 0x352e5638e4b0aa5 0x352c0d390cb0dc5 0x26048648ccb0e32)) (q (w 0x39cc3a68deb0b96 0x20344c58e670da2 0x48c7f0480d8a7e 0x6fc15886809a97) (w 0x9b428481ef0d56 0xeb46f5856d0132 0x30945eb8cf7201a 0x166c29685b510c2))) (q (q (w 0x37c42aa855308ba 0xfec5d288db1a96 0x25f41528c7912ea 0x194432786e312ae) (w 0x1b4429f89231306 0x260473386e70dfe 0x435c4bb880d0e9a 0x161c4e541bf930a)) (q (w 0x139c01785c92022 0x352c2968b09095e 0x3a344c9845b054a 0x1bfc368880d092e) (w 0x112a0f7c74d1cce 0x43bc7028e7301d2 0x1ec879897484db 0x1e6c54281771586))))) (q (q (q (q (w 0x1b9c30488451076 0x2b0e86b89771cce 0x38143c68d4b2185 0x22d407c8ac30b96) (w 0x260473386ff101a 0x6fc0f7897d0e9a 0x17746f64b098b36 0x1e944ba88ff07f6)) (q (w 0x25dc4918e730256 0x10046844deda1ae 0x172c30488ff1076 0x2c242aa84651bda) (w 0x399c373853f0b36 0x26040df90d712ee 0x1cc3ba4b098e9a 0x5c40bb8299025a))) (q (q (w 0x1ecc66983a31252 0x223c02087fb0f36 0x100446d871f1a96 0x2b0c47f85a70b3a) (w 0x2b9c13680f90b96 0x7bc4be8b091b86 0x248c4c38979037e 0x260473386e70a7e)) (q (w 0x25dc40688b50e9a 0x38f423341bfa1ae 0x12344788497163a 0x15446e186d1054a) (w 0x2b0c4be41ef8a7e 0x236c80885a719c6 0x14fc6e181ef1a96 0x399c38c880d116a)))) (q (q (q (w 0x3e40df874d1302 0x431c4be41ef8b96 0x7bc2cd854f1586 0x260440688b50b96) (w 0x7be07c81bf0e9a 0x279468d840111fd 0x38147398d4b0256 0x22d473380f903de)) (q (w 0x7be86b8977101a 0x16d44f28d3911fd 0x399c877848717ae 0xa962cd90d712ee) (w 0x8ac1a98c9712e9 0x37ac28186910bfe 0xa942c388ff17ae 0x1b8c0f78df10aa6))) (q (q (w 0x1b443a68981037e 0x203445a853f1cce 0x7be16087c4837f 0x1662152c01121a5) (w 0x262a3bac5511dca 0x34f466341bf837e 0x248e2328cce901b 0x10c421983fd0519)) (q (w 0x9b457349e599be 0x358a561c53f1b86 0x6fc2834b098a26 0x34261fd8df6837f) (w 0x352e22e87a519c5 0x358e4b88389119d 0x3a2a3adc1050eb5 0xa9c1654ded8baa)))))) (q (q (q (q (q (w 0x9422942a7873a 0x123c2818aee804b 0x4b40998f648597 0x4b4099875e873b) (w 0xff41f9876088a7 0x1b742428ee08a07 0x2cee2a48b3a95df 0xc3c19c83530ecd)) (q (w 0x2ddc16983609c0b 0x123a5bbc6dd048e 0x14140ad801918da 0x44499864506c2) (w 0x150c36583a50df6 0x3a2e36e861d061e 0xe8474581151c09 0x1b742a186cb074e))) (q (q (w 0xcf21d3c30f0c3a 0x18b41578e05822a 0x18741238293043e 0x3a2e1d38017061e) (w 0xd7414983331e2d 0x5c18780e916ee 0x1b7430e8e8b074e 0x18b4157833c9d23)) (q (w 0x1bcc00c421f843e 0x21ac5e7467b8cf6 0x3d424786cb0cf6 0xa4c34c8b7702b6) (w 0x19142828e91043e 0x5c1d38e8b1266 0xc3c30e86dd0022 0x87e822825481eb)))) (q (q (q (w 0x15047f28be70029 0x1841b083a50d96 0xa4c1878641091e 0x87c30e8d031b3a) (w 0x11221b0c6910dba 0x18aa1d2c62f1866 0x9241d28cdb0d3a 0x3d430e83610c92)) (q (w 0xe921b0c6dd043e 0x190c124844b0442 0x87c07a861d0c8a 0x1a7c25243a78dba) (w 0x3dec22d844b0c56 0x87c1d3836115de 0x87e07a861d0dba 0x112c315869d0c85))) (q (q (w 0x3d41d2822119b6 0x17aa07ac6dd0c3a 0x187407a81fd0846 0x123477040f58dba) (w 0x87c07a83618dba 0x26b462940f58c3a 0x18aa10fc30f17d2 0x170c15243a59fca)) (q (w 0xe9e36490870aa2 0x15542a885b50549 0x19fc71a44238a82 0x190630e8fe5074a) (w 0x155233dc31515e5 0x27401788bb0d8a 0x129425585330d42 0x1a6608a8d5c8cff))))) (q (q (q (q (w 0x43c234fc2df1539 0x1124255493388b6 0x134c56d4af38896 0x10cc216870d0572) (w 0x17da5bbcdbd196a 0x1d7a629c4bb097e 0x41a26aecc7f03ea 0x16742fc4e8b8dae)) (q (w 0x17e657486090c1a 0xd22748c84f15b5 0x34fa15fc347057e 0x22f2754ca49058a) (w 0x92a770c5af0b72 0xa8c0514ee5859e 0x3c5e0ac90ae8147 0x4242420c6331081))) (q (q (w 0x48434c4fe183f6 0xb9e14282e68d33 0x3a2208bc1d9022d 0x1b3c3214e89824e) (w 0x40262a29008a01b 0xfa834c5472181 0x121c4a0403f8246 0x3a060aa8e809283)) (q (w 0x3b5227fc65b09fd 0x7f483b4ed58996 0x20de0908836a0ef 0x3d2a0fbc36d03ed) (w 0x3c9c10f4f4b88d6 0x272622289c8843f 0x39c2793c0fd1f89 0x13447204445888a)))) (q (q (q (w 0x39061e1909889a3 0x2c4213ec27d2115 0xec0604b118bae 0x30609c85268077) (w 0x2dda13ec27d1cad 0xc0c5dc45279966 0x67c20b4b77827a 0x41ca0cfc6fb079e)) (q (w 0x115c5a944178cb2 0x191416487bc96a7 0xc5c0ce4cb38d56 0x35861e08d60833b) (w 0x1afc5d882c90c89 0x148c2874bb18daa 0x12e42ef868a8a47 0x315a2efcefb10ca))) (q (q (w 0x39ec41648658502 0x282a62bc44b089a 0x1c1a72bca090ca2 0x24a2738c6e90af6) (w 0xd6273dcc7515fa 0x2a3277dc3631e72 0x194c4f44a8d8792 0x4184839ca0b1f8b)) (q (w 0x88423281271c6a 0x542459074a117 0x2f9e367861d17ce 0x344e1fd8d1321d9) (w 0x24a2718c1131c61 0x12b2685c4011a16 0xc0c5d4507584ce 0x42663018858a123)))))))) (q (q (q (q (q (q (q (w 0x2812850c65313e9 0x194450f50af9812 0x431e1b4821ea183 0x432e2a085af1b65) (w 0x3d32867c6391579 0x21146f650d3868a 0xb42872c7930f36 0x356c66c50f1891e)) (q (w 0x356e0488ede99b3 0x3c2a76fc7631f49 0x10d621a8f0b82a2 0x7b429982fb0d55) (w 0x221434090c30d36 0x86441b8df1152a 0x24d443286bb0426 0x1ce44af90b90b02))) (q (q (w 0xdf461590990872 0x10d621a89a68d37 0x42e24afc69b146d 0x3e9651b8187087a) (w 0x2062785cf0b134d 0x43ce49c84251b22 0x206287ac74f146d 0x370287ec08900fe)) (q (w 0x3c4c18a86fb0a82 0x1b746818dd50526 0x2d4c499861d12a2 0x55c0a988189267) (w 0xeb485c8a36a1ff 0xd2c52d87f1147a 0x30ac51b510187f2 0x8c4882ca272207)))) (q (q (q (w 0x25c448c812b2202 0x257e78581a712be 0x257c880c381146d 0x284c84c8a3692bf) (w 0x2214869818c9427 0x4412442c12106fa 0x48487989f50ca6 0x2216880888512e2)) (q (w 0x6246ee89391ab5 0x43f249cd1010242 0x10b445383ad15be 0x310c8574d5b9bee) (w 0xfe451b8d5b0fe2 0x6244b889191426 0x3e926adc1212202 0x356c4df4ddd8242))) (q (q (w 0x6226add1011bba 0x4841be83451e9a 0x87c3698a36868b 0x356c4d38ef71bba) (w 0x4840b48939068a 0x21948818eca868b 0x6ec35d90f50686 0x2f0466d84130aaa)) (q (w 0xc3c0a881550c3e 0x4844d384351e16 0xdf6442834502fa 0x33d42c38c2b0f19) (w 0x11746e281bb2186 0x30e429f815721fe 0x284c3018121125a 0x10d6442834502fa))))) (q (q (q (q (w 0x8c445382df0c7d 0x30ac47a8a2703b2 0x28dc21a8c5b12be 0x246409089bf07f2) (w 0x22141a2817d0256 0x43d44b8837d0682 0x2e9c0dd89449273 0x1a6c0908f4f2172)) (q (w 0x24e451b843518b6 0x5f40bd837d0682 0x22140908951068a 0x26340188e8682fb) (w 0xc3c58c43458242 0x10d603d8a4486fb 0x1a6e0b8902b02ed 0xb6c1e0866b04ad))) (q (q (w 0x221608d818c84af 0xac615884e90d01 0x2a5a274c5d51d51 0x17543704939890a) (w 0x25dc4ba8f730dc3 0x25162838e6721ae 0x257e1d983091be9 0xd1a4c6c13d168d)) (q (w 0x291652d8a59186a 0x3da54bc4630ab1 0x17741f24b19831e 0x34b25d3c401168f) (w 0x3ba25e0c53f04da 0x342261ac483012e 0x2f5a6adc88f0ff6 0x14b427d852b1fe2)))) (q (q (q (w 0x1d425784ab112e 0x185c747452b80ce 0xc45b146178aa2 0x141a44bc6c51bb6) (w 0x435c4bb89750dc2 0x6fc4bf874d1302 0x33025ebcc791cce 0x20f427a84ff061a)) (q (w 0x2ab41d983ff0262 0x34dc1f28d7f0c12 0x17543738cdd04ae 0x3b442f28c9c861b) (w 0x298c52c8a852042 0x211441e883b0ff6 0x341c44745e58dce 0x3b42660cc9d15b6))) (q (q (w 0x201e1e082db100e 0x2924683cafd2041 0x40c43f38b8d1982 0x261c186859d0bca) (w 0x29ac4a2834112f2 0x260437388070baa 0x399c86b89770e9a 0x408457e84e8861b)) (q (w 0x1fe45578dec928b 0x37c48754ddd8fe2 0x1c40bb80f90aa6 0x377466987c10ebe) (w 0x330427590e503ea 0x14dc29c853b128a 0x39d446d8807061a 0x261c37385d514d6)))))) (q (q (q (q (q (w 0x2f5c4ab897f12f2 0x26040df90d712ee 0xc366658e670e9a 0x116c6ef87690c2d) (w 0x2e0c29b865312fa 0x1a0c6d6898514b2 0x2a144bf85d51a7e 0xc344c18739131e)) (q (w 0x399c0df8bd712ae 0x185a3b4c74d1302 0x271401a845b0a5a 0x1a0c6d6876908d2) (w 0x263c2ea8a851a7e 0x2f5c18689830e72 0x25fc3a689811cce 0x1a446d6452d837e))) (q (q (w 0x25f400a8653130a 0x116c23088610a82 0x156400e8e310aa6 0x3e466b859b11b6) (w 0x5d40bb86091a42 0x14b43c9883b03ea 0x1ce44c785d512f2 0x2f5c4ab830d1306)) (q (w 0x25fc3a689811cce 0x116c295452d837e 0x260c296807b12fa 0xc365eb8957061a) (w 0x14ae1e185a71561 0x4342296cd5b1c2d 0x141c1868b51037e 0x43245a388fe837f)))) (q (q (q (w 0x25d435d86e707f6 0x1ce470a86e3131e 0x399c3a68981037e 0xc3445a90d712ee) (w 0x175c3958446837f 0x111e1fd842c861b 0x141e2e685391559 0x1cae24385ef1cd5)) (q (w 0x18320dfc1bf1315 0x11a418647698a26 0xf0c293860e90c3 0x73413f48b58b4e) (w 0x36f4219842d0572 0x847b4427f996a 0x2422e8f5291b7 0x181c269870291ff))) (q (q (w 0x2d1446d44d38b46 0x181e2eb8a91026e 0x1d8246dc1370ac5 0x16745a0476187ee) (w 0x94602a825092af 0x187437d8f1903e1 0x25de2658cf692eb 0x25e637685cf1791)) (q (w 0x34124bec6e71659 0x2606270897f89f6 0x6fa0bcc179037d 0x45467543db87b6) (w 0x1b4c1b186e29307 0x40247838014930b 0x262e30e8d9c930f 0x87a4c7c5d710fd))))) (q (q (q (q (w 0x4224e2c6bb06ce 0x37d4014813f028a 0xc0c3ec8ba90213 0x29dc6fa4ab187f2) (w 0x292596cdc90baa 0x9e15081af004e 0x3c62052c5f51915 0x438464f41af8c3a)) (q (w 0x2d1e0ab857e8543 0x35da378c6f1037d 0x150464f417b82f6 0x2d460928acd0aa6) (w 0x154c2ac85411531 0x2e0e31c89489533 0x2d8a5e4c1231511 0x2f5e22d8ddf20fe))) (q (q (w 0x322e1188c971211 0x27aa64bcc7d1a79 0x2c346fe4cc18ca2 0x332e70d8998961b) (w 0x17546bf86ad07c9 0x24c64988f7c99a7 0x1bdc2f98b0f15c5 0x37f459e8a4a961f)) (q (w 0x536014814c9497 0x335e36b85f31395 0x2a0a675c47f0949 0xd8c0df4d3d9b8a) (w 0xc1e1838ed686c7 0x324a6adc4e70d01 0xbc6f44c9388f6 0x112c2524d778ab2)))) (q (q (q (w 0x15402983569b93 0x399e14086809bd3 0x5740ad87a51b91 0x2d247da8cf69b93) (w 0x39b2735c6df02b6 0x44477f4e6d8a7e 0x11040df4e8f82a2 0x3b2e14f83268883)) (q (w 0x233a76bc40f15b5 0xbc2604ee982fa 0x3bfe57488309def 0x104218dc5a30635) (w 0x2662208c76d0fd6 0x1f442468a851d36 0xc0418c831f105a 0x25d42a08b1d0d96))) (q (q (w 0xe947eb820304c2 0x1a0c34e86910c5a 0x269c4cd83bd1176 0x1d043a681f11352) (w 0x6fc4c881af0e72 0x1874367837f070a 0x2dba0d7cc2b124e 0x7c60d78c2b02d2)) (q (w 0x26a418cd0971201 0x26444bac7390fd7 0x266c0f888b7070e 0x1d344d381bf1856) (w 0x154c2a083a483e3 0x3374316859b0666 0x22ec341869d0d22 0x26a44cd86e70baa))))))) (q (q (q (q (q (q (w 0x26640f887390e9a 0x7c64d38c2b0c3a 0xe1e2468e2d0afd 0x3c447f280d90c81) (w 0x2504493882d01e6 0x18740d7853f070e 0x1f8461941af8d9e 0x1d040f8861d035e)) (q (w 0x208c802831e835f 0x3a6c447888b0ee2 0x206c81087c683e3 0x2a143fc85df1df2) (w 0x1e64872851715ea 0x5dc7cb87950f26 0x29323f0c5d500f6 0x2812526d0211e42))) (q (q (w 0x3e466d87e106c2 0x15042da85531c62 0x1ec80388f5074a 0x277c34886830c66) (w 0x80c4348a3b145e 0x18ac316893313ea 0x6fc30e88bb0d3a 0x233c63c897101ea)) (q (w 0x425c45647e19c2a 0x3d40df88d11267 0x18342768cf89c5b 0x298c5578cb10e0a) (w 0x2234221859d0b46 0x17540f88d371112 0x3e0a77cc6e71d36 0x239c2da855301f2)))) (q (q (q (w 0x279c2a0807b200e 0x80c4b1845b074a 0x164437e4f078c5a 0x151c46a85710b23) (w 0xd843d28cdb062e 0x38b40d28ef91e0e 0x80c01e8285052a 0x18ac3168e5d03f6)) (q (w 0xef463c8e150d3a 0x1b3c43486910fc2 0x1a0c07a81bf0c42 0x18223f0c61d1176) (w 0x1d043f04397872e 0x151c46a47e1835e 0x18741b08cdb062e 0x30bc09b89028a8f))) (q (q (w 0x38b674d888f0f36 0xd8477cc0f319b5 0x18b42328e2d1826 0x26fc615869d0c56) (w 0x38543a082a11172 0x27043488683135e 0x31e44ad892b10d2 0x1d3c3f0861d1176)) (q (w 0xd4c2b94c13835e 0x327c2a08bd69c5b 0x1a4463c8c1316a6 0x22ec0d780f50e9e) (w 0x22e23f0c7e10c3a 0x1abc6b44bd79c2a 0x1bec2c488d49827 0x1e942c88c728b13))))) (q (q (q (q (w 0x18ac316803d0a8e 0x187443482850cea 0xc545b387b68a8f 0x151c72e82930ce6) (w 0x340c07a86cf0a1a 0x1d3449f87410c3a 0x164673d890c8a8f 0x28541de854713f2)) (q (w 0x1d0442c874d1366 0x6fc30e8c4510d2 0x31e43f081af01ea 0x2eb42b141af835e) (w 0x19d62c088b68a8f 0x1bee31983851b31 0x22e23d2cb451ab9 0x1f1a1b7c37506de))) (q (q (w 0x304c19043758782 0x169c6ca8e748fc3 0x1ab473a878a975b 0x1e6c6bf802102e2) (w 0x20ec52c8b45108a 0x10645fb4c138c12 0xb6c16b85f88833 0x2fde2eb8cdf0866)) (q (w 0x5ac2198ac50091 0x232c193825f0d66 0xef41048f2715ea 0x1444019404980e2) (w 0x5ae304860d0b36 0xe8a12fc0d10ae5 0x6fa559c5dd1566 0x4dc4c74ac5837a)))) (q (q (q (w 0x31ce32a89f4931f 0x3eea681c6c51571 0x1a846d74d69835e 0x35a44f48d4b1c86) (w 0x16426b4c99b127e 0x1ce442c8a15077a 0x16466b489f90e82 0x266c2c88c451365)) (q (w 0x2594457899a8b23 0x41c40df45918b22 0x39ea2c8c99b0b22 0x1d342c848af877a) (w 0x38e40de88b68b23 0x17948184c459332 0x34d60d78d348bcb 0x34d44ac86cf0ce9))) (q (q (w 0x34d437d89588ceb 0x21cc55f85f88df7 0xef45f683ff07ea 0x2e346ee8e4c90e7) (w 0x3f43b287630972 0x1b9c5358873020a 0x34dc2ce85d508f2 0x33445a04873877a)) (q (w 0x22045428aaf1d36 0x21cc13d8ed110ee 0x175469b8a6b0b3a 0xc1de8c091332) (w 0x255a55fc6e71342 0x13a46f6860914d6 0x2a1437385d51d36 0x255e4408aaf10ee)))))) (q (q (q (q (w 0x310455f8c27037d 0x25640d7899d0c66 0x26442c886751a6a 0x255c76846758df6) (w 0x39d446e487390e6 0x6fa620c113157f 0x264433a837f12ea 0x164469a89590df6)) (q (w 0x14842948f108ceb 0x2564622838a8df7 0x5fc7888f7104ce 0x1bec6d78d2708aa) (w 0x1b8c3a78591035e 0x26644cb8ce30d9e 0x2e9467281be92eb 0x161c48089cd212e))) (q (q (w 0x26442c88cb712ea 0x1ce44d486e70e9e 0x25d633a89971332 0x12bc256847d1fb5) (w 0x99c02a8ee4988b 0x3c443488f710a1e 0x1b3c25286e308aa 0x19d44cb86fb188a)) (q (w 0x2b840c0838a8a1f 0x166c556418180ae 0x17542aa85590a6e 0xbc620844a99a3) (w 0x11a402b849f19a2 0x26444938c450a1e 0x26a42ea86e70e9e 0x1bec2c889750e72)))) (q (q (w 0x17fa287c675132e 0x21c12184ad0d42 0x46c620c4850716 0x38c42a984c7024a) (w 0x1d3c49385b51792 0x15044cb86cf0dc6 0x17542878cd1957e 0x264439c89a90dce)) (w 0x25d42c886750e9e 0xa1f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,11363757329598631878681),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,153933305790469),(18,1459208065542299657),(19,1207024627612819469),(21,84627611602420354080899078),(22,128450877253388956818538501),(25,9187519001181518635156),(26,125908041670854),(29,66498963746517840032841861),(31,8449347462419258081413),(36,4649875532026801104056239559951559193801203721),(37,10551960982613777399815),(38,38386973832963681350451225),(40,8376949633909195151582347344945156),(45,13825794191),(50,609136323133350497794323972231),(62,178283314408939000453610389508),(81,1207024624592855044),(82,1148554259388358860),(86,62871706577752443885592712),(90,4422080338314117699579800034803847),(95,9961593115210722435078),(96,3800358072196891090951),(99,31132238211059700178690070),(104,1121523314164293729),(105,15436906723),(106,547227834528895546174341185669),(108,13154820243),(114,262472003489930288054682533909),(121,69823915677937120580886660),(122,127008962437301),(132,10801235123717297160016108834881994773),(133,125908511482057),(139,8117414155484079988869),(140,55617266207344130883035289),(166,6936816843471758707284663626539014),(167,421964425521710937570674693505602948218884),(177,117659959230615),(178,1121500773102297223),(179,963869838073323654),(181,106394659645078099504930910),(188,869298643609600052),(189,6789217054780443140229),(190,138550613057660),(192,492758170901037906384802455689),(200,2150128559605231334346751075393563),(201,139650863194285),(206,8080498149338322731155),(207,66195809909387146512580765),(208,10940022939),(210,17047003262),(212,118210990350469),(214,708130115659372115451963482134),(215,136904701681718),(216,11806335077677747380245),(222,8412530502476195242009),(223,1474612),(224,9335092931777203462169),(231,10551758312384208519190),(240,1013431975908974737),(247,14905469169393964777511),(248,2576175537922622588514282166984740),(249,1040449724912705683),(250,1261055727171215367),(251,7121267462453429715080),(252,548888),(255,89618586804285),(263,10773132750418941878293),(264,12886237208),(271,74356022284786947610296468),(273,810742502202318980),(274,1026915284316102788),(275,1026919682362613892),(276,1026919682631049348),(279,21103644608690191010825628886476464148),(283,4828255632155160073100154185134072239816556584),(293,819750800968704134),(294,1035927981531660455),(295,1035923583082487942),(296,1035927981531652233),(298,1108012516289085603),(299,4612140932571649646633),(300,2398324448454548594696),(301,136903627563161),(303,616568497025389828027635122273),(306,833265998501306502),(310,9187478466033005797508),(318,17614096561584327188257083269163991089),(319,517282369395550988209216889593359155773463),(321,1135012671562997812),(323,11363464594523139940357),(324,2150173131189928875084353894891550),(326,20771337592410081520240230993746149422),(328,8412706204991989809284),(329,102266259734690),(336,8523427206229074116672),(338,810733705035423879),(339,105016045478050),(344,138554371768461),(351,767611684168060962188527058950),(357,631424986976031819071848169606),(360,74357461319984127709347974),(371,7121222419309793493125),(372,106115355779234),(373,114362699792517),(377,123709488013469),(378,7416370328337436999816),(383,2535563670948496279326200072478766),(387,15385134050510213914643),(389,28412155085388391460806675),(390,3579082729298824781846),(396,55010810828463633773019189),(397,2576175538225075449395465035399212),(404,136904701304985),(406,1008928926910300366),(408,609124836788429574634028155030),(410,29319661214948087363190792),(417,623979815286658158755778363540),(418,828761847507263621),(427,855785096552431766),(431,2892057),(432,1040455773166428295),(433,106115288719412),(439,1121498024322269208),(442,123617277219031559224901678),(446,7932928714644005372054),(451,609136323133386550782746493063),(458,9298127387684947132540),(459,37782510954696407897251876),(460,1270082716897075218),(461,126035017979635242799374362),(462,2150098845719631791801134525636612),(465,1441221704109391903),(466,1062975421309206734),(467,7564047874715941011591),(468,38388006895662307666608159),(475,1711436584052023325),(482,11363433064927097757716),(487,869298643609600157),(490,1139514621251829917),(493,139101174472756),(495,851279847053607069),(498,4686022487209388245054),(499,1135012671898681519),(500,1135012671898681500),(502,26296534923593984560586772),(515,1720444882952609823),(520,262462633466165444101101944862),(521,14765301893),(522,1855552871975321687),(523,14020390286112150470763),(524,8523265057949247488175),(528,139650863194294),(529,986396082614501511),(530,7416419879479216906373),(535,38388006850631809420886047),(538,29319919527911915526496276),(540,1008912431551160473),(544,106115154288692),(546,119998505593084561550729220),(547,1441221704109490231),(548,887298196832829572),(549,896305396087570564),(550,950348591616016516),(551,124804368744580),(553,14647012049144898576388),(563,1026932878649892996),(571,12027664488512367419398),(572,423386198627786759),(583,963883583378350214),(584,631423777459952433327421112520),(585,1035945575462789254),(586,1035945575865442438),(596,8449545648294411444359),(601,1513259508011958288),(603,210015244607582),(604,15053020595190753755202),(606,923326993851793540),(608,932334193106534532),(610,12986944728738600427593),(611,986377388634980484),(612,76170591758966841065111705),(613,119860593524899),(616,307041169708493862060008423452),(617,114860939934234693262360653),(618,76775866352537745550262422),(621,540419908405385789073630399235132445892629),(622,1076480171736342663),(628,14093884498192760496175),(639,4095636594410358423596),(641,14352044306644888551455),(643,436899747497435206),(646,127008962699471),(647,9187519002279284809782),(655,1013429776953188485),(657,8781663611061588770958),(659,63144820480369490933441471402446692412),(661,4612122911576070422557),(662,314474552489409746191140593681),(670,1801489334743490578),(675,3579091739247999762454),(692,122608969900183),(695,122060220711062),(698,1013428127551529110),(703,1040449725516660871),(704,136905707823257),(705,1873550777609060432),(706,126035128804232467466305562),(708,75264155698218545339392178),(711,4612077861835095908377),(712,136904700592182),(714,14698111124),(715,76776087812551869449257115),(725,262472305979671133941301526556),(728,1117016417478754461),(731,1139540462795194525),(735,125907840344228),(739,1139547059999326365),(751,8276168942867201505423600160178242),(752,1540281106178498585),(754,778601282009792779466657232228638741574572677781392990249),(757,15839568035),(764,58488567378209363114513462012817031212),(765,628945479308345479789888979086),(767,130857387475110),(771,56830176156968597781785874137180528665),(779,8449599688191069552808),(783,846777897163571333),(787,8449514108251398111364),(788,8781681617762845589669),(794,15237474527328594223126),(799,2398355982998929981462),(800,571997517196726894896272965764),(803,1031423831812808851),(805,125357748822163),(806,8781690632659889864870),(811,828750302903738518),(815,38387195238940657437827097),(816,3579091739246523285552),(817,69824827285535),(818,38388006882169101574660118),(823,1639370194458083372),(826,9187518980285226623030),(829,860288146155643045),(831,5050891980363244010336070120030305),(832,1135037413527748780),(837,115465919361883271307444302),(838,1648386740299874350),(844,99515802632216),(845,123622995624126564679229460),(847,11806479192864413949969),(858,120960708747417),(865,1130507972356915350),(880,38388006895679900658098201),(888,77078282130749906077515828),(893,981899631222243382),(894,1144052860663316666),(900,136904701190297),(903,11437553318590417354790),(914,1148549311787319474),(915,3449161),(916,138555311210687),(917,8523409190181364228249),(929,1026904282823467032),(930,136347965448279),(933,26296534923593984560586777),(939,9298280511172125073473),(940,11437553313091718209561),(941,14499438108649850052614),(942,139654687866976),(943,1787965337157812228),(944,117571946960034927953240108),(945,1823994134176776196),(946,1842008532686258180),(947,7748447747163028619411),(948,1585320401457242185),(949,6789122479188201316487),(950,1769972931565568044),(951,1112492474403037348),(952,3547445),(953,1144039658133987369),(954,5071152112789361013403091452731526),(955,37781330178397317089099784),(957,3318029),(958,24483625863555102978187268),(960,3318031),(961,3350799),(962,3481873),(963,3547409),(964,1072075721353374567144484126761),(965,19949194611137382822494212),(966,9187514498681872695496),(967,255041944812201889348811350041),(968,3568263527607189246879915393821370851401130001),(971,1144039663100477481),(972,3514649),(973,3547417),(974,136905774579814),(976,3318043),(977,3350811),(978,8052963448264860111174443603304473),(980,136905708019865),(981,3547421),(982,3383583),(984,3514655),(985,3547423),(987,1008926177124515936),(989,8486470657789723353222),(990,74357719596934550942761128),(991,1031427681043259561),(992,1783483730447679532),(993,14499618272979467206722),(994,1819512527466643500),(995,1842030525603495980),(996,2150096369234795185854336536477712),(997,29233154995240032919045565305617155745198672855044),(998,11252991316006586122306),(999,14794766178158820032578),(1001,1126035161940942995),(1002,1144039663100821630),(1004,4611978786491584626724),(1005,4612235510914549719069),(1007,2398346975800010784799),(1008,940927521757171778295085572116),(1010,3547447),(1011,14942340130748496445506),(1012,124826092304153396034289690),(1013,76773504723375066968408117),(1014,1441187618040832017),(1015,756685010740740136),(1021,3547457),(1022,3252549),(1023,3252551),(1024,135254830145559),(1025,122060220211335),(1026,124809335308436),(1027,4612235513111626752041),(1028,1878068121400131634),(1029,3318109),(1030,8032705751221024314995693410861085),(1031,1026900988382969956),(1032,900800198816596040),(1033,864771401797632064),(1036,1134987379439861884),(1037,1720444884026400827),(1038,1143994578694602878),(1039,15790975927630359339028),(1041,3449175),(1043,3514711),(1045,963850593599782998),(1046,819735405523927094),(1047,8376949633909195151592244694401028),(1048,307041169708493860410606764060),(1049,1035908187637710950),(1051,8412661163496614076548),(1052,684627416702812184),(1056,1121527164602982526),(1057,1008886589873487968),(1059,1144039658134233161),(1060,3416421),(1061,3449189),(1062,139654687866944),(1063,1585335794821341257),(1064,1144006672785383497),(1065,3383655),(1066,3449191),(1067,3481959),(1068,138555176222816),(1071,38386973832963681350492182),(1072,7342241041083630084118),(1074,1135012671898640540),(1075,69822587354720235020370070),(1076,140204444541154),(1077,1144052860663341242),(1078,1040455222470844551),(1079,1134992872366907445),(1080,106113812078644),(1081,11602063208964359474606087427587538842157937238041),(1082,125908041670792),(1084,4611978782643293831199),(1085,125909182521480),(1087,29319919473868719998050326),(1090,828750302903738504),(1091,68915560935102388437680265),(1097,37782916652445147639242774),(1098,55616491349508640773226512),(1099,69218788604267915004674185),(1104,37782510824075525693349910),(1111,4686035992508765741087),(1112,19647258425753689154379796),(1114,63145470000283397004500115044417675293),(1117,1121527164602957921),(1118,136354073264332),(1125,11363649245956354228265),(1130,9224493560170953719986),(1131,7268841412844082880644),(1133,12617996332615759814681),(1136,1040455223679312073),(1137,1116993323170717828),(1141,1026938368556605481),(1143,1441187618913329169),(1144,1108003719927357575),(1148,118210789040263),(1149,28412155085398837223964697),(1151,1035945575529382021),(1155,80273342496798),(1162,936859236700463249),(1166,136901479964825),(1168,15053034108739421585474),(1169,1031445275376517253),(1170,887315241612025989),(1172,1441221704109490207),(1174,120960708944025),(1175,28412966809700322802835487),(1176,38388006895661207014055961),(1177,45943867181353914962714648),(1178,136901345706137),(1179,1335320),(1180,1040445876621942919),(1182,7932991765588678590617),(1184,1040455773166649551),(1185,1035942826683719814),(1186,38388006895679900658032681),(1187,12986944727638283509791),(1188,103367843486942513972305945),(1189,9150490364358582894632),(1191,38386973832971928358608918),(1193,1108003719121903763),(1195,7727912533544107950237209091301442),(1199,4611978786491987320854),(1206,609136019684333933426464112808),(1210,9187518980285226729526),(1211,8043748803320638677191),(1212,945824577172375984732845383724),(1213,14942159953224739758086),(1214,38388006895661207953637405),(1215,8043744301370278731862),(1216,8744738593318865789014),(1217,1135006621899997308),(1218,136902151168181),(1219,9076811512392852275335),(1220,1387177408666705956),(1221,127008962420909),(1222,1445703312832929799),(1223,29319661219451688064376857),(1225,125908847091913),(1226,11437553330685045162015),(1233,14093884496543895789647),(1238,77075810226508334890238102),(1245,32947139744644019507281964),(1250,63777921358654241313570964),(1252,119998505593084561550655492),(1253,1108007568822427798),(1254,1144014365272825887),(1256,11437373174605322559519),(1258,828761849185247365),(1259,122060220588185),(1260,1035941177416278183),(1262,136349240836228),(1264,15237433991081509568534),(1265,26296350433634148675690504),(1266,53171655395067583412431608611286155295),(1272,122113314174702019414540329),(1280,12130544221903226470881691335905116169),(1287,26296534932603932728795161),(1289,16912449632),(1291,126459138613289),(1293,122406174390860263425384454),(1297,137455463973027),(1302,14020088513049668321325),(1304,15089828501747556081668),(1306,314466089898014505589604278294),(1310,1441187618913443871),(1311,124826276812123779788972063),(1312,3813571725788089097428966604677465285943738412),(1313,76473782579684604398510133),(1314,15237402456538739040278),(1315,1148524020133961878),(1316,1720444885033271358),(1317,38388006882151508784439321),(1318,122113314269300151913193513),(1319,3468379737509561810964),(1320,3468379737509561810952),(1321,3579060201952221798408),(1322,12618009843414641926166),(1323,1148536116574019785),(1324,3383639),(1325,3383607),(1326,1265545583842869270),(1327,2287643992258225815572),(1328,14093884498192760234015),(1329,3416445),(1330,1715924790651093072),(1331,37783433354953239219109968),(1332,4612235516962065334364),(1333,4612235513113774637133),(1334,2398346971949840908308),(1335,15235514516),(1336,130857387319462),(1337,13023973324872827199510),(1338,12655038443398636167190),(1339,1540282755446104086),(1340,136905707921561),(1341,16846127252),(1342,1396149973036736534),(1343,11437373172956055117855),(1344,1148539965200285846),(1345,14430011540),(1346,3383679),(1347,66797837569700770466988063),(1348,115462211010693),(1349,115462211281029),(1350,11363757328498918924313),(1351,28412966787175725985407001),(1352,12618009843414641926169),(1353,101715093749800),(1354,120960373399705),(1355,120960037585029),(1356,8117495244469245739072),(1357,8456732736),(1358,1441220604597764125),(1359,3137889),(1360,210562987049040),(1361,101715093651496),(1362,3449141),(1363,64987179143083960426365063),(1364,2548021),(1365,16979828883),(1366,3579091739247999860806),(1367,3514721),(1368,309504657079770822412660342808),(1369,4685909887870908629023),(1370,29319919473864323361112112),(1371,250083535267882063511752671273),(1372,1040449725517078678),(1373,101709120864280),(1374,115465033918161135642271766),(1375,450657327019078901515644575798),(1376,120960373596361),(1377,1121518367771648162),(1378,8412152194057900466201),(1379,84122639171612),(1380,1112492474403037332),(1381,1261055726500126728),(1382,112713432014996),(1383,136905774579798),(1384,756688860037414952),(1385,16711614647),(1386,136349710721076),(1387,3514653),(1388,114362699792393),(1389,262470492037476332793191841836),(1390,14093884496542821785631),(1391,103366442524819),(1392,896315842521899142),(1393,7933005284632488460420),(1394,9076626847213796114495),(1395,14765711508),(1396,193520556818509),(1397,3137879),(1398,139102315061396),(1399,1040455772226904199),(1400,112713432350856),(1401,7416320781044350500996),(1402,3416373),(1403,2398324456700751585302),(1404,112713432014995),(1405,1148522920622260386),(1406,3137857),(1407,38388006850631808145678353),(1408,2398346974700297912356),(1409,1117022463114641508),(1410,1720444883154198590),(1411,9371594577064925274121),(1412,1585320400450560031),(1413,1144045712428294318),(1414,38388006895662307666550809),(1415,5172559208745083154613084496306308),(1416,29319845718411576177057817),(1417,103367843513964111937658905),(1418,689133764974657566),(1419,85838345315539249942134796),(1420,7748434234164989026331),(1421,869295894495019144),(1422,1121523316177813670),(1423,126035128835757662777286697),(1424,117657945956485),(1425,38387453493357689371549721),(1426,11363433067675876753413),(1427,4611978786491718869014),(1428,37783433305389451108917273),(1429,136903559987286),(1430,314466089639638481471992684566),(1431,37783433282875301464145940),(1432,96723253011536644953047095),(1433,1896029188494884872),(1434,1040455223410835663),(1435,14020097521897922011165),(1436,2398346971949840908296),(1437,9076816019291618295955),(1438,3137847),(1439,1108009218089869510),(1440,274854729019115366590001463342),(1441,22065294554938933353062422),(1442,1540282755445891091),(1443,1040449725516685447),(1444,118210789040275),(1445,135254830145686),(1446,135254360244374),(1447,314474552304843223513463930918),(1448,66498521042692063309832256),(1449,127008962617545),(1450,139103590490260),(1451,1117010917370028164),(1452,9076694401758298259591),(1453,4685765761687045423142),(1454,314470321470415540720478142508),(1455,4686035995257544867871),(1456,7416419867934143488133),(1457,125909249630372),(1458,136899399221272),(1459,9076816018191838306482),(1460,900819985864597567),(1461,112713432334472),(1462,13758963848),(1463,9187311814706059346072),(1464,136903559659584),(1465,389300641935232441916208542080267184160785),(1466,1139514621721690274),(1467,4990062091780815168226278605496345),(1468,445705566935737865860366737463),(1469,37783433305411993916276796),(1470,4612235510914415722556),(1471,1387141674270367780),(1472,828762948898160788),(1473,6936898554770341732061924385153049),(1474,1441221704109449264),(1475,16711139424),(1476,4686022487208448499743),(1477,9187509997278986576008),(1478,14905541226988472623148),(1479,3579091736498750930966),(1480,2810167),(1481,4665501443022380666878840074731654),(1482,11437553318590417379366),(1483,9371914347487110922366),(1484,1711437685778513980),(1485,38388006895662307465281567),(1486,1387199398496583700),(1487,4612172460519632535612),(1488,314467903397401870129397424169),(1489,3579091739246523301948),(1490,4612235510912603635741),(1491,4686022487209253806111),(1492,2398355985748044693524),(1493,4612235510914550038588),(1494,37782510954693659453530134),(1495,10330568524684251570193),(1496,77078282337941328869294242),(1497,4612235516959917588540),(1498,4612235516959917514800),(1499,4686035980413466746918),(1500,4990062091780815168226278605471766),(1501,28412966809694825110355993),(1502,6789217068524942598277),(1503,74356280566225577106915463),(1504,75264044986225605880332420),(1505,6493974569610130817105),(1506,63477573991950504935607605853692813374),(1507,1261030437330010129),(1508,115462211084421),(1509,130855843790957),(1510,828750302635278469),(1511,8117513257767505510534),(1512,120956547833989),(1513,846777897297813668),(1514,13154549853),(1515,1121501872612966424),(1516,1121496924677243028),(1517,14610298737421724516418),(1518,17614238573113873849913672600012554271),(1519,1445724207111176252),(1520,125908846616709),(1521,16711139452),(1522,153940822007828),(1523,9187519006129992007815),(1524,828761849185280148),(1525,15237582613718174720022),(1526,38386863053418398359134228),(1527,1121499673590669476),(1528,1144034165945630846),(1529,154487894016080),(1530,74659581981825655412949145),(1531,3925366737142386083887481578132847604015636511),(1532,1720444882952634419),(1533,2287643984011888607240),(1534,9408708773487305965734),(1535,136902083592256),(1536,124830114095222515898785879),(1537,16980582526),(1538,3449113),(1539,2398355975300804935697),(1540,16711868600),(1541,1002816059322052934992117514246),(1542,11437274089914821238809),(1543,1108012517093875847),(1544,115461875736729),(1545,170157302256692433843703631796592034627590),(1546,1144035816084848668),(1547,30528070408622419048865812),(1548,2072640),(1549,153940822007830),(1550,1396207697866973206),(1551,14093623317),(1552,15385147558008749203476),(1553,136905707937973),(1554,4686035995257544867895),(1555,136904701288617),(1556,1540282755714834454),(1557,16711999672),(1558,1022418282630906004),(1559,1261048030589820950),(1560,1261037034399662085),(1561,125909249327237),(1562,532374972757682964120619630737),(1563,4611978786491718869030),(1564,118210654806169),(1565,13023964316573926596628),(1566,139104865722574),(1567,15503483006),(1568,571989053756664312422594707591),(1569,15237447501881062907935),(1570,69823509800020207830368310),(1571,4686035998006323896349),(1572,1013430327111630998),(1573,76166901865148915283861512),(1574,1040455773166575782),(1575,1040457422433755271),(1576,1441187618913329161),(1577,1144037465621446861),(1578,38388006873161902521286687),(1579,64985740238497216365363254),(1580,1031425481885761669),(1581,117659959222405),(1582,4685968442362645954608),(1583,626473526762809314453939830934),(1584,8302030229852285730952),(1585,77078171616918101954863252),(1586,38388006850641155605127193),(1587,8301904129062719258757),(1588,123708548628616),(1589,139103322128532),(1590,125909249663177),(1591,1121527164602982598),(1592,1720444885033402430),(1593,1135017065582469161),(1594,14093884498192089227295),(1595,9298194926832661831741),(1596,16711606441),(1597,11437373174605322436639),(1598,14647012062339038109700),(1599,1261030437598470149),(1600,1585320401323122719),(1601,4686035998008270356542),(1602,123708212748441),(1603,1396149973036507155),(1604,1585336894333083677),(1605,4056796395283044900504370476818457),(1606,71939609054679745840750600),(1607,120960373399709),(1608,139102315258013),(1609,1108009217821368521),(1610,16644579454),(1611,21103644608692608973194863281422131204),(1612,139102650998985),(1613,120960373399685),(1614,519972560299795235629690440237428496515116),(1615,981897982156210240),(1616,1589840494832894014),(1617,62871559003799854209179781),(1618,1585335794821341201),(1619,37782510824071675792039961),(1620,11437260579116945760281),(1621,136347965464671),(1622,1035945568818085929),(1623,14130629332913430413334),(1624,208924121587772),(1625,609138439122577824249869156520),(1626,1711436584052072507),(1627,127008492937417),(1628,9150584977888808198276),(1629,262470492148165809933201719312),(1630,115461677160245397711233118),(1631,1396146124343336982),(1632,1026930673116053545),(1633,1261048030455603207),(1634,20771337609743961784390301034488209425),(1635,8032705751221024315005589015511069),(1636,14905446628855839596585),(1637,93095184136492409348857876),(1638,1148544913740849353),(1639,120960709066900),(1640,338959623353931350212800213107410620391478),(1641,4685909894469454905366),(1642,120960708944029),(1643,140202431144086),(1644,3456759802611396243640586916833859183545827332),(1645,108312969494662),(1646,4686022494356415168604),(1647,1441220604597854239),(1648,1148555359436914878),(1649,127008023060630),(1651,136905708019893),(1652,235846922059796),(1653,936862535437025415),(1654,968389382095954055),(1655,115461676867485035196833886),(1656,14093884496543492988990),(1657,232759023920552554471440326663),(1658,9298167939327006572692),(1659,8043748802220925706402),(1660,269902968788186869195566759980),(1661,9076653868810755031187),(1662,194065480204296),(1663,140203236565158),(1664,3456759802610970293228846808983953707041439748),(1665,1040456322922389654),(1666,981902380337037398),(1667,1724948480633724969),(1668,11806488200064608313361),(1669,4686022485558174384159),(1670,136347965202495),(1671,1148554258851373191),(1672,9408947493957323702462),(1673,4686022494354267406391),(1674,17114792060),(1675,4686022485558174400572),(1676,38387896201692564689477661),(1677,2398355985746165415956),(1678,136352864444457),(1679,136354744303657),(1680,1585335794821480477),(1681,76473265944715673285705885),(1682,1585381974309847132),(1683,1040449725382860936),(1684,74961333821337757129318409),(1685,7181353014),(1686,1026936177184374916),(1687,136354073288905),(1688,139652338819167),(1689,1144052852139499615),(1691,4686035998008136097852),(1692,4686035998008135876639),(1693,1144024264971427881),(1694,7932946729592270520454),(1695,1720444885033402462),(1696,4685909879624235917343),(1697,14429167637),(1698,126459138351134),(1699,1540300897656692758),(1700,115460939060763134205345854),(1701,8523364146487838040226),(1702,3579091732646768836616),(1703,936859236700397701),(1704,110514207334535),(1705,1035953271506206761),(1706,66498484090639526938181777),(1707,6789217068525882196125),(1708,1585335794821365789),(1709,1135037413527888044),(1710,983009019209995691254937231378),(1711,2576128490155799620174094440783916),(1712,1441220604597739537),(1713,9298280511169976664088),(1714,140202431144134),(1715,1148554810150936802),(1717,905331838540906661),(1718,1585320401457192977),(1719,12986944728738600427537),(1720,828750302635163781),(1721,564561413225786108994502443156),(1722,846777897163423897),(1723,1013430875927904389),(1724,7932969247039242313876),(1725,9297915671219567656989),(1726,1026943873765933152),(1728,4686035998005518393373),(1729,38388006895683748747452445),(1730,4612122919274464043068),(1731,7785431311701242953865),(1732,3925366737142386083887481836387264635949473836),(1733,74357424376962982666748038),(1734,7932928701997742358663),(1735,8153897781426362400790),(1736,828750302635262087),(1737,1143967638042107934),(1739,37782510954696409709248534),(1741,981895232839811205),(1742,125909249466541),(1743,1116979029519540358),(1744,1585320400987488287),(1745,129757876101284),(1746,12618036868861838041110),(1747,129757876101316),(1748,9335083949870005256360),(1749,1144051204818452534),(1750,1121527164602982497),(1751,1040449725382860996),(1752,14765711556),(1753,125908847050953),(1754,110514207260805),(1755,3579091739248268337174),(1756,563003285842878486),(1757,114859759342597481028878381),(1758,14020966716625669070893),(1759,1035945575865442455),(1760,9224480049372071608498),(1761,14765670533),(1762,7268863942938726662278),(1763,10330568524685056909337),(1764,64987437555145122602213508),(1765,8449626707038980866180),(1766,3579082729299630088217),(1767,3579082729299630284831),(1768,120959769223301),(1769,5903665252851260727429),(1770,1108012517094449353),(1771,14020097521897586565149),(1772,968375087236694163),(1773,8449559153044570308740),(1774,1445725305884565583),(1775,125908175888532),(1776,1040449724913057928),(1777,1139548160517439645),(1778,127008962584740),(1779,129757741654180),(1780,855785096552194183),(1781,1108003719927685270),(1783,314466089898014497342797111321),(1784,14094540948),(1785,16711139395),(1786,2398355985748178911254),(1787,1441187619047546897),(1788,1040449725181534344),(1789,14093884498192558989367),(1790,11437553313092724842521),(1791,135254830145734),(1792,1108007568553951367),(1793,999917328669024391),(1794,846776247694688403),(1795,1967609153070722035388248335024153),(1796,125907571515539),(1797,7932955736241568268438),(1798,75264155684704446714396840),(1799,139103590695076),(1800,869295893689606294),(1801,1261048029516054545),(1802,16711606425),(1803,115457101809195093984813111),(1804,8781690611767021191318),(1805,1387141674270367764),(1806,1010265461440143036158426333250),(1807,139102315061401),(1808,139102650605721),(1809,113812943962248),(1810,193528878342238),(1811,1040442027995627655),(1812,138003609215111),(1813,28412044404934394966654998),(1814,74356870952116175167217831),(1815,968373436022988947),(1816,14765236371),(1817,7932928714642126086279),(1818,127008962543780),(1819,1071983719337238694),(1820,136903627546777),(1821,11437553318590417379350),(1822,139653010940109),(1823,1108007568822427783),(1824,37782510923156367232720925),(1826,4685968444013859700798),(1827,1396198901773951026),(1828,130855843766437),(1829,1144037465621504206),(1830,1441220604597878837),(1831,262463237744553761983627837444),(1832,8523251547150365376678),(1833,8818579612809165349060),(1834,140203236540614),(1835,1035953273653952553),(1836,140203236311206),(1837,122113314174702019414515753),(1839,1121496924677243037),(1840,4686036005155297280092),(1841,981897982155882520),(1842,99516138307731),(1843,1135037413527748783),(1844,14020088513049064284205),(1845,68010010372119423368839315),(1846,123709488210121),(1847,15385147558008279416877),(1848,1711436584253612092),(1849,136904097587350),(1850,4612235510914549817373),(1851,31133418915280303409061913),(1852,1585336894333091871),(1853,4686035992508765798431),(1854,110514073116808),(1855,1261030437329993745),(1856,7932969247039242313863),(1857,1139534415212748953),(1858,139103724937380),(1859,950360688592978068),(1860,125906430894213),(1861,140202833797270),(1862,125908511432852),(1863,869295344135118995),(1864,479138343962291101425352960164701283926060),(1865,1585320401322975249),(1866,4686022490505305563183),(1867,11474446838077608960055),(1868,1035911483957256216),(1869,14093884498193632993367),(1870,15237433991081509568537),(1871,136904701386905),(1872,75264155684695099590377606),(1873,828750302635261975),(1874,122060220588179),(1875,11363649242107862130708),(1876,1720444885033271343),(1877,1040455773166313607),(1878,119687567288493311217205314),(1879,1148554809681158351),(1880,1400655222267109407),(1881,2398346975799809400854),(1882,120959769190533),(1883,1022421581635739802),(1884,11437373172956055117849),(1885,1108016365720846471),(1886,74356870835014338048475289),(1887,828750302635253896),(1888,11437445230550093045801),(1889,519972560685230346670207241320874834755615),(1890,55617340012335922936791142),(1891,93091014645392451370721300),(1892,968375085693083795),(1893,11363685274753373151252),(1894,122113314269300151913250860),(1895,129757741858853),(1896,14020088513049668362285),(1897,616566079173800146065191190732),(1898,8302016736099391078601),(1899,21103644591356310488466181659103166495),(1900,1139537711398584407),(1901,819750800968704151),(1902,968375085223272584),(1903,419245490366227134823198005600562700140548),(1904,136354543149262),(1905,7932928714642595979400),(1907,38386973832966430800666646),(1908,138550612819992),(1909,100617461989529),(1910,2251609936497299083896645445173292),(1911,74356059178275094828253334),(1912,136903627563177),(1913,15089914069593136472110),(1914,124826276812127629019258942),(1915,7637681711578803675270),(1916,4685803661178150183250208442335364),(1917,609124836751527081486377599138),(1918,140203236565190),(1919,58488547095799759462933123253595029532),(1920,139103590449316),(1921,14610298723676822274079),(1922,7121289988698641997972),(1924,15089733919010300411908),(1926,1026926273056210985),(1927,14905446628856175190060),(1929,1135026966690889852),(1930,1035947774888738918),(1931,824242854582845526),(1933,981897982156013608),(1934,14020088505352482988085),(1935,15385147558008749203492),(1937,6198808639032118452264),(1938,12617964804669790478343),(1940,725163654659670032),(1941,93394131737687874263891990),(1942,66497856775238581576958099),(1943,1585406721173233756),(1944,6862949995027451101320),(1945,3210003715043230949396),(1946,981897982155915292),(1947,11363649248705133297709),(1948,869299743725289634),(1949,11363685274753373192237),(1950,76775866172376166591283348),(1951,941353488532947080),(1952,475426708082689692630238068884),(1953,1108012517094187174),(1954,1261055728110739476),(1955,1116984526607818884),(1956,58337681405931764137042065),(1957,436896997912944662),(1960,31133418946813199999688726),(1961,8486466154740724072582),(1962,124830113842983000930181145),(1963,77077839584549018143350918),(1964,20771337599837721755763337266649415684),(1965,589385676195812714953657517110199597547526),(1966,135805055565988),(1967,121509860581509),(1968,609126650177158998776142250116),(1969,1035927981732978822),(1970,2150098845719631791801134055735300),(1971,106115221495971),(1972,262474421489161483201370275844),(1973,38387453479834795660140561),(1974,136345952182359),(1975,1261055726500126740),(1976,127007486189734),(1978,136345280765975),(1979,136354743263273),(1980,1117003218775326857),(1981,1031448572972146821),(1982,11363757328497979400217),(1983,1071983718800367782),(1984,136345280520215),(1985,2213847999418284015624),(1986,1076487319165960318),(1987,139100570427549),(1988,4685896368825353822246),(1989,63473212966837899587181743815665393708),(1990,130857387474983),(1991,9335183031809378451618),(1992,1144040757645844521),(1993,194065480204308),(1994,9076838540037863366854),(1995,29319919473868719998050324),(1996,28412966787176825497002004),(1997,11363757328498919055401),(1998,14130597807717649653791),(1999,936859236700463239),(2000,1724912745834659862),(2001,1022421581367271574),(2003,124809201172684),(2004,1932183892480761948),(2005,3579060207449779937300),(2006,2072672),(2007,9150157071043290169397),(2008,9150157071043290112029),(2009,2072739),(2010,1108009218089869462),(2011,115462211051653),(2012,139103523373224),(2014,16980574304),(2015,900803495136141336),(2016,38386863053417298377564180),(2017,423386195406520339),(2018,1008916274606768169),(2019,7748752016770491247400335016730668),(2020,125909249785989),(2021,16980574272),(2022,1107986675685154966),(2023,1540300898059345987),(2024,8117414157133615865989),(2025,115465033918148489311936534),(2026,71939609626716073085943942),(2027,127008962322565),(2028,2150098845719558013830939430526982),(2030,1387141674538803220),(2031,8377207150223629689048501349703702),(2032,896314743211597958),(2033,1116979029250982020),(2034,125908712800453),(2035,16980574334),(2036,11807303351597028188180),(2037,1400689311288639550),(2038,1121498022309003316),(2039,15237582609869883826198),(2040,14765744324),(2041,16980336836),(2042,28412966764657727445843988),(2043,136352864460841),(2044,136354743509033),(2045,28412966764657727714304022),(2046,4685864846376405737503),(2047,1117002668414541833),(2048,136352864460901),(2049,15200572009439448866836),(2052,1108009218089869447),(2053,84633957858852359148658713),(2054,1121527164602958022),(2055,28412966764657727848521748),(2056,6641530511650326749316),(2057,38386604798997516188327944),(2058,30527775260712291088408584),(2059,65894242622850078675615876),(2060,1143998427991883804),(2061,2150158270771006118245676664365097),(2062,120410617389204),(2063,1585320400316342301),(2064,1441221704109383721),(2065,815235105437220888),(2066,1139536614437535948),(2067,936859236566245521),(2068,869298094323531929),(2070,1261037035473543173),(2071,210023767433310),(2073,1441187617906696221),(2074,76774537867159927188332597),(2075,1010191112170163810792387452994),(2076,14093884489946221633567),(2077,1365185175439622160390),(2078,980563363679048018061489979436),(2079,15089733919008555704326),(2080,1002816059063739968965534875654),(2081,14765432979),(2082,15369576611),(2083,114362699776135),(2084,1441187619047645213),(2085,119860794826885),(2086,12618036868861837647879),(2087,7674750865952830988453),(2088,1026926275069476905),(2089,1144040764491153449),(2090,2398355981899552555037),(2091,900819987944882217),(2092,38386973832963681350492185),(2093,32038674262801896899411984),(2094,136354743509065),(2095,38386973832966430800666649),(2096,125907571605652),(2097,9371765736939972976680),(2098,1720444882952609847),(2099,8523364151435908800665),(2100,1108003719121936531),(2101,38388007008281436214435871),(2102,9076811512392852299977),(2103,9408807866424211587205),(2104,136904701305013),(2105,1035951073020084265),(2106,7674750867052342616231),(2107,69823399128566814393819289),(2108,8486484173537817460935),(2109,7932924209391486197857),(2110,9371981930072179581093),(2112,9298167931629485654164),(2113,140203236565127),(2114,8449622215535994978509),(2115,13758783636),(2116,1010196854899879905402200621122),(2117,8449617691590234210345),(2118,968374535534575763),(2119,122060220711091),(2120,2398355985748178935828),(2121,55617266225352479594782781),(2122,4685909879623765975069),(2123,4686035998006323879967),(2125,68916667739741308687400985),(2126,135255433986211),(2127,127007083225174),(2128,1135017065582485545),(2129,37782658398028115369959465),(2130,1144050650632871967),(2131,19647332235249081842376729),(2132,8412372896833289904169),(2133,1148524020133961863),(2134,7896021699202881994838),(2136,846777897163571353),(2137,7895967656007152246870),(2138,1062963875161890992),(2139,3726634145196720463891),(2140,1121499673657778324),(2141,1144024264971444265),(2142,136903963115668),(2143,38388006936200202005422109),(2144,1135032458745274409),(2145,1135030266232430748),(2146,38387453493361539474448406),(2147,75264708933886677141864596),(2148,7748321630426986422324),(2149,125909182669001),(2150,4686035995257544630301),(2151,7748727257969004527485739950465046),(2154,127008022913159),(2156,38388006895679900456771609),(2157,7748474768760792842387),(2158,86321931657268),(2159,74357276821027540949966995),(2160,1040457422635385037),(2161,3579082725447514112020),(2162,1265581320789745743),(2163,8523427206779433664659),(2164,14647043593583743614985),(2166,14093884496544365289527),(2167,136904097587398),(2168,4990044759108665712519609887031430),(2171,14093884489946423107615),(2172,1585336894332993567),(2173,67103426737414140121596054),(2175,9298127371192272715900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16443a78cd11321 0x26a4373850f0b96 0x1aaa668c6750e72 0x9941258ce59cce) (w 0x311402a82671a6b 0x17dc37d86911ee2 0x1b8c39c8c5319a2 0x164430181af0d9e)) (q (w 0x156c33a89970dfe 0x269a287c50f12ea 0x143e28785f78e82 0x38b233ac5dd0869) (w 0x143c2c886cf01a2 0x23ae47589628df7 0x3f1a4bac6551165 0x1d8a622c83d1112))) (q (q (w 0x1f1456d810508e6 0x298c4c48327082e 0x29ac2ce8c4515ea 0x42dc5d58807128a) (w 0x8242ea86e7077a 0x1792221c443037e 0x232c27f86b3096a 0x196c6228af51312)) (q (w 0x110c0f8880714d6 0x2eac2ce89450412 0x17540df86e7077a 0x293457e8e9a8887) (w 0x11ce4a287e71682 0x3e5c07090411499 0x144c19a8ddd21ca 0x28642d1859d08e6)))) (q (q (q (w 0x110c5d58479139e 0x175437381bf077a 0x1d3c786447380f6 0x3d7c6e144b5835e) (w 0x1a4424385fe8bcb 0x204c0898d2c928b 0xb1427f49898bca 0x12d463c895a988b)) (q (w 0x36ba25ac50f0e9e 0x327c350881308b2 0x151445d83611baa 0x1d3c2c886cf0d8a) (w 0x116628784811692 0x1a8461586fb0bfd 0x1164676881305d6 0x1d3c28784811692))) (q (q (w 0x1b146ea8f5e88b3 0x2f1a629cbc91ba2 0x3544600889b0f26 0x13fa668c249090a) (w 0x39a41da82c509ea 0x1c1c66e8cd30a8e 0x33444098e310b36 0x314c481813712ae)) (q (w 0x256c0df87db11be 0x17543718c7906d2 0x12d44d784591362 0x143c2c886cf0c66) (w 0x6bc4da89b91356 0x1d3c3a089bf0dce 0x11641b78c2a88b3 0x3854287436f8a1e))))) (q (q (q (q (w 0x12d684b890888b3 0x279c6048369037e 0x255e1b7850f0b22 0x6fc84b8655121d) (w 0x16441b781af037a 0x6fc84b88fc99a3 0x16446688c0906d2 0x2312668c36f0a1e)) (q (w 0x255c0d78cd112ea 0x23ae4ab81af11d6 0x23aa4abcc790a1d 0x23ae28789570652) (w 0x179469681131031 0x14fc37d90d5128a 0x6fc80a88f51812 0x287c28781bd00f6))) (q (q (w 0x281422c88cf035e 0x11662c8874113ea 0x281422c8ef112e1 0xdbc3a0850f11d6) (w 0x255c32a897088b3 0x1d040d78a1f13ea 0x25ac43989668df7 0x11cc4ab895d0dce)) (q (w 0xdbc3a781af0c66 0x164422c831d0df6 0x143c19488b288e7 0x6bc70a874290e7) (w 0x11cc4ab88730a1e 0x143c19488be88e7 0x110c4b0474388e6 0x11cc4f5874312ae)))) (q (q (q (w 0x16440d78633063a 0x1bec22c836f0e9e 0x6fc611850e88b3 0x143a22cc6cf08b2) (w 0x2bf45244473a0e2 0x19fa3a1ce4d0df7 0x120486a909f1a96 0xdcc70a85910ab6)) (q (w 0x21ce28786cf0dc6 0x2814475d0971215 0x6fc1b787410b22 0x255e22c887308e6) (w 0x5ac25680f917c9 0x17fc3c9883b0d42 0x143c12484851802 0x16444ab85d508b2))) (q (q (w 0x277c5178ede92eb 0x6fc221902100e2 0x3dbc47e85d51f86 0x110e0b88177008a) (w 0x28644b38a1b1499 0x5c40228443139e 0x5ac07c81771f86 0x1fc43c987d11076)) (q (w 0x1d040d786331802 0xdcc23981bf0e9e 0x143c36784590dc6 0x16444ab836f0baa) (w 0x144456c8176808b 0x20ec0b5860d01f2 0xa4a221c5910f26 0xfa405983ab0566)))))) (q (q (q (q (q (w 0x3da059c11301d6 0x1a9400c80b30b2a 0x150c29085330d52 0x24641de8d368167) (w 0x166c422879b1596 0x150c0df855302d6 0x32f405984ad00ce 0x17541b78443150a)) (q (w 0x6bc113844912ae 0xdcc33f845d08aa 0xd4c1a78e1512ea 0x91c36786e306a2) (w 0x1d3c23981fd0a1e 0x164402280d10e82 0xfd413e496788b2 0x10b42198ae912f2))) (q (q (w 0xa4c3fc8845052a 0xeac3cc879b21ca 0x5dc6a683e910de 0x259c07c811301d6) (w 0x32f405984ad00ce 0x29645428fcf205e 0x115411384490886 0xd4c1a7867f08ba)) (q (w 0x7f412380d106a2 0x6bc3198975008a 0xdbc39c874f0e82 0x385423981bf092e) (w 0x1b3c22c86e306e6 0x255c2c885d50a1e 0x2ce49988ce808b 0x11cc0df8e15008a)))) (q (q (q (w 0xdbc3a0850f0b22 0x89e6e48ab8808b 0x3e403d82090eed 0xda46968973037e) (w 0x27dc604853f18f2 0x28845f1850f10e6 0x1ce402289c1035e 0x34467d434f8e9e)) (q (w 0x12b440e83ef0256 0x14cc49c8e4d02e2 0x12445487f30f2a 0x18cc7c1806700ea) (w 0xef432a89f70412 0x31e44b9874f1382 0x1b8c1b481bf17c6 0xd3c503850f0d9e))) (q (q (w 0x1ce40d78a210b22 0x34c40b54049808a 0x154c2cd8b1f107a 0x25cc0d78a210b22) (w 0xda40df83bd18f2 0x2f8c28786cf0dc6 0x1d3c39c80451382 0x150c577881c82d7)) (q (w 0x12407c816b0d8a 0x31e44b9865513ee 0xd3c0d78a210a1e 0x1822024c739008a) (w 0x20f4441817104fe 0x2c7c3b887f30f2a 0xef42d381031efa 0x314c69d416b8412))))) (q (q (q (q (w 0x31e44b9816b11ee 0x6bc51085910092 0x143c61181bf1466 0x1144e08be30d9e) (w 0x2342024c74f0e72 0x11428780490652 0x1a8425640458e72 0x2c7475080550093)) (q (w 0x5ae30e80450682 0x90c7558eb71e61 0x254c5d48af3075a 0x164c1fc8ae701f2) (w 0x2fc4210891b0b0e 0x37e4256845d09fa 0x27044aa83411bc2 0xc0c36786e3070a))) (q (q (w 0x69461381bf008a 0x2fc20d7c481196e 0x14242a98df10b0e 0x99c40e85ff12a6) (w 0x12040d780870126 0x1b3c3718cb70a7e 0x115426f84a4835f 0x283c1fc891a84ff)) (q (w 0x3b6451d83bd11a2 0x6fc2c081af140e 0x1b8c1c289c1184e 0x207a0d7c0450d9e) (w 0x4445b743298f32 0x150c1a090430aa6 0x296c4e8891a869f 0x7cc18f8a070fa2)))) (q (q (q (w 0xe2c1818209206a 0x150c4b98341037e 0xb7c59c43519382 0xabc340407580ea) (w 0x2cec31e86aa855f 0xd4e256847d17e2 0x14cc09e80751151 0x270430a8a15037a)) (q (w 0x25ec7878a4486df 0x95c53687f1131a 0x4f42da88f7153a 0x11f416a8a0717e2) (w 0x12b41a984690902 0x1c5451d82af06de 0x234419e8df1075a 0xd4453c8313022a))) (q (q (w 0xd04001874f1382 0xd3c2cd85431466 0x379451081af12e6 0x11436786e3034a) (w 0x99435185fe86a3 0x34842e988b486a7 0x1e6c53187f9108a 0x5d447b87950f32)) (q (w 0x6f41ef8579027a 0x1aac50a86931f0a 0x127c15783530e9a 0x3644688df10946) (w 0xd040018a79022a 0x19c2a1801112aa 0x28ec21b89c106a2 0x6bc4b9834f0e2a))))))) (q (q (q (q (q (q (w 0x379402286cf0dc6 0x3dc45f842af834a 0xfa412585b50b86 0x10dc38a82af07ce) (w 0x6bc1a780110682 0xabe02286cf0dc6 0x23ba1a7c3131c09 0x232c4548af50fe6)) (q (w 0x27041c59035012e 0x288436786e30682 0x150c0d789731bca 0xd3c0df830306a2) (w 0x1d3c02281a5055e 0x234040881c855f 0x2362428d508103 0x234579845d1cf9))) (q (q (w 0xe2a046c2af12aa 0xd4675a8559024e 0xd4e288852b1429 0x2fc47f98a3b0c2a) (w 0xd447af84df11ee 0x12ac242847d15e6 0x22a416f8955095e 0x30521b7c9c112e6)) (q (w 0x28ec2908bf106a6 0xeae60186151382 0x27044b988a905be 0x2bcc24284ad08aa) (w 0x1d3c046836f08ba 0xd0436786e3035e 0xf9e4aa82af008a 0x154c08d81250715)))) (q (q (q (w 0x2fc41a9854111ee 0xb7c6018a3b0a42 0x11544e089731152 0x11745798485095a) (w 0x6bc3a7808d06de 0x1141a086cf0dc6 0x1d341f38955055e 0x1b14607844c811b)) (q (w 0x1141a0855106a2 0xeaa1a9c6cf0dc6 0x2554251835309be 0x23404088a905be) (w 0x27040d78973055e 0xeb403a43538e9e 0xe2c09e8075867a 0x155404886c911a2))) (q (q (w 0x281c2428181103a 0x1141a08daf094a 0x1b3c37181a512aa 0x1d3c4e081af12e6) (w 0xabc04680811152 0x153c03a409186a6 0xd041c58973034a 0x303c36386e3035e)) (q (w 0x270404088a90d9e 0x338c503813d0e9e 0x207404288d100a6 0x234157809108ba) (w 0x2a745f14075808a 0x5b447b87990ff2 0x1d401980f9024a 0xe2c6718a07027a))))) (q (q (q (q (w 0x2074042805311a2 0xb7c1a9809108ba 0x23403380811152 0x25cc157874f1382) (w 0xd0436786e3035e 0x1d669d8033808a 0x2104040c69d0c59 0x1d4510808d8c3a)) (q (w 0x97c1394075834a 0x4ac09e82d5140e 0x5dc0b8843300ce 0x1f5c57a87990fe6) (w 0x1140d283bd1c36 0x16044688c27037e 0x25cc5f180918d9e 0x270407c854d00ea))) (q (q (w 0x303c1394075942a 0x3e14231844d0486 0x15040df8b770d46 0x309c29b86c50a86) (w 0x281c0d289550aa6 0x1604468807515ce 0x2ce20c0c0450d9e 0xef416a82fb160e)) (q (w 0xa5c3e541af827a 0xc7c010843301fa 0x2bd43cc87f11c36 0xc3ee87e314b6) (w 0xef46fa83f10682 0x25ca12fc303027a 0x3e145dc41818302 0x1b3c16d8adb099a)))) (q (q (q (w 0x11451983410006 0x11a458e8a20855f 0xd242b088cb0456 0x1fcc52d8a5915ea) (w 0xfc415784330fe2 0x3d2c6fa8db907ee 0x114181803313ee 0x52448d42af877a)) (q (w 0x1132157c045055e 0xd4e0c28dd300fe 0x14dc0df82af1475 0x6042a985410d8a) (w 0x270450a8ae7140e 0x154a157cc0300ea 0x1f9a1b7c3811d0e 0xeb47c28e5b099a))) (q (q (w 0x2f8c19e88bb1b72 0x154c36486c50a82 0xcd451983410006 0x1ec0ba87990ff2) (w 0x234409e803313ee 0x2b9c50381a506de 0x17346144335808a 0x60419a82ae86df)) (q (w 0x1d344e08a1500ea 0x24940df40758e9e 0x25cc04687968303 0x28545f189c10122) (w 0xcc0d2874d0e9e 0x232048c0750a96 0x3c3c6fa408d834a 0x1ba45ed87e718fa)))))) (q (q (q (q (q (w 0x3c74383866b0cd2 0xef418183410006 0x3a4c1fb87c8855f 0x2abc72684331e6e) (w 0x220c44087fb0ee2 0x23dc7af84eb055e 0x6fc0818303077a 0x25cc2c08c2711a2)) (q (w 0x2884696801d0ee6 0x28545f189c1011a 0x114367874d0e9e 0x166c01989f71466) (w 0x24403a854f0a96 0xabc3028d8880eb 0x298c3fc88450bf2 0x1e643cd820d0416))) (q (q (w 0x19c0ba89e30f2a 0xfdc1f8822b04e6 0xef40d78eb90692 0x3b641818a3b04be) (w 0x15fc40e408d837e 0x14fc088811f172e 0x4ac7c986088123 0x166c07c853f0afe)) (q (w 0x36c43088a150b96 0x1d4541809111a2 0x21143b88a8c835f 0x2fc42e086091476) (w 0x6fc6f588f70606 0x207432580e90226 0x161c3088a15035e 0x1143678bc10b96)))) (q (q (q (w 0x69471a803312aa 0x23446d8859b0a7e 0x6be03a8a830122 0x28ec30483c91875) (w 0x18445f88a150b82 0x37ac73985cb0b0e 0x213212fc59b0a7e 0x11412f812b15ee)) (q (w 0x49c0df812311ee 0x3e404888d1035e 0x1b3c03a8db11506 0x94c613808c8123) (w 0x288451983410006 0x5a40d280751c6a 0x27dc022813d1e96 0x281c3a68a150066))) (q (q (w 0x1d471a87d50122 0x2364268033034a 0x234468870910a1 0x38d4510803313ee) (w 0x371a019c1a500ea 0x169c08183c90652 0x1ce4019407591be 0x3c7af8a96811b)) (q (w 0x97e1de8e1a835f 0x1e6453187f91b75 0x257a157c3c10f2a 0x1ba45bd432987e2) (w 0x137425643358b3a 0x10ac15b82368757 0xc840a5814c846f 0x1dc44118e3b063e))))) (q (q (q (q (w 0x360c447888b0fca 0x17541fd8e171a82 0x11418187390066 0x2aec1bf81bf077a) (w 0x3504456414d84a6 0x53446087390122 0x6fc1298abb077a 0x1d046b1409186fe)) (q (w 0x2ac2048c2530122 0xe24048414d877a 0x191434190ec8123 0x2d3c43b822b150a) (w 0x230a1f3c6e71732 0xe2404883e98e9a 0x2cf471d40919856 0x15cc2e5812b0e42))) (q (q (w 0x1a0c210c3fb0ada 0x11436784810bfe 0x1d443d488c28857 0x29e40df44438d9e) (w 0x11ce3a689b288b3 0x1ce4022803307f6 0xc0c3c4449f8886 0xb5c55b866e8947)) (q (w 0x1f9c5a0885b04f6 0x1c742bd84d909ee 0x2e64287c7051bf6 0xc0c2518883111e) (w 0x1b3c3198a79037e 0x127c1f483410006 0x1140488965141a 0xcc22189b30dce)))) (q (q (q (w 0xe04615449f8e72 0xef42b0c1bf0a9b 0x110c4d983e9093e 0x110e3a0885887d3) (w 0x32c428743e987d2 0x128c441888f1732 0xc0c1a080030dce 0x1d341f4449f877a)) (q (w 0x4445a3844887d3 0x14fc5738db11b86 0x164669e81be8a1f 0x6fa308c6631205) (w 0x18444d846159c72 0x25f446f85c30a1e 0x26fc01983030412 0x1d0439c8fed136a))) (q (q (w 0x12ec0228c2b0542 0x256c10883e9097e 0x184401942a18122 0x12fe4d880450e72) (w 0x11f47b88f9f1a69 0x3e3231ec6910a42 0x240c6938b9b0d42 0x30ac362857302fe)) (q (w 0xd043678e0d0902 0xcc3a089bf07d2 0x38e40df83030e72 0x5fe0228091097e) (w 0x17fc1158b9b1205 0x121c24689888cdf 0x55c34889888cff 0x237c33f85730cde)))))))) (q (q (q (q (q (q (q (w 0x18744da820912fa 0xc0c4ad86cf0d8a 0x1140488e39037e 0xcc1f48741137e) (w 0x5fe0bf84bf0e72 0x4ac2b885870a1d 0x103444787e5068e 0x327c2a2890314c2)) (q (w 0xc0c0bf88bb0d22 0x1ce40df89bf0066 0xa8425f8e390e82 0xfa402286cf0422) (w 0x177420683e482ff 0x5fe74f817e8543 0x5fe0bf874f1171 0x166c2d390230aa5))) (q (q (w 0x112225fc8c10a7e 0xe1c4a08fe521be 0x14fc6d88ae71f92 0x24402283410d9e) (w 0xe2c615450f8c3a 0x19fe2a0901c8cdf 0xcc340c6631159 0x1a8e46080450e72)) (q (w 0x127a384d0e11cc5 0x39940df477387f6 0x1e5e2a686a28f13 0x425c3e4c49f11f9) (w 0xfec3cb87d5837e 0x18cc30e88690066 0x5fc1f48091008a 0x2c9c2b048418dfe)))) (q (q (q (w 0x210448783f90292 0x2106351817f008a 0x18cc43487730065 0x1e5c0df86ff008a) (w 0x21044b189fb0c3a 0x2e9a3cbc17f0122 0x428c0df48418dce 0x1e5c35183f90a9a)) (q (w 0x1140bf809112c6 0xfec046454d9216 0x216e0bf8851808a 0x8da090c121037d) (w 0x127c447896b0ff6 0xd040018e17176e 0x18cc04683bd0dfe 0x5fc1f48091008a))) (q (q (w 0x158442d854d0f2e 0x1bfc3b942378d46 0x17fc0958c1c8a9b 0x340c70645618ae6) (w 0x3efc351c0450682 0x13fc116834b0256 0x1b9c38e8cf11da2 0x22cc42d80450c66)) (q (w 0x1fc45428a5b0122 0x5fc3f98a63196a 0x8dc2ad8e39097e 0x339476d422d87d2) (w 0x14946f588f104ca 0x19fc7318691128a 0x22ac44881251be2 0x1b9c1168ba51bee))))) (q (q (q (q (w 0x1ce4371853f0066 0xd043678e391166 0xfa437f80450122 0x188442d823702fe) (w 0xcc6a087c8845b 0x8b40df83bd0e72 0x1bfc02280910c66 0x8b642d817f07d2)) (q (w 0x2443198e390fa9 0x5fc1f486ff008a 0x1c2225fc85b046e 0x1a4c149831116ce) (w 0x36b428681bf1b3a 0x22cc462849f0c3a 0x8443678633097e 0x1bfc0228091084e))) (q (q (w 0x216c11b817f07d2 0x1c5a116c08d045a 0x16cc2a08dc1065e 0x8b45b242378de6) (w 0x127e3a08a1e865f 0xfa411686911b5a 0x2447dc8a1e897f 0x139c26446f3845a)) (q (w 0x3f941d2853f0e22 0x8441f486030a1e 0xcbc30e817f084e 0x1902287c6f3097e) (w 0x43c4004801514f2 0x1141a086cf0a1e 0x187425f832f0122 0x36a478944bf8de6)))) (q (q (q (w 0x36b40b5850516a6 0x8b41f480910c3a 0x1b3c25f8a79093e 0x127a197c32f045a) (w 0x198c48c449f845a 0xcc1168741140a 0x3be225fc0450e72 0x1a743168da7007a)) (q (w 0x36b425f8545070e 0x1b3c197849f0c3a 0xfa404880450682 0xcbe0bf84270422) (w 0x8b4048897118e6 0x127e2e288e687d3 0x3c4a1f4c74107d1 0x46c33f8acd0c7a))) (q (q (w 0xd0442d905511ea 0x1b3c371862102fe 0x824022830307d2 0xcbc467817d037e) (w 0x8b4048874112e2 0x5ae0b58c6e8123 0x28120bfc51f05d5 0x12aa116c8591896)) (q (w 0x3b4a197c485181e 0x405a1f4c5290d42 0x34c473044bf801e 0x1a0c0338033045a) (w 0x3092116c8bb0122 0x21644d988e90786 0x12fc2e1822d0a1f 0x1ce401983e9095e)))))) (q (q (q (q (q (w 0x3a84234847d0e82 0x14fc2a1854b065e 0x1141a086c50a82 0x1b3c371837b184e) (w 0x417c61f422d8b36 0xfa640988431056 0x11a42aa80d915c2 0x11a41f4844a8a3f)) (q (w 0x114773808c87d3 0x244613909b0256 0x151c2ea808c8a8b 0x1b8c1bd85451362) (w 0x2322a2c12b0d9e 0x23a41e1854b984a 0x151442c89b30c7b 0x16cc2da858d1cca))) (q (q (w 0x115422d83e90032 0x11f424084850a3e 0xdec048804508d2 0x2a2c2cd86cf0dc6) (w 0x18f442c451f845a 0x166c02285b30b6a 0x18f63a090c28a8b 0xdec4d985450032)) (q (w 0x36422a86cf0dc6 0xd3c7248d6a8c83 0x30941d685210d22 0xdec4d98045011a) (w 0x216461386cf0dc6 0x166c32085c501b2 0xdec4d985450032 0x36422a86cf0dc6)))) (q (q (q (w 0x419414c84fe8c83 0x18fc7c482b521ee 0x1f94115824b111e 0x14242b080330bfe) (w 0x641fc84eb14ae 0x4ac2e5858711fa 0x256c4b186a3196e 0x1141a08633037a)) (q (w 0x1b8c1bd8c270122 0x116c22a80110d9e 0x3c8c4b8456181b2 0x2440b481628c7f) (w 0x58e2ad80450682 0x35aa20acf550829 0x6e4125834f0502 0x1ccc34b8cf50bfe))) (q (q (w 0x165400c84150066 0x19042b081630ece 0x4406c811508aa 0x309c04880450682) (w 0x58e28f822d0b36 0x24402284150119 0xeac6f041b98b36 0x23c402985870bfe)) (q (w 0x258c3f786a3196e 0x309c048816b037a 0x8b40dc86cf1516 0x6fc3a681630a3e) (w 0x6e6290801482d7 0x3dc400a43ab89be 0x12b422a80550ac3 0x210c2a283ab094a))))) (q (q (q (q (w 0x147c0b1816b1366 0x1b8c1bd822d1516 0x58e3a681bf0d9e 0x1ce401983fb180d) (w 0x35440488045113e 0x112407c848512ca 0x15047f88a8b0aa6 0xdec4d9893f2086)) (q (w 0x5ae61386cf0dc6 0x1b142a884550ac1 0x8b60b586cf0c92 0x1542568af10371) (w 0x2a2a0b5c16b045a 0x5ac75088430d8a 0x410c61380450682 0x6e622e835082d7))) (q (q (w 0x410c421848502d5 0x1b3c371837b0372 0x5ae0228341184e 0x3d544228d591535) (w 0x6f47a287930f36 0x237c07c83331bca 0x256c2908b511532 0xdec6138091008a)) (q (w 0x8b628886cf0dc6 0xd463c98f550119 0x11409e80f902e2 0x137432143ab8122) (w 0x154c2ac86c50a82 0x2441d581bc89bb 0x183c3998d7a8757 0x1e6c7aa88450066)))) (q (q (q (w 0x2440228f450f26 0x223c3d981ac8a3f 0x1fc4390860b147a 0x418c5f5868314e6) (w 0x172c47e85ff0066 0x32dc47887390256 0x147c4b1853f0d46 0x4946f283ab11b2)) (q (w 0x8b426e80f90666 0x309c02283410a22 0x2320d6c6cf0dc6 0x1144b1822d9646) (w 0x8b40de43ab8122 0x309c04880450756 0xd445d743ab8d06 0xeac4ad889b1362))) (q (q (w 0x14c02a86a30bfe 0x6b401a8939095a 0xdec6138091008a 0x5ae0b586cf0dc6) (w 0x410c0b5844f1d41 0x1b3c371837b0372 0x5ae0228341184e 0x5ac240848507d1)) (q (w 0x1d340b190430372 0xd0436786e306f6 0x6fc6138091008a 0x1a742f581bc82c7) (w 0x34412a86450ab6 0x210c3f7844f0896 0x34661380910d9e 0x119428288bb1af9))))))) (q (q (q (q (q (q (w 0x1b1429f8559091e 0x309c0688c9b024e 0x1b1416840d1a086 0x1141a086cf1936) (w 0xb420b5c0d1184e 0x1b3c068816b089e 0x410c61380450682 0x119c3968e3c81a3)) (q (w 0x6b66138d7c82d7 0x30bc4d786e113e9 0x23409e8f550f26 0x309c022909b1f72) (w 0x24436786e306f6 0x25c4370808c8373 0x1b8c1bd81b912b6 0x24484d8fb90d9e))) (q (q (w 0x6b40dccc27008a 0x36c40b585fe835b 0x6b429f90ef11e2 0x5ae06880090d9e) (w 0x1b8c2a983330101 0x2f9a040c61d0d9e 0x38d212ac6911fca 0x952168c5590666)) (q (w 0x5ac63780810a82 0x3f94168416b81a2 0x6e46be42559856 0x1234245854104aa) (w 0x6e6613816b01a2 0x3440b5848d0359 0x18740408644835b 0x5ac03181b9035a)))) (q (q (q (w 0x2063a686cf01a2 0x3e52068c48d0bfd 0x58c040416b89f6 0x104c7434081837e) (w 0x256a0d6cc9b024e 0xf0c47341b98c7e 0x426c4fc42559362 0xd463678ce685a3)) (q (w 0xe94149832b0b11 0x1a4c34e85eb1b46 0x143a195c98b0c3a 0x166c022832b1b5a) (w 0xeae39c80332186 0x3092209c50f0089 0x6f44ad89710372 0xcc1d58413082a))) (q (q (w 0x166c61587410e72 0x24404083510e9a 0xeae02281bf184e 0x121c1f285cb21dd) (w 0x6f44b88f1b0dce 0x2441fd841505a2 0x18440de42d1808a 0x309c04882d112b6)) (q (w 0x6f639c8033008a 0x13ec1408d5b1965 0xb4634886430f7a 0xcf4696803d0aa9) (w 0xeb416886c70d8a 0x26cc42c87b7184a 0xd443a6859b037a 0x1b3c0228341184e))))) (q (q (q (q (w 0x23520dec7390066 0xa2c189854310d6 0x1a4475d87bd1086 0x1b3c4b2908b0f6e) (w 0xb4630e80450682 0xb446d686910655 0x1b3c39c86e3037a 0x16d42e1874d184e)) (q (w 0x2041d585c5024a 0x5d2040c163037e 0x90c0684163826a 0x6fa068c8bb089e) (w 0x5425f4125824a 0x17342cf8db6837b 0x239c62389b085a3 0x3284304432b940a))) (q (q (w 0xeae1dd90a686a3 0x43e21f2c6891c89 0x4d42ee840d14e6 0x37f45548ea68917) (w 0x13761fd83aa897f 0x105620984150655 0x11433f85530b36 0xcc3a787410122)) (q (w 0x1754527450f8e72 0x23a228fc32b027a 0x151650689b3217e 0x3e4089851f10b2) (w 0x20423484810a1e 0x15243a08091008a 0x152639c80330e9e 0x403432482670091)))) (q (q (q (w 0xd043a7838b0a92 0xc740488169008a 0x12636786e30102 0x622a4c1130cfd) (w 0x104c01940498092 0x166c3508d671176 0x12bc2a085511792 0xfa4049800f08ba)) (q (w 0x1243a08481090a 0x1141a0874f0716 0x1b3c3718081063a 0x2bca2b0c09102d2) (w 0x192412182671b6a 0x1d3c1c58561213a 0x5a402283410092 0x1b8c040831d0122))) (q (q (w 0x1263678dd50d9e 0x1f94478888f1a91 0x37f420680e90892 0x24645738db11b86) (w 0x1146b285870066 0x172c3a080810122 0x2dba2b0c6cf0ada 0x13f42ff84ad04ce)) (q (w 0x158478985898a12 0x20418e81690682 0x1b8c3a08091008a 0x1b3c240856d1572) (w 0x5a41a085888ac3 0x2440228081063a 0x1b3c240856d0dc6 0x16563a789028b13)))))) (q (q (q (q (q (w 0x3a422488f10856 0x2b9c6d88dc31496 0x3e9c6b285870066 0x15b42e585610b12) (w 0x20436784811572 0x1b141008091008a 0xd043a78c408857 0x5a436786e3008a)) (q (w 0x1586040831d0122 0x370c2cc80eb0891 0x16d420a40eb8aa2 0x1d0404880450b36) (w 0x104c03a89b0882b 0x244022831d16f2 0x237a03ac0810e82 0x15142d3832b0dc2))) (q (q (w 0x11242e5854900ea 0x10542a88dc301d6 0x24402280810a1e 0x15843a7808d0e82) (w 0x1b1410086bf1f4e 0x292a03ac0490856 0x3ae4fc890d0bce 0x11f47b8852120e9)) (q (w 0x1141a0874f0716 0x20418e809102d2 0x1d603a86cf0dc6 0x1d3c4df885f0119) (w 0x2164502813d0403 0x114024842b00ea 0x1263a080810122 0x11a4240851f0119)))) (q (q (q (w 0x154407c827f0b86 0x24402280759be2 0x12422a874110b2 0x2814341822c84ff) (w 0x9fc362853f1176 0x26fc42c8091008a 0x1cb4019422d8e82 0x8b63a7822c84ff)) (q (w 0xcae62682671bf1 0x3b428f87250065 0x150c6f880f90226 0x24c32483e908d2) (w 0x1d04048804504ce 0xcac22a832f1176 0x1b3c024874f1856 0x99e024845516d6))) (q (q (w 0x244022845500e9 0x1b143a780490e82 0x3a5c71d407584ce 0x204022808d0dce) (w 0x1a0c6b38032811b 0xef46fa808d07f6 0x8b404083031366 0x24403a89f9027a)) (q (w 0x30aa046c74f008a 0x236024808d0656 0x1544133c59b0a95 0x1d3c4d983bd08aa) (w 0x11403a808d0d8a 0x126040822d0092 0x5a402283410cdd 0x124040831d0122))))) (q (q (q (q (w 0x26ba024c74d0e9e 0xe6459440758e9e 0x4e400f80070f3e 0x2c5c0d98135025e) (w 0x1e6456b817702e2 0x2a341e485a70fae 0x11418183410006 0x1e04880810206)) (q (w 0xcc3a790bf1365 0x1143a68a0d0e72 0x7e3a088590102 0x1d3c01984dd137d) (w 0x20400f80070e72 0x1e3a08091008a 0x206434e80f30749 0x3f5c6d6850d189e))) (q (q (w 0xe2c3a089510c3a 0xc7402283410e9e 0x5a436786e30102 0x44c068401f8122) (w 0x23629f80491a5a 0x242f2815f1bd5 0x1141a086cf0016 0x34629f809102d2)) (q (w 0x296c0468dfd04fd 0x5c460b879312e2 0x20642bf89190256 0x34b45e080f90226) (w 0x1140408303143e 0x1d0402489f512a2 0x7c068853f0122 0x23200fc74111ea)))) (q (q (q (w 0xcc60b895b0e5a 0x3e42e589031496 0xc0c4da8d2d1782 0x14fc49580450102) (w 0x24402489af01a2 0x38c42e18c9e811b 0xe2c627881301e6 0x23430e8c2b1282)) (q (w 0x237c495853f01a2 0x2440b480450682 0x23600f8081063a 0x3cc71885c30031) (w 0x131c2108f84825f 0x1a0c097844b097a 0x1a742f5412f8a7e 0xe942738db08273))) (q (q (w 0x6c0798fe51e6a 0x3f5c4a08139025e 0x20402286cf0a7e 0x43a2079cc4f0c3a) (w 0x2b9a09cc17501fa 0x21445d480f904ce 0x114181808d077a 0x1d3c0408007003e)) (q (w 0x3e4458890c803f 0xef429f80d11a5a 0xc0c3a688e91366 0x1d0442c8049008a) (w 0x4ba046c74f0102 0x14fc06880f3070e 0x20402283410d9e 0x18747578d670c3a))))))))) (q (q (q (q (q (q (q (q (w 0x26cc474893f011a 0x313c22440f38e9e 0x30246d88e310716 0xcc1f3859b01a2) (w 0x23a44d983bd01e6 0x5a41a086cf127e 0x2440228303063a 0x1d3c040874110b2)) (q (w 0x7c3a6808d0c3a 0x199c7674007800e 0x7e1de8bb30fb2 0x242a046c3f9164d) (w 0x20439c8033161a 0x27e43a08a05008a 0x1e00380910e9a 0x2162068d0e902e9))) (q (q (w 0x4f43a080810402 0x3ce0228091000e 0x1f0426d8b911391 0x41409e83410006) (w 0x27245c882be825f 0x80609e807300da 0x8ac34184eb1fa9 0x22345dd8e9b0bbe)) (q (w 0x1d7c413804108de 0x18cc3e387c11392 0x4f42ad83410006 0x134c86c840b080a) (w 0x20ec2ea86e710ee 0x8b608280fd1eaa 0x99e1e38f3b0e09 0x18cc116820102e5)))) (q (q (q (w 0x1f043c985d5027a 0x1f44133876d0f72 0xc0c3738f5510ee 0x80686c84050816) (w 0x8ba116c74d13d1 0x1f441008267025e 0x244c202840b10ee 0x175458690d91eaa)) (q (w 0x20407586e70606 0x1c2ad80490122 0x1d340798033008a 0x27a437089ae8103) (w 0x1143a680810e9e 0x3cc00380490122 0x6fa003c7390066 0x1aec54a403386fe))) (q (q (w 0x31e445b40458dc6 0x2063738bb48093 0x2c9a048c5bd1c61 0xfec5d440eb87f6) (w 0x413c2df40f38606 0x1d82097c52908ae 0x24313420187e2 0x1aec6c38a791ea6)) (q (w 0x382422d80070aaa 0xef41f688fc845f 0x256411780f915a2 0x8be2ad891f1c2a) (w 0x6fa13fc5c51ba1 0xdec0df42bf87b2 0xcbe1d086fc8657 0x324a1bdcfe50aa1))))) (q (q (q (q (w 0x35d40df437f8da2 0x175409e90c4870f 0xe8608d8acc8733 0x2b60ef82fd0159) (w 0x121ecc61f037d 0x5fa002cca91552 0x39c429343e791c2 0xbce17981be87db)) (q (w 0x1bfc0dc83bd0249 0x1ce44b941b992b6 0x256436990c68827 0x10563a7812b027a) (w 0x30c2210c59d0a0d 0x174c3b4442ba1d2 0xc1415c8a4088af 0x167472684330d66))) (q (q (w 0x29643fc83211fd2 0x1e4c3cc8af51842 0x1bea15cc3bd0f2a 0x23f449484010bba) (w 0x104c3a781b912b6 0x168c61041b992e2 0x1242237c7950572 0x23f2248c4c30be6)) (q (w 0x1d3c4ad89711082 0x25cc0dc8ae70b36 0xc4c0df44db8e72 0x13766c28aac8627) (w 0x22cc1d68aa32171 0x11b42a3841509ba 0x6fc003896912c2 0x6fc551804489bb)))) (q (q (q (w 0xae615c8176808b 0x141e374859d1755 0x13741178bf50dc5 0x256c55180450b36) (w 0x1160df85d70e9e 0x175c2a384751825 0x25641b490bc845f 0x8bc2cd85a71c0e)) (q (w 0x6fc02288b3082a 0x256c003896912ba 0x425c20940458e9e 0x1d3c4ad88fd008a) (w 0x25c40dc84db12c6 0x19a428c8b9e808b 0x2e943578ba88373 0xde40df422f8776))) (q (q (w 0x104e81481be86f3 0x6fa20ac15719c5 0xe040df42138426 0xcde19b81be8703) (w 0x6fa19dc33b037d 0xda40df43398672 0xf361e681be86d3 0x6fa1ebc3d7037d)) (q (w 0xcfc0df433d867a 0x4a618e8128867f 0x6fa087c10f037d 0x4740df4115822a) (w 0x49e09381be823b 0x6fa199c333037d 0x8640df437786ee 0xd961b281be8433)))))) (q (q (q (q (q (w 0x6fa1b3c367037d 0xc440df430f861e 0xf461e881be8623 0x6fa1e9c3d3037d) (w 0x8840df421b8436 0xe4618e83908443 0xe321c5c31d0715 0xc74111438d863a)) (q (w 0x8a618e82288447 0x6fa1f1c3e3037d 0x2a540df43e187c2 0x13765e981be89b7) (w 0x6fa287cbef037d 0xf7c0df451f9716 0x15165ec81be87bf 0x6fa2a4ca47037d))) (q (q (w 0x30e40df454b9822 0x15fe5f481be8ac3 0x6fa1a1c343037d 0x2ef40df458996ea) (w 0x179661681be8bbf 0x6fa308cc91037d 0x221c0df416782ce 0x18fe32581be8c3f)) (q (w 0x6fa320ca8b037d 0x5940df464b9aae 0x109621281be82cb 0x6fa337ccd5037d) (w 0x38bc0df46899b8a 0x1a8674181be8d3b 0x6fa351c9d5037d 0xc746ed46cf9ae6)))) (q (q (q (w 0x6a60d481be8de7 0x6fa37dcb81037d 0x191c0df4709925a 0x1c7672f81be8c8f) (w 0x6fa392cbcf037d 0x10e40df472d926a 0x1d8657081be8873 0x6fa3b3c96d037d)) (q (w 0x317c0df47698ede 0x1dbe79e81be8edb 0x6fa3b9cf41037d 0x2b240df47978f7e) (w 0x46608c81be8f3f 0x6fa3dbcf87037d 0x3dec0df47b998c6 0x70618e81c08f7b))) (q (q (w 0x6fa3dfcbf5037d 0x3a240df47c9a126 0x1fbe18e8dca8fab 0x3b62428c31d20f5) (w 0xc74808485b863a 0x21ce78281be90d3 0x6fa443d0b1037d 0x410c0df4837906e)) (q (w 0x36606c81be9123 0x6fa44fcadf037d 0x3d40df48a9a156 0x105e18e841681eb) (w 0x6fa1d3c31d074d 0x339c0df421f843e 0x22ce6ce81be9163 0x6fa211c31d0845))))) (q (q (q (q (w 0xc7415246998d32 0x22d662c81be854b 0x6fa45dcefb037d 0x5f40df437d86fa) (w 0x185e18e861682fb 0x6fa44bc31d112d 0xd140df48d59d0e 0x236677581be868b)) (q (w 0x6fa474cc23037d 0x42b40df48fd9dd2 0x244e4e281be921f 0x6fa1a7c34f037d) (w 0x260c0df417b82f6 0xc7618e8626923f 0x6fa313c985037d 0x8dc0df49259316))) (q (q (w 0x6b60d681be846f 0x2320dfcc8f037d 0x214487408d8292 0xc9a487c1870316) (w 0x414592492d840a 0x24d63738b289267 0x1be637c83110d95 0x1c2c10183ad0679)) (q (w 0x24e61fc84308e17 0xf4618883d10679 0xdea0d1c58d0345 0xecc1ba437b8a7e) (w 0x1636181893486eb 0x24d62d38a65166d 0x295a49fcdd11fc5 0x30143d249418a7e)))) (q (q (q (w 0x1e963f887f514b2 0x1e9421690331719 0x167c2ea87e717b6 0x25ec7e1459f8b4a) (w 0x2e343e081f50ebe 0x40cc8108c7f07ea 0x167c6ee90e5085a 0x2ba464e459f8baa)) (q (w 0x439454288451912 0x408481987930f36 0x254607d8fc28b4b 0x211451c8d211a29) (w 0x1e946ae879b0b4a 0x16964a889db1456 0x245a3d2c6ad1ce9 0x2a1452c812b1fa6))) (q (q (w 0xeae1fc83aa92a7 0x1f8657a8a630fc1 0x1b9c4abc73d1471 0x220c38685a71422) (w 0x1abc1dd8a8d0ee2 0x257629f8ac092b3 0x245a4afc45d1aed 0x39aa4b0ca391f82)) (q (w 0x27724aec01712ba 0x33b44af89678e9a 0x21a24aec95d0a7e 0x1dd400c495f9b86) (w 0x4a42ba856f002e 0x14fc35b8dc310d2 0x120c6a847759cda 0x3ed44bb857292d3))))))) (q (q (q (q (q (q (w 0x25ae836898702be 0x68426585ed0b31 0x1adc0af84490aea 0x312400a41a192d6) (w 0x7a2265c4830aea 0x14c430c875312d2 0x15440d084cb0ad6 0x257429f896b1b86)) (q (w 0x1dd44e541a19cda 0x3a42ba80190bda 0x68473680111122 0x11240ab84ca8023) (w 0x3ad408889370aa2 0x686736853f02d2 0x120c265805318d1 0x374436889dd1cda))) (q (q (w 0x25ac0d080110226 0x14fc0d080110226 0x14fc2a98e6d12ba 0x28dc20680048023) (w 0x26944798a39122e 0x33a43f14005919a 0x1c8c16381908343 0x19a40728e2b03ae)) (q (w 0x39620686e70cd6 0x298c424870b0c45 0x1b9c072880883d3 0xc243738ec281cb) (w 0x1ec444781a101ca 0x13ac2ad87e30fca 0x186c51585750256 0x396334866b081a)))) (q (q (q (w 0x64456d85e30b09 0x1d6435983090466 0x19ac33480e5068e 0x423c275800303d2) (w 0x4ac2aa8451000a 0x166c67b85ef0a7e 0x23cc0a988cd1456 0x3a3450e861b0b7a)) (q (w 0x16ec51b86e701d2 0x28e42ba8917081a 0x641bf89a51282 0x442dc8e6b0b5e) (w 0x306c6344005802e 0x4ac67b80050f2a 0xdfc2ba8153119a 0x442dc85af0032))) (q (q (w 0x2cd41bf8a25002e 0x442dc85af0032 0x200c77b40058a7e 0x12b2072c54f094e) (w 0x14c4002815f00a6 0x41b436f847b0aea 0x2a2426040e98a7e 0x24dc23d853f01ca)) (q (w 0x17bc07481691c06 0x3b5429880050022 0x1600885af0b72 0x462d4857b0511) (w 0x3961d6859b1849 0xcea074c0051365 0x55c0c2415f8d7a 0xeec6fa41a1810a))))) (q (q (q (q (w 0xab411141e98606 0x3d7431585550072 0x2812144c6b90d76 0xb1e1de83bb093e) (w 0x22742998e531c91 0xc9c57a87f311de 0xc264b182030446 0x10cc3b8825d064d)) (q (w 0x308478e87f31106 0x18c43338711140a 0x976163859b08b6 0x3e412e80390611) (w 0x185c1638963000e 0xc47a9430988b6 0xc2418e90610012 0xd2184c45b000e))) (q (q (w 0x139c00a852108fe 0x1504110862b1056 0x377c83085590d8a 0x309201ac45b01b2) (w 0x1c442cd8a0504aa 0x2b3c31585511332 0x1b8c35c86bb0da6 0xd4092845b084e)) (q (w 0x9545ef8b30864f 0x15442cd8711140a 0x2d8c31886c50cce 0xc9c1b483331332) (w 0x116c2138035024a 0x1b1412e8550806b 0x332a12ec45b16c6 0x220c4b1877118f2)))) (q (q (q (w 0x26c41638f1d04ba 0x166c3888a050e9e 0x18c436286670aa2 0x25fa12ec45b16c6) (w 0x12bc255842309be 0x1c2c0826b1ea6 0x26c4163c3090dc6 0x3e412e845b0e9e)) (q (w 0x12ac4c0862a864f 0x154413586c5095e 0x97419386171fe2 0x97622d86e301f2) (w 0x97483082c70ab1 0xd422d874f1362 0x32b201ac74f1362 0x2eda12ec963000e))) (q (q (w 0xc244f342c78462 0x27f412e89fb0ca6 0x258c3a789b1000e 0xc263a68a0284bb) (w 0xc9e32390b30a3d 0x1b9c1fd8303003d 0x1b8a00fca03064e 0x280c1c4801f0d72)) (q (w 0xc9e2c08a02803f 0x21dc58a8a8514c1 0x1a8c41b8b990d9e 0xe244fc87c90242) (w 0x7c19386bd0d76 0x432450189b10612 0xc2419386bb13f2 0x26c418489f911d6)))))) (q (q (q (q (q (w 0xd1e2a18d2c803f 0x280c00f8acf064d 0xc9e3a08a04803f 0x266200fca03003e) (w 0x1d3c501801f123a 0x1d04501401f9406 0x127e39c8a0286ff 0x2dc21bfc37f1409)) (q (w 0x281c1bf8a0311d6 0x116418489f9093e 0x280a265ca030da6 0x76412a44e78e9e) (w 0x26c46848f89113a 0x298444787fb09ce 0x34c426589990462 0x27f41bf849f140e))) (q (q (w 0xc244fc8a03000e 0x139e485801f12c6 0x97600f825d1405 0x166c2d38ac72179) (w 0x280c1c0830913f2 0x30c34a85fa8a3f 0x27c2498d050a4a 0x1ce41ef85c302f6)) (q (w 0x42f40c3818d1b22 0x1c49d83870cfe 0xe04273801f0612 0x125c12e90dd1406) (w 0x132c61289988187 0x30c12a849f140e 0x9741bf851f084e 0x29841188fa08187)))) (q (q (q (w 0x3c5c58a89990802 0x243c2128a070256 0xdfc06189e7093e 0xc244fc800713fa) (w 0xe04273801f12c6 0x280c5b88a0304ba 0x30e08d8dde803f 0x38248228d8710e9)) (q (w 0x97626f85c882f7 0xdfe1e485a71841 0x12ac27084fb0379 0x1504362845b0c56) (w 0x5ec70490451b0e 0xdfc2eb858282f7 0x28444798a37122e 0x1294042844a870f))) (q (q (w 0x26c3f743df895e 0x4114225844f0956 0x3edc22d854b1c12 0xe2479f442582f6) (w 0x26cc11883a88927 0x264448189bf136e 0x18c40d2875712b6 0x124c14486e30d4a)) (q (w 0x152c3a787391c2a 0x16cc71385310186 0xf7c29084df002a 0x36cc8228e091f6e) (w 0x214255806302f6 0x3e41c3428988b6 0x16cc2418289003e 0x109404280150956))))) (q (q (q (q (w 0x166c6ef80c30a96 0x14c46d984df0a22 0x5ec7db83df0a42 0x30e822845b1c12) (w 0x18aa0bdd0250b91 0xe1e22d82898d4a 0x23cc4d283c913c5 0x1b8c1ae88cd146e)) (q (w 0x379c101826b04c6 0x9ae03380c30d4a 0x9ac01ac0351405 0x3b42b783870d72) (w 0xbc094809d10d2 0x15042c385b31bbe 0x14c4299852102f6 0x116c25584a509be))) (q (q (w 0x3fcc0bd409d8186 0x3b6085845b1932 0x24c01788971bbd 0x9a4111410b88b6) (w 0x12bc352863084d7 0x3a3422d802f0072 0x26942c68a38805f 0x233451b8a1111e6)) (q (w 0x21a41368ea51502 0x30c822802f0896 0xbe29f80051d1a 0x9b62df82031261) (w 0x8bc1c3c1c902d9 0x1e9c4de87990366 0x3df4552873f0fae 0x9b40d28739122e)))) (q (q (q (w 0x80c74680f90b36 0x12bc03385c90b7e 0x14076858704ba 0x88a136c3c908b6) (w 0x1ce4371907d025e 0x9b4508412f8b7e 0x4bc4668a3711e6 0x9742df84af0062)) (q (w 0xbc2c385670b92 0x116c002848101da 0x1252017c09d0186 0x3c72076c4bb16a6) (w 0x1dc435588830cce 0x26f41118f7d04d2 0x430c28287531c92 0x3d4c24a84a10216))) (q (q (w 0xbc04e859b08b6 0x80c47980c3119a 0x1b546e0412f946e 0x377c69b8fe1034a) (w 0x5ec50885410b16 0xf24097847d1dc2 0x274076859b146e 0x3b60178a0311e6)) (q (w 0x3d4c724826b0d55 0x70469780390a0a 0x3fcc5aa8671187a 0x233404e845b01da) (w 0xe60178a030186 0x28e44448add122d 0x166c39e8c2112b2 0x1d4c4de83c90206)))))))) (q (q (q (q (q (w 0x125451b86672186 0xe46f28f010c62 0x116c46688f31406 0xe6017809d0186) (w 0x1c24a874d0c79 0xbe04e802f0072 0x21c636887b0b91 0x377c5aa831d0d8a)) (q (w 0xbc00482a50846 0x4a2017c0c308b6 0x156436285431f92 0x30c22d802f0aa2) (w 0x21c7118014805f 0x1504379844d18da 0x15445f08e310d8a 0xe6017845b208a))) (q (q (w 0x1bcc22685210951 0x116c8228543037a 0x542908cea813b 0x113c14484a481db) (w 0x2746ef81130896 0x170c2da80ed208a 0x27622d802f0072 0x16d404e810b1b35)) (q (w 0xbe22d802f0072 0x6f407687bd0981 0x2b346ef867f0d8a 0xbc06c9045024a) (w 0x14c40bd403988b6 0x130422684a50aa2 0x364822844b097a 0xe601c845b005e)))) (q (q (q (w 0x2760768529208d 0x3b63de86c50c81 0x3b422d809d0071 0x214c31d4039805e) (w 0x183c1af8f44813b 0xd44668a11134a 0x18c41998f610186 0x377c07c90cb0d4a)) (q (w 0x1b1c82385110b36 0x3b426386b91c02 0x15442c380d9208a 0xe42a0845b005e) (w 0x1a941998630806b 0x1ae401a810b8dc6 0x411407684c7208e 0xe42a08ddf01b2))) (q (q (w 0x39fa01ac45b005e 0x233450888a517e6 0x42c01a84ab1296 0x3e486580c30d72) (w 0x15042a8859b1bbe 0x131c82385330a22 0x36482280ed0072 0x411c144845b005e)) (q (w 0x3640768039098e 0xbe22d9045005e 0xd62a185410379 0x14201cc061177d) (w 0x4f474e8949219e 0x1465428a590baa 0x22ea076c6b91a21 0x42e1878767048a))))) (q (q (q (q (w 0x245a097c6950d55 0x7d481f417b8cc6 0x178430341bd8d36 0x29642ea8abc8383) (w 0x17a42d54245950a 0x1774203425d8bc6 0x9ae2e18d5484d3 0x25ba136c5bd037d)) (q (w 0x5240f442898e9a 0x1d04022431d87f2 0x116144896512de 0x206a144c6d311d1) (w 0xcce67c89bb09ee 0xfb21d4c27d13c9 0x280a1efc4ef077a 0x1121f6c9f31b4a))) (q (q (w 0x1c78a43838706 0x17b445e4407917a 0x109609e8a4e8847 0x29fa22dc17b1471) (w 0x25c7dc44038806 0x103452f4493812a 0x1d8c5264495826a 0x124022449fa05a)) (q (w 0x128660f87068093 0x2f72254c7970089 0x1922255c5f91612 0x3e0a265c6451eae) (w 0x203226fc10500e2 0x5c480f807318fa 0x13863cc8aaf02ee 0x2e62f480b903a9)))) (q (q (q (w 0x1a72273ccaf0e3d 0x112415f83cd0346 0x158438488710d12 0x1722277c12106f2) (w 0x2d342c3879f07b6 0x38440f380571006 0xde40ab8d910312 0x1c242b084e30242)) (q (w 0x13de82584a689c7 0xcfa13cc2790089 0x86c02244fb857e 0x141636483388437) (w 0x43c28fc3130675 0x149684f8af2821f 0x2772271c4e309dd 0x1582277c15302ae))) (q (w 0x60600f84e30302 0x15ca271c1e30ed5 0x55c0c480570a0a 0xde43cf87a88a0b) (w 0x2434331899a8a53 0xaab 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,15101255881),(3,2040039),(7,119860593524869),(8,20771337607270500553677534112361201693),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,14362550358),(16,153933305790469),(18,1459208065542299657),(19,1207024627612819469),(21,84627611602420354080899078),(22,128450877253388956818538501),(23,1876169),(25,136901614182452),(26,14161658060),(28,9076694405056833142919),(29,66498963746517840032841861),(31,8449347462419258081413),(34,1376296),(36,1121479873723170840),(37,10551960982613777399815),(38,38386973832963681350451225),(40,1022576859423557065249462099972),(45,13825794191),(50,609136323133350497794323972231),(58,136902620020800),(62,178283314408939000453610389508),(64,4686036004053637832752),(70,4612077867332788461599),(72,15100780691),(78,15237506057474526461990),(81,1207024624592855044),(82,1148554259388358860),(86,7674768878700193783944),(89,76167935017930529062690840),(90,4422080338314117699579800034803847),(92,86442881931259165720920081),(95,9961593115210722435078),(96,3800358072196891090951),(97,15369576601),(99,31132238211059700178690070),(104,119996218102232281298157586),(105,15436906723),(106,547227834528895546174341185669),(108,13154541620),(114,8154312130736572342327),(116,968384433688936512),(117,4686035980413466746902),(118,1148548762098712766),(121,4685765761687045447700),(122,127008962437172),(132,10801235123717297160016108834881994773),(133,40878426302497288868861098451729965108),(135,828752501658509364),(138,10000425012),(139,8117414155484079988869),(140,55617007907890002828402740),(142,84122639835188),(144,10268876852),(146,10537312308),(147,10000310324),(148,5756068780064155664437),(151,1062963875161702575),(156,983009018693486863787871092757),(166,37781330187413862595395608),(167,421964425521710937570674693505602948218884),(175,1112490274037334068),(177,1261038134314082312),(178,1121500773101920308),(179,963868736682508340),(181,1108012517094465743),(188,869298643609600052),(189,136347965382711),(190,138548733771828),(191,1013429776416292997),(192,106113140441140),(200,2150128559605231334346751075393563),(201,139650863194285),(206,8080498149338322731155),(207,66195809909387146512580765),(208,7933005263191407755399),(209,121508518396059),(210,17047003262),(212,118210989957172),(214,120958628175924),(215,981897979001733253),(216,11806335077677747380245),(220,37782658542159797596684305),(222,123622995624126565484666905),(223,120960373202996),(224,6937277362911205783907758458003481),(231,10551758312384208519190),(240,1013431975908974737),(244,2398355982999265452054),(247,14905469169393964777511),(248,2576175537922622588514282166984740),(249,1040449724912705683),(250,1261055727171215367),(251,7121267462453429715080),(252,548888),(255,89618586804285),(256,14352044306644888641580),(263,10773132750418941878293),(264,12886237208),(265,95119098552372),(268,92919806599220),(269,125905154768936),(271,74356022284786945529905204),(272,125905155432500),(273,774711505958502453),(274,1026915284316102788),(275,571993285661219343515241431172),(276,1026915284114505781),(278,136902620217416),(279,37782510824075525559132180),(283,626472017524212379006811807796),(290,15237582622516415488022),(293,819750800968704134),(294,1035927981531660455),(295,1035923583082487942),(296,1035927981531652233),(298,7896071240446439505981),(299,4612140932571649646633),(300,2398324448454548594696),(301,136903627563161),(302,2576128491969815615461235752165404),(303,11363757335096324431892),(306,833265998501306502),(307,114859316620756203868667949),(308,1720444883153936415),(309,7564011834922329342097),(310,123709152272436),(316,828759099466383400),(318,17614096561584327188257083269163991089),(319,139101711081605),(321,1135012671562997812),(323,11363464594523139940357),(324,16711606324),(326,20771337592410081520240230993746149422),(328,8412706204991989809284),(329,102266259734690),(336,4686022487209253724191),(338,702645114753835061),(339,105016045478050),(343,1265580220942393389),(344,138554371768461),(348,1393940871747516479141375800033539079272562696),(351,106115556941876),(355,38388006922689403123310633),(357,631424986976031819071848169606),(360,436899197472710678),(371,7121222419309793493125),(372,106115355779234),(373,114362699792517),(377,123709487816756),(378,7416370328337436999816),(383,2535563670948496279326200072478766),(387,15385134050510213914643),(388,15101247574),(389,28412155085388391460806675),(390,3579082729298824781846),(391,12282388532),(392,12550823988),(393,12013690932),(396,55010810828463633773019189),(397,2576175538225075449395465035399212),(398,3210026233041367851037),(403,136903559970902),(404,562985691509088278),(405,136902151184436),(406,1008928926910300366),(407,1144052860663316669),(408,609124836788429574634028155030),(409,4259615214474626482376950595803867541219426348),(410,4612122919274396909628),(411,846777896962129972),(412,846777896961998900),(413,828760198978109492),(414,846774597487591476),(415,846777896022474804),(417,623979815286658157105034461236),(418,828746453270700084),(419,1026930676136566916),(423,103365100068916),(424,4685968444013859799102),(425,4279989567306056674019465418129553),(427,855785096552431766),(431,2892057),(432,1040455773166428295),(433,106115288719412),(434,101717107875892),(435,101717107744820),(436,136901614297140),(439,1540284404982276118),(442,15089999660526313381934),(443,106115288604724),(444,106115288473652),(445,1031445275578392782),(446,7932928714642998607924),(447,15385147560757058314260),(448,136901614051380),(449,106115288473640),(451,84627131802403763166281736),(453,7084382990302365024309),(454,9150449853405433495605),(456,9150449853404493840437),(458,9298127387684947132540),(459,37782510954696407897251876),(460,38387453493360439627014169),(461,126035017979635242799374362),(462,2150098845719631791801134525636612),(464,112713432015001),(465,1441221704109391903),(466,1062975421309206734),(467,7564047874164373119029),(468,3568289390562456733461773799184536994226585631),(469,2398324456700885835801),(475,1711436584052023325),(482,11363433064927097757716),(486,106115557187636),(487,869298643609600157),(488,842263300809064500),(489,139100906020916),(490,1139514621251829917),(491,106115557072948),(492,846777896961876020),(493,139101174472756),(495,7708107968795214563182757821292597),(496,139100905906228),(497,139100905775156),(498,38386973864497126689980463),(499,8523409190180961697925),(500,38386002167939151762148302034351611929),(502,103372308125991632708026390),(513,11437373171306787676191),(515,119860593524838),(520,262462633466165444101101944862),(521,869298092914188340),(522,1040449724912705671),(523,14020390255875379257397),(524,8523265057949247488175),(528,563003285842878534),(529,9150598493086072553676),(530,3468379737511575101460),(533,983009018693486863787871059973),(535,38388006850631809420886047),(538,29319919527911915526496276),(540,1008912430745722932),(544,106115154288692),(545,16711123040),(546,119998505593084561550729220),(547,1441221704109490231),(548,887298196832829572),(549,896305396087570564),(550,950348591616016516),(551,124804368744580),(553,14647012049144898576388),(555,1585320400987480137),(556,136905707692084),(557,139654620438583),(563,1026932878649892996),(567,382498151756759435198178190410558715895828),(569,136902083346496),(571,12027664488512367419398),(572,423386198627786759),(581,4685909887870237401113),(583,963883583378350214),(584,9408947489558740263112),(585,1139536060319146121),(586,4685720721840870203412),(591,435607955214782188190436114303638191620102),(592,14020471320668671541269),(593,130868618329269356340879401),(596,1031427681042202664),(597,479138343962291097193928092543165833510943),(601,1513259508011958288),(602,60450977016729465529049141),(603,210015244607582),(604,15053020595190753755202),(606,923326993851793540),(607,2576116100176383390432318338572308),(608,932334193106534532),(610,12986944728738600427593),(611,986377388634980484),(612,76170591758966841065111705),(613,631423777496863933123563667590),(616,307041169708493862060008423452),(617,114860939934234693262360653),(618,76775866352537745550262422),(621,120960373170228),(622,846777897297674292),(623,2213848002167801323525),(624,71282427402458384919758670520064876564),(625,7121271958906030137479),(627,38387896201690913341390870),(628,14093884498192760496175),(631,1117010915356762244),(635,8043685748527271575685),(637,7121271964953813876788),(639,4095636594410358423596),(641,14352044306644888551455),(642,609131486028015899737309896756),(643,563003286044237884),(646,127008962699471),(647,1121499673590530100),(655,828752501322965044),(657,8781663611061588770958),(658,69822882331462787459481686),(659,63144820480369490933441471402446692412),(660,9187347846799801090100),(661,4612122911576070422557),(662,314474552489409746191140593681),(670,1801489334743490578),(674,1121496923536261172),(675,3579091739247999762454),(676,1148524020133707828),(677,115461875507252),(678,38388006918185803495940137),(682,1008906380612730967),(688,118210654576692),(692,122608969900183),(695,122060220711062),(703,828760199582089268),(708,1139514621251829812),(711,4612077861835095908377),(712,7932946729590055813172),(714,16710631454),(715,76776087812551869449257115),(719,172881056634404904272801227475779668123673),(722,8052730660229118212312928069328921),(728,1117016417478754461),(731,1139540462795194525),(739,1139547059999326365),(751,6789203547829985910836),(752,1540281106178498585),(754,1022418281489924148),(757,15839568035),(763,136901412487222),(767,130857387475110),(776,139102315061300),(778,136903627317300),(783,68915560921586090655162420),(787,136902151168052),(788,8781681617762845589669),(794,15237474527328594223126),(799,125357748543540),(800,115462210887732),(805,6789203555527171481652),(806,8781690632659889864870),(811,828750302903738518),(815,38387195238940657437827097),(816,3579091739246523285552),(817,69824827285535),(818,38388006882169101574660118),(823,120960708747316),(826,314466089824141939459288670228),(829,860288146155643045),(831,14698127508),(832,684616968187600920),(836,7268863942936511954996),(837,115465919361883271307444302),(838,1648386740299874350),(844,81922609283096),(846,968358592548855860),(847,11806479192864413949969),(848,1139534415212519476),(858,120960708747417),(865,1130507972356915350),(871,564561413225772584451523641396),(880,38388006895679900658098201),(888,77078282130749906077515828),(892,9408947487359112798260),(893,828762947757178932),(894,1144052860663316666),(900,120960708714548),(903,11437553318590417354790),(910,1121496923536334900),(914,8117513257766230212660),(915,3449161),(916,138555311210687),(917,8523409190181364228249),(918,136900204765236),(929,4686035996357056512053),(930,136347965448279),(933,26296534923593984560586777),(941,14499438108649850052614),(942,139654687866976),(943,1787965337157812228),(944,896305396288897076),(945,1823994134176776196),(946,1842008532686258180),(948,1112492474402897972),(950,626473526762809309505466318900),(951,76775866172376164510892084),(952,3547445),(953,475426708082676179631124676660),(955,37781330178397317089099784),(957,3318029),(958,24483625863555102978187268),(960,3318031),(961,3350799),(962,3481873),(963,3547409),(964,84672462872628),(965,19949194611137382822494212),(966,9187514498681872695496),(967,255041944812201889348811350041),(968,3568263527607189246879915393821370851401130001),(972,3514649),(973,3547417),(974,136905774579814),(975,1112492474402766900),(976,3318043),(977,3350811),(978,4612122919273859915805),(981,3547421),(982,3383583),(984,3514655),(985,3547423),(987,139100570230836),(988,77078171616918100075774004),(989,8486470657789723353222),(991,74659581981825654540410932),(992,1783483730447679532),(993,14499618272979467206722),(994,1819512527466643500),(995,1842030525603495980),(996,55617155432282649463857204),(997,29233154995240032919045565305617155745198672855044),(998,11252991316006586122306),(999,14794766178158820032578),(1001,1126035161940942995),(1002,125906430500916),(1004,4611978786491584626724),(1005,4612235510914549719069),(1007,2398346975800010784799),(1008,126035128867268016761905172),(1010,3547447),(1011,14942340130748496445506),(1012,124826092304153396034289690),(1013,76773504723375066968408117),(1014,1441187618040832017),(1021,3547457),(1022,3252549),(1023,3252551),(1024,135254830145559),(1026,124809335308436),(1027,4612235513111626752041),(1028,1878068121400131634),(1029,3318109),(1031,1026900988382969956),(1032,900800198816596040),(1033,864771401797632064),(1036,1134987379439861884),(1038,1143994578694602878),(1039,15790975927630359339028),(1041,3449175),(1043,3514711),(1045,963850593599782998),(1046,819735405523927094),(1047,8376949633909195151592244694401028),(1048,307041169708493860410606764060),(1049,1035908187637710950),(1051,8412661163494734856244),(1052,684627416702812184),(1056,4686035998008135917599),(1057,1008886589873487968),(1059,1144039658134233161),(1060,3416421),(1061,3449189),(1062,139654687866944),(1063,1585335794821341257),(1064,7932924180253085802549),(1066,3449191),(1067,3481959),(1068,138555176222816),(1069,1139537709519003701),(1071,38386973832963681350492182),(1072,7342241041083630084118),(1074,1135012671898640540),(1075,69822587354720235020370070),(1076,5756068781163868618805),(1077,1144052860663341242),(1078,1040455222470844551),(1079,1134992872366907445),(1080,106113812078644),(1081,7121289979352054923316),(1084,4611978782643293831199),(1087,29319919473868719998050326),(1090,828750302903738504),(1091,846777896962039860),(1096,14765154356),(1097,37782916652445147639242774),(1098,55616491349508640773226512),(1103,103366442246196),(1104,37782510824075525693349910),(1108,1148524020133584948),(1111,4686035992508765741087),(1112,136905708019764),(1113,125909249400884),(1114,1031425481684066356),(1117,609124836751513567388557918260),(1118,136354073264332),(1125,11363649245956354228265),(1130,950360687451996212),(1131,7268841412844082880644),(1132,100616321048628),(1133,12617996332615759814681),(1136,1040455223679312073),(1137,1116993323170717828),(1143,1441187618913329169),(1144,1108003719927357575),(1148,118210789040263),(1149,28412155085398837223964697),(1150,138546787024920),(1151,1035945575529382021),(1155,80273342496798),(1161,63777921358638847949439028),(1162,936859236700463249),(1167,1134989028707237940),(1168,15053034108739421585474),(1169,1031445275376517253),(1170,127008962355252),(1172,1441221704109490207),(1174,11363464594522804396052),(1175,28412966809700322802835487),(1176,38388006895661207014055961),(1177,11363433067675876794373),(1178,38388006895683749955411997),(1179,1335320),(1180,1441187618577842207),(1182,7932991765588678590617),(1183,9150575962989415014534),(1184,140202162643145),(1185,1035942826683719814),(1186,127008023109798),(1187,12986944727638283509791),(1188,103367843486942513972305945),(1189,9150490364358582894632),(1191,38386973832971928358608918),(1192,423386195674996755),(1193,15238127580613328953409),(1195,16644841598),(1199,66498668413960677508685877),(1200,76775939553963615659139092),(1203,123704857116804),(1223,29319661219451688064376857),(1225,125908847091913),(1226,11437553330685045162015),(1233,14093884496543895789647),(1238,77075810226508334890238102),(1245,32947139744644019507281964),(1252,119998505593084561550655492),(1254,1144014365272825887),(1256,11437373174605322559519),(1259,122060220588185),(1260,1035941177416278183),(1262,136349240836228),(1264,15237433991081509568534),(1272,122113314174702019414540329),(1280,12130544221903226470881691335905116169),(1289,16912449632),(1291,126459138613289),(1293,122406174390860263425384454),(1297,137455463973027),(1302,14020088513049668321325),(1304,15089828501747556081668),(1306,314466089898014505589604278294),(1310,1441187618913443871),(1311,124826276812123779788972063),(1313,76473782579684604398510133),(1314,15237402456538739040278),(1316,1720444885033271358),(1318,122113314269300151913193513),(1319,3468379737509561810964),(1320,3468379737509561810952),(1321,3579060201952221798408),(1322,12618009843414641926166),(1323,1148536116574019785),(1324,3383639),(1325,3383607),(1326,1265545583842869270),(1328,14093884498192760234015),(1329,3416445),(1331,37783433354953239219109968),(1332,4612235516962065334364),(1333,4612235513113774637133),(1335,15235514516),(1336,130857387319462),(1337,13023973324872827199510),(1338,12655038443398636167190),(1339,1540282755446104086),(1341,16846127252),(1342,1396149973036736534),(1344,1148539965200285846),(1345,14430011540),(1346,3383679),(1347,66797837569700770466988063),(1351,28412966787175725985407001),(1352,12618009843414641926169),(1353,101715093749800),(1358,1441220604597764125),(1359,3137889),(1360,210562987049040),(1361,101715093651496),(1363,64987179143083960426365063),(1365,16979828883),(1366,3579091739247999860806),(1367,3514721),(1369,4685909887870908629023),(1370,29319919473864323361112112),(1373,101709120864280),(1375,450657327019078901515644575798),(1377,1121518367771648162),(1378,8412152194057900466201),(1381,1261055726500126728),(1382,112713432014996),(1385,16711614647),(1386,136349710721076),(1387,3514653),(1389,262470492037476332793191841836),(1393,7933005284632488460420),(1394,9076626847213796114495),(1395,14765711508),(1396,193520556818509),(1397,3137879),(1398,139102315061396),(1402,3416373),(1403,2398324456700751585302),(1404,112713432014995),(1405,1148522920622260386),(1407,38388006850631808145678353),(1408,2398346974700297912356),(1409,1117022463114641508),(1410,1720444883154198590),(1412,1585320400450560031),(1413,1144045712428294318),(1414,38388006895662307666550809),(1415,5172559208745083154613084496306308),(1416,29319845718411576177057817),(1417,103367843513964111937658905),(1420,7748434234164989026331),(1421,869295894495019144),(1423,126035128835757662777286697),(1424,117657945956485),(1425,38387453493357689371549721),(1427,4611978786491718869014),(1429,136903559987286),(1430,314466089639638481471992684566),(1431,37783433282875301464145940),(1433,1896029188494884872),(1434,1040455223410835663),(1435,14020097521897922011165),(1436,2398346971949840908296),(1437,9076816019291618295955),(1439,1108009218089869510),(1440,274854729019115366590001463342),(1441,22065294554938933353062422),(1442,1540282755445891091),(1443,1040449725516685447),(1444,118210789040275),(1445,135254830145686),(1446,135254360244374),(1451,1117010917370028164),(1452,9076694401758298259591),(1453,4685765761687045423142),(1454,314470321470415540720478142508),(1455,4686035995257544867871),(1456,7416419867934143488133),(1458,136899399221272),(1459,9076816018191838306482),(1460,900819985864597567),(1462,13758963848),(1464,136903559659584),(1465,389300641935232441916208542080267184160785),(1470,4612235510914415722556),(1471,1387141674270367780),(1473,6936898554770341732061924385153049),(1474,1441221704109449264),(1475,16711139424),(1476,4686022487208448499743),(1478,14905541226988472623148),(1479,3579091736498750930966),(1480,2810167),(1481,4665501443022380666878840074731654),(1482,11437553318590417379366),(1484,1711437685778513980),(1485,38388006895662307465281567),(1486,1387199398496583700),(1487,4612172460519632535612),(1488,314467903397401870129397424169),(1489,3579091739246523301948),(1490,4612235510912603635741),(1491,4686022487209253806111),(1492,2398355985748044693524),(1493,4612235510914550038588),(1494,37782510954693659453530134),(1496,77078282337941328869294242),(1497,4612235516959917588540),(1499,4686035980413466746918),(1505,6493974569610130817105),(1506,63477573991950504935607605853692813374),(1507,1261030437330010129),(1508,115462211084421),(1509,130855843790957),(1510,828750302635278469),(1512,120956547833989),(1514,13154549853),(1515,1121501872612966424),(1517,14610298737421724516418),(1519,1445724207111176252),(1521,16711139452),(1525,15237582613718174720022),(1526,38386863053418398359134228),(1531,3925366737142386083887481578132847604015636511),(1532,1720444882952634419),(1533,2287643984011888607240),(1534,9408708773487305965734),(1535,136902083592256),(1536,124830114095222515898785879),(1538,3449113),(1540,16711868600),(1541,1002816059322052934992117514246),(1542,11437274089914821238809),(1548,2072640),(1552,15385147558008749203476),(1554,4686035995257544867895),(1559,1261048030589820950),(1560,1261037034399662085),(1561,125909249327237),(1562,532374972757682964120619630737),(1563,4611978786491718869030),(1566,139104865722574),(1567,15503483006),(1569,15237447501881062907935),(1570,4095636594410694066220),(1571,4686035998006323896349),(1576,1441187618913329161),(1577,1108012515416318085),(1578,38388006873161902521286687),(1579,64985740238497216365363254),(1581,117659959222405),(1582,4685968442362645954608),(1584,8302030229852285730952),(1586,38388006850641155605127193),(1587,8301904129062719258757),(1589,139103322128532),(1592,1720444885033402430),(1594,14093884498192089227295),(1595,9298194926832661831741),(1596,16711606441),(1597,11437373174605322436639),(1598,14647012062339038109700),(1600,1585320401323122719),(1601,4686035998008270356542),(1602,123708212748441),(1603,1396149973036507155),(1605,4056796395283044900504370476818457),(1606,71939609054679745840750600),(1610,16644579454),(1611,21103644608692608973194863281422131204),(1612,139102650998985),(1617,62871559003799854209179781),(1618,1585335794821341201),(1619,37782510824071675792039961),(1621,136347965464671),(1627,127008492937417),(1628,9150584977888808198276),(1629,262470492148165809933201719312),(1631,1396146124343336982),(1632,1026930673116053545),(1633,1261048030455603207),(1634,20771337609743961784390301034488209425),(1635,8032705751221024315005589015511069),(1636,14905446628855839596585),(1638,1148544913740849353),(1639,120960709066900),(1641,4685909894469454905366),(1643,140202431144086),(1644,3456759802611396243640586916833859183545827332),(1645,108312969494662),(1646,4686022494356415168604),(1647,1441220604597854239),(1648,1148555359436914878),(1649,127008023060630),(1650,76171108312835801694470319),(1654,968389382095954055),(1655,115461676867485035196833886),(1657,232759023920552554471440326663),(1658,9298167939327006572692),(1659,8043748802220925706402),(1660,269902968788186869195566759980),(1662,194065480204296),(1663,140203236565158),(1664,3456759802610970293228846808983953707041439748),(1667,1724948480633724969),(1668,11806488200064608313361),(1669,4686022485558174384159),(1670,136347965202495),(1671,1148554258851373191),(1673,4686022494354267406391),(1674,17114792060),(1675,4686022485558174400572),(1676,38387896201692564689477661),(1677,2398355985746165415956),(1678,136352864444457),(1679,136354744303657),(1680,1585335794821480477),(1681,76473265944715673285705885),(1682,1585381974309847132),(1684,74961333821337757129318409),(1685,7181353014),(1686,1026936177184374916),(1687,136354073288905),(1688,139652338819167),(1689,1144052852139499615),(1691,4686035998008136097852),(1692,4686035998008135876639),(1695,1720444885033402462),(1696,4685909879624235917343),(1697,14429167637),(1698,126459138351134),(1699,1540300897656692758),(1701,8523364146487838040226),(1703,936859236700397701),(1704,110514207334535),(1705,1035953271506206761),(1708,1585335794821365789),(1709,1135037413527888044),(1710,983009019209995691254937231378),(1711,2576128490155799620174094440783916),(1712,1441220604597739537),(1713,9298280511169976664088),(1714,140202431144134),(1717,905331838540906661),(1718,1585320401457192977),(1719,12986944728738600427537),(1720,828750302635163781),(1724,7932969247039242313876),(1728,4686035998005518393373),(1729,38388006895683748747452445),(1733,74357424376962982666748038),(1734,7932928701997742358663),(1735,8153897781426362400790),(1737,1143967638042107934),(1739,37782510954696409709248534),(1743,1116979029519540358),(1744,1585320400987488287),(1749,1144051204818452534),(1752,14765711556),(1756,563003285842878486),(1758,14020966716625669070893),(1759,1035945575865442455),(1761,14765670533),(1766,3579082729299630088217),(1767,3579082729299630284831),(1768,120959769223301),(1770,1108012517094449353),(1771,14020097521897586565149),(1772,968375087236694163),(1774,1445725305884565583),(1777,1139548160517439645),(1780,855785096552194183),(1781,1108003719927685270),(1783,314466089898014497342797111321),(1784,14094540948),(1785,16711139395),(1786,2398355985748178911254),(1789,14093884498192558989367),(1790,11437553313092724842521),(1791,135254830145734),(1793,999917328669024391),(1797,7932955736241568268438),(1799,139103590695076),(1800,869295893689606294),(1801,1261048029516054545),(1802,16711606425),(1803,115457101809195093984813111),(1804,8781690611767021191318),(1805,1387141674270367764),(1806,1010265461440143036158426333250),(1807,139102315061401),(1808,139102650605721),(1810,193528878342238),(1812,138003609215111),(1816,14765236371),(1817,7932928714642126086279),(1819,1071983719337238694),(1821,11437553318590417379350),(1822,139653010940109),(1823,1108007568822427783),(1824,37782510923156367232720925),(1826,4685968444013859700798),(1827,1396198901773951026),(1829,1144037465621504206),(1830,1441220604597878837),(1831,262463237744553761983627837444),(1832,8523251547150365376678),(1834,140203236540614),(1835,1035953273653952553),(1836,140203236311206),(1847,15385147558008279416877),(1849,136904097587350),(1850,4612235510914549817373),(1851,31133418915280303409061913),(1852,1585336894333091871),(1853,4686035992508765798431),(1856,7932969247039242313863),(1858,139103724937380),(1861,140202833797270),(1863,869295344135118995),(1864,479138343962291101425352960164701283926060),(1866,4686022490505305563183),(1868,1035911483957256216),(1869,14093884498193632993367),(1873,828750302635261975),(1875,11363649242107862130708),(1876,1720444885033271343),(1878,119687567288493311217205314),(1880,1400655222267109407),(1881,2398346975799809400854),(1882,120959769190533),(1884,11437373172956055117849),(1886,74356870835014338048475289),(1887,828750302635253896),(1888,11437445230550093045801),(1890,55617340012335922936791142),(1891,93091014645392451370721300),(1892,968375085693083795),(1893,11363685274753373151252),(1894,122113314269300151913250860),(1899,21103644591356310488466181659103166495),(1902,968375085223272584),(1904,136354543149262),(1905,7932928714642595979400),(1910,2251609936497299083896645445173292),(1911,74356059178275094828253334),(1913,15089914069593136472110),(1914,124826276812127629019258942),(1918,140203236565190),(1919,58488547095799759462933123253595029532),(1921,14610298723676822274079),(1924,15089733919010300411908),(1927,14905446628856175190060),(1934,14020088505352482988085),(1935,15385147558008749203492),(1938,12617964804669790478343),(1940,725163654659670032),(1941,93394131737687874263891990),(1942,66497856775238581576958099),(1943,1585406721173233756),(1945,3210003715043230949396),(1947,11363649248705133297709),(1948,869299743725289634),(1953,1108012517094187174),(1955,1116984526607818884),(1956,58337681405931764137042065),(1957,436896997912944662),(1960,31133418946813199999688726),(1964,20771337599837721755763337266649415684),(1965,589385676195812714953657517110199597547526),(1967,121509860581509),(1969,1035927981732978822),(1970,2150098845719631791801134055735300),(1971,106115221495971),(1972,262474421489161483201370275844),(1973,38387453479834795660140561),(1974,136345952182359),(1975,1261055726500126740),(1976,127007486189734),(1978,136345280765975),(1979,136354743263273),(1980,1117003218775326857),(1982,11363757328497979400217),(1983,1071983718800367782),(1984,136345280520215),(1985,2213847999418284015624),(1988,4685896368825353822246),(1989,63473212966837899587181743815665393708),(1991,9335183031809378451618),(1992,1144040757645844521),(1995,29319919473868719998050324),(1996,28412966787176825497002004),(1997,11363757328498919055401),(1998,14130597807717649653791),(1999,936859236700463239),(2001,1022421581367271574),(2004,1932183892480761948),(2005,3579060207449779937300),(2006,2072672),(2007,9150157071043290169397),(2008,9150157071043290112029),(2009,2072739),(2011,115462211051653),(2014,16980574304),(2016,38386863053417298377564180),(2017,423386195406520339),(2018,1008916274606768169),(2021,16980574272),(2022,1107986675685154966),(2024,8117414157133615865989),(2028,2150098845719558013830939430526982),(2030,1387141674538803220),(2031,8377207150223629689048501349703702),(2034,125908712800453),(2035,16980574334),(2037,1400689311288639550),(2039,15237582609869883826198),(2042,28412966764657727445843988),(2043,136352864460841),(2044,136354743509033),(2045,28412966764657727714304022),(2046,4685864846376405737503),(2047,1117002668414541833),(2048,136352864460901),(2049,15200572009439448866836),(2052,1108009218089869447),(2053,84633957858852359148658713),(2055,28412966764657727848521748),(2057,38386604798997516188327944),(2058,30527775260712291088408584),(2060,1143998427991883804),(2061,2150158270771006118245676664365097),(2063,1585320400316342301),(2064,1441221704109383721),(2067,936859236566245521),(2070,1261037035473543173),(2073,1441187617906696221),(2075,1010191112170163810792387452994),(2076,14093884489946221633567),(2077,1365185175439622160390),(2078,980563363679048018061489979436),(2079,15089733919008555704326),(2082,15369576611),(2084,1441187619047645213),(2086,12618036868861837647879),(2088,1026926275069476905),(2089,1144040764491153449),(2090,2398355981899552555037),(2091,900819987944882217),(2092,38386973832963681350492185),(2093,32038674262801896899411984),(2094,136354743509065),(2098,1720444882952609847),(2099,8523364151435908800665),(2100,1108003719121936531),(2101,38388007008281436214435871),(2103,9408807866424211587205),(2105,1035951073020084265),(2107,69823399128566814393819289),(2108,8486484173537817460935),(2112,9298167931629485654164),(2113,140203236565127),(2114,8449622215535994978509),(2115,13758783636),(2116,1010196854899879905402200621122),(2118,968374535534575763),(2120,2398355985748178935828),(2122,4685909879623765975069),(2123,4686035998006323879967),(2128,1135017065582485545),(2130,1144050650632871967),(2132,8412372896833289904169),(2138,1062963875161890992),(2141,1144024264971444265),(2142,136903963115668),(2143,38388006936200202005422109),(2144,1135032458745274409),(2145,1135030266232430748),(2148,7748321630426986422324),(2150,4686035995257544630301),(2154,127008022913159),(2156,38388006895679900456771609),(2157,7748474768760792842387),(2158,86321931657268),(2159,74357276821027540949966995),(2160,1040457422635385037),(2161,3579082725447514112020),(2162,1265581320789745743),(2163,8523427206779433664659),(2164,14647043593583743614985),(2166,14093884496544365289527),(2172,1585336894332993567),(2173,67103426737414140121596054),(2175,9298127371192272715900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245c47985a70541 0x1554150c6e7134a 0x1cfc20981db034a 0x104e439830f0302) (w 0x221c209874902f9 0x2852209c52906f2 0x104a294c1810aaa 0x35ac46a44138ea6)) (q (w 0x28222aac5590aa6 0xa8451c45678186 0x1d4c38c85288ad7 0x14a439f8a148a53) (w 0x1d3c2b545298ea6 0x104c1ed817d057e 0x42f2294c73f0a52 0x295448b456b8b36))) (q (q (w 0x60439d85490256 0x169c2b588f28aeb 0x28e43dc905c8ad7 0x104c1ed817d0dce) (w 0x39e448b457b8a52 0x2abc2ba81a50b03 0x1c1c43b888114b2 0x14a446c83ad0af6)) (q (w 0xafc1ed817d0ad6 0x60423683790826 0x15d631385288ad7 0x187c08590c31725) (w 0x1efc2aa8d6b2102 0x6042ad89f30186 0x236421c82bf07b6 0x5e420c83d71e72)))) (q (q (q (w 0xc3c1bc841310e2 0x2892085c5750a52 0x5e420c85750ad6 0xc3c1bc841310e2) (w 0x15d4508810b0a52 0x20c022410b8ea6 0x42e090810a8107 0xb9c06e85010189)) (q (w 0x2240f1828105e2 0x298c2508e1a818b 0x30c4cb418195ea 0x421420342bf933a) (w 0xf242d3870c85cf 0x23c40fb89a485e3 0x24dc62b81570e9e 0x26920fbcedd02d2))) (q (q (w 0x7de3a781f70dbe 0x23cc08589351929 0x28444f9851b1c22 0x1d3c452818b03ce) (w 0xde62e5815709c6 0x28dc1edc4271831 0xde63a78379080f 0x19c4209c43d0e2d)) (q (w 0x11221cc55108ce 0x139421c427584ea 0x28dc61e85510826 0x28e420685dd1b06) (w 0xde45408e291c06 0x42c47989171422 0x79c70881f70e9e 0x1121bcc1570316))))) (q (q (q (q (w 0x360c20344139636 0x79c5088917081a 0x42c70888f30316 0x1b5c51c856f0b96) (w 0x4c76e8ae3169a 0x7dc1bc874f02ae 0x156c0f9852483ef 0xfd416d87c686f3)) (q (w 0x4084779842d0866 0x10f67f58a7c8873 0x55400d88d71909 0x31e4022401b82a2) (w 0x11243a6894c8943 0x154c07c80f289c7 0x2074435892b077a 0x302439c874f0066))) (q (q (w 0x288c1478c79105a 0x1bfc22486d10a7e 0x19443a080451032 0x11244a680071066) (w 0x2772272c82b101e 0x112410885018e9e 0x20b432f892a8423 0x255439c894c8a4b)) (q (w 0x11463c85248a53 0x1c41986510e9e 0x139440784e31086 0x277422485290422) (w 0x138e1c28f668423 0x139637383fb1765 0x249c1b986a704e1 0x138c49581ff09ca)))) (q (q (q (w 0x1c4198653008a 0x17ac4088667129a 0x206422481fd208a 0x113c66d82111c1e) (w 0x20620fec4490a52 0x1d3442141ff9f66 0x13043a088bc8423 0x20640ff84bd098e)) (q (w 0x20b432f881c83ff 0x138e003878c8893 0x105a0cfc28f033d 0x42c489428f8cba) (w 0x6be09181ae882f 0x1242272c4bb21c1 0x14bc05644918dae 0x149618788ba815b))) (q (q (w 0x26ea198cfcd0661 0x2406245298cb2 0x15561de87c8818b 0x2d02077c0ef21bd) (w 0x196467c456b8cb6 0x15d61fd8b2c8adf 0x1f8206ac0a701a9 0x1b54265457b877a)) (q (w 0x2e005803a8997 0xd4a01dc6e720d5 0xe24022435383b2 0xbb617680448713) (w 0x112177c2ef0089 0x84c0224215842a 0xb8e17180448427 0x11217bc2f70089)))))) (q (q (q (q (q (w 0xdcc02242f985f2 0xe161c2804486e7 0x1121b5c36b0089 0xbec022437786ee) (w 0xb96172804485f7 0x11204ac0950089 0x26c02240998132 0x23e04780448137)) (q (w 0x112045c08b0089 0x8640224087810e 0xdc61b880448433 0x1121b2c3650089) (w 0x8ec02242398472 0x8f611e80448477 0x112121c2430089 0x85c02242418482))) (q (q (w 0x87610e8044842f 0x112049c0930089 0x98c022426184c2 0x8fe11f804484c7) (w 0x112019c0330089 0x9bc022427184e2 0x9de13b804484df 0x932022c2730089)) (q (w 0x94c125424d84a6 0x93e129824e8497 0x88a112c2530449 0x94c1c7422384a6) (w 0x27e129809e84e7 0xe2a1c7c2530721 0x94c1c6438b84a6 0xe361de846e84a7)))) (q (q (q (w 0x18ba1c8c59d1901 0x1a94252446f8436 0x18bc15682228b07 0x130427142ad8c56) (w 0x138c39c85fc89c7 0x160c26084c70e9a 0x112c4ee844f0c56 0x90432444e383fa)) (q (w 0x26d406189ae8b07 0x13263a684c88b0b 0x20743708ad31059 0x1d3c39c88431026) (w 0x984604882b0e9a 0x92a130c9dd03fe 0xd9c44342cd859a 0x1b742c1458b861e))) (q (q (w 0x1bfc0fe84c88b07 0x131c25e844d03fe 0x12f60b489dd126e 0x190a156c2ad2151) (w 0x113c3478c3f0896 0x2d7c483444b903a 0xef461244c983fe 0x204c1de84c88b1b)) (q (w 0x7fc39c881d0e9e 0x13260fe8db10b36 0x7ec271459993ba 0x358476641fb8c5e) (w 0x1406280881289c7 0x1b8c39c86d30891 0x1c41984bd1072 0x20ac4b388430a02))))) (q (q (q (q (w 0x19b45cf44498b32 0x20722d5c5170b46 0xdcc41686e10e72 0x210c28084bd1072) (w 0x166441581ff12ce 0x1c41982ad0892 0x112a156c44f03fa 0xab44ee44498daa)) (q (w 0x197c3a78812855b 0x1c4198739103a 0x112e10884bd1072 0xa2c287824f04c1) (w 0x1ca437e832f06b2 0xa0c22684c70d96 0x1b4c1b4874f0e72 0x113c225882d061e))) (q (q (w 0x12f441c81ff0dfe 0x7fe15689dd000e 0x20ac15680331811 0x7ea127c9dd03fe) (w 0x7fc415844f03fa 0x93c562821083f7 0x7fc25e883903f6 0x20720fdc2ad13ba)) (q (w 0xbc86041fd8892 0x5cc011832283ff 0xdac2094023820a 0x84604d827682e7) (w 0x9d472882151e71 0xdc475e424f86d6 0x8fc0fd42618dbe 0x3e8c1ab87d30507)))) (q (q (q (w 0x26fa145c3730da6 0xcbe3a783238e82 0x26da209c5dd1bdd 0xa4a224c0070e9e) (w 0x27ca225c2ef05ca 0x130c25d894d21f6 0x120c11f893c889f 0x26c0ac81891b3e)) (q (w 0x90413b448386e2 0x140604d84ac898f 0x27cc501846d11b5 0x28dc1de89608a1f) (w 0x108e2f784228b33 0x17145768ced127d 0x37f44d285af8a7e 0x425c51b888f0fca))) (q (q (w 0x155a2dcd09511e6 0x171c29f84630246 0xdac5fe44638976 0x118431845bb8482) (w 0x49427d45bd8ce6 0x16fe0478c6689f7 0x3afc0c5815503f5 0xa4c0cd81fa8b8f)) (q (w 0x2f12124c2470492 0xd5c1ae83ef0d8e 0x1b741208fdf0256 0x7ea2e4ca8514b2) (w 0x17ae2e385e38106 0x3a04086c10d03f5 0xdb40ed8d79179a 0x20c0fb45f982b2))))))) (q (q (q (q (q (q (w 0x8fc0ae83568bf7 0x61c719810c8c0f 0x7ea086c1590316 0x3d7c6e846178222) (w 0x35942da8b0e8c33 0x7ea30fc9410c32 0x436a0aac15502a2 0xfe4848419b8336)) (q (w 0x18ae1c486e28c4f 0x18be2e184610ab1 0x11231ec6cd0c55 0x90c2ff464385aa) (w 0x86446c4647890a 0x61c04a81ec8c93 0x14bc06b46598312 0x196e17d82788a5f))) (q (q (w 0x187432ec21d1865 0x19ce2328a828cdb 0xdb40048e3303ed 0xe0c2fd41f78a7e) (w 0x93a2fdc0090a7e 0xb8c1148293062a 0x90413b827505da 0x9dc18a844a849f)) (q (w 0x1582130c37104c2 0x35c42e342e388ca 0x119616a827685db 0x171e08e8219067d) (w 0x11406b82ab0451 0x354417d805d00c6 0x362a06bc0090a66 0x15c5a6469b8a7e)))) (q (q (q (w 0xd9c3b746a380a6 0xc4c10d833a8d6f 0x2432365caa30c7e 0x266c31e8a150cc6) (w 0x23c0c6463d9c2a 0x9e47b182748de7 0xd7433d82768dfb 0x8e4149467b86ae)) (q (w 0x26b457d831506ae 0x1c2e1778278862b 0x1c50586510acd 0x282c31e8fc50c7a) (w 0x27c0c44567800e 0x7ec747815103c6 0x86c37d409f86da 0x159e2b38a1083c7))) (q (q (w 0x3f72054c0a90189 0x4540fd40c5876a 0x19ee33d82748c7b 0x9c237dc23f010e) (w 0x196a38fc359054e 0x1a1c638465b8116 0x8dc1d2472387fe 0x19c4742861d0a1a)) (q (w 0x8e429242378db6 0x5ca0bcc3d702f2 0x191a1d2c087047e 0x84c13c43d78d1e) (w 0x149611d80550526 0x18c2323c23d1e85 0x149413846318436 0x5400781fa8e53))))) (q (q (q (q (w 0x16fc2f5400f8032 0x560f38e8f06da 0x6633e82170c59 0xab6041808f0559) (w 0x84c26e45eb862e 0x8fc0ae837c8cfb 0xf8433e415d86ca 0x159c4fc437d86ca)) (q (w 0xa3e1478a2e87c3 0x1ca413c808f03f5 0x437408c83d105ca 0x46610d8aa3021e) (w 0x3b8a2b3c513128d 0x29c5e1467d86e2 0x1c2e109870a8eaf 0x9be1aa82a704dd))) (q (q (w 0x18e13a80630df9 0x230a17bc2f71e91 0x41bc1bc435587c2 0x38dc1eb809b20ee) (w 0x333436284810d1e 0xab422584c686f3 0x38647288151083a 0x1a3c1208a7106e2)) (q (w 0x16ec3638582883b 0x160c03084ca8b07 0xdac120841b06ae 0x7f2030c5bb0d8e) (w 0x9da0fec0870126 0x3d9220dc2e5047a 0x1be414944cb9e4a 0x16ee1888b668b07)))) (q (q (q (w 0xb3667f90830599 0x128a37cc3f30955 0x14142c844a3877a 0x141638481210e2a) (w 0x3a3acc0771401 0x17c2bb47678b66 0x86c022476b93b2 0x15dc02f80530eeb)) (q (w 0x4c0fd405f8912 0xfa006c017001a 0x2be467b4013843a 0x250430c861f15c6) (w 0x8f42c14017801a 0x3467f861d124a 0x48e0918922807f 0x333a10ec11f0979))) (q (q (w 0x4846f844899fca 0x26c5b644bd8a7e 0x1e361208e588b07 0x75c0ea80e7032d) (w 0x9846ec82ac81cf 0xbec26341978482 0x76c1c1843e8f2f 0x145c21c84b88707)) (q (w 0x40e456d44398b9e 0xb1420847a796ba 0xdcc1b888cc858b 0xaec3d980e68823) (w 0x1a1c3d38c5d111e 0x340cb40e784f6 0x144c3428e44832f 0x1afc00c427b8bb2)))))) (q (q (q (q (q (w 0x287433887171a46 0x5c200cc00d07aa 0x23ec48b42bb94ba 0xf5618185cf0afa) (w 0xee47798b8d07c9 0xebc82d43e59f5e 0x10b42188d6d0772 0x223c44687fb155e)) (q (w 0x13fa3d4c5cf160a 0xee41d787b9857a 0x10046a08ab31c8a 0x16da3dec9170bba) (w 0x12b41d68d2f0d4a 0x252c57189a501e6 0x9fc2d78e3101f2 0x3439a8a3915ce))) (q (q (w 0x20d440583e48b6f 0x20c42d685d90a26 0x290a1f2c9db1456 0x245c6a08b890dca) (w 0x28e43278a1d0ce2 0x12c428b87bd0e6a 0x1cd42db89f31472 0x34343d446e58b36)) (q (w 0x28ac3278019056a 0x1cd42db89f31472 0x3e3c0c986c28033 0x28e42138d411486) (w 0x118c5ab8917001a 0x9044a288bd0cee 0xf544d28019144a 0x27cc37283e50af2)))) (q (q (q (w 0x166c39a8a390b6e 0x388446681a70dfe 0x13843fc40198e82 0x3ec451c4193888e) (w 0xf9647983d58e6a 0x14fc0888b4703f5 0xf9600c83e488c7 0x3ba270c3bb01e5)) (q (w 0x264c077c00f01a6 0x4a434d8deb1932 0x16de29f8869054a 0x14fc5738dc30c56) (w 0x641f280070da2 0x4243ec40198b36 0x23e2084c62707f2 0x269420887bb16b2))) (q (q (w 0x154a1f2c8cd029a 0x23cc33bc8cd0236 0x4d475946c38a7e 0x269418189170dcb) (w 0x28dc2d386c3077a 0x346a3d4c59b0032 0x10ac22941398272 0x2c245ed8139025a)) (q (w 0x1fd43fc8c05155e 0x417209cc3bd1c9a 0x1a6c01c83a708c2 0x17d40d78b57169a) (w 0x28940b486d7014a 0x32e20d7c49113e6 0x4e41f781af1b86 0x28ac4f987a9122e))))) (q (q (q (q (w 0x23cc2ce85a313b6 0x169c51c86c30a7e 0x6be2cd8019146e 0x187c49f8acd1179) (w 0x3429f8d0f14ae 0x3b42b48e0a874f 0x90472c864514e2 0x4e41f783f9134a)) (q (w 0x27cc36b89db1456 0xe9c0d789170d1e 0x168c2cd8a390d86 0x28dc2d388f30b3a) (w 0x41464b40ed8032 0xfec07980eb0e86 0x425c48b41af877a 0x6451b80ed0857))) (q (q (w 0x3e431389a481db 0x22f45a68acd16ae 0x1b5c52b80170c3e 0x3429f8d411472) (w 0x15a618186e4802f 0x1a8c47886430865 0x44c57a84c90fe6 0x23dc0d289a904be)) (q (w 0x302439c80f906e6 0x1b4429f8ae71b86 0x169c076859b077a 0x3e407989008c87) (w 0x2222361cc0906e6 0x1b0c57346e58302 0x166c3219097077a 0x125448c464381da)))) (q (q (q (w 0x302407c8373134e 0x12565f1859b15ce 0x125624a8d631811 0x1aa43e88b9d0089) (w 0x23c409584ad17d6 0x2b8c2648b4d0d46 0xc0c27088f50226 0x172c07c8be3134e)) (q (w 0x2b0c5738dc30942 0x1b0e00686d10a7e 0x6407686430929 0x21fc816839c8033) (w 0x211428985db0f36 0xfcc1fe86f915b6 0xc044d640ed8272 0x8145a18b010256))) (q (q (w 0x2694076829505b6 0x28ac1de813907f2 0x109c0b4838f13b6 0x139445e438f801a) (w 0x194c51243f38a1a 0xe3e1c78916892b 0x27cc1c7842b1471 0x245a1c7c53f0cee)) (q (w 0x23cc1c78dd1002e 0x37cc0764017877a 0x425c03d8777040a 0x17d47f28cc0871f) (w 0xe3c4f689f70922 0x156c84b86271a56 0x15ea1c7c007077a 0x1e5410282090ade)))))))) (q (q (q (q (q (q (q (w 0x3e5c0bb8f830a26 0xe3c484890500f6 0x36c457385cb01f2 0xe3e00683bd1586) (w 0x5a248ccc113d9 0x169c2d1859d071e 0x7ea1c7c59b0032 0x23dc4d4811319da)) (q (w 0x14fc1de90970c4e 0x264c39c8d4501f2 0x1c29f8ae71b86 0x168c2ce8017071e) (w 0xe3e2cd80190b4e 0x234a272d01911a1 0x139484b88ad0236 0x5c1c78ae70e72))) (q (q (w 0x166c2d385a30b3a 0x332455940178032 0x20c42d685131016 0x39143dc8ab2871f) (w 0x12c620084b10a2e 0x15e451283f31a3d 0xee41d784b1071e 0x28e44ed8a2b1a82)) (q (w 0x5c51b85cb0e6a 0x2872272c01913e6 0x245a2bdc65507e6 0x2fac80144e589ca) (w 0x3e44d2812b0606 0x2b9c2d78ce3143a 0x1cd451c84e5005e 0x28dc00c859b0b96)))) (q (q (q (w 0x139651288f3002e 0x15ea2d6c0171a29 0xebc258838f0af2 0x28e42ee8d410772) (w 0x276c51580170b5a 0x28942728cb713e6 0x127a1c7c9170032 0x6224fc7fb0f36)) (q (w 0x3fe2258c38f1fee 0xe3c25884e5805e 0x3a1450e438f8032 0x1ec7c190150406) (w 0x12c608183bb13e6 0x12c4573895f19c5 0x12c60d3853f02d2 0x15ee51284e51fed))) (q (q (w 0x642cd838f0962 0x15ea1c7c017146e 0x14fc2a98dc308c6 0xe3c46680190b36) (w 0x12c63a08a26871f 0x15ee1c78007002e 0x62164c2c90499 0x42822d6c57b0ca2)) (q (w 0x1d0450f8643805e 0x6400b838f0af6 0x3f0448640178b5a 0x2e1c3a685cb077a) (w 0x345618ae701f2 0x5c2cd874110b2 0x264c22a80ee8033 0x21a4094869b1bd6))))) (q (q (q (q (w 0x36c45738dc3054a 0x3be36880070a7e 0x3632094c6d10c55 0x4440fd8613055a) (w 0x14fc5618ae71b86 0x972152c00d0712 0x100401d8d1709b2 0xef44ed8a2b122e)) (q (w 0x647de403b8dce 0x5c01d425d802e 0x69c12e8a370032 0x6450889570032) (w 0x1044086403b802e 0x10440ac8bcd02d2 0x17c44b0410d82d2 0x233408183bb0b96))) (q (q (w 0x4ac599438f91e6 0x1b7c49485710fea 0x28ac85f89a5122e 0xe3c46681030776) (w 0x23cc29f80171422 0x12e21c7c0190076 0x10042f48ba91e12 0x1cc03689170b32)) (q (w 0x1cf44f98a39071e 0x28dc2d085a9000a 0xeec4ed8a2b0e8e 0xec47988cd0206) (w 0xe3e00c80171422 0x12c39084f91eb1 0x1fc43d68a8503aa 0x412407f81070356)))) (q (q (q (w 0x172c48b840117da 0xe3c0b483bb1456 0x23cc12e8a370b52 0x2692025c0190076) (w 0x28ac02589d7217e 0x23cc12e8a37071e 0x28444ab80190076 0x302200bc0170032)) (q (w 0x26dc329801986e6 0x1c3a78ced135e 0x370c0778e310992 0x240a01dc53f0b36) (w 0x22e44c8804b961a 0xec3a789b3137e 0x302201dc741002e 0xf1c49640ef870a))) (q (q (w 0x115432789ae8357 0x17d47f2800f136a 0x26dc5618db10be6 0x34003859b1382) (w 0xee01d80170e9e 0x15446e18d4b0b6d 0x3436f853f15ce 0xe3e245891684bb)) (q (w 0x104600b803b1f95 0x93c6ec80931295 0x268a127c00d0482 0x5d2245c5131542) (w 0x245a264d0e918fa 0x15c0b944d9961a 0x41e43554057847e 0x67412084611616)))))) (q (q (q (q (q (w 0x333c2cb82390c4a 0x44c18b8dd9211a 0xbe429f805703f6 0x1186091836b0dbe) (w 0x181c13882171e71 0x13e6006836b047e 0x189428484fd0d55 0x333c2cb88bd09fb)) (q (w 0x44c18b908d033a 0x15dc71e84f903f6 0xbc0918b5708c2 0x118617c86df0a7e) (w 0x22c1e7823902e5 0x22e00681df1fa2 0x904263803104e1 0xdac17c864f144a))) (q (q (w 0x7ec02b857682e7 0x14fc4f9817316ae 0x15e26c89a50dbe 0x15c6e88ae30ad9) (w 0x13644d286df0a7e 0x5cc1484057801a 0x13644d2853f13e6 0xe940fd4173943a)) (q (w 0x15c71e81731ba2 0x284426c89a50e32 0x2d7431d4057943a 0x2024327830508ee) (w 0x1f3c5ed853d0ffe 0x2abc0ea90f909e6 0x223409987b310aa 0x139c44788891116)))) (q (q (q (w 0xfbc512861b1492 0x8ac120818f052a 0x37648468eef06b6 0x37c089815b062e) (w 0x245c2308a1d00ae 0x13644d286df06d6 0x1c644ed8a2b0ab6 0x32ac51b8a110dce)) (q (w 0x168c00b89bd0b36 0x28dc2d388f30b3a 0x37444f940579422 0x27cc246849482e7) (w 0x18944a190b483ab 0x165c17483f30912 0x42340cd819d199e 0x7540fd8113062e))) (q (q (w 0xbc0918b570aee 0x75600686df0a7e 0x23cc2cd8f7702e5 0x2d2a148ca370b4e) (w 0x166c0ea829116ae 0x169c4798017137a 0x269436f80570e32 0x28444668917161a)) (q (w 0x75601d8411146e 0x2a1406281ab0f4d 0x5dc3ca879315ea 0x1b9c24584b9207e) (w 0x18741b040c580f6 0x28ac02080c5144a 0x31658689a513b6 0x165c17484fd0911))))) (q (q (q (q (w 0x42340cd819d199e 0x3140fd8113062e 0xbc09189f316ae 0x269436f87190a7e) (w 0x3160068a37161a 0x33da091c65502e5 0x24fc5718173833a 0x19544f9857319da)) (q (w 0x31450e812316ae 0x269436f81d51c7a 0x26f42cd8917161a 0x23cc2ce85a3002e) (w 0x32ac38c853f0b4e 0x23342088a3700ae 0x3254006803b1422 0xee01d8017137a))) (q (q (w 0x15e2f685ef06f5 0x26f2062c5e915b5 0xec00b81238ea6 0x2b0c02b90508337) (w 0x15e0068007136e 0xee01d874d0335 0x37ac2b885931179 0x75660c8a368337)) (q (w 0x54c1564291802e 0x2a4c0c6818702a7 0x23ca14ac03b002e 0x284414885a70d6a) (w 0x185a148c03b0b36 0x2a4c14a85fb0b7e 0x26f401d829103ce 0x118c24a41e7802e)))) (q (q (q (w 0x144f981e7023e 0x14fc2a982910076 0x30644df41e78b36 0x5c4d988df0b4e) (w 0x166c35a81e70e9e 0x166c15242918076 0x1d3c2cd8056852b 0xec0f38291052a)) (q (w 0x4d448b4017802e 0x245c6c08c948077 0x23cc5088749146e 0x170c2da800e80af) (w 0xed41e387c083cf 0x187c2e1800e8523 0xa5600683a71282 0x245c152cb0d1929))) (q (q (w 0xf6c51b8a11119a 0x2c410a82b285d3 0x8e418b833103f6 0x1b7c303835706b6) (w 0xfbc64140b186d6 0x5bc09580b1042b 0xeb433388450f36 0x1b9c69c8a670c1a)) (q (w 0x146c48b82f90bba 0x1cfc51c88a51ffe 0x85417b40b193e6 0x28e448b85dd06d6) (w 0x34bc35542158e7e 0x33743d386830af2 0x93c5358a251346 0xbe44ed8a2b143a))))))) (q (q (q (q (q (q (w 0x34e41e383b506d6 0x5c3738a690cce 0x2c4127c02f0bba 0x85473c883b150a) (w 0x1cfc51c8d39075a 0x32a058c017122e 0x1de41488027016e 0x3ffc28d8e1308a6)) (q (w 0x22944ed8a2b13e6 0x854058824f020a 0x20ec3cd8787150a 0x39e453483ad108a) (w 0x245c2ee80171a72 0x9e39f8a390dce 0x12ec71e86191971 0x11ec27b40b18a7e))) (q (q (w 0x1864049845d0986 0xba401389a4816f 0x233402b83db146e 0xeac48b40279422) (w 0xdfc68a4057937a 0x104c48b42158f2a 0xf7c307424f802e 0x298c3fc88450c12)) (q (w 0xba63ca87990f36 0x5dc15e812d0eb1 0x1fec3cd843102e2 0x39e41dc8351108a) (w 0x245c6a084010bba 0x4b64f989db002e 0x1d643e0845302e9 0x1fec3cd83a3057a)))) (q (q (q (w 0xee41d78351108a 0x350420085dd1cf2 0x4b408280fd122e 0x26f44ed8a2b002e) (w 0x245a096c9f31422 0x20f47268609039a 0xef461081710fe6 0xbde00b89db05d2)) (q (w 0x4e45ed81cd01a1 0x182442785670722 0xe740ba40d185d2 0x10cc6de83fd0eb2) (w 0x20f43fd8a631c9a 0x3f448b80d1108a 0xef417482f7020a 0x4b451c8735146e))) (q (q (w 0x26f44ed8a2b002e 0x233401389f31422 0x2d2c5b680a4825b 0x5c40bb812b00ce) (w 0x26f47d88a39042a 0x15c4d286df0206 0x4e612789bc80af 0x15cc0898af902e5)) (q (w 0x1b7c6768b5703f6 0x28e405b8139134a 0x15c479853f052a 0x2844466812d001a) (w 0x160451c4027804e 0x5dc3cd8215108a 0x9c00b89f300f6 0x15e46681031422))))) (q (q (q (q (w 0x30f205bc65109fd 0x269436f825d1bd6 0x14fc466812b026a 0x103c27880b6825b) (w 0x1abc1828bf90e36 0x21141e28ea70c16 0x1e4c3cd8af5150a 0xbc50e80170f2a)) (q (w 0x4e639a8a390bba 0x4b409c8d2902d9 0x40c5088027122e 0x15c0178a1d119a) (w 0x1cfc4de412d91e6 0x1c41c381988273 0x1dec3d080a30002 0x8bc34f8a9d1992))) (q (q (w 0xbc438386e90272 0x220c0d981b7076e 0x1e5451c877115ae 0x24c47be881f0fe6) (w 0x4b451b83c906fe 0x15c0178a1d0412 0x28ac00b88f30206 0x60138a11119a)) (q (w 0x1cd448b86751471 0x213c32a856e80af 0x298c42281ab0e06 0x17643ca879b15ea) (w 0x1ec21a81770b9e 0x15c51b8c950dce 0x23344ed801713e6 0x34fa02bc0271422)))) (q (q (q (w 0x182c2078515016e 0x2a144228ea717f2 0x1e543c9879b15ea 0x2cbc1e383b50bba) (w 0x28e00b82090dce 0x186449f908d03f5 0x2d2c6f5819b1c96 0x14fc67680b10dbe)) (q (w 0x2294051816c8163 0x14842538d4f00ce 0x2d5c30c845d08f6 0x2c344d280b10256) (w 0x28e448b8c19146e 0x15c0178295143a 0x9c50888cd137a 0x10e451c40578002))) (q (q (w 0x28dc30787350a26 0x1e6c17487f9108a 0x1ec21a81770f32 0x276c515801713e6) (w 0x2fe425f89a48147 0x177451b85b90b5e 0x28e448b90970802 0x28c0178295143a)) (q (w 0x9c50888cd00ae 0x103c52440578002 0x2a1461784530522 0x34e4422883b0f36) (w 0x325408285dd1cf2 0x27cc48b8c19146e 0x26f44ed8a2b002e 0x2de67e8e788147)))))) (q (q (q (q (q (w 0x117423d85210949 0x26940588b570c32 0x28e451b8917161a 0x284405182951832) (w 0x144c3fd84388147 0x2e645be8bab1106 0x127a096c3bd0dce 0x39e405b88450266)) (q (w 0x1d8c66f89f0816f 0x30bc42281330ff6 0x28dc17483bd01a2 0x245c05b8a390e6a) (w 0x28ac00b89f300f6 0x10ac51b40b793b6 0xa545768a3901a3 0x41407e80a3016e))) (q (q (w 0x14fc000805701f2 0x60138a11119a 0xf3a013c00d0525 0x3457d4057801a) (w 0x2de00685888147 0x1302099c00d0899 0x34325416d801a 0x6660068cf682e7)) (q (w 0x1d820cdc00d0e49 0x343b641ab801a 0x7360068f38836f 0x439a10ac00d10cd) (w 0x34153424f801a 0xa460068bb084bb 0xd4a149c00d1869 0x3411342a7801a)))) (q (q (q (w 0xbc60068ae2844f 0x46200dc00d0035 0x3420e4119801a 0x986006826085ef) (w 0x112a137c00d04dd 0x343944331801a 0x926006824886a7 0x1c7a0bcc00d02f1)) (q (w 0x3418a437b801a 0x360068524862b 0x21c3c1230001 0x24a448b439d8e8e) (w 0x28e45cc88830ff6 0x400b873d0747 0xe7451b8387077a 0xe1e24083e68003))) (q (q (w 0x19ca1cec24f03f5 0x3edc0fd411f823e 0x26c29f85fb1dba 0xe9e2fa844e874b) (w 0x3b043f18aaf1cf1 0x298448b43ab881a 0x28dc59b8877150a 0x23cc39f8a391832)) (q (w 0xe721dbca11137a 0x14fc5a383f3023e 0x26921cecf77023f 0x7dc3dd43b7876e) (w 0x2b945fc43c58002 0x392c5e843018602 0xc9407c809f0312 0x21dc3b88a850602))))) (q (q (q (q (w 0x284451c8b371106 0x14fc6f581f706da 0x275c2e581590dbe 0x28dc39f83c90002) (w 0x47c50e82090e92 0xdb41e2819711e6 0x1d4c4de83b70002 0x41c0a7409f937a)) (q (w 0x296c270830301fe 0x111c5ad87f1046a 0x1cd451c909507f6 0x40b489db0ab6) (w 0x47e47983030776 0x41c3758e6f1c9d 0x51409f82330fe6 0x1f7c51e8627174a))) (q (q (w 0x5c48b83f91d66 0xc0c1dd89db1456 0x53c08f8a36829f 0x53e04f811f91e6) (w 0x1d1c51b90bf12ad 0x284404f88f31456 0x27a0a7ca25029e 0x23ca0fbc8f307aa)) (q (w 0xede04f83019f62 0x7b417780af0a5d 0x5641b8867d062a 0x40cc2898190815f) (w 0x1fcc1fe81b30c16 0xdfc1178ad7155e 0xe20c8c3bb103e 0x64407c90870e5e)))) (q (q (q (w 0x29448b84cd015e 0x7dc51b83b71472 0x2d34351805d0b96 0x28ac00b87bb13ae) (w 0x109c4f988f313b6 0x26940ac86df013e 0xe65088001029e 0x3a2c1d1405d8e8e)) (q (w 0x28dc0008159002e 0x23cc04f83bb00ba 0x17601c814f134a 0x28420a7cfaf1471) (w 0x64604f88f307aa 0x37d40958cd719e9 0x245c1fc862701f2 0x28e418183bb0a7e))) (q (q (w 0x23cc5158a37217e 0x65a0c8c09f0322 0x6444d2819786e2 0x27ca0c8c0390002) (w 0x40c88039073a 0x1d1c85f8a368073 0x269404f88f31456 0x1cf451c8001032e)) (q (w 0x28da0c8c03900ba 0x1d1c48b8a3916be 0x23cc1dd80171d16 0x40ac809f0072) (w 0x1d1c01c41f7934a 0x6442a681f6845f 0x28dc02e8633013e 0xe601c8957045e))))))))) (q (q (q (q (q (q (q (q (w 0x5a455d8001074a 0xe202ec9bd0002 0x17602e8a2509ca 0x22f204fc3011471) (w 0xe9c66b805b015e 0x47c4d2815904c2 0x401c84970136 0x17404f8427144a)) (q (w 0x8241cb405b9422 0x1cd450e85cb146e 0x400b802f13ae 0x269447983bb0072) (w 0x17404f805b023e 0x277202dca11144a 0x7cc20a853f1f6e 0x16e000803900b6))) (q (q (w 0x419c26a86c51ba9 0x17624086db02b2 0x35943628d2f20ed 0x16a04fce551cb2) (w 0x63201cc039000a 0x76c08d865702a6 0x5a455d80010072 0x275a02dc9bd0002)) (q (w 0xf944d29087014a 0x388408d8a37029a 0xe40d3800102d2 0x245a057c9170dae) (w 0x388451b811f9736 0x28942fc89a50462 0x42fc89a50606 0x325402d89bd0072)))) (q (q (q (w 0x3884068414d937a 0x34651c80390002 0x194c0a680af029a 0x2be50889f3144a) (w 0x40a6ce21146d 0x284451c811f0072 0x17e44d282310606 0x402d8039137a)) (q (w 0x2bc01c8295144a 0x148423d8500823f 0x51409f875e82a7 0x1fc428c8790827f) (w 0xfec5398beb0c16 0x34450841458bba 0x298c737903c8323 0xa411987f3027e))) (q (q (w 0x30dc5938e4d1752 0x1cd451b83bd0fb2 0xc0c48b819107f2 0x276c00b8483134a) (w 0xa601c80011456 0x3afc2568b6105e1 0x229404b853303b2 0x1c3c52d87f11a12)) (q (w 0xd04181823104a6 0x4fe21380010072 0x4fc4d281590161 0xa400080391472) (w 0xa608f8a25015e 0xa2058c23110f1 0xa601c80af052a 0x4344d280170b19))))) (q (q (q (q (w 0x7743a38a3700b6 0x2be4ab80390002 0x27cc51286530052 0x47e24a89f2821b) (w 0xa601480050219 0x28d2068c0d100b5 0xef4084410d8bba 0x34439a8a37122e)) (q (w 0xc0c01c81a702d2 0x65c4d28a1100b6 0xa202dc0290002 0x27cc02d8001073a) (w 0x92a057c0af00b7 0x380c291864d059e 0x1cac34884870bde 0x16c05786b50b62))) (q (q (w 0x16e01480390002 0x3dc43f28e4709a9 0x2e6c530822b111e 0x53420684810db6) (w 0x28e402e89a50606 0x16c01489170072 0x27a01cca110002 0x5fc4ee405d8902)) (q (w 0x17401c88e110da 0xa402d81f30902 0x103408640018002 0x5b40ab8dea8053) (w 0x128c4418b988073 0x111a02dc3fb077a 0x12844c8409f8776 0x34625089a6815f)))) (q (q (q (w 0x42618b8b3b0331 0x230a086c0051429 0x144cd413f800a 0x6600c8990829b) (w 0x5b63a080ef137d 0xe1455d804b1381 0x12e000816d1812 0x402580ef0031)) (q (w 0x6407784728033 0x94413c404b8002 0x1ce402540ef84e2 0x1d3c000404b8002) (w 0x5fe32989b682db 0x5b44d7804b000e 0x5fc4d7404b8002 0x267c2c68a2682db))) (q (q (w 0x104c48c417f9452 0x15a448d41919476 0x6661de858d032f 0xc644d341918322) (w 0x6440fbc9a903e7 0x27d42c689968323 0x16344cd422f93ee 0x644128ca1510b2)) (q (w 0x1d34604874106e6 0x38ec070825e8323 0x220c3ee87711eb6 0xfec5cc82350302) (w 0xef45db86e70606 0x1d041b98d63116e 0x7e4310853f1812 0x6444688007118e)))))) (q (q (q (q (q (w 0x28a40968a2681c3 0x1c096c65313a6 0x156c1a08d2b0e82 0x27dc25a89f48303) (w 0x30241c587410302 0x2432070c42701c2 0x1c1c44187fb1252 0x285442c86e7077a)) (q (w 0x3863a6874101c2 0x287a0c0c7410165 0x646003817f0c9e 0x6442c6864f1339) (w 0x65a0bfc00702fe 0x5fc51d89a9077a 0x30243a08373045e 0xdcc128419181c2))) (q (q (w 0x65e60487410e9a 0x22fc003864f118d 0x6460708191118a 0x4b2117c7410001) (w 0x1c00b817f10a2 0x1c11784910002 0x5c000819101c2 0x42ec51440e18096)) (q (w 0x40c8800701c2 0x2442070c04b002e 0x220c3fd89290ca6 0x8bc42c83bd1732) (w 0x8b40008007002e 0x12c00b80010322 0x384000875d01c2 0x422025c0010e72)))) (q (q (q (w 0x7ec5a48e3115f2 0x33b449888df1792 0x34c4da838b0412 0x1c017853f0dc6) (w 0x64197874f0da2 0x12c000874f1382 0x4025874f01d2 0x21bc08180f28033)) (q (w 0x1b0c4d381e711ea 0x38625087411476 0x1bb404c8145114d 0xee41d7843d095a) (w 0x273409a852108f6 0x24644d380e11a82 0x1d0451d8a2f1a66 0x1faa04cc4a10006))) (q (q (w 0x65c25080990332 0xc5c59d85fc8133 0x7ec7398deb1c62 0x425447a8bc9072a) (w 0x180c3688a3b1232 0x3512070c53f19da 0xe2c0709053212e 0x1c01786e301a6)) (q (w 0x2643a787410da2 0x28545af890c8133 0x1d0442c83bd000a 0x12c00b80190132) (w 0x60445c40198002 0x6409f88d10e9e 0x439c80010096 0x26bc32981288033))))) (q (q (q (q (w 0x12e3a78007136e 0xc0c1188b9b0645 0x289a04cc007136e 0x3ce4cf80e18a9a) (w 0x7cc16383ab1231 0x2c448d40f381e6 0x28a451d89a90163 0x1c3a0825b01e6)) (q (w 0x282a025c1290096 0x1d3483940f38ca6 0x1ce40258129000e 0x4a404c89028097) (w 0x1d3c4c8874f1382 0x117c87f40999c2a 0x14cc48a84af0526 0x287c45388f5012e))) (q (q (w 0x1fc43288d09013e 0x28ec1188b9514b6 0x2c45144103944e 0x1d04003810300b6) (w 0x7dc09480990096 0x2663a08e150132 0x432058c74f01d1 0x2c43a0885900b6)) (q (w 0x534094804b0132 0x1ce402580991c2a 0x600b80010032 0x5e4de8737146d) (w 0x3d2c25c903f1fe9 0xe340b8401988f2 0x43a481f82b88097 0x10842e98ead0972)))) (q (q (q (w 0xeec7fd405b88da 0x18dc1838d008133 0xd2483282670046 0x34fc53186e70606) (w 0x384c1af8d6c8047 0x3a60cf80268163 0x29ac1e390e515b5 0x4f479981711b72)) (q (w 0x101420585d50dce 0x209c8264103a1b2 0x1f1468087630fc6 0x14443b87d104ce) (w 0x1b9c181810501fa 0x4364202840b0baa 0x91c538841880a3 0x42621b80570d26))) (q (q (w 0x4361e38bcb0e09 0x9a4341831b0a22 0x3cbc69f8b8f0dce 0x306451b873f1472) (w 0x4dc4de89db05f2 0x11b448b85d7119a 0x223473b80011406 0x29644138a631076)) (q (w 0x2334512850f1042 0x27cc50189170bae 0xa944d241298002 0x28dc096c917119a) (w 0x26f40008a0310b6 0x2bac345413f8252 0x2f6c08288631392 0x20ec269816f0fce))))))) (q (q (q (q (q (q (w 0x3d2c6dc88770f26 0x28e403386e71802 0xdac1208061098e 0x28ac4ed82f9027e) (w 0x175c4668137137a 0x28dc31989f3122e 0x4501812910b6 0x24cc4178c9480c3)) (q (w 0x1e4c57a8a5914ee 0x18cc0308c2f0f2a 0x26f44ed89f30252 0x245c2eb88cd026e) (w 0x4292030c0011406 0x5e0008a03002e 0x175c09b86350f25 0x4dc2eb86348253))) (q (q (w 0x168c6b7807c827f 0x5d42eb81c1209a 0x2dfa0a2c1370042 0x102468083c70416) (w 0x20a43f284031d72 0x4fc3e8883b028a 0x4a40b8802101fa 0xc0c0178a1d002e)) (q (w 0x233409b8a2b13b6 0x28940308497122e 0x1e9a00bc0011406 0x28e41928269078e) (w 0x83423889db0e7e 0x28ac2eb8ae91ed2 0x3da408280011406 0x29dc2f08b4515d2)))) (q (q (q (w 0x296454288451522 0x1e543c9879b15ea 0x175c46681371456 0x26f45018a25122e) (w 0x4a650e800103aa 0x245c2eb87db11e5 0x4fe00081d51406 0x8a40ef82ab05e9)) (q (w 0x19c0378279114a 0x3da400e810502de 0x157c356813f14d6 0x28ac54885e1168a) (w 0x245c2eb88cd026e 0xdac5018a2505f2 0x5c4d281d5137a 0xbc0948a1d0002))) (q (q (w 0xf1c516401780c2 0x1b9c74d826916ba 0x22346dc8ae9192a 0x29644138a631076) (w 0xbc50e80171042 0x175c466813713b6 0x26f45018a25122e 0x5e000806103aa)) (q (w 0x216c51b812d1379 0x45018017003b 0x3c415581c48253 0x44c0f38057039a) (w 0x23cc20c8e5106ba 0x24c4a58d81062e 0x131c7b882711472 0xdac36e82410e7e))))) (q (q (q (q (w 0x5c42d8a370252 0x450189bd05f2 0x289200bc061122e 0x3c600b806109ca) (w 0x760008a03003a 0x2a1412284e90ad5 0x3a2089c79321ca 0x2ac15886ab0d26)) (q (w 0x2b427580dd117a 0x12e429982fd03be 0x2f1c0de8067114a 0x2874535811302ea) (w 0x36046dc88f3005e 0x7439f8a390dce 0x3c4319885b146e 0x276c2eb8061002e))) (q (q (w 0x245c09b89bd1456 0x5e46680011406 0x5c00ec7531421 0xe346184017937a) (w 0x64518903f00e6 0x122c23c85a30972 0xef437385d51a6e 0x74c16180bc80c3)) (q (w 0x2ba4418857d03a2 0x28ac4ed8f4b061a 0x2ba400c40ad8bae 0x1dfc05683bd1b72) (w 0x1dc3ad87b31076 0x11e4527882914b2 0x175c5478a9114a6 0x28942368917026e)))) (q (q (q (w 0x27cc5018a2b13b6 0x233400b8a110002 0x365c2d1801880ef 0x28ac4ed89a5027a) (w 0xef428389f31406 0x2b64668001002e 0x9042d188611cb1 0x141c0568a390032)) (q (w 0x245c09b85d71cf6 0x1dc42d8a37077a 0x27cc5018a2b13b6 0x233400b8a110002) (w 0x28dc42d84948033 0x6400089f31406 0x145c16d80ec80ef 0x175c4c78b430a0e))) (q (q (w 0x1dc1de8917026e 0x28ac4ed8a110032 0x44f980171406 0x28dc3a38019919a) (w 0x245c73d895680ef 0xef400c80011406 0x245a00cc01700ee 0x1d1450140779cf6)) (q (w 0x1cf450840ad8002 0x12e42d181b8817b 0x280a06ec069207e 0x28e405e80011eda) (w 0x3e0404c40ad815a 0x280c00b88f3015a 0x351a04cc8cd0002 0x1e4c87284d114b2)))))) (q (q (q (q (q (w 0x3eac2008f6f19a6 0x1a1c7b540e9826e 0x1d7c3b187c1171a 0x3a448b40ed80de) (w 0x2644ed8a2b034e 0x233400b80011406 0x28dc7de8a371fce 0x20457a8eca8133)) (q (w 0x1f0427182dd0fe6 0xef4037875f0ec6 0x280c807891680df 0xef405688cd0002) (w 0x3872040c0170132 0x2964422903f06de 0x1e4c3cd90e508ea 0x3b204cc17514a2))) (q (q (w 0x1ecc0eb40e980d2 0x1f482680431052 0x2641dc83af01d2 0x245c09b84011a82) (w 0x276c42d8a250ca2 0x41405684971456 0x2040178a1d01fa 0x45018a390032)) (q (w 0x372021c017119a 0x1da04ccb8f0a2a 0x28e40218a37077a 0x10e0008a03002e) (w 0x245c3a388af146d 0x280c51c80431422 0x1cd4021c0170002 0x904537864481bb)))) (q (q (q (w 0x2942074c6d90d1e 0x365a04cc5070132 0x1e345128f690b46 0x3b62838a2b08d2) (w 0x3a4512861b0c75 0x32ec278804710ae 0x1f4412859b0b46 0x158c1868b8f0132)) (q (w 0x28ac4ed80ed14a2 0x3f408280f9092e 0x287405685070086 0x4dc00c8081005e) (w 0x233448b874b134a 0x5c06e8a37077a 0x232a023c0011406 0x1e4c57a8a5914ee))) (q (q (w 0x1fec62840818f2a 0x20a2076c84501d3 0x13b454840e981d2 0x12e4076860d01d2) (w 0x168c0408acb037a 0x4dc0238209072e 0x28ac4ed8507122e 0x287405680011406)) (q (w 0xef400c88cd005e 0x2f400b80dd146e 0x238c0c140178086 0x10e04a81170033) (w 0x15aa023c1db0541 0x351c75484f5098a 0x91455783ed0ac6 0x21dc4408a59150a))))) (q (q (q (q (w 0x27cc4ed85a7166e 0x45018a390baa 0x238a056c73f0103 0x298445289a50116) (w 0x209c41d888d1ada 0x3cb44ee408b94b2 0x9dc62d80570486 0xfb451284c70836)) (q (w 0x175c4f982f90116 0x76c08d8183122e 0x166c69b40579406 0x15aa02bca0300ae) (w 0x11b454282451d52 0x3d2c5c7883b0b46 0x146c6b6833516fa 0x15a045c6e70bae))) (q (q (w 0x28e404588a5012a 0x245c05688f30e7e 0x450189db13e6 0x36044794057802e) (w 0x76c44240ad9472 0x15c04d8917015a 0x5c549873f002e 0x23ca02bc1d5137a)) (q (w 0x1cfc85240ad9c22 0x5c1b689a5122e 0x125205ec0011406 0x29c06a81c70212) (w 0x46c17e818311c6 0x23cc4d288a503b6 0x28e404086630116 0x2f44f9801713b6)))) (q (q (q (w 0x1cfc0008a03122e 0xfbc54381c6814f 0x8541ad83dd0156 0x277418b811f0dba) (w 0x46c03f808911c6 0x23cc4d288a503b6 0x28e404086630116 0x280c4f9801713b6)) (q (w 0x2f448b873f0002 0x238c708407f814e 0x269447981db16c2 0x280c51c86631b02) (w 0x2f439f80170002 0x75402b807f122e 0x3dd44d24057937a 0x15c00b89bd06da))) (q (q (w 0x2b203fc0011406 0x5c0958d370b4e 0x101c0008a031472 0x1cfc03f8057137a) (w 0x5ec4d24057937a 0x28e44de801706da 0x9da03fc0011406 0xd34452822b012a)) (q (w 0x2abc48b81491ada 0x2924447888d0fca 0x28dc023843f07de 0xd0418182f91832) (w 0x15c1d689bd002e 0x280c51c85d513e6 0x62023c07f0002 0x46c45280950152)))))))) (q (q (q (q (q (q (w 0x29244468aaf1ada 0x76c1c183ef039a 0xbe40ea83c911e6 0x26f400b8047134a) (w 0x17544f98057075a 0x1fc0008a031472 0x422d8a028033 0x2ac0e6843e808f)) (q (w 0x3b5c273408185fa 0x2922044c5d51e96 0x1e1c54280cb0396 0x35b4422883b0112) (w 0x20445280790a36 0x71c0c780a1122e 0x16742d1811b0386 0x27cc51589db0b36))) (q (q (w 0x2260ed86e70baa 0x17547a58c4509cd 0x1e1c0e580ca8117 0x3374422808b1906) (w 0x1e428d8d6d0ca6 0x63c0508081114a 0x245c08d81c3038e 0x76c37385d513e6)) (q (w 0xf1c1e488f30112 0x11c4d281d5076a 0xeb451c807f0032 0x280c00b89bd00ae) (w 0x311464140798002 0x1b9c2ea865319ba 0x22403c81e709d6 0xf241da83c711e6)))) (q (q (q (w 0x6402389a503aa 0x26f400b8a3900fe 0x280c4f98057075a 0x664de873f0002) (w 0x298203cc09b1109 0x280c48b840d1f3a 0x1fe51c81d50002 0xdb47478f7905d9)) (q (w 0x76c00c807f134a 0x15c0ea83c911e6 0x26f439f8017137a 0x1d8c0f787208033) (w 0x3fc02786ef150a 0x345c3f8820d0416 0x41542708f8903d2 0xfec18183bb013e))) (q (q (w 0x15e1b885c8809f 0x9041ae85eb0cf5 0x87203fc3710dba 0x3ec400c40818222) (w 0x76402140899472 0x20ec2e28d6d114a 0x350451f8a37075a 0x6408d8917212e)) (q (w 0x280c4f98a390baa 0x11c4d283710002 0x10e04488f3002e 0x35b404787971149) (w 0x15c03f883b11c6 0x5c1b88043144a 0x11c4d28a390baa 0x10e0008a0313e6))))) (q (q (q (q (w 0x2aca02bc14f0031 0x4ca03fc51b05be 0x20142a1803500ca 0x3a1424984670aae) (w 0x238c05582230492 0x9ac08b81c3038e 0x245c03f88a503b2 0x11c4d28a390dba)) (q (w 0x17141d6804313e6 0x15c1de8a370236 0x5c04488f30032 0x10e4f98043092a) (w 0x290c23f86a51f3d 0xe8436080350266 0x23cc70f8aab04fe 0x425c84a8d41146e))) (q (q (w 0x28e400c8017122e 0x1e9455640438086 0x11b468a80478b4e 0x10c00b82f7144a) (w 0xc744d285d713e6 0x45018019122e 0x81c52c84ca80af 0xe5c41d814105b6)) (q (w 0x34847208d970cc2 0x175c1dd85a70f4a 0x276c48b80571a2a 0x27cc00c80431456) (w 0x245a02bc0011406 0x640008a03011a 0x26940218735146e 0x1fe10b905c80cb)))) (q (q (q (w 0x1274228864f1605 0x199c03f827900ce 0x157417786ad0e0a 0x298c52c8727062a) (w 0x20f441d883f0256 0xef428d8d6d171e 0xdc400c8735146e 0x10c17b8a2508da)) (q (w 0x19448b85d713e6 0x1fe0008a03002e 0x4ac4718757171d 0x76404a82fb0306) (w 0x11b42eb807f114a 0xbdc1b88a25122e 0x450189f30086 0x15c479811b00ca))) (q (q (w 0x81c2224057802e 0x10b418f8f9b1e06 0x20ec3fd877114b2 0x111203fc3bd108a) (w 0x2f6c52c8af5050e 0x213c22b87f10fe6 0x175c283807f17ee 0x12642ae407f877a)) (q (w 0x2fdc6d087f114b2 0x2b6a044c3bd0bae 0x157416b82db08d6 0x20ec3fd8a590866) (w 0x2eac2d18089108a 0x1fc35786b3060a 0x15c48b85d70a0e 0x276c39a8a37077a)))))) (q (w 0x27cc00c80431456 0x2e9202bc0011406 0x1f9c56d8f0f0dd6 0x62437d808080ff) (w 0xbdc1b888ff11c6 0x19436c80010136 0x22600b80570086 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(1,1491011),(2,15101255881),(3,2040039),(5,8117549285463603519621),(6,56221839806624734437081128),(7,14631420108),(8,20771337607270500553677534112361201693),(9,8449315930624192716840),(10,1013416031312617512),(11,16644243509),(12,136345951928373),(13,8301859076023881072668),(14,16644579424),(15,14362550358),(16,153933305790469),(17,171563034824164040804667458654726058591083395172888051938576506902),(18,1459208065542299657),(19,12483674284),(20,38386973855489925824372758),(21,84627611602420354080899078),(22,128450877253388956818538501),(23,1876169),(25,136901613223976),(26,14161658060),(28,74356870952121120821756036),(29,136343133036567),(31,77078097838974297084166184),(33,139654620520501),(34,792724804889280552),(35,37782510954693659789369373),(36,1121479873723170840),(37,170158797820741757707318536198358858645524),(38,38386973832963681350451225),(39,2576128493480935874888136810471453),(40,1416267478904515311245225428804333319221354517),(43,136352864411701),(45,93545788386145527065908552389117127930400909899743238),(46,9408956497307482267801),(47,40878406091895764278397132244477444136),(48,1416267478904515311246132898013367328699752473),(49,69520577260744911948415016),(50,136351656452149),(55,95044101629375619900468999851047580209107821211492358),(58,136902620020800),(59,9150157086437929394236),(60,7416419867934143488040),(62,178283314408939000453610389508),(63,1393940870750453483152542626525872306040176669),(64,10268876934),(65,84121834545192),(67,110510113611816),(68,136345951838248),(71,84121834528808),(72,15100780691),(73,110510113595432),(74,84122371432488),(76,93545788363844781701224414917070612520900292606337041),(77,110511187370024),(78,15237506057474526461990),(81,140200551833772),(82,1148554259388358860),(87,1121501864626929704),(88,3579091728798478155793),(89,76167935017930529062690840),(90,4422080338314117699579800034803847),(91,139100905914420),(92,86442881931259165720920081),(95,9961593115210722435078),(96,3800358072196891090951),(97,15369576601),(98,21103644603739337658778825546034151455),(99,31132238211059700178690070),(104,1135044003616964648),(105,15436906723),(107,68916187962248216017543208),(108,13154541620),(112,623991297720391897348741439529),(114,8154312130736572342327),(115,1728750012462785400515650242660890895220494952491670298652),(117,4686035980413466746902),(119,69520023849412203543560232),(121,1035951066040573993),(122,127008962437172),(129,172884213733456389944582290705991873011732),(133,12953264180),(134,940906368617794316284484558893),(135,828752501658509364),(138,10000425012),(140,1031410636598706216),(142,84122639835188),(143,136354878521385),(144,10268876852),(145,16644841536),(146,10537312308),(147,10000310324),(151,1062963875161702575),(156,17114792000),(169,968387732828266536),(170,100615582834820),(174,968374534258720808),(175,1112490274037334068),(177,1261038134314082312),(178,1121500773101920308),(179,963868736682508340),(181,1108012517094465743),(182,1035937878343417897),(185,828760199649271860),(188,9076667382909312073768),(189,136347965382711),(190,138548733771828),(201,172881056634355380324332343279085395582996),(205,990907380098187316),(206,8080498149338322731155),(208,7933005263191407755399),(209,121508518396059),(210,17047003262),(212,118210989957172),(213,109411407282228),(214,120958628175924),(215,21104029996758603524979576041539805209),(216,11806335077677747380245),(219,76473819184913245789143092),(220,37782658542159797596684305),(223,120960373202996),(231,10551758312384208519190),(240,1013431975908974737),(241,8449437548705657290792),(243,14832746653),(248,2576175537922622588514282166984740),(250,1261055727171215367),(252,548888),(253,9798992004),(254,8523301065852458090536),(255,1135017615338299433),(256,14352044306644888641580),(263,10773132750418941878293),(264,7416419876730840490024),(265,95118829191208),(268,90718635196456),(269,125905154768936),(271,74356022284786945529905204),(272,125905155432500),(274,1026915284114505769),(275,69823399128566814393950340),(278,136902620217416),(283,1139537714687434804),(284,100617059360808),(285,96218475716648),(286,127005338427432),(287,100616522227752),(288,127005875298344),(290,15237582622516415488022),(293,819750800901324841),(294,1035927981531652137),(295,1040457422702567571),(298,7896071240446439505981),(299,4612140932571649646633),(300,2398324448454548594696),(302,12819341489),(305,91820295004200),(306,833265998501306502),(308,1720444883153936415),(310,123709152272436),(311,472950223541218124266982146088),(312,828759099600830504),(313,9150449853405433364521),(314,828753601908244520),(315,828759099600601128),(316,828759099466383400),(317,4685936918815461417022),(318,17614096561584327188257083269163991089),(319,139101711081605),(321,824250550828695592),(324,16711606324),(325,75567051060247575357587496),(326,20771337592410081520240230993746149422),(327,1711506409751666741),(328,9408970011955728621740),(336,9150404801462549848161),(339,63776629951444050058035345),(342,689131016530862120),(343,1265580220942393389),(348,1393940871747516479141375800033539079272562696),(349,2287643984011888607252),(351,819739251532431414),(354,274854727617041208801543684126),(355,38388006922689403123310633),(356,1035927981732978729),(357,631424986976031819071848169606),(358,9408879935012694573097),(360,436899197472710678),(369,1031442522436575284),(370,11879702568),(371,8449622215535994978406),(372,84931650950845872730546229),(373,114362699792517),(374,828762947488784520),(377,123709487816756),(380,12953460776),(381,11879456808),(383,2535563670948496279326200072478766),(388,15101247574),(389,28412155085388391460806675),(391,12282388532),(392,12550823988),(393,12013690932),(394,9408668240540165390376),(397,2576175538225075449395465035399212),(403,136903559970902),(404,562985691509088278),(405,136902151184436),(406,1008928926910300366),(407,16711123008),(408,12483698728),(409,4259615214474626482376950595803867541219426348),(411,846777896962129972),(412,846777896961998900),(413,828760198978109492),(414,846774597487591476),(415,846777896022474804),(417,623979815286658157105034461236),(418,828746453270700084),(419,1026930676136566916),(423,103365100068916),(424,4685968444013859799102),(425,56221839806623085169639464),(426,123159664394264),(427,855785096552431766),(432,1040455773166428295),(433,106115288719412),(434,101717106917416),(435,101717107744820),(436,136901614297140),(440,101717107744808),(441,136901614297128),(442,15089999660526313381934),(443,106115287646248),(444,9408879927316784029736),(445,609123627862609962203474067496),(446,1139511322648936488),(448,136901614051380),(451,1040455223410761861),(452,136901614051368),(455,9150157071044296761369),(456,1585335794821455903),(460,38387453493360439627014169),(461,126035017979635242799374362),(464,112713432015001),(468,3568289390562456733461773799184536994226585631),(486,106115557187636),(488,842263300809064500),(489,139100906020916),(491,1148544912062472232),(492,846777896961876020),(493,2072769),(496,123159664861280),(497,139100905775156),(500,38386002167939151762148302034351611929),(505,1117019716550607063),(515,16644579452),(523,7785350241959946649652),(525,1040432680737505320),(528,563003285842878534),(529,1117016417613045964),(530,3468379737511575101460),(535,38388006850631809420886047),(544,106115154288692),(545,16711123040),(547,1441221704109490231),(548,16710942784),(555,1585320400987480137),(556,136905707692084),(562,828753600028483624),(567,1031448572635545640),(572,423386198627786759),(581,38387896242242555669504073),(583,963883583378350214),(585,1139536060319146121),(586,136354877481001),(592,16711606312),(596,1031427681042202664),(597,479138343962291097193928092543165833510943),(600,136904633712742),(601,1513259508011958288),(603,210015244607582),(604,15053020595190753755202),(606,118211258556468),(612,983009018693486864887382687748),(621,120960373170228),(622,846777897297674292),(623,2213848002167801323525),(628,14093884498192760496175),(631,1117010915356762244),(637,869295894159401012),(639,4095636594410358423596),(640,936859236700463144),(641,14352044306644888551455),(642,9335160505015215530036),(643,563003286044237884),(646,127008962699471),(655,828752501322965044),(659,63144820480369490933441471402446692412),(660,4021840609816753848364),(661,4612122911576070422557),(662,314474552489409746191140593681),(674,1121496923536261172),(675,3579091739247999762454),(676,1148524020133707828),(677,115461875507252),(682,6789203543979815608381),(688,118210654576692),(695,32946918338680239438708780),(698,38386973832963681686052886),(703,828760199582089268),(705,112713431982120),(706,864775247806136384),(709,103366375186484),(710,4686035995257544826933),(711,4612077861835095908377),(712,7932946729590055813172),(714,16710631454),(719,172881056634404904272801227475779668123673),(722,8052730660229118212312928069328921),(725,4612122909927339950125),(733,9076816018191838306356),(734,15369609380),(739,6936804518167793008680),(740,1022608294705032899583736995880),(751,6789203547829985910836),(753,689131016531509288),(754,1022418281489924148),(763,136901412487222),(767,130857387475110),(776,139102315061300),(778,136903627317300),(788,8781681617762845589669),(791,125907839983764),(792,1062975419294580776),(794,15237474527328594223126),(798,81922609938484),(799,125357748543540),(800,115462210887732),(801,1135033008501088297),(803,1108012517094187048),(804,824242853374230568),(812,554655172828296330144885407784),(813,828752501121523752),(814,125909249073192),(815,38387195238940657437827097),(816,3579091739246523285552),(817,69824827285535),(818,38388006882169101574660118),(822,127008962027560),(823,120960708747316),(829,74355727132368820700774440),(831,14698127508),(832,684616968187600920),(836,7268863942936511954996),(838,1648386740299874350),(844,81922609283096),(845,9076834030390317596806),(846,968358592548855860),(847,11806479192864413949969),(848,1139534415212519476),(859,76775866167856072209104948),(869,7379386761600534216744),(871,564561413225772584451523641396),(880,38388006895679900658098201),(882,115762395423628729147383861),(888,77078282130749906077515828),(889,6789122479188067000360),(894,69520023849405603923410984),(900,120960708714548),(901,828757448319205416),(910,1121496923536334900),(913,14093884498193162969135),(918,136900204765236),(929,4686035996357056512053),(943,1787965337157812228),(945,1823994134176776196),(946,1842008532686258180),(947,139103053660364),(948,1112492474402897972),(949,4990042282019698233650276585496711),(951,76775866172376164510892084),(952,3547445),(953,475426708082676179631124676660),(954,8449401510561984184360),(958,24483625863555102978187268),(960,3318031),(961,3350799),(962,3481873),(963,3547409),(964,84672462872628),(965,19949194611137382822494212),(967,255041944812201889348811350041),(972,3514649),(973,3547417),(974,136905774579814),(975,1112492474402766900),(976,3318043),(977,3350811),(978,4612122919273859915805),(981,3547421),(984,3514655),(985,3547423),(987,139100570230836),(992,1783483730447679532),(993,14499618272979467206722),(994,1819512527466643500),(995,1842030525603495980),(997,29233154995240032919045565305617155745198672855044),(998,11252991316006586122306),(1001,1126035161940942995),(1002,125906430500916),(1005,4612235510914549719069),(1010,3547447),(1012,124826092304153396034289690),(1014,1441187618040832017),(1021,3547457),(1022,3252549),(1024,135254830145559),(1026,124809335308436),(1027,4612235513111626752041),(1039,15790975927630359339028),(1041,3449175),(1043,3514711),(1051,8412661163494734856244),(1056,4686035998008135917599),(1059,1144039658134233161),(1060,3416421),(1061,3449189),(1062,139654687866944),(1063,1585335794821341257),(1068,138555176222816),(1071,38386973832963681350492182),(1074,1135012671898640540),(1091,846777896962039860),(1096,14765154356),(1097,37782916652445147639242774),(1098,55616491349508640773226512),(1103,103366442246196),(1104,37782510824075525693349910),(1108,1148524020133584948),(1112,136905708019764),(1113,125909249400884),(1114,1031425481684066356),(1118,136354073264332),(1132,100616321048628),(1137,1116993323170717828),(1143,1441187618913329169),(1150,138546787024920),(1167,1134989028707237940),(1168,15053034108739421585474),(1170,127008962355252),(1175,28412966809700322802835487),(1180,1441187618577842207),(1184,140202162643145),(1186,127008023109798),(1188,103367843486942513972305945),(1191,38386973832971928358608918),(1192,423386195674996755),(1193,15238127580613328953409),(1195,16644841598),(1226,11437553330685045162015),(1233,14093884496543895789647),(1254,1144014365272825887),(1256,11437373174605322559519),(1262,136349240836228),(1264,15237433991081509568534),(1289,16912449632),(1291,126459138613289),(1293,122406174390860263425384454),(1304,15089828501747556081668),(1310,1441187618913443871),(1314,15237402456538739040278),(1316,1720444885033271358),(1318,122113314269300151913193513),(1321,3579060201952221798408),(1324,3383639),(1325,3383607),(1328,14093884498192760234015),(1329,3416445),(1333,4612235513113774637133),(1335,15235514516),(1337,13023973324872827199510),(1338,12655038443398636167190),(1341,16846127252),(1344,1148539965200285846),(1346,3383679),(1352,12618009843414641926169),(1359,3137889),(1361,101715093651496),(1363,64987179143083960426365063),(1367,3514721),(1370,29319919473864323361112112),(1373,101709120864280),(1375,450657327019078901515644575798),(1378,8412152194057900466201),(1382,112713432014996),(1386,136349710721076),(1387,3514653),(1389,262470492037476332793191841836),(1396,193520556818509),(1403,2398324456700751585302),(1407,38388006850631808145678353),(1410,1720444883154198590),(1412,1585320400450560031),(1416,29319845718411576177057817),(1417,103367843513964111937658905),(1420,7748434234164989026331),(1423,126035128835757662777286697),(1424,117657945956485),(1425,38387453493357689371549721),(1429,136903559987286),(1431,37783433282875301464145940),(1434,1040455223410835663),(1436,2398346971949840908296),(1437,9076816019291618295955),(1439,1108009218089869510),(1442,1540282755445891091),(1443,1040449725516685447),(1444,118210789040275),(1445,135254830145686),(1451,1117010917370028164),(1454,314470321470415540720478142508),(1456,7416419867934143488133),(1458,136899399221272),(1460,900819985864597567),(1462,13758963848),(1464,136903559659584),(1465,389300641935232441916208542080267184160785),(1471,1387141674270367780),(1473,6936898554770341732061924385153049),(1474,1441221704109449264),(1478,14905541226988472623148),(1479,3579091736498750930966),(1480,2810167),(1484,1711437685778513980),(1487,4612172460519632535612),(1488,314467903397401870129397424169),(1489,3579091739246523301948),(1490,4612235510912603635741),(1491,4686022487209253806111),(1494,37782510954693659453530134),(1497,4612235516959917588540),(1507,1261030437330010129),(1510,828750302635278469),(1514,13154549853),(1515,1121501872612966424),(1517,14610298737421724516418),(1519,1445724207111176252),(1521,16711139452),(1525,15237582613718174720022),(1533,2287643984011888607240),(1535,136902083592256),(1538,3449113),(1540,16711868600),(1541,1002816059322052934992117514246),(1542,11437274089914821238809),(1554,4686035995257544867895),(1561,125909249327237),(1569,15237447501881062907935),(1571,4686035998006323896349),(1577,1108012515416318085),(1578,38388006873161902521286687),(1584,8302030229852285730952),(1586,38388006850641155605127193),(1589,139103322128532),(1594,14093884498192089227295),(1595,9298194926832661831741),(1597,11437373174605322436639),(1601,4686035998008270356542),(1602,123708212748441),(1603,1396149973036507155),(1605,4056796395283044900504370476818457),(1606,71939609054679745840750600),(1617,62871559003799854209179781),(1618,1585335794821341201),(1619,37782510824071675792039961),(1628,9150584977888808198276),(1629,262470492148165809933201719312),(1631,1396146124343336982),(1632,1026930673116053545),(1633,1261048030455603207),(1634,20771337609743961784390301034488209425),(1635,8032705751221024315005589015511069),(1636,14905446628855839596585),(1641,4685909894469454905366),(1644,3456759802611396243640586916833859183545827332),(1645,108312969494662),(1646,4686022494356415168604),(1647,1441220604597854239),(1648,1148555359436914878),(1650,76171108312835801694470319),(1655,115461676867485035196833886),(1657,232759023920552554471440326663),(1658,9298167939327006572692),(1667,1724948480633724969),(1669,4686022485558174384159),(1670,136347965202495),(1671,1148554258851373191),(1673,4686022494354267406391),(1674,17114792060),(1675,4686022485558174400572),(1676,38387896201692564689477661),(1678,136352864444457),(1682,1585381974309847132),(1686,1026936177184374916),(1687,136354073288905),(1688,139652338819167),(1691,4686035998008136097852),(1697,14429167637),(1699,1540300897656692758),(1705,1035953271506206761),(1708,1585335794821365789),(1709,1135037413527888044),(1710,983009019209995691254937231378),(1711,2576128490155799620174094440783916),(1712,1441220604597739537),(1718,1585320401457192977),(1735,8153897781426362400790),(1737,1143967638042107934),(1739,37782510954696409709248534),(1744,1585320400987488287),(1749,1144051204818452534),(1752,14765711556),(1756,563003285842878486),(1759,1035945575865442455),(1761,14765670533),(1766,3579082729299630088217),(1767,3579082729299630284831),(1768,120959769223301),(1770,1108012517094449353),(1771,14020097521897586565149),(1774,1445725305884565583),(1777,1139548160517439645),(1780,855785096552194183),(1786,2398355985748178911254),(1789,14093884498192558989367),(1791,135254830145734),(1793,999917328669024391),(1799,139103590695076),(1801,1261048029516054545),(1802,16711606425),(1803,115457101809195093984813111),(1807,139102315061401),(1810,193528878342238),(1816,14765236371),(1823,1108007568822427783),(1826,4685968444013859700798),(1832,8523251547150365376678),(1834,140203236540614),(1835,1035953273653952553),(1836,140203236311206),(1850,4612235510914549817373),(1853,4686035992508765798431),(1858,139103724937380),(1864,479138343962291101425352960164701283926060),(1866,4686022490505305563183),(1868,1035911483957256216),(1869,14093884498193632993367),(1873,828750302635261975),(1876,1720444885033271343),(1878,119687567288493311217205314),(1880,1400655222267109407),(1882,120959769190533),(1890,55617340012335922936791142),(1891,93091014645392451370721300),(1892,968375085693083795),(1904,136354543149262),(1910,2251609936497299083896645445173292),(1914,124826276812127629019258942),(1918,140203236565190),(1919,58488547095799759462933123253595029532),(1921,14610298723676822274079),(1927,14905446628856175190060),(1934,14020088505352482988085),(1935,15385147558008749203492),(1940,725163654659670032),(1941,93394131737687874263891990),(1945,3210003715043230949396),(1947,11363649248705133297709),(1955,1116984526607818884),(1957,436896997912944662),(1960,31133418946813199999688726),(1972,262474421489161483201370275844),(1975,1261055726500126740),(1976,127007486189734),(1979,136354743263273),(1983,1071983718800367782),(1989,63473212966837899587181743815665393708),(1992,1144040757645844521),(1996,28412966787176825497002004),(1999,936859236700463239),(2001,1022421581367271574),(2004,1932183892480761948),(2006,2072672),(2014,16980574304),(2017,423386195406520339),(2028,2150098845719558013830939430526982),(2034,125908712800453),(2035,16980574334),(2039,15237582609869883826198),(2043,136352864460841),(2046,4685864846376405737503),(2047,1117002668414541833),(2048,136352864460901),(2052,1108009218089869447),(2053,84633957858852359148658713),(2057,38386604798997516188327944),(2061,2150158270771006118245676664365097),(2063,1585320400316342301),(2064,1441221704109383721),(2067,936859236566245521),(2073,1441187617906696221),(2075,1010191112170163810792387452994),(2077,1365185175439622160390),(2079,15089733919008555704326),(2086,12618036868861837647879),(2091,900819987944882217),(2092,38386973832963681350492185),(2093,32038674262801896899411984),(2098,1720444882952609847),(2100,1108003719121936531),(2113,140203236565127),(2116,1010196854899879905402200621122),(2123,4686035998006323879967),(2145,1135030266232430748),(2148,7748321630426986422324),(2150,4686035995257544630301),(2154,127008022913159),(2156,38388006895679900456771609),(2161,3579082725447514112020),(2166,14093884496544365289527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2730340 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149c0e484ed0ac9 0x2b5c35688830366 0x3b1c40f8b2f0ee2 0x82478f88210fe6) (w 0x1174813408b8776 0x1eac0da408d8a66 0x2ec293877d1106 0x238c58c409f83a2)) (q (w 0x7ec2a18317013e 0x1d7c0208147011a 0x22c07c80ff020e 0x140c30588150966) (w 0x229448b85d71e06 0x1ebc41e869f085a 0x169c12b8f1f0fe6 0x28ac4ed88f30776))) (q (q (w 0x5c24b80011406 0x287404482090032 0x1cd451b8057005e 0x7ea045c04300ca) (w 0x11f424288bd033a 0x27c5378e54813f 0x194475a8a2511c6 0xbc50e8b1f0b36)) (q (w 0x1cd451b83bd0112 0x46c00c804300ca 0x15c00b808b0742 0x328c4718184813f) (w 0xb540ec80970a66 0x1fcc4778433114a 0x22c1de811b013e 0x5c0448735146e)))) (q (q (q (w 0x19402b80190086 0x764de801d0033 0x255a021c6971efd 0x27443f2888f18ea) (w 0x280c3a38a37122e 0x269400c8a110002 0x5400b401d803a 0x5600e80191422)) (q (w 0x10ba02bc0191f59 0x45018a3908ca 0x26f400b801d06e2 0x1b6433d4065922e) (w 0x624040823f00ca 0xbb40ee88f30776 0x64508801d06e2 0x19600a89bd002e))) (q (q (w 0x16a416e87b316e5 0x179c62a842f111e 0x4ac4ab840118ea 0xeec02b8a3700ca) (w 0x7940ee88a511e6 0x280c51589db05da 0x544de83710002 0x64508801d122e)) (q (w 0xe6c56d4057802e 0xb6416e87b30172 0x223c44485a10b52 0x31d462a86e7085e) (w 0x154a032c3bd0802 0x28e418a82850346 0x63c0ee88f300ca 0x31ac07b8187146e))))) (q (q (q (q (w 0x150c0a88317114a 0x15c15680950222 0x280c51589db122e 0xdc400c8a110002) (w 0x544de8017003a 0x1d4c03b89bc802b 0x28e47d68a370792 0x6450880011406)) (q (w 0x64508873d11e6 0x244153855280af 0x69c261800b0036 0x2e08d8c8503ba) (w 0x46c005867f0c01 0x5c02b801d03c2 0x6450885350002 0x166c62a89168017))) (q (q (w 0x229457f8916802f 0x43a38a371406 0x284400a8753137a 0x5c0058a390032) (w 0x28dc1de8a031472 0x1d4c4de80010e8e 0x284439e80191422 0x38544cf400b8032)) (q (w 0x5e10384de802b 0x6646780c3143d 0xf242c78d371351 0x1944250401b8b4e) (w 0x265c329899e803b 0x19600f88c080af 0x7ea040ceff0c11 0x5d2044c093010e)))) (q (q (q (w 0x40fc81b407d80fa 0x10940608f4b171e 0x1f02045c303027a 0x3f43af805b0b56) (w 0x3043c78329020a 0xef4181813d1e66 0x6e4174807c80b7 0xef423a8f690b46)) (q (w 0x2743e8407d9b72 0x217479b82350d1a 0x3ab43e18adb0ebe 0x3362048c61b0606) (w 0x3c7479b88830fca 0xc0c2d186691e56 0x25615f88b68127 0x2dc204bc13d01d5))) (q (q (w 0x163204ec00b0002 0x122a04fc1af0b46 0x12844cc40a18bb2 0xc9c4ff89c7013e) (w 0x276000809d0016 0x2c04e874d13f1 0x2c0008b2b0002 0x194c01789e6813b)) (q (w 0x1c4fe89fb013f 0x1944000800b013a 0x2c04e800713fa 0x2e0c4f0409d8002) (w 0x29e2ea8a59048a 0x8a054c32f0015 0x1e4c3e887e5111a 0x29c4148821104e)))))) (q (q (q (q (q (w 0x175474a813d1292 0x3e8c32e40238dce 0x33bc4da83ef0516 0x4ac3278a851dea) (w 0x146c6b68b8f1076 0x1c4db846d0baa 0x43425540a786e6 0x3a6c27482690d06)) (q (w 0x145c531883b111a 0x208452c88270a22 0x240c09b8b13171e 0x2644053889b05f6) (w 0x26e44d5846d0046 0x1b9c0058007136e 0x26cc04e89c10baa 0x264402881028047))) (q (q (w 0x26bc01784a1136a 0x26dc4dc89c10046 0x1ce43a789b31356 0x2a404e800b000e) (w 0x22a011c00b0e9a 0x2854236805b1b72 0x4f40018a291466 0x16e7e1806e80a3)) (q (w 0x1be4d3905910b1 0x1bc0038097133d 0x2c04e80230e82 0x11b421080608117) (w 0x168c02d82b880c3 0xfd41ff83bd1a6e 0xd202dc5d50e86 0x40fc2a984b909d6)))) (q (q (q (w 0x35c44c805b01f2 0x2240fd8b6d0082 0x265c0178dd11c62 0x2374283859b0b46) (w 0x6c2ea8d3700c2 0x1ce404b89a11336 0x1d3403783bd0006 0x8c005809d0e82)) (q (w 0x26428e401b8116 0x1f0c0488817171e 0x3c03e84eb0126 0xfdc566867f1442) (w 0x3e408280fd005e 0x27dc1948df511ee 0x14457b804b1b72 0x28cc1de8303027a))) (q (q (w 0x2f8c4d48a151452 0x8c00380030036 0x274005874d0e72 0x9f200dc00b0942) (w 0x1fec44684331346 0x2e3c2b18829104e 0x12c08280fd1ed2 0x34dc2d185070dce)) (q (w 0x17543a183f5077a 0x1064e189ef0047 0x2822025c6530035 0x1d344f48651005e) (w 0x27dc0178a2080a3 0x1863a0800a80b7 0x12e43b18ddd1499 0xef473d891080df))))) (q (q (q (q (w 0x1d3c4db8741144e 0x1f604e800b000e 0x194400d408b8096 0x26bc03e802f136a) (w 0x246005808b0e9e 0x12e4102868503e1 0x28c43b187c51ed2 0x4ec1ff83f50b46)) (q (w 0x34dc28380170262 0x27d41de80410e86 0x28c403740418baa 0x5c098813b0b46) (w 0xef40118d370a0e 0x7fc02040178baa 0x1f400d801700c2 0x5e048809d0116))) (q (q (w 0x270c0178651139d 0x2224531828e8047 0x8c00b84b70e82 0x1f404e801b0baa) (w 0x5e005808b0e9e 0x142011c02f0459 0x6c03e808b002e 0x1ce451440178016)) (q (w 0x5c0058041800e 0x194402d404b8096 0x12c020801b00a3 0x2c39c800b002e) (w 0xc8481d8b7e802f 0x52c3e8801b8606 0xfec42f8ef50286 0x11b42ea8047077a)))) (q (q (q (w 0x12e000801700ca 0x3ff43a78bd71321 0x1124426859508da 0x2c000801700ca) (w 0x3854331899e80b7 0x1c4638a291222 0x246433189a680df 0x425c025890080fb)) (q (w 0x1d040598e1500fa 0x2c000801700ca 0x385449789a88097 0x11b402588d11236) (w 0x16c698800b00de 0x12e000801700ca 0x231a02dcdab11a1 0x425c258406f8ca6))) (q (q (w 0x22e00580071222 0x12e00587390095 0x1b92048c34703f5 0x24e6fd83bd0dce) (w 0x2abc08d8e250aa5 0x29843ed888d11be 0x264435d86e70b2a 0x128437185d5065e)) (q (w 0x19455d884d1172 0x2c3a78001002e 0x1942eb8d92812f 0x231204cc001002e) (w 0x28ea04ec8bf005e 0x1941a0806100fa 0x17da03ec0170002 0x5c03e80491c2a))))))) (q (q (q (q (q (q (w 0x1dc400d407d8016 0x37ec0a1814b111e 0x234404e804f10be 0x19402581f91192) (w 0x6e1de8001002e 0x9e403186a90a01 0x24c0d289f70136 0x6c1c486e30d76)) (q (w 0x25c00580070682 0x6e025809900fa 0x12484b8e151201 0x25c03e801b00b6) (w 0x2c39c80170016 0x2c00b8b648037 0x112432885848093 0x16e005874f009f))) (q (q (w 0x2c003808b1451 0x27d4328801880c7 0x12402d806300c2 0x6602580170036) (w 0x231c45c82c711a1 0x13c00b800b000e 0x28a2024c00b0e9e 0x13e005800701c2)) (q (w 0x12402782c700a1 0x194404e40498dfe 0x2c00b8007118e 0x560038014809f) (w 0x543288e150129 0x2c00c8049009e 0x1ce400d80170096 0x1d341aa40158016)))) (q (q (q (w 0x400b80150033 0x8e41ac40018016 0x561b081fa8017 0x182200bc5c10ecd) (w 0x422200dc1711a86 0x2d140ca40498b46 0x173429c86e90fd2 0x18e4876404b94b2)) (q (w 0x1467948894809f 0x86c55185e51c1d 0x57c01c405b8002 0x48410d8aa30d96) (w 0x4171853f0186 0x121c83481fa8073 0x1ada030c6db168e 0x1b44282406382b2))) (q (q (w 0x3fda03ec0010702 0x18451280390186 0x14fc384801705c6 0x40be800100fa) (w 0x41f18de280fb 0x4090805a8117 0x24e3a089f280b7 0x211427f87fb2041)) (q (w 0x182427583bf0762 0x166c00b8ba306a2 0x407a8494812b 0x24c3a0817b134a) (w 0x3f9a02dc05b0186 0x1f400f805b0e82 0x16ea02dc00102fa 0x11bc7f280270002))))) (q (q (q (q (w 0x1874492850d0c8e 0xfa203ec0010db6 0x1b54336803f0a86 0xfe00090831dfa) (w 0x15448f851f03f5 0xbe43ea827104f2 0x25e00083770436 0x438b854f0679)) (q (w 0x78c45a863c8133 0x4187836502ba 0x1844364833c813b 0x29e000812507c6) (w 0x22a054c001046d 0x1b8a055c5c514f6 0x289a056c0010066 0x2b4059c0070c86))) (q (q (w 0x2b205cca370da2 0x16c46680bb8da2 0x407c2648bda817b 0x2a146028aaf160a) (w 0x1fd43fc80fb0202 0xeb421681930fe2 0x9ec045809911e6 0x383c51286bf0d8e)) (q (w 0xfec338807d0c62 0xc10d8a2b137a 0x40178093013a 0x2ec4d287351472) (w 0x1d2405c80bd013a 0x2e405d8fbd0172 0x2e405484948117 0x1d04045802f13e6)))) (q (q (q (w 0xd4c4ee408b8172 0x2dc1e9811505ca 0xd9425481e3116a 0x86c32f89a5061e) (w 0x3a1451240998002 0x3ef4000821b0132 0x22c501805b119a 0x345451c4099946e)) (q (w 0x2664de8099013b 0x2a600081250155 0x3f645c686ef1a2d 0x40840bb8c0b0f82) (w 0x21143fd879b2066 0x11e42d28951198e 0x1ec4ed8a2b0baa 0x19c405488f31fce))) (q (q (w 0x16c466802f13e6 0x26f451b808b1406 0xf6c51b8fbd0132 0x8fc48f4099946e) (w 0xc3c25481e306f6 0x4019821b0da6 0x28ec36680ac8157 0x21640038a270cbe)) (q (w 0x2e404b89be8173 0x22c19380ab134e 0x16e04c805b119e 0x16e02d80b30131) (w 0x16e02d87410131 0x3c0fd85871c7d 0x1c24171815f021e 0x23340908aa30072)))))) (q (q (q (q (q (w 0x4032821b0b7a 0x46445983ea8073 0xcfc19d83110002 0x1bfc0908aa30bca) (w 0x4045c21b00b6 0x42c3404097919a 0xe601c80970002 0x7ec12780611fc9)) (q (w 0xb8c2b0853f168e 0x7c061811f0002 0xe6466817b0072 0x186000810b0115) (w 0x2a02045c3750091 0x12f417180a509de 0x25e00080650a7e 0x337c22b901b0861))) (q (q (w 0x36e43f8883b15d2 0xc1f08c430bae 0xfe40a4855b0682 0x27cc08589bd12ae) (w 0x402d80c31456 0x41108c328133 0x25c04c89168157 0x233401c80611472)) (q (w 0xc4c08a833a8073 0x41bb84fa80c3 0x10b442782fe812f 0xec01c4099960a) (w 0x27cc24d838e8077 0x5d2059c02f0072 0x2cc01c803b8076 0x211439180988167)))) (q (q (q (w 0x1e643cd8a850ff2 0x2cc37380a10f26 0x28ac1a0800307f6 0x1f4512802f13e6) (w 0xa8204cca1100b6 0x16c04c89bd012e 0x410d8a110682 0x29436b8800812f)) (q (w 0x266000821b0b7a 0x37c4ee805f0ed5 0x3ffc3c580130eea 0x5c4010806700da) (w 0xe41a0800302ea 0x1f429f802f13e6 0x23cc09283d10662 0xa32009c0010436))) (q (q (w 0x28f41c88b090466 0x213c1a08003181a 0x296c3fc8845122e 0x4c3c987990f36) (w 0x27cc51580990652 0x1b5c03e8a25005e 0x16c10d85bd014a 0x3032009c0010072)) (q (w 0x8ac48b805f9d62 0x26602d83c30072 0x19c7ff82fb0ee9 0x26401d80a18002) (w 0xee01c802f0026 0x213c1f883f70a51 0x1fe4422870d085a 0x1e643cd82af14c6))))) (q (q (q (q (w 0x169c1e1803b0f2a 0x27cc02d86210026 0x25c51c8139005e 0x4438640139422) (w 0x2d2c35c862d0cce 0xc02d812b026a 0xb2008c6030682 0x114407c829f0546)) (q (w 0x154c19987650142 0x248411582351b62 0xd2c2cd85a10b52 0x321c0088c251126) (w 0x1fdc52d8a8514c6 0x1a1434387f10fe6 0xfec689842d1a2e 0x28ac00186210dce))) (q (q (w 0x16f4211853f005e 0x26f41e180390436 0x23cc02d83410ea6 0x1f4512801305e6) (w 0x4c4ab80011406 0x1cc3c540119406 0x294c7cc830b08f2 0x41a080030bae)) (q (w 0x4e50889f3122e 0x298c3e5829b0e19 0x14ac422883d0ff6 0x5c424d80fb1ab2) (w 0xd0400181750042 0xf0c2d3813d0652 0x1c34427856e805b 0x1e6c1578a63108a)))) (q (q (q (w 0x169c1e1802d0f2a 0xfc512846d0026 0x28ac1a080030c42 0x1b8451c84270ab6) (w 0x4f402d8f4b1b72 0xbc4f980390022 0x403040139422 0x9e47a38270805b)) (q (w 0xddc01682f90faa 0x4c4de80010436 0x440bd89568027 0xbc7fb80118026) (w 0x289433f83f28027 0x23cc00081250026 0x1bdc2f987308077 0x1b6c1f9868f059a))) (q (q (w 0x1861a082a0807f 0x280c01d805b034e 0xec01f8a388077 0x441a08013144a) (w 0x6ac59f403b9406 0x3b8417385532012 0x4c51286db166a 0x280c29f803b1422)) (q (w 0xa4431440138002 0xfa4165802d01b2 0x3bf4166827302d6 0x28e439f86d52106) (w 0x249434880ab02f6 0x194c512861d0682 0x19fc00789f30022 0x4c2ad86030c5e)))))))) (q (q (q (q (q (q (q (w 0x494017803902d2 0x404c48b403b8002 0x284439e8a3900f6 0x4401c80130076) (w 0x2844091802f13e6 0x5ec009403b8076 0x6ac37882ca807f 0x420c77e82cd04e6)) (q (w 0xfc51c873f0daa 0x28942ad81690682 0x4401c80130ca6 0x401d802f13e6) (w 0x1b7c09080628023 0x1540fd40138002 0xe613c82710faa 0x9c413a825d1bd1))) (q (q (w 0xee000823f06ca 0x86c01682f90071 0xec4ee40398002 0xd94254802d116a) (w 0x444d2830f0436 0x1774685403b8002 0x1e8c0738374807f 0x168c2ce80490766)) (q (w 0x17742008ba7007e 0x194c01d403f8dce 0x3d4512802f13e6 0x460008011134a) (w 0x40088459117d 0x1c30a806e8077 0x1b4401d40558002 0x2ea01dc011005e)))) (q (q (q (w 0x19401d801100aa 0x27b464589e88077 0x166c5d3891080ab 0x18e000853f037e) (w 0x194c0318ba511d9 0x15407983fb0dce 0x2ec017800700ae 0x443a6805b0022)) (q (w 0x8c412c891a80ab 0x27dc4d48a2900f6 0x2ec01780070e72 0x3ba02ac0550022) (w 0x18b409288650d4e 0x2b43b486b902be 0x16c37f821b0066 0x18e0008011000e))) (q (q (w 0x44003809f13f9 0xec02a842700c6 0xcc01c89b08077 0x15600080110176) (w 0xbc003874f02d9 0xee01d80550022 0x1da421d83cd06a5 0x15600080330dc6)) (q (w 0x142037c42700c5 0x2e844ca88bf0702 0x1992028c0010462 0x228c1c081d91d46) (w 0x69c0928051118e 0x175429683fb000e 0x470b888f0fca 0x2e8462388e480a3))))) (q (q (q (q (w 0x1ec63b844680f7 0x385c44787fb00a2 0x9b2028c0070dfe 0x14400c407b8002) (w 0x8c00840198ab6 0x25e331891080fb 0x4364003807d0ca6 0x44037802f0032)) (q (w 0x661fd803b00b6 0x1ce446881a50e59 0x1f600c80010022 0x3324185806b1435) (w 0x31c15d8bfb0bae 0x4f40018b691212 0xca432989ef0462 0x4f402d86530046))) (q (q (w 0xec037807d005e 0x6400880410022 0x1bc01790568033 0x440038019133e) (w 0xcc01c80628033 0x1e72011c0010022 0x194c4db88b1012e 0x1c017802300ea)) (q (w 0x401d80190022 0xe432980748047 0xcac003899f005e 0x6401180111322) (w 0xa2400840198002 0xcda008c0010032 0x419d40198002 0xbe00083388047)))) (q (q (q (w 0xcf201cc00106c5 0x419f403b8002 0x18e000812480b7 0x472035c0010229) (w 0x4093406f8002 0x1f6000831280eb 0xc4204bc001061d 0x426d40998002)) (q (w 0x2860008ad4813f 0x1512052c00109b9 0x42a440ab8002 0x2ce000854a815b) (w 0x15fa05cc0010ac1 0x41a140bd8002 0x2de00080b68183 0x59a061c0010bbd))) (q (q (w 0x437840cb8002 0x35e000863e81ab 0x1e2a06cc0010c81 0x456240dd8002) (w 0x39e000817281c3 0xf62074c00102c9 0x433740eb8002 0x3be000868881db)) (q (w 0x1b3a078c0010d39 0x43c440f38002 0x3de00081a881eb 0x1c7207dc0010e11) (w 0x40cd40fd8002 0x406000872c81ff 0x6da081c0010ed1 0x43b741058002)))))) (q (q (q (q (q (w 0x4260008772820f 0xbca086c0010f3d 0x430a410f8002 0x44e00088868223) (w 0x224208ac001106d 0x486441178002 0x46e000889e8233 0x87a08ec0011151)) (q (w 0x434c411f8002 0x49e0008344824b 0xa22094c00111b1 0x42c8412d8002) (w 0x4ce00088fc8263 0xd3a09dc001082d 0x4220413f8002 0x50e00081be8283))) (q (q (w 0x1a820a2c0010f6d 0x409041478002 0x52e00083668243 0xe020a6c00106d1) (w 0x40d6414f8002 0x566000815e82a3 0x42a019c0010065 0x4551410b8002)) (q (w 0x596000837682bf 0xd920b3c0010431 0x4109416b8002 0x5be000858a82db) (w 0xdf20b9c0010b8d 0x438541778002 0x5fe000820e82fb 0x5720c0c0010d95)))) (q (q (q (w 0x40bc415d8002 0x60e000864882f3 0x1412006c0010019 0x425e41858002) (w 0x61e12c89168003 0x22e20c7c099004d 0x28920c8c8cd0ea2 0xfa0c9c9b70ea2)) (q (w 0x2d201fc8410b4e 0x7b412682c90502 0x2160d08085154e 0xa141cf8225027d) (w 0x4407d80f10346 0x380c2858084816b 0x148405a81fb02ae 0x6000812101ee))) (q (q (w 0x1a6c35e87150075 0x34b405c803d0012 0x3ec2d980170002 0x2600881210a7e) (w 0xa628880291349 0x21616a80c71349 0x1aac1598695004d 0x26404287150e22)) (q (w 0x273401487150076 0x4ac48b859b0e32 0x34b401e80370012 0x57c2d980170002) (w 0x14fc09080fb0172 0x5ca000c0110c66 0x14fc0a98d2d0e2a 0x4407d80170242))))) (q (q (q (q (w 0x55c38a81308053 0x48407d80290012 0x26f442089168013 0x171401bc1330053) (w 0x26f2042c0fb0b36 0x25447940018002 0x172c0af8719139a 0x5c24386db1bfe)) (q (w 0x26f4512891701f6 0x166c04280370002 0x632000c8cd01f6 0x34b409381730376) (w 0x79c090853f02a6 0xa201bc01101f6 0xa609980fb0b36 0x387c00486db0309))) (q (q (w 0x4466853f0052 0x266ea800e8003 0x6508800100c9 0x29cc5f587930035) (w 0x245c1fd81350bba 0x44de8a03134a 0x3ac0fd40019422 0x1d40fd401b8236)) (q (w 0x59c011402980d6 0x1ac08f408580ea 0x5740428b5703f6 0x4c46680e102d6) (w 0x1c6400080970dbe 0x47a000ca030022 0x2140fd806b02b6 0x1b7c04b816b02ba)))) (q (q (q (w 0x60008a1080d7 0x2fa04ac15f0cb1 0x1a606780cd00d2 0x183421880c902e9) (w 0x2fac53987f10f26 0x2a7c83240b587f6 0x59c02d40bf8c1a 0x46c09281fb00b7)) (q (w 0x5740bc801a818f 0x6e0b280970dbe 0x46c0fd807500b5 0x1d601e822480b7) (w 0x1034641859b01d9 0x28dc50889170bba 0x18651b8a1100c2 0x384030801b1349))) (q (q (w 0x42c4668a031422 0x43a480110002 0x50a030c0bb0003 0x1b8c35d810d01ca) (w 0x4193803300c6 0x32409689988193 0x32600080611362 0x3361ae823f0051)) (q (w 0x169c5cc8fa91101 0x18419388e704aa 0x18600087190192 0x18400080bb13f1) (w 0x2312030c0010e9e 0x53c07080bb9d32 0x440308001000e 0x1c72b80011812))))))) (q (q (q (q (q (q (w 0x600880610002 0x18400f80e11181 0x6008800113f2 0x233200fc0111439) (w 0x11fc0fd406182be 0x140404f8117006a 0x400401ac5831d6a 0x26f42cd894f0a22)) (q (w 0x334c00089170292 0xfec00f89170292 0x3264668001137a 0x26f2067c6ff0ea9) (w 0x32600080c90cbe 0x2dc01380990225 0x123a072c41b02fa 0xb742ff84ff09d6))) (q (q (w 0x2ad415a823d0d26 0xeb405b80bf1c8a 0x229406389f30a36 0x39424980830136) (w 0x156c4de8a2507f6 0x403080c90baa 0x2fe09988cd0022 0x106c0be818f01cd)) (q (w 0x2fc38c80ce818f 0x351c27887cc817f 0x29d430682e115d2 0x2d414c82bd14e6) (w 0x13459183fb0aea 0xc2ea8a2b137a 0x405f813d0682 0x34b40af8210809b)))) (q (q (q (w 0x4ec0c1823905ca 0xa0a05ac0110242 0x4241cf835701ea 0x55405a802701ce) (w 0x4840c1816f017a 0x2694466809702be 0x1a9c13b40b5809a 0x2dc02d8717010e)) (q (w 0x21c389805a817f 0xb9416982770d56 0x28741ab9001017e 0x440b58177020a) (w 0x8fc05b805a810f 0x21a064c16b0472 0x253c66985110b36 0xd5c48b83ef026e))) (q (q (w 0x4064816b137a 0x9c37a80be810f 0x9dc08b8088804f 0x4004013c02705ca) (w 0x254c41d86090b36 0x26f450e85d5010e 0x4064816b02ee 0x36a043c011134a)) (q (w 0x229402c805305f6 0x27cc06b8d6d02c2 0x18342cd8511004e 0x20ec0958cd303d6) (w 0x39442e4835d07de 0x3240438a250dba 0x5dc04b816b028a 0x17542ad8a37134a))))) (q (q (q (q (w 0x405a8169009a 0x9e38c80cf0022 0x9c026c7410265 0x26fc32f8a2680b3) (w 0x402c80878e82 0x34202cc027000e 0x16601380590e82 0x79c6ad8521025d)) (q (w 0x50c05e8d2d05ca 0x44042806301ce 0x169c08c88aa816b 0x14048618dbe817f) (w 0x44090809f01e6 0x33e6eb88aa8193 0x33c08a8d250191 0x22244468a63155e))) (q (q (w 0x42ea855b1bf6 0x2d405f8085000e 0x1b8c35d86ff0d7a 0x34da05fc0110066) (w 0x43435d83ad0232 0x2fc45c81210dc6 0x16401380330002 0xf2c3428d5e817f)) (q (w 0x169c69b839919a6 0x175446f8db914d6 0x4f41a080030dce 0x4437089b51372) (w 0x1aec35e80b48193 0x32405ac0330dc6 0x405f86e1136e 0x16437f8027000e)))) (q (q (q (w 0x128405a8abe817f 0x2bc2ea86e70dfe 0x2fc02c80270002 0xec1408224804f) (w 0x1667cf87150496 0x5c7b8847d0a42 0x1aec35e855301b2 0x19e411240af8022)) (q (w 0x4413f80a9014e 0x150422a8008817f 0x2604f85590d8a 0x148436382eb00b1) (w 0x5c7b8847d1baa 0x5e00880af0012 0xd0450e8651144a 0x19e403a40598022))) (q (q (w 0x171405480a70ab2 0x16468e40758022 0x16600880a1143a 0x62429b812b1b1d) (w 0xf401885590166 0x52c09480bd044a 0x28402c89a5012e 0x9c2ea8133119a)) (q (w 0x2f6a018c0110002 0x16657480811aba 0xb6c1df859f0cc1 0xfd43e040818baa) (w 0x1bbc68c409f87fe 0x2abc5828058814f 0x1fe46ee8a85180a 0x1f0481087f10fea)))))) (q (q (q (q (q (w 0x2042ea8951014e 0x17542d28081013e 0x1d202cca2b13b6 0x28dc02c88f300c6) (w 0x9c01889bd0002 0x2d840dd81508063 0x34dc01e8bd480b3 0x4a405e8555044a)) (q (w 0x5ec4d280970296 0x4400088cd0142 0xf60188027137a 0x1c4358802b0c45) (w 0x13b4101875f0aba 0x1f040fa8b450c1a 0x208c5578adb0076 0xecc380879b1092))) (q (q (w 0x222c446859d075a 0x320c68b888f1112 0x201c2ea8a6b1492 0x12c41d402b8dce) (w 0x17545ae831b0c12 0x276c686802a8077 0x1b844d280971456 0x287473a88f300c6)) (q (w 0x4424b86e70baa 0x12e6838ea88057 0x2874025802b1a39 0x26f400880010baa) (w 0xae0188027007a 0xaa018c0bd0449 0x1c043403d809a 0x401e812d0bee)))) (q (q (q (w 0x434371403d8056 0x364112404d829e 0x40402686bb0552 0x44090814f0dc6) (w 0x4400380bb009b 0x2038c02b004e 0x4b402b405180a2 0x9c0388051000e)) (q (w 0x345a028c03d0056 0x1c63738c830116 0x1e84024803b19b9 0x1c41fa8b8d0f8e) (w 0x201c00784eb007e 0x18c566867f14d6 0x26744d0899f034e 0x1b843738003157e))) (q (q (w 0x4b400885d50096 0x15a01dc001000e 0x194c476403f8dc2 0x1b9c2ea8e7511ca) (w 0x41c59082248097 0x12c03180fd017a 0xfc04b86d3029a 0x1c6402881690076)) (q (w 0x1c01380010ab6 0x354c008803d0056 0x440158007004e 0x2332015c407004f) (w 0xf2c776403b8216 0x320c66e85470726 0x169c1688d9714d6 0x201ec6e70baa))))) (q (q (q (q (w 0xf2c162403f82f6 0x337464181370726 0x23cc2d3803d1a6e 0x28ac50e89a50282) (w 0x1b9c01f803b13b6 0x9c21385d50056 0x9c3a780110002 0xae0748028804f)) (q (w 0xf601384431421 0x2a14522804f0695 0x9c1aa813d14b6 0xfe1fd80010ab6) (w 0xbc13b80990019 0xeb407c806700b6 0x10b40b8817505aa 0x156c1aa813d170a))) (q (q (w 0x9c4d983fb0002 0xfc3c987f10066 0x9c4d980071416 0x2824328803d0dce) (w 0x4401380071416 0x25c06681068003 0x400e899a801b 0x282450880071416)) (q (w 0x2842000c011004e 0x6000874f004e 0x1d34000401d828e 0x178a013c011143a) (w 0x4ca01ec18b179a 0x166c07d401d803a 0x43c47983c3184a 0x74000874d0002)))) (q (q (q (w 0x1c6400989a4803b 0x2332009c01d0222 0x403280130e9a 0x42c3a689bc8027) (w 0x4e00080130322 0x89c5a486c50029 0x5629883870902 0x430187471425)) (q (w 0xfe0878000803b 0x168433582c10189 0x17c6898d170b52 0x3e2c512404b9766) (w 0xa465c90d50b96 0x2a1429f85531b86 0x16a42d0866b0fe2 0x43345d9842d0b36))) (q (q (w 0x276c37384010786 0x4334194804a809f 0x103409a86e70786 0x23cc48b89a50246) (w 0x12e0008a2b13b6 0x19444f980150325 0x13c4de801b0caa 0x23cc00089170096)) (q (w 0x9c00e8013007e 0x418480010e9a 0x561e18e7a8027 0x269400dc17b0025) (w 0x23ca01fc16b004f 0xeb41e1802f00c6 0x269404b802f80ee 0x4c01f801d0036))))))))) (q (q (q (q (q (q (w 0x200dc0010246 0xbc4de401d8e8e 0x9c0a580970216 0x4c466801d0266) (w 0x1d1c00a8a36803b 0x14dc632401591e6 0x405f807b146e 0x3fbc3c9900b002a)) (q (w 0x26f448b81370002 0x440188022802b 0x543a980008047 0x1d34009801d0036) (w 0x318401a40018002 0x4e29881210136 0x1bca00ac03b1379 0x3b2401e84ef00de))) (q (q (w 0x7601980608037 0x272013c15f00f1 0x1fc40d8402f8002 0x175c5888c431f32) (w 0x8406e403187f2 0x310c7cc87930616 0xc609e85d70062 0x2cea01dc1e701d9)) (q (w 0x7ec2a98cf500fa 0xec687803d8052 0x1407b853f1282 0x28e450186d70dfe) (w 0xfc421640058002 0x34c002403f8766 0x4004008802f0c66 0x11fc0774005803e)))) (q (q (q (w 0xd428084af0376 0x26c33f800f0a42 0x18c0af83a1004e 0x174c2388046804f) (w 0x9e01388cc806b 0x23cc2d387a51b9d 0x1401785d7004e 0x2842013c917134a)) (q (w 0x233400e80270026 0x31ea009c01f2002 0x175c11a904d1722 0x14547a840278062) (w 0x135c311402f8ba6 0x1e1c424817f00d2 0x1464422883d21c6 0x1e043da8669194a))) (q (q (w 0x3c3c1008adb0092 0xfdc1e0842906ea 0x1a414e8622808f 0x21243c280250c0a) (w 0x1fcc3fb8b390c6a 0x358416e87fd0fe2 0x2b6c5ed87830cd6 0xfdc30d85a30092)) (q (w 0x9609e802f198a 0x2b6c3358bdf1ac1 0xbc02380250372 0x4f430d8cc507ee) (w 0x28440138916804b 0x4c51c80030e7a 0x160008005134a 0x1fc65d866b173d))))) (q (q (q (q (w 0x416a009c5a70786 0x212c2198623052e 0x133c441887d0ff6 0x4c3348b9f0e1a) (w 0x22841fb85a70786 0xd46dc8329004a 0x1f4a009c13d0c36 0x2a012c1fb01aa)) (q (w 0x1b640b58097083e 0x1b6401480248017 0x5b413780a4804b 0xd741ac80530146) (w 0x2140738025047e 0x2c36c816b012e 0x34c0028a390017 0x4400084270c66))) (q (q (w 0x3dc40f380fe800b 0x150c01682631cb2 0x406383d703fa 0x23c0418090804b) (w 0x7401b4027818e 0x7b2017ca03119a 0x2d1c00d8cdb0cb6 0x2e409081811a5a)) (q (w 0xde439e801d0a7e 0x444668a031472 0x2894213802f0002 0x250401d401b800a) (w 0xfc6b08e90805f 0x1e6c3fc88450fda 0x384c2e885db0f32 0x37201ac1350162)))) (q (q (q (w 0x1cc03681cf01c6 0x1f8c0c382bb0f62 0xf0482d8cbf056e 0x4d4216803f1272) (w 0x269448b803507f2 0x336a01bc0031456 0x79c402848d01be 0x191472c804501ba)) (q (w 0x8ac6618067128a 0xd2c0b881630042 0x1fc43fa8a5b180a 0xd445282fb006e) (w 0xc48b813507f2 0x1cd451b89a51456 0x18c0d386d50d1e 0x1cf4508802f13e6))) (q (q (w 0x145128a391406 0x245a017c0010036 0x269401788f3194e 0x284439a8a370036) (w 0x6e0008a390e7a 0xcb406580c119c1 0x25406a80e52186 0x9404d83d70012)) (q (w 0x48400e8a390daa 0x9a004c001119a 0x244668121003a 0x109c0028a250ab6) (w 0x26008801b0c06 0x175c39a8bad146d 0x2447989170292 0x400d89a51472)))))) (q (q (q (q (q (w 0xc46798c8c8013 0x1a3c48b83f90bae 0x28e40028a250006 0x400d8009134a) (w 0x1e4c67981628013 0x6e2eb80311886 0x400489571421 0x23c13781728013)) (q (w 0x9ba00ec16b02aa 0xb400c81fb00a6 0x2c8400cc16b012e 0x28c0b6801d00d6) (w 0x28941208ec51ca2 0x2404b816b1472 0x160008427000a 0x1400081a50201))) (q (q (w 0x1439c800111a2 0x40c11d80b68013 0x1b8c04486fd04ea 0x76019802d000e) (w 0x1400388471451 0x744fb80110002 0x7600080051476 0x285447b8ca70025)) (q (w 0x28cc001874d016a 0x244d480071452 0x28840d2801d0dfe 0x140198c09140e) (w 0x28a432780110002 0x45108005000e 0x2600287390022 0x21405580190055)))) (q (q (q (w 0x25c01981a5001a 0x400280090da6 0x1c06984270016 0x160088009000a) (w 0x4e2004c0011471 0x2ffc004c009000a 0xa2002c001000a 0x694371815900aa)) (q (w 0x24002873b0066 0x13451c40058002 0x1400088d113ee 0x4cc3a08a1c8013) (w 0x1944002400b8022 0x28940908016801b 0x4cc00688cd0126 0x4ca005c0050016))) (q (q (w 0x2e004800b0e66 0x3392006c00d003d 0x3e7c011824b04ca 0x3754021847d0d8e) (w 0x1a3c697800f18a6 0x289433f83a10daa 0x18c37f800d13e6 0x3646680050022)) (q (w 0x343c07b80d30079 0x280c02e853f0dae 0x4400486ff13e6 0x524450400f919a) (w 0x54479891707f2 0x2c006800f1422 0x2439c89a50012 0x16404681ec8017))))) (q (q (q (q (w 0x5bc01189f30186 0x25c08581210296 0x3646680050016 0x1b64006814d0dc5) (w 0x2439e80090016 0x28e40038f908013 0x4400080051442 0x1400880e08017)) (q (w 0xc00d8916801b 0x24005800d0e72 0x2c39c81388007 0x2c39c89a50006) (w 0x3639c8a108007 0x3452001c00b0006 0x13cc65d400f8e72 0x1ecc41d81d11b42))) (q (q (w 0x37344148a590b46 0x175c09b8db90abe 0x38c008800501c2 0x3dbc01080dd0a76) (w 0x28ac00781f5178e 0x4dc005873913b6 0x44002800901c2 0x2ba427683a88027)) (q (w 0x2a4466f8da10722 0x1e6c52c87f9108a 0x175c00987930f32 0x28ac007800901c2) (w 0x14005873913b6 0x1ce40d389170022 0x175c6cb40138016 0x169c1e18917026e)))) (q (q (q (w 0x38439c801311e6 0x14005800f0012 0x3dc590400f8022 0x2b408e80290046) (w 0x25c39c89bd0072 0x3c0064013800a 0x240b480030026 0x330402040038016)) (q (w 0x4002800313e6 0x1cf400540018022 0x285c00240018002 0x12001c0070022) (w 0x400180111eee 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h16 h28 h44 h52 h58 h59 h60 h64 h79 h106 h108 h120 h122 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4128,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1563,(R Z2434 u79 79)⟩,⟨⟨Z174,Z3878,Z174,Z174⟩,(R u85 Z1060 85),Z1799,Z2804⟩,⟨⟨Z470,(R Z3965 u79 79),Z470,Z470⟩,Z1235,(R u101 Z1988 101),Z3178⟩,⟨⟨Z605,Z4041,Z605,Z605⟩,Z1436,(R u37 Z2291 37),Z3388⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,Z4147,Z929,Z929⟩,(R Z1602 u79 79),Z2541⟩,⟨⟨Z247,Z3910,Z247,Z247⟩,(R u21 Z1085 21),Z1851,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u106 Z501 106),Z3983,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1311 u28 28) u58 58),(R u120 Z2043 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4059,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u85 Z1482 85),Z2339,Z3447⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,Z971,(R u37 (R u1 Z1666 1) 37),Z2639⟩,⟨⟨Z333,Z3930,Z333,Z333⟩,(R u21 Z1142 21),(R u101 Z1894 101),(R u121 Z2940 121)⟩,⟨⟨Z525,Z4001,Z525,Z525⟩,Z1341,(R u121 (R u106 Z2096 106) 121),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z719,Z4078,Z719,Z719⟩,Z1515,(R u106 Z2372 106),Z3521⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1017,(R u106 Z1755 106),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z408 1),Z3947,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1205 u56 56),(R u101 Z1934 101),(R u128 Z3085 128)⟩,⟨⟨(R Z560 u79 79),Z4022,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1393,(R (R Z2194 u44 44) u59 59),Z3323⟩,⟨⟨Z818,Z4100,Z818,Z818⟩,Z1544,Z2395,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,Z4133,Z898,Z898⟩,Z1570,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z178,Z3882,Z178,Z178⟩,(R u85 Z1065 85),Z1809,Z2826⟩,⟨⟨(R Z481 u42 42),(R Z3969 u79 79),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u57 Z1248 57),(R u101 Z1998 101),(R Z3182 u64 64)⟩,⟨⟨(R Z615 u108 108),Z4045,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1440,(R u101 Z2307 101),Z3412⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z4153,Z934,Z934⟩,Z1608,Z2586⟩,⟨⟨Z285,Z3917,Z285,Z285⟩,(R u85 Z1107 85),(R Z1867 u116 116),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z506,Z3987,Z506,Z506⟩,Z1315,(R u120 Z2049 120),(R u128 Z3241 128)⟩,⟨⟨Z677,Z4064,Z677,Z677⟩,(R u85 Z1493 85),Z2349,Z3456⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3776,(R u1 Z92 1),(R u1 Z92 1)⟩,Z982,(R u101 (R u65 Z1692 65) 101),(R Z2644 u116 116)⟩,⟨⟨Z372,Z3934,Z372,Z372⟩,(R u85 Z1156 85),(R u101 Z1901 101),(R u121 Z2944 121)⟩,⟨⟨Z531,Z4008,Z531,Z531⟩,(R (R Z1365 u28 28) u59 59),(R u121 Z2109 121),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z736,Z4084,Z736,Z736⟩,Z1519,Z2379,Z3545⟩⟩,⟨⟨⟨Z146,Z3833,Z146,Z146⟩,Z1027,Z1765,Z2770⟩,⟨⟨(R u65 Z434 65),Z3952,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1217 120),(R u101 Z1941 101),(R u57 Z3111 57)⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,Z1424,Z2214,Z3331⟩,⟨⟨(R Z824 u79 79),Z4105,(R Z824 u79 79),(R Z824 u79 79)⟩,Z1549,Z2402,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,(R Z4138 u60 60),Z906,Z906⟩,Z1574,(R u128 Z2464 128)⟩,⟨⟨Z182,Z3895,Z182,Z182⟩,(R u85 Z1073 85),Z1814,(R u120 Z2838 120)⟩,⟨⟨(R u106 Z489 106),(R Z3974 u79 79),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u121 Z1268 121),Z2011,(R u128 Z3198 128)⟩,⟨⟨Z621,Z4050,Z621,Z621⟩,Z1446,(R u101 Z2316 101),Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z945,Z4159,Z945,Z945⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z290,Z3921,Z290,Z290⟩,(R u85 Z1112 85),(R u37 Z1873 37),(R u57 Z2926 57)⟩,⟨⟨Z516,Z3991,Z516,Z516⟩,Z1325,(R u120 Z2054 120),Z3263⟩,⟨⟨Z690,Z4069,Z690,Z690⟩,Z1503,Z2359,Z3465⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3783,(R u1 Z104 1),(R u1 Z104 1)⟩,Z988,Z1712,(R u52 Z2651 52)⟩,⟨⟨Z393,Z3939,Z393,Z393⟩,(R u85 Z1168 85),(R u37 Z1907 37),(R u121 Z3028 121)⟩,⟨⟨Z541,Z4014,Z541,Z541⟩,Z1372,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u128 Z3309 128)⟩,⟨⟨(R Z746 u16 16),Z4088,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1532,Z2386,Z3563⟩⟩,⟨⟨⟨Z155,Z3861,Z155,Z155⟩,(R Z1037 u116 116),Z1782,(R u120 Z2790 120)⟩,⟨⟨(R u65 Z443 65),Z3956,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,(R u37 Z1961 37),(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4032,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1428,(R Z2219 u108 108),Z3339⟩,⟨⟨Z830,Z4109,Z830,Z830⟩,Z1554,Z2414,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,Z4142,Z923,Z923⟩,Z1584,(R Z2483 u108 108)⟩,⟨⟨Z186,Z3902,Z186,Z186⟩,(R u21 Z1078 21),(R u52 Z1824 52),Z2850⟩,⟨⟨Z497,(R Z3979 u79 79),Z497,Z497⟩,(R u121 Z1280 121),Z2026,Z3211⟩,⟨⟨(R Z644 u5 5),Z4055,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1467 21),Z2325,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,(R Z4166 u60 60),Z967,Z967⟩,Z1646,Z2613⟩,⟨⟨Z309,Z3925,Z309,Z309⟩,(R u21 Z1131 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121)⟩,⟨⟨Z520,Z3997,Z520,Z520⟩,(R Z1337 u122 122),(R u57 Z2076 57),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z707,Z4073,Z707,Z707⟩,Z1511,(R u106 Z2366 106),Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u52 Z996 52),Z1751,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z403,Z3943,Z403,Z403⟩,Z1190,(R u37 Z1913 37),(R u121 Z3038 121)⟩,⟨⟨Z548,Z4018,Z548,Z548⟩,Z1389,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3318⟩,⟨⟨Z814,Z4092,Z814,Z814⟩,Z1538,Z2390,Z3570⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,(R Z1041 u116 116),Z1788,(R u120 Z2794 120)⟩,⟨⟨Z459,(R Z3961 u79 79),Z459,Z459⟩,(R u120 Z1226 120),(R u37 Z1974 37),(R u121 Z3144 121)⟩,⟨⟨Z594,Z4036,Z594,Z594⟩,Z1432,Z2276,Z3375⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4124,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1559,(R Z2430 u79 79),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,(R Z4130 u60 60),Z883,Z883⟩,Z1565,Z2435⟩,⟨⟨Z175,Z3879,Z175,Z175⟩,(R u85 Z1061 85),Z1800,Z2806⟩,⟨⟨Z471,(R Z3966 u79 79),Z471,Z471⟩,(R u57 Z1239 57),(R u101 Z1995 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z612,Z4042,Z612,Z612⟩,Z1437,(R u37 Z2296 37),Z3390⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,Z4149,Z930,Z930⟩,(R Z1603 u79 79),(R Z2566 u58 58)⟩,⟨⟨(R Z270 u5 5),Z3911,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1086 21),Z1857,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u106 Z503 106),Z3984,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2045 120),(R Z3237 u59 59)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4060,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u85 Z1484 85),Z2343,Z3449⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,Z972,(R u37 (R u1 Z1672 1) 37),(R Z2641 u116 116)⟩,⟨⟨Z336,Z3931,Z336,Z336⟩,(R u21 Z1143 21),(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨⟨Z528,Z4002,Z528,Z528⟩,(R Z1362 u28 28),(R u121 (R u106 Z2100 106) 121),(R u128 Z3302 128)⟩,⟨⟨Z720,Z4079,Z720,Z720⟩,Z1516,(R u106 Z2373 106),Z3522⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1018,(R u106 Z1756 106),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z411 1),Z3948,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1213,(R u101 Z1936 101),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z561 u79 79),Z4024,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1421,(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨⟨Z820,Z4101,Z820,Z820⟩,Z1545,Z2398,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,Z4134,Z901,Z901⟩,Z1571,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z179,Z3883,Z179,Z179⟩,(R u85 Z1066 85),Z1810,(R Z2829 u56 56)⟩,⟨⟨(R Z484 u42 42),(R Z3971 u79 79),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u57 Z1251 57),(R u101 Z1999 101),(R Z3183 u58 58)⟩,⟨⟨(R Z616 u108 108),(R Z4047 u60 60),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1441,(R u101 Z2310 101),Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,(R Z4156 u60 60),Z936,Z936⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z287,Z3918,Z287,Z287⟩,(R u85 Z1108 85),(R (R Z1868 u108 108) u116 116),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,Z1316,Z2050,(R u128 Z3242 128)⟩,⟨⟨Z678,Z4065,Z678,Z678⟩,Z1496,(R Z2351 u42 42),Z3458⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3778,(R u1 Z99 1),(R u1 Z99 1)⟩,Z983,(R u101 (R u65 Z1698 65) 101),(R Z2645 u116 116)⟩,⟨⟨(R Z375 u16 16),Z3935,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1157 85),(R u101 (R Z1904 u69 69) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z532,(R Z4011 u60 60),Z532,Z532⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2148 106),(R u128 Z3306 128)⟩,⟨⟨Z741,Z4085,Z741,Z741⟩,Z1520,Z2382,Z3546⟩⟩,⟨⟨⟨Z149,Z3835,Z149,Z149⟩,Z1029,Z1770,Z2771⟩,⟨⟨(R u65 Z437 65),Z3953,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1218 120),Z1958,(R u57 Z3112 57)⟩,⟨⟨Z567,Z4028,Z567,Z567⟩,Z1425,Z2215,Z3333⟩,⟨⟨(R Z826 u79 79),Z4106,(R Z826 u79 79),(R Z826 u79 79)⟩,Z1550,Z2404,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,Z4139,Z920,Z920⟩,Z1577,(R u128 Z2471 128)⟩,⟨⟨Z183,Z3896,Z183,Z183⟩,(R u85 (R Z1075 u69 69) 85),Z1815,(R u120 Z2839 120)⟩,⟨⟨(R u106 Z492 106),(R Z3975 u79 79),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1271 121),Z2016,(R u128 Z3199 128)⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,(R u21 Z1449 21),(R u101 Z2317 101),Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z954,Z4160,Z954,Z954⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2594⟩,⟨⟨(R Z295 u69 69),Z3922,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1128,(R u37 Z1875 37),(R u57 Z2928 57)⟩,⟨⟨Z517,Z3992,Z517,Z517⟩,Z1328,(R u120 Z2056 120),(R u128 Z3291 128)⟩,⟨⟨(R Z694 u16 16),Z4070,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1504,(R u106 Z2361 106),Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3784,(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,(R Z1734 u42 42),(R u52 Z2657 52)⟩,⟨⟨Z396,(R Z3940 u79 79),Z396,Z396⟩,(R u85 Z1170 85),(R u37 Z1908 37),(R u121 Z3029 121)⟩,⟨⟨Z542,Z4015,Z542,Z542⟩,Z1375,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R Z747 u16 16),Z4089,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1533,Z2387,Z3564⟩⟩,⟨⟨⟨Z156,Z3866,Z156,Z156⟩,(R Z1038 u116 116),Z1783,(R u120 Z2791 120)⟩,⟨⟨(R u65 Z446 65),(R Z3958 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1223 120),(R u37 Z1962 37),(R u121 Z3137 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4033,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1429,(R Z2220 u108 108),Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4111 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1556,Z2420,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z4143,Z924,Z924⟩,Z1586,(R u57 Z2490 57)⟩,⟨⟨Z187,Z3903,Z187,Z187⟩,(R u21 Z1080 21),(R u52 Z1837 52),Z2858⟩,⟨⟨(R u106 Z498 106),(R Z3980 u79 79),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1282,Z2029,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z650,Z4056,Z650,Z650⟩,Z1470,Z2329,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z968,Z4167,Z968,Z968⟩,(R u128 Z1647 128),(R Z2620 u59 59)⟩,⟨⟨Z318,Z3926,Z318,Z318⟩,(R u21 Z1132 21),(R u101 Z1889 101),(R u121 Z2937 121)⟩,⟨⟨Z521,Z3998,Z521,Z521⟩,(R Z1338 u122 122),(R u57 Z2080 57),(R u128 Z3297 128)⟩,⟨⟨Z713,Z4074,Z713,Z713⟩,Z1512,(R u106 Z2367 106),Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1001,(R u106 Z1752 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z404,Z3944,Z404,Z404⟩,Z1193,(R u37 Z1915 37),(R u121 Z3039 121)⟩,⟨⟨Z554,Z4019,Z554,Z554⟩,Z1390,Z2170,Z3319⟩,⟨⟨Z815,(R Z4097 u60 60),Z815,Z815⟩,Z1539,Z2391,Z3572⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,(R u21 Z1044 21),Z1796,Z2796⟩,⟨⟨Z460,(R Z3962 u79 79),Z460,Z460⟩,(R u120 Z1227 120),(R u101 Z1985 101),(R u121 Z3150 121)⟩,⟨⟨Z596,Z4037,Z596,Z596⟩,Z1433,(R u37 Z2278 37),Z3378⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4125,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1560,(R Z2431 u79 79),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z4131,Z894,Z894⟩,Z1566,Z2437⟩,⟨⟨Z176,Z3880,Z176,Z176⟩,(R u85 Z1062 85),Z1801,Z2823⟩,⟨⟨Z473,(R Z3967 u79 79),Z473,Z473⟩,(R u57 Z1242 57),(R u101 Z1996 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z613 u108 108),Z4043,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1438,Z2299,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z4151 u60 60),Z932,Z932⟩,(R Z1604 u79 79),Z2573⟩,⟨⟨(R Z272 u5 5),(R Z3915 u60 60),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1103 85),(R (R Z1865 u108 108) u116 116),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u106 Z504 106),Z3985,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1313 u58 58),(R u120 Z2047 120),(R u128 Z3239 128)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4062 u60 60),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u85 Z1488 85),Z2344,Z3452⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,Z979,(R u37 (R u1 Z1677 1) 37),(R Z2642 u116 116)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3932,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1144 21),(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨⟨Z529,Z4003,Z529,Z529⟩,(R (R Z1363 u28 28) u59 59),(R u121 Z2102 121),(R u128 Z3303 128)⟩,⟨⟨Z722,Z4080,Z722,Z722⟩,Z1517,(R u106 Z2374 106),Z3524⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,Z1020,(R u106 Z1758 106),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z415 1),Z3949,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 Z1215 120),(R u101 Z1937 101),Z3105⟩,⟨⟨(R Z563 u79 79),Z4025,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1422,(R Z2196 u59 59),Z3327⟩,⟨⟨Z821,Z4102,Z821,Z821⟩,Z1546,Z2399,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z4135,Z903,Z903⟩,Z1572,(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨Z180,Z3885,Z180,Z180⟩,(R u85 Z1068 85),Z1811,(R Z2830 u56 56)⟩,⟨⟨Z486,(R Z3972 u79 79),Z486,Z486⟩,Z1256,(R u101 Z2000 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z617 u108 108),Z4048,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1442,(R u101 Z2311 101),Z3418⟩⟩,⟨⟨⟨Z61,Z3735,Z61,Z61⟩,⟨Z941,(R Z4157 u60 60),Z941,Z941⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z288,(R Z3919 u79 79),Z288,Z288⟩,(R u85 Z1109 85),(R (R Z1869 u108 108) u116 116),(R u57 Z2924 57)⟩,⟨⟨Z513,Z3989,Z513,Z513⟩,Z1317,(R u120 Z2051 120),(R u128 Z3245 128)⟩,⟨⟨Z681,Z4066,Z681,Z681⟩,Z1500,(R Z2354 u42 42),Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3780,(R u1 Z100 1),(R u1 Z100 1)⟩,Z984,(R u101 (R u65 Z1703 65) 101),Z2646⟩,⟨⟨(R Z377 u16 16),(R Z3937 u60 60),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u85 Z1166 85),Z1905,(R u121 Z3026 121)⟩,⟨⟨Z533,(R Z4012 u60 60),Z533,Z533⟩,(R Z1367 u59 59),(R u106 Z2152 106),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z743,Z4086,Z743,Z743⟩,Z1527,Z2383,Z3551⟩⟩,⟨⟨⟨Z150,Z3841,Z150,Z150⟩,Z1032,Z1773,Z2773⟩,⟨⟨(R u65 Z440 65),Z3954,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1219,(R u37 Z1959 37),(R u57 Z3117 57)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4029,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1426,(R Z2217 u108 108),Z3334⟩,⟨⟨(R Z827 u79 79),Z4107,(R Z827 u79 79),(R Z827 u79 79)⟩,Z1552,Z2409,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z4140,Z921,Z921⟩,Z1579,(R u128 Z2475 128)⟩,⟨⟨Z184,(R Z3897 u79 79),Z184,Z184⟩,Z1076,Z1817,(R u120 Z2842 120)⟩,⟨⟨(R u106 Z495 106),(R Z3976 u79 79),(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1274 121),Z2020,(R u128 Z3200 128)⟩,⟨⟨(R Z639 u5 5),Z4052,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u21 Z1458 21),(R u101 Z2320 101),Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3749,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z956,Z4161,Z956,Z956⟩,(R u128 Z1642 128),(R u52 Z2604 52)⟩,⟨⟨(R Z298 u69 69),Z3923,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u37 Z1878 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z518,Z3993,Z518,Z518⟩,Z1331,(R u120 Z2057 120),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R Z695 u16 16),Z4071,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1507,(R u106 Z2362 106),Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3787,(R u65 Z117 65),(R u65 Z117 65)⟩,Z990,(R u106 Z1749 106),(R u52 Z2663 52)⟩,⟨⟨Z400,Z3941,Z400,Z400⟩,Z1182,(R u37 Z1909 37),(R u121 Z3036 121)⟩,⟨⟨Z546,Z4016,Z546,Z546⟩,Z1384,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u128 Z3313 128)⟩,⟨⟨(R Z748 u16 16),Z4090,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1536,Z2388,Z3566⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,(R Z1039 u116 116),Z1785,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z447 65),Z3959,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1224 120),(R u37 Z1970 37),(R u121 Z3138 121)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4034,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1430,(R Z2221 u108 108),Z3351⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4112,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1557,Z2425,Z3616⟩⟩⟩,⟨⟨⟨⟨Z35,Z3703,Z35,Z35⟩,⟨Z925,(R Z4145 u60 60),Z925,Z925⟩,Z1592,(R u121 Z2516 121)⟩,⟨⟨Z188,Z3908,Z188,Z188⟩,(R u21 Z1082 21),(R Z1840 u44 44),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z499,Z3981,Z499,Z499⟩,Z1288,(R Z2034 u56 56),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z651,Z4057,Z651,Z651⟩,(R u85 Z1475 85),Z2332,Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u128 Z1648 128),Z2632⟩,⟨⟨(R Z323 u5 5),Z3927,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1133 21),(R u101 Z1890 101),(R u121 Z2938 121)⟩,⟨⟨Z522,Z3999,Z522,Z522⟩,(R Z1339 u122 122),(R Z2086 u42 42),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z717,(R Z4076 u60 60),Z717,Z717⟩,Z1513,(R u106 Z2368 106),Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u52 Z1002 52),(R u106 Z1753 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z405,Z3945,Z405,Z405⟩,Z1196,(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨⟨Z558,Z4020,Z558,Z558⟩,Z1391,(R (R Z2191 u44 44) u59 59),Z3321⟩,⟨⟨Z816,(R Z4098 u60 60),Z816,Z816⟩,Z1540,Z2392,Z3574⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,(R u21 Z1052 21),Z1797,Z2797⟩,⟨⟨Z462,(R Z3963 u79 79),Z462,Z462⟩,(R u120 Z1228 120),(R u101 Z1986 101),Z3155⟩,⟨⟨Z597,Z4038,Z597,Z597⟩,Z1434,(R u37 Z2285 37),Z3380⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4126,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1561,(R Z2432 u79 79),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3654,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z4132,Z897,Z897⟩,Z1569,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z177,Z3881,Z177,Z177⟩,(R u85 Z1064 85),Z1808,Z2824⟩,⟨⟨Z476,(R Z3968 u79 79),Z476,Z476⟩,(R u57 Z1245 57),(R u101 Z1997 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z614 u108 108),Z4044,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1439,(R u101 Z2304 101),Z3399⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,Z4152,Z933,Z933⟩,Z1606,Z2577⟩,⟨⟨Z284,Z3916,Z284,Z284⟩,(R u85 Z1104 85),(R Z1866 u108 108),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u106 Z505 106),Z3986,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1314 u28 28) u58 58),Z2048,(R u128 Z3240 128)⟩,⟨⟨Z671,Z4063,Z671,Z671⟩,(R u85 Z1490 85),Z2345,Z3454⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3775,(R u1 Z91 1),(R u1 Z91 1)⟩,Z980,(R u37 (R u1 Z1678 1) 37),(R Z2643 u116 116)⟩,⟨⟨Z353,Z3933,Z353,Z353⟩,(R u21 Z1145 21),(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨⟨Z530,Z4004,Z530,Z530⟩,(R (R Z1364 u28 28) u59 59),(R u121 Z2106 121),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z723,Z4083,Z723,Z723⟩,Z1518,Z2375,Z3525⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,Z1023,Z1761,Z2753⟩,⟨⟨(R u1 Z417 1),Z3951,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1216,(R u101 Z1939 101),(R u57 Z3106 57)⟩,⟨⟨(R Z564 u79 79),Z4026,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1423,Z2213,Z3328⟩,⟨⟨Z822,Z4104,Z822,Z822⟩,Z1548,Z2401,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z904,Z4136,Z904,Z904⟩,Z1573,(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨⟨Z181,Z3886,Z181,Z181⟩,(R u85 Z1069 85),Z1813,(R u120 Z2837 120)⟩,⟨⟨Z488,(R Z3973 u79 79),Z488,Z488⟩,(R u121 Z1265 121),Z2009,(R u128 Z3187 128)⟩,⟨⟨Z618,Z4049,Z618,Z618⟩,Z1445,(R u101 Z2313 101),Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z944,Z4158,Z944,Z944⟩,(R (R Z1630 u16 16) u64 64),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z289,Z3920,Z289,Z289⟩,(R u85 Z1111 85),(R (R Z1870 u108 108) u116 116),(R u57 Z2925 57)⟩,⟨⟨Z515,Z3990,Z515,Z515⟩,Z1319,(R u120 Z2053 120),(R u128 Z3247 128)⟩,⟨⟨Z688,Z4067,Z688,Z688⟩,Z1501,(R u106 Z2356 106),Z3462⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3782,(R u1 Z102 1),(R u1 Z102 1)⟩,Z985,(R u101 (R u65 Z1704 65) 101),(R u52 Z2650 52)⟩,⟨⟨(R Z379 u16 16),Z3938,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1167 85),(R u37 Z1906 37),(R u121 Z3027 121)⟩,⟨⟨Z534,Z4013,Z534,Z534⟩,Z1369,(R u106 Z2161 106),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R Z745 u16 16),Z4087,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1529,Z2385,Z3557⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,Z1036,Z1774,(R Z2776 u56 56)⟩,⟨⟨(R u65 Z441 65),Z3955,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1221 120),(R u37 Z1960 37),(R u57 Z3118 57)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4031 u60 60),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1427,(R Z2218 u108 108),Z3337⟩,⟨⟨(R Z828 u79 79),Z4108,(R Z828 u79 79),(R Z828 u79 79)⟩,Z1553,Z2413,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z4141,Z922,Z922⟩,Z1580,(R u128 Z2477 128)⟩,⟨⟨Z185,Z3901,Z185,Z185⟩,(R u21 Z1077 21),Z1818,Z2849⟩,⟨⟨Z496,(R (R Z3978 u60 60) u79 79),Z496,Z496⟩,(R u121 Z1277 121),Z2022,(R Z3209 u122 122)⟩,⟨⟨(R Z643 u5 5),Z4053,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1461 21),(R u101 Z2322 101),Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z959,(R Z4165 u60 60),Z959,Z959⟩,(R u128 Z1645 128),Z2607⟩,⟨⟨Z308,Z3924,Z308,Z308⟩,(R u21 Z1130 21),(R u37 Z1879 37),(R u121 Z2935 121)⟩,⟨⟨Z519,Z3994,Z519,Z519⟩,(R Z1336 u122 122),Z2064,(R u128 Z3294 128)⟩,⟨⟨(R Z697 u16 16),Z4072,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1510,Z2365,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3789,(R u65 Z118 65),(R u65 Z118 65)⟩,Z995,Z1750,Z2700⟩,⟨⟨Z402,Z3942,Z402,Z402⟩,Z1187,(R u37 Z1912 37),(R u121 Z3037 121)⟩,⟨⟨Z547,Z4017,Z547,Z547⟩,Z1388,(R (R u106 Z2168 106) u122 122),Z3317⟩,⟨⟨(R Z749 u16 16),Z4091,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1537,Z2389,Z3569⟩⟩,⟨⟨⟨Z159,Z3873,Z159,Z159⟩,(R Z1040 u116 116),Z1787,(R u120 Z2793 120)⟩,⟨⟨Z455,Z3960,Z455,Z455⟩,Z1225,(R u37 Z1972 37),(R u121 Z3143 121)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4035,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1431,Z2222,Z3372⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4113,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1558,Z2429,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z4146,Z927,Z927⟩,Z1597,Z2537⟩,⟨⟨Z190,Z3909,Z190,Z190⟩,(R u21 Z1083 21),Z1848,(R u120 Z2888 120)⟩,⟨⟨(R u106 Z500 106),Z3982,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1310 u28 28) u58 58),Z2042,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z654,Z4058,Z654,Z654⟩,(R u85 Z1481 85),Z2333,Z3446⟩⟩,⟨⟨⟨Z87,Z3760,Z87,Z87⟩,Z970,Z1653,Z2636⟩,⟨⟨(R Z326 u5 5),Z3928,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1140 21),(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨⟨Z524,Z4000,Z524,Z524⟩,(R Z1340 u122 122),(R u121 (R u106 Z2093 106) 121),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z718,Z4077,Z718,Z718⟩,Z1514,Z2370,Z3519⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u52 Z1008 52),Z1754,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z406,Z3946,Z406,Z406⟩,Z1199,(R u101 Z1933 101),(R u121 Z3041 121)⟩,⟨⟨(R Z559 u79 79),Z4021,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1392,(R (R Z2193 u44 44) u59 59),Z3322⟩,⟨⟨Z817,Z4099,Z817,Z817⟩,Z1543,Z2394,Z3575⟩⟩,⟨⟨⟨Z172,Z3877,Z172,Z172⟩,(R u21 (R Z1059 u5 5) 21),Z1798,Z2798⟩,⟨⟨Z465,(R Z3964 u79 79),Z465,Z465⟩,Z1229,(R u101 Z1987 101),Z3158⟩,⟨⟨Z599,Z4040,Z599,Z599⟩,Z1435,(R u37 Z2287 37),Z3384⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4127,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1562,(R Z2433 u79 79),Z3635⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
