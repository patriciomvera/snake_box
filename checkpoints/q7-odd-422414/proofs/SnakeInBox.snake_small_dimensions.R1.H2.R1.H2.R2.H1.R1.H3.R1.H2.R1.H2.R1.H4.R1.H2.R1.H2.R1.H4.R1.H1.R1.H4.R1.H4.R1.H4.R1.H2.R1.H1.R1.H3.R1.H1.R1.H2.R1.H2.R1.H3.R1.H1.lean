import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 401449) (lf 48934106488855) (lf 3473729)) (node (lf 116560313417877) (lf 3825655849) (lf 6376087583) (lf 3252619)) (node (lf 8117414157133615890572) (lf 4228341791) (lf 138554371817644) (lf 1425454)) (node (lf 11879653513) (lf 630859) (lf 25636356158) (lf 11879653513))) (node (node (lf 1400975) (lf 11289668611578937106450) (lf 66526426882121) (lf 3457359)) (node (lf 118209782210711) (lf 136901614182553) (lf 1612345848116297766) (lf 3506559)) (node (lf 87421510402190) (lf 14228750536) (lf 134156727894194) (lf 1523770)) (node (lf 12550774955) (lf 43435743043599) (lf 3383707) (lf 12550774955))) (node (node (lf 25840603750407) (lf 7852236853) (lf 50033349713947) (lf 3342685)) (node (lf 7969822190145161560200) (lf 103366643826858) (lf 66527500755017) (lf 95667712540696)) (node (lf 434217) (lf 126457663258823) (lf 139104664576213) (lf 136354072559706)) (node (lf 15906218155) (lf 63228026200147) (lf 3227941) (lf 15906218155))) (node (node (lf 1187857) (lf 30239992635415) (lf 12839352759550854397980) (lf 3539307)) (node (lf 12550660251) (lf 8389107741) (lf 129207851638955) (lf 95668115193886)) (node (lf 100617059377319) (lf 58829979623499) (lf 16712016057) (lf 100617059377319)) (node (lf 96768768688294) (lf 6241853525) (lf 3277107) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 97318457409704) (lf 12617996333166656798742) (lf 3178821)) (node (lf 47832447000599) (lf 66524279136281) (lf 1859683) (lf 3449251)) (node (lf 18144022421519) (lf 4094107697) (lf 202317388120112) (lf 136351119769646)) (node (lf 8560118009301034123400) (lf 893005) (lf 3187075) (lf 8560118009301034123400))) (node (node (lf 1663147) (lf 133602945179827) (lf 136903762043093) (lf 3424599)) (node (lf 117659959279767) (lf 33539064487979) (lf 128108608643239) (lf 86871082516496)) (node (lf 2214846489) (lf 56630687899719) (lf 68727597867123) (lf 138550948364346)) (node (lf 129205167055019) (lf 113813011087502) (lf 3277083) (lf 129205167055019))) (node (node (lf 9961593105863934074886) (lf 16443154611) (lf 12765570287405265141786) (lf 3260771)) (node (lf 50031738724379) (lf 102816283967642) (lf 13282196222757367775272) (lf 126454038577176)) (node (lf 1482925) (lf 7047028807) (lf 2039929) (lf 1982578)) (node (lf 15906218125) (lf 12470512451469814947858) (lf 3162407) (lf 15906218125))) (node (node (lf 792721505079378060) (lf 11437260579116744491030) (lf 139103053766861) (lf 3375473)) (node (lf 981886983952629915) (lf 103916399599773) (lf 129207784521898) (lf 117658348077086)) (node (lf 100067236446375) (lf 1486246157188956235) (lf 68727329366077) (lf 100067236446375)) (node (lf 96218677297294) (lf 14832804051) (lf 3424567) (lf 96218677297294)))) (node (node (node (lf 110511187435657) (lf 1466419) (lf 119311441649815) (lf 3342661)) (node (lf 30238650327047) (lf 8120639529) (lf 194621209395299) (lf 3391869)) (node (lf 86441664369572614550765582) (lf 1441185969646010416) (lf 63228563054643) (lf 119858981978166)) (node (lf 58827831877675) (lf 15906611405) (lf 3285391) (lf 58827831877675))) (node (node (lf 13758505101) (lf 133053122248883) (lf 136903762043033) (lf 3359067)) (node (lf 101715631349911) (lf 94902964506261946789871642) (lf 127558852821158) (lf 113259361976336)) (node (lf 2214797329) (lf 56630687883271) (lf 68727597867093) (lf 128656685744206)) (node (lf 1417261) (lf 113813011087502) (lf 3440927) (lf 1417261))) (node (node (lf 96217938927759) (lf 12685058197) (lf 120960977617050) (lf 3457383)) (node (lf 10404368998033204142098) (lf 4094124061) (lf 136904835670185) (lf 86871887822876)) (node (lf 56628003282983) (lf 15638012103) (lf 1693419988130267224) (lf 133056342933606)) (node (lf 26941189316623) (lf 133605361361107) (lf 3244331) (lf 26941189316623))) (node (node (lf 1812127763) (lf 101167352135846) (lf 139103053652125) (lf 3391859)) (node (lf 121508719763613) (lf 139100905906333) (lf 7315742765) (lf 128653464518686)) (node (lf 3825541159) (lf 129207314784459) (lf 1711436585662906428) (lf 3825541159)) (node (lf 3288719401) (lf 16443449557) (lf 3359035) (lf 3288719401)))) (node (node (node (lf 1269901) (lf 32439284424723) (lf 118761685827734) (lf 3342663)) (node (lf 84023517546404981246148614) (lf 101717107875993) (lf 16242262243) (lf 3383707)) (node (lf 720663361889681550) (lf 178126521466952) (lf 1666395090623021106) (lf 136351656640566)) (node (lf 1342130966965354539) (lf 1695823) (lf 3449251) (lf 1342130966965354539))) (node (node (lf 112710479126669) (lf 7852171315) (lf 1117012018828214424) (lf 3490139)) (node (lf 6789122479188201341064) (lf 11584834533905444192282) (lf 1908841) (lf 128652524994576)) (node (lf 88521357598865) (lf 127007486189767) (lf 13724936103172250435636) (lf 1753174)) (node (lf 4094042157) (lf 1513252360850833424) (lf 3178785) (lf 4094042157))) (node (node (lf 13892837519) (lf 1499191) (lf 1810525) (lf 3359083)) (node (lf 120407194837147) (lf 68723570860061) (lf 1630362445917470794) (lf 119857237147676)) (node (lf 56628003266567) (lf 1044953874296258696) (lf 16712114409) (lf 138554169589866)) (node (lf 11142112670088899641358) (lf 133055538430163) (lf 3440943) (lf 11142112670088899641358))) (node (node (lf 5570256915) (lf 100617260679318) (lf 1135028616763637916) (lf 3228021)) (node (lf 8117288054694580748428) (lf 516151) (lf 8389500973) (lf 102266258800686)) (node (lf 12416524455) (lf 14698537163) (lf 16980484285) (lf 12416524455)) (node (lf 3288719377) (lf 9003002018649834406036) (lf 3350935) (lf 3288719377))))) (node (node (node (node (lf 17314234374) (lf 401425) (lf 47834326425623) (lf 3506497)) (node (lf 1237015) (lf 3825655833) (lf 6376054863) (lf 3375481)) (node (lf 1302559) (lf 4228309039) (lf 138554371571884) (lf 126455514972206)) (node (lf 15637815465) (lf 6241755211) (lf 2072825) (lf 15637815465))) (node (node (lf 1663119) (lf 11289920813158069854226) (lf 66526426882073) (lf 3490127)) (node (lf 100066162573463) (lf 833265998702641304) (lf 1612345848116068390) (lf 3539327)) (node (lf 1318945) (lf 1630279) (lf 134156727763122) (lf 126456320278586)) (node (lf 129205167038635) (lf 12322848423038629232654) (lf 3244303) (lf 129205167038635))) (node (node (lf 43432789794823) (lf 12416622771) (lf 12765570287955625001034) (lf 3318163)) (node (lf 1269787) (lf 103366643826842) (lf 66527500754985) (lf 100065759117336)) (node (lf 160532187676712) (lf 126458200129735) (lf 139104664576181) (lf 138553095848026)) (node (lf 12685025453) (lf 63228026216531) (lf 3260709) (lf 12685025453))) (node (node (lf 6493974569610265067656) (lf 11437260579666835947558) (lf 12839492372788570325020) (lf 3244397)) (node (lf 14698143899) (lf 95509714816837451367415836) (lf 129758144512202) (lf 100066161770526)) (node (lf 127005338443943) (lf 58829979639883) (lf 1121530463204868280) (lf 127005338443943)) (node (lf 792729753094504590) (lf 7852466261) (lf 3309875) (lf 792729753094504590)))) (node (node (node (lf 2617434119) (lf 97318457409680) (lf 12617996332616565440534) (lf 3195205)) (node (lf 30238650327059) (lf 3825639449) (lf 63229100089443) (lf 3187075)) (node (lf 17044242358287) (lf 4094107681) (lf 1990771) (lf 138550143057966)) (node (lf 1400875) (lf 7315628109) (lf 3195139) (lf 1400875))) (node (node (lf 909820593553129612) (lf 133603213615283) (lf 119311441764505) (lf 3490135)) (node (lf 1253401) (lf 33539064487963) (lf 128108608413863) (lf 95667175669776)) (node (lf 2214846481) (lf 56630687948871) (lf 66528306159701) (lf 119860592590926)) (node (lf 15772016811) (lf 113813011087502) (lf 3391773) (lf 15772016811))) (node (node (lf 10671497359) (lf 12685090997) (lf 121510733439179) (lf 3309923)) (node (lf 32437673615379) (lf 1548349) (lf 136904835915977) (lf 128653061865496)) (node (lf 12081004712) (lf 729161) (lf 66528306077753) (lf 2031736)) (node (lf 1433647) (lf 12470512453668838203410) (lf 3211559) (lf 1433647))) (node (node (lf 792721505079378056) (lf 101717107957927) (lf 121510733389981) (lf 3457393)) (node (lf 1286173) (lf 139100906021037) (lf 1941613) (lf 119857371365406)) (node (lf 126455515512999) (lf 120410416455883) (lf 68727329235005) (lf 126455515512999)) (node (lf 1450033) (lf 16443416787) (lf 3473719) (lf 1450033)))) (node (node (node (lf 109961364504713) (lf 32439284441139) (lf 118211661586583) (lf 3162439)) (node (lf 47830836371463) (lf 8120639513) (lf 133606435250403) (lf 3416479)) (node (lf 86441664369572064459407374) (lf 1441185969646010400) (lf 1666395641519816786) (lf 1490998)) (node (lf 58827831894059) (lf 14832738445) (lf 3293443) (lf 58827831894059))) (node (node (lf 11611119757) (lf 133053390684339) (lf 136903762026649) (lf 3391835)) (node (lf 101715094462601) (lf 11584834534455804051498) (lf 1044962122311188646) (lf 119856431841296)) (node (lf 10625473221738958618640) (lf 12027664488512367419398) (lf 68727597867061) (lf 136353267253326)) (node (lf 3288703019) (lf 647245) (lf 3473695) (lf 3288703019))) (node (node (lf 113810124972175) (lf 16443220149) (lf 120960977551514) (lf 3539303)) (node (lf 10404369013426366930962) (lf 8389107771) (lf 128108541313192) (lf 95667980976156)) (node (lf 56628540153895) (lf 13490512009) (lf 1693419988130267192) (lf 136354877866086)) (node (lf 25841409253391) (lf 133605361377491) (lf 3309867) (lf 25841409253391))) (node (node (lf 3422740499) (lf 101167352135830) (lf 1135028616763703500) (lf 3424627)) (node (lf 121508719730837) (lf 1135011022429913260) (lf 68726792478797) (lf 136350046027806)) (node (lf 3825606697) (lf 14698520779) (lf 1711436585126035516) (lf 3825606697)) (node (lf 3288719401) (lf 16443482325) (lf 3391803) (lf 3288719401)))) (node (node (node (lf 1400973) (lf 63225878470707) (lf 118211594469526) (lf 3244363)) (node (lf 100615985504407) (lf 136901614297257) (lf 1892455) (lf 3408255)) (node (lf 87971601793174) (lf 1679561) (lf 134706483716275) (lf 138550679928886)) (node (lf 102816082665643) (lf 5302214727) (lf 3482023) (lf 102816082665643))) (node (node (lf 1171471) (lf 4094107701) (lf 1794139) (lf 3539291)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 8121032807) (lf 136349106503696)) (node (lf 88521223381137) (lf 127008023060679) (lf 139104933028083) (lf 1785946)) (node (lf 7315365933) (lf 1728595) (lf 3244321) (lf 7315365933))) (node (node (lf 13892968591) (lf 31339772796967) (lf 68725718605909) (lf 3391851)) (node (lf 12550643867) (lf 4094074909) (lf 1630362445917470762) (lf 1277980)) (node (lf 56628540137479) (lf 1663051) (lf 16712114361) (lf 138555109113976)) (node (lf 11142112669538808283150) (lf 5973385299) (lf 3457327) (lf 11142112669538808283150))) (node (node (lf 99516339658901) (lf 1515577) (lf 1135028616360984732) (lf 3277173)) (node (lf 8117414157133615939732) (lf 516143) (lf 13429788191944845393964) (lf 113261375242286)) (node (lf 11342766217) (lf 15772278987) (lf 16980353213) (lf 11342766217)) (node (lf 3288702993) (lf 1761367) (lf 3375425) (lf 3288702993))))) (node (node (node (node (lf 1543626759) (lf 97318524526737) (lf 12617996333166656897094) (lf 3522881)) (node (lf 30238650343447) (lf 8120639543) (lf 6376054815) (lf 3408249)) (node (lf 18144022454295) (lf 4228309023) (lf 7315726385) (lf 128654538260526)) (node (lf 15637881001) (lf 7315497035) (lf 2064632) (lf 15637881001))) (node (node (lf 1400987) (lf 11289920815357093109778) (lf 12691760790363645214744) (lf 3244369)) (node (lf 117658348617879) (lf 1116994424628740264) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 18144022470673) (lf 47834058006599) (lf 133605831098546) (lf 128655343566906)) (node (lf 15772000427) (lf 113813078204559) (lf 3211543) (lf 15772000427))) (node (node (lf 43433863536647) (lf 12685058227) (lf 12765570287955625000986) (lf 3514795)) (node (lf 32437673631771) (lf 103366643761306) (lf 8121032777) (lf 102264782405656)) (node (lf 1417385) (lf 1646665) (lf 1135041812513849524) (lf 1884262)) (node (lf 15906250925) (lf 50033618214931) (lf 3309861) (lf 15906250925))) (node (node (lf 720655664502898824) (lf 11437260579666835947542) (lf 139103053766869) (lf 3342701)) (node (lf 120409073901723) (lf 103916399665309) (lf 129758144512170) (lf 102265185058846)) (node (lf 127005875314855) (lf 1486237360290627659) (lf 2072701) (lf 127005875314855)) (node (lf 96768768688270) (lf 7852499029) (lf 3359031) (lf 96768768688270)))) (node (node (node (lf 4765048839) (lf 97318457376912) (lf 119311441748167) (lf 3227973)) (node (lf 47830836371475) (lf 8120639541) (lf 194620672491619) (lf 3219847)) (node (lf 86441664369572614550798358) (lf 4094042145) (lf 64329148555315) (lf 102266795671606)) (node (lf 32438747504683) (lf 14832738507) (lf 3227907) (lf 32438747504683))) (node (node (lf 10537279629) (lf 133603213631667) (lf 136903762043081) (lf 3211609)) (node (lf 84122774184073) (lf 33539064422427) (lf 127008828350631) (lf 100065222246416)) (node (lf 2214830105) (lf 47834057990151) (lf 66528306159669) (lf 1687630)) (node (lf 15772115115) (lf 13893189774) (lf 3359007) (lf 15772115115))) (node (node (lf 11745239183) (lf 12416622741) (lf 120960977617098) (lf 3342691)) (node (lf 50029859659795) (lf 4094124085) (lf 136904835915945) (lf 136349643374616)) (node (lf 1368103) (lf 860233) (lf 66528305946681) (lf 2064508)) (node (lf 26941189349415) (lf 120410953392339) (lf 3309863) (lf 26941189349415))) (node (node (lf 792721505079361672) (lf 101717107957911) (lf 139103053766813) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 139100906021021) (lf 8389501035) (lf 1294366)) (node (lf 126456052383911) (lf 129206509478091) (lf 1711436585663037532) (lf 126456052383911)) (node (lf 3288719405) (lf 14295916693) (lf 3506487) (lf 3288719405)))) (node (node (node (lf 109962438312073) (lf 63225610018867) (lf 118761685926086) (lf 3211591)) (node (lf 47832447049751) (lf 101717107974297) (lf 15705358563) (lf 3539325)) (node (lf 88521357615255) (lf 1441185969645944864) (lf 1666395641519816754) (lf 126456051843126)) (node (lf 1342104577880981547) (lf 15906480269) (lf 3326211) (lf 1342104577880981547))) (node (node (lf 13758603405) (lf 3825639475) (lf 136903761928345) (lf 3440987)) (node (lf 119307280507017) (lf 11584834534455804051482) (lf 127558852591782) (lf 1179664)) (node (lf 88521357631641) (lf 12027736546106405347334) (lf 13724918087124272185396) (lf 138552290541646)) (node (lf 4094009387) (lf 647241) (lf 3490079) (lf 4094009387))) (node (node (lf 113811198713999) (lf 16443154581) (lf 990912328639266970) (lf 3309929)) (node (lf 10671595675) (lf 68723570860085) (lf 136355079848104) (lf 100066027552796)) (node (lf 30239724199943) (lf 15638143177) (lf 1693419988130136120) (lf 138553901154406)) (node (lf 11142112670088899674150) (lf 119861130461395) (lf 3359023) (lf 11142112670088899674150))) (node (node (lf 5570224147) (lf 828762948696850582) (lf 995415378645057692) (lf 3506547)) (node (lf 121508719730829) (lf 1135011022027194524) (lf 68726792478765) (lf 138549069316126)) (node (lf 7046897705) (lf 15772262603) (lf 16980549853) (lf 7046897705)) (node (lf 3288719377) (lf 14832803989) (lf 3522875) (lf 3288719377)))) (node (node (node (lf 1663117) (lf 63225610002451) (lf 1777753) (lf 3342667)) (node (lf 118208171548823) (lf 136901614297241) (lf 57731273252903) (lf 3441023)) (node (lf 87971601793166) (lf 1745097) (lf 133605898215603) (lf 113262180548666)) (node (lf 11745468587) (lf 5302214671) (lf 3514795) (lf 11745468587))) (node (node (lf 25840603766799) (lf 3825639445) (lf 51133398278219) (lf 3178845)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 7047274569) (lf 85772107743256)) (node (lf 88521156264080) (lf 127008023109831) (lf 136905641320661) (lf 126458467762266)) (node (lf 11879686315) (lf 50033618231379) (lf 3178789) (lf 11879686315))) (node (node (lf 113811198828687) (lf 31339772796951) (lf 68725718605901) (lf 3441003)) (node (lf 14698127515) (lf 8389107765) (lf 1630362445917274154) (lf 136349911810076)) (node (lf 10847144907794660253702) (lf 50033081294923) (lf 136905641107641) (lf 10847144907794660253702)) (node (lf 96218744414351) (lf 6241820755) (lf 3522863) (lf 96218744414351))) (node (node (lf 117108525703317) (lf 3825655861) (lf 6376087639) (lf 3309941)) (node (lf 8117414157133615939724) (lf 516127) (lf 139104127639757) (lf 117659421818926)) (node (lf 15637749927) (lf 15772377291) (lf 139104664395965) (lf 15637749927)) (node (lf 401453) (lf 48934106587207) (lf 3408193) (lf 401453))))) (node (node (node (node (lf 2617368583) (lf 97318524493969) (lf 12617996333166656897046) (lf 3547567)) (node (lf 47830836387863) (lf 66524279136297) (lf 6375989279) (lf 3424633)) (node (lf 18144022454287) (lf 4228243487) (lf 860209) (lf 133052584837166)) (node (lf 15637749897) (lf 761933) (lf 3162371) (lf 15637749897))) (node (node (lf 1663131) (lf 102816619602099) (lf 12691900403601361141784) (lf 3342675)) (node (lf 117659959230615) (lf 1531963) (lf 128108608643271) (lf 85771570872336)) (node (lf 2214846493) (lf 56630151028807) (lf 2007157) (lf 136351925076026)) (node (lf 12550791339) (lf 13893189830) (lf 3244315) (lf 12550791339))) (node (node (lf 43433863667727) (lf 12148170901) (lf 12765570287955624935450) (lf 3162467)) (node (lf 50029859676187) (lf 846779546229620890) (lf 8121032745) (lf 1245208)) (node (lf 1482921) (lf 5973286983) (lf 1135043461982617780) (lf 1917034)) (node (lf 15906349229) (lf 63227757748243) (lf 3326245) (lf 15906349229))) (node (node (lf 792713258540826760) (lf 11437260579666835849238) (lf 121510733455517) (lf 3285391)) (node (lf 14698373275) (lf 139100906021045) (lf 129758144315562) (lf 113260301500446)) (node (lf 127005875364007) (lf 1486246156383649867) (lf 68727329366109) (lf 127005875364007)) (node (lf 96768768655502) (lf 14564368595) (lf 3408183) (lf 96768768655502)))) (node (node (node (lf 92919001391241) (lf 97318323159184) (lf 119311441748119) (lf 3293509)) (node (lf 47832446984211) (lf 3825541145) (lf 194621209362531) (lf 3375485)) (node (lf 86441664369572614550798350) (lf 3825606689) (lf 64329148424243) (lf 113261912113206)) (node (lf 58827026571307) (lf 15906480331) (lf 3260675) (lf 58827026571307))) (node (node (lf 11611021453) (lf 102266796671155) (lf 119311441666201) (lf 3342681)) (node (lf 119307280507029) (lf 32439015923739) (lf 127558852821190) (lf 102264245534736)) (node (lf 2214830097) (lf 56630151012359) (lf 68727329415221) (lf 126457662455886)) (node (lf 1053944579064430763) (lf 13893157006) (lf 3408159) (lf 1053944579064430763))) (node (node (lf 13892722831) (lf 16443187381) (lf 990912328639266970) (lf 3424615)) (node (lf 50031738740763) (lf 4094124077) (lf 128108608430249) (lf 138548666662936)) (node (lf 30239724216359) (lf 14564270279) (lf 66527500640313) (lf 128658296356966)) (node (lf 26941189349391) (lf 133605092925651) (lf 3162411) (lf 26941189349391))) (node (node (lf 5570207763) (lf 100617327796375) (lf 139103053717661) (lf 3359091)) (node (lf 121508719730843) (lf 139100905971869) (lf 7315742797) (lf 126454441230366)) (node (lf 3288670247) (lf 13893214411) (lf 1711436585663037500) (lf 3288670247)) (node (lf 3288719405) (lf 14832836821) (lf 3522871) (lf 3288719405)))) (node (node (node (lf 1171597) (lf 63225878454323) (lf 118761685926038) (lf 3293511)) (node (lf 47832446984199) (lf 136901614297269) (lf 16242229475) (lf 3359103)) (node (lf 720663361889681550) (lf 1441185969377509408) (lf 1666395641519685682) (lf 128655075131446)) (node (lf 1342130966160048171) (lf 1062970472097464460) (lf 3350935) (lf 1342130966160048171))) (node (node (lf 95118293082253) (lf 4094074931) (lf 1117012018962530504) (lf 3473755)) (node (lf 119307280490633) (lf 11584834534455803985946) (lf 127008761233574) (lf 126453501706256)) (node (lf 88521357631633) (lf 118211393167559) (lf 13724936101522781667380) (lf 119861129461846)) (node (lf 7315234859) (lf 647185) (lf 3522847) (lf 7315234859))) (node (node (lf 11745353871) (lf 9002857885867424759956) (lf 120410617757850) (lf 3342697)) (node (lf 102815008792731) (lf 68723570860077) (lf 1925227) (lf 102265050841116)) (node (lf 56628540203047) (lf 15638012041) (lf 1693419987324829752) (lf 136355146301546)) (node (lf 11142112670088899674126) (lf 133055269994707) (lf 3408175) (lf 11142112670088899674126))) (node (node (lf 3422773267) (lf 101167352037526) (lf 1135028616763703452) (lf 3539315)) (node (lf 6936696433977169445004) (lf 516155) (lf 8389501005) (lf 100067235512366)) (node (lf 11879653543) (lf 129207314800843) (lf 16980484317) (lf 11879653543)) (node (lf 401455) (lf 16443416725) (lf 3277117) (lf 401455)))) (node (node (node (lf 1269903) (lf 63225878437907) (lf 66526426882133) (lf 3440975)) (node (lf 118209782161559) (lf 136901614280857) (lf 1612345848116297798) (lf 3473791)) (node (lf 87971601760398) (lf 1745101) (lf 134156727894226) (lf 119859250413626)) (node (lf 129204361732267) (lf 5302181903) (lf 3547567) (lf 129204361732267))) (node (node (lf 43433863553039) (lf 7852204085) (lf 51133398212635) (lf 3244381)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 7047274537) (lf 86871619387416)) (node (lf 368681) (lf 117661570236615) (lf 136905641320629) (lf 128657491050586)) (node (lf 12684992683) (lf 63227757764691) (lf 3195173) (lf 12684992683))) (node (node (lf 927837191354318991) (lf 31339772698647) (lf 68725718605853) (lf 3457387)) (node (lf 120409073885339) (lf 8389107757) (lf 1630361895557480490) (lf 138548935098396)) (node (lf 10847144912192706764806) (lf 58829174317131) (lf 16712016089) (lf 10847144912192706764806)) (node (lf 792729753094504590) (lf 7852433491) (lf 3162419) (lf 792729753094504590))) (node (node (lf 116560313385109) (lf 66524279136309) (lf 6376087631) (lf 3342709)) (node (lf 8117414155484147122316) (lf 4228341815) (lf 139104127639725) (lf 119858445107246)) (node (lf 12416589993) (lf 1053962173398221003) (lf 778303) (lf 12416589993)) (node (lf 3288670225) (lf 48934106587159) (lf 3440961) (lf 3288670225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c023aec3d30829 0x16b23afc6b503f2 0x841d645ad8d32 0x1d2a3b1c4e70ec3) (w 0x17ea3b2c7450976 0x33c08647678d32 0x1541d6476985fa 0x18162cf86048ed7)) (q (w 0x16d418b859d0c05 0x1a1e34486868c07 0x80c18b476d8bfe 0x1dc606787208edf) (w 0xc823b9c493095d 0x1a642ea4775885e 0xbec17c86f68eef 0x1dee25d85508ef3))) (q (q (w 0x16743bec6a10b01 0x4443c0c5b50eff 0x1e1634b85808f07 0x1e2634187878b42) (w 0xeb23c5c6990d05 0x1a642f8478d8076 0x183c32185c48be3 0x15523c7c3190286)) (q (w 0x166c32847918f12 0x1dea3cac4a50f27 0x1d9c2ea47898f12 0x1e2e3c585e48bab) (w 0x11323cbc33d074d 0x8c1d7479987a6 0x1e7619e879b874e 0x4723cfc3970641)))) (q (q (q (w 0xbdc3c247a1804e 0x7c1d647858b42 0x1d8a3d2c4530f47 0xdb41d6476386f6) (w 0x16de2cf85b686db 0x13ec2e086810cc5 0x1e9e0d481e88cc7 0xb023d4c15703a9)) (q (w 0x7dc18b47ab845a 0x176c33685b28f5b 0x1ec619183b08f5f 0x1c323d9c08304e5) (w 0x1cea3dac2f705f2 0x43a3dbc73908fa 0x120437647b9819e 0x64c0eb47bb8e76))) (q (q (w 0x1efe09586b48f7b 0x1be617d82f70df1 0x88c2de868b0bbd 0x28409045df8286) (w 0x1f0e14282628f83 0x151a3e2c2d30621 0x131c284424f849e 0x8c27341f383e6)) (q (w 0x90c11747c783ca 0x1f2e2f885fa8f93 0x18fc3e6c6810c19 0x1f4623087cf8632) (w 0x47a3e9c1670961 0x17408e47d5813a 0x1bde02b86f68faf 0x18823ecc2f70629))))) (q (q (q (q (w 0x191431146218cda 0x17a62cc85e88c47 0x1f6e34886930bf9 0x17ca3eec6990c61) (w 0x1a742c047df8d26 0x11a41b584528d3b 0x1dd6215877486d7 0x1cb23f0c59b0bb5)) (q (w 0x120c39c47e380b2 0x179634c85e48fcb 0x1fa613387e78bf6 0x16c4314c6890c51) (w 0x16c62f485b08fd7 0x16042ed866d0d3d 0x167c2ee45db83b2 0x1fb60ce81e48bbb))) (q (q (w 0xc823f7c16704f1 0x1a4c348446988d2 0x16762ce85b48fe3 0x1c4c2dac2850e95) (w 0x1fd602c811c8fe7 0x170c11285910bc1 0x1fde30483188b23 0x165e0a185970b8d)) (q (w 0x7a22e3c05b03d1 0xb14160826b003e 0xbe437147f98336 0x1ff602b811c8ff7) (w 0xb023ffc4850dd9 0xb22400c2c3004a 0x69c38048038042 0x16402b86fa900b)))) (q (q (q (w 0x20260d481e0900f 0x384405c0570241 0x203e0d484e6901b 0x50a408c05d0241) (w 0x14ec29046638cc6 0x204e24984e48a77 0xeba40ac6930c65 0x193c2514817867a)) (q (w 0x16ce31085b29033 0x2022ccc5991031 0x20612883f501e6 0xa4128c16703d1) (w 0x16c1d783ad0686 0x1d441e1873c9033 0xb4c16886de8ea3 0xc543b386969037))) (q (q (w 0x207617086978b02 0x1c2a40fc1a703d1 0x1b82385c6d305c2 0x128a370c2fd05f6) (w 0x180c08848218976 0x1ffc39c460385fa 0x208e24586f08fff 0x1d24412c48b0e8d)) (q (w 0x1a8632286a0904f 0x1cea335c59b0cd5 0x20a636d874d08be 0x20ae0df81c709cd) (w 0x115a416c6990cb1 0x1a24339482f8776 0x19be34c866e8ce7 0x1a6604e81350235)))))) (q (q (q (q (q (w 0xa9232cc7670cb1 0x19da152c1450292 0x1f6c18946778b3e 0x55c39e47678ae2) (w 0x20b434748318e22 0x20ce3418556905b 0x20d6121824b0585 0xc4a342c7f10d09)) (q (w 0x11fc39d48378bf6 0x1a2c2c348398e5a 0x50c00185bd1077 0x19c241fc18f107b) (w 0x53425246718d26 0x75c2ea83149083 0x16242c380029087 0x16261bc83ac8b0f))) (q (q (w 0x2116133878b0aad 0x1b32423c6930bad 0xada366c283050a 0x64c38448498f96) (w 0x55c133484b8e4e 0x167e2cf85f4909b 0x1a3a2fac1570949 0x166c2f5484f8be2)) (q (w 0x86c16487208b37 0x9c27448518422 0xddc1d64853804a 0x8401184e890ab) (w 0x2166142831690af 0x216e39684870dd9 0x1134232c46508d1 0x1f963f2872c88d3)))) (q (q (q (w 0x99242ec337074d 0x2186189885f8fce 0x792431c66d0cbd 0x792432c1bf0386) (w 0x166c328486782ee 0x194610d82b48b37 0x196a434c19309b9 0x167c159486b8d26)) (q (w 0x196e423865a90db 0x20e4423c3990fc5 0x21c60ab826290df 0x1dba439c0890d8d) (w 0x13b42b9476f8afe 0x21de1e9845690eb 0x9ca327c6890c9d 0xc82344c16b02f2))) (q (q (w 0x1741d6487987de 0x17bc33b851890f7 0x105a33bc2690916 0x108c2aa487d869e) (w 0x8340a2820a90ff 0x8362f286688417 0x99a440c0270759 0x7a2441c4a30b36)) (q (w 0x218c26e48858356 0x222602e83b0910f 0x15ca344c68904f1 0x18222d0c5a10d1e) (w 0x182618c80031076 0x20ee10982191079 0x472445c2530a8d 0x1224290488d8096))))) (q (q (q (q (w 0x224611682c8911f 0x224e2be825305e9 0x11e244ac34f067d 0x105a23bc477063e) (w 0xfcc28f447987a6 0x22661bb83a6912f 0xc5a43ec87d0835 0x50a3f3c2650fce)) (q (w 0xe3422845918b22 0x8b4292489b88ae 0x227e2568496913b 0x1e42450c6930b5d) (w 0x205434d48a38a52 0x229e2c08443114b 0x1132454c35d0c11 0xb0a455c451004e))) (q (q (w 0xabc28c48ad81ca 0x168431848af89be 0x10441fc45a18886 0x13b426c43f98826) (w 0x18ce45086328c63 0xee418c87cd0c49 0xf141de86088773 0xd8c06384468c4b)) (q (w 0x197c33686368f9b 0x1d2a32fc4df0886 0x22863a6866d8b06 0x7a2458c33d0835) (w 0x9c3d1486790ce 0x16542fc861c8f47 0x155a1b3c00306ce 0x13f4271461d8526)))) (q (q (q (w 0x22d609c811e9167 0x1482440c8810239 0x84429148b7845a 0x12c09c81169173) (w 0x22e629388b8822f 0xaa1d5c03b0755 0x6b444848bb805a 0x22fe0168064917b)) (q (w 0x18aa460c17702d5 0x1024350c5810d42 0x1e063c087689187 0x1a6a462c69b0b01) (w 0x1a462c086910d26 0x184418c469b8ada 0x231e347856e8c23 0x4823bfc77f0c71))) (q (q (w 0x1f6c2b948c980b2 0x1a7e34f85809197 0x18aa466c1230235 0xc14461462b8c8a) (w 0x167c35148c3812a 0x17ba467c5810572 0x99435185ef8c0e 0x22414486078b02)) (q (w 0x234e16c82b491a3 0x105246ac5ef04d1 0x5ac13848d78682 0x236e04a810c91b3) (w 0x1062355c3b70d55 0x237e05088dd8682 0x9da470c4bb093d 0x59425848e382fe))))))) (q (q (q (q (q (q (w 0x1482473c4cd11cb 0xc62474c53f0452 0x1a4c462460d8c1a 0x23ae15b85f38be6) (w 0xdec3b0c76109d1 0x15762ae827291db 0x134a15cc0cf0571 0x8a429148ef82fa)) (q (w 0x122424f48f18a7e 0x23d6067844691e7 0x1132307c60f0631 0x122428f48f786e2) (w 0x1494124854691f3 0x191431c48fb8a3e 0x191607384568c73 0x138a47ec09504c9))) (q (q (w 0x240627288ff8052 0x11122f9c5f30569 0x23fa452c581114a 0x47a47fc8130926) (w 0xa0c18b4903803e 0x21be43787ba920b 0x22123b4c4810ed1 0xbdc3e2488580ae)) (q (w 0x1f0e17c87c28f8b 0xa46dc30511b5 0x165400145938b26 0x162e2c580028b2b) (w 0xa2c6c58d0005 0x16f40a140038b1e 0x16f62df81428b1f 0x50a2dfc5c10285)))) (q (q (q (w 0x17140a145c18b86 0xc6630583188287 0x16aa2c0c6a30b01 0x1a2c32345ab8d26) (w 0x171634586128b87 0x173a2e4c68b0b91 0x1a342c545cf8d16 0x16f634685bc8b17)) (q (w 0x19e218cc68d0631 0x1a042c6460b8d02 0x16fe34085be8b1b 0x1922306c6810c19) (w 0x199c00146138cce 0x170633385c08007 0x164a30bc6430c2d 0x190c30745938c86))) (q (q (w 0x16562fc85948c1f 0x230a2fcc48511b5 0x107c3074643890a 0x42c1d146478842) (w 0x18a431084490816 0x231434e869f102a 0x199e06488d28c93 0xc4a33cc84f0add)) (q (w 0xd2c3c7468185a2 0x1304261878e8d17 0x1a4e3c385fa8d1b 0x114a351c5930bc5) (w 0xfa444b484f86e6 0x14841f58524912f 0x234e16f85969187 0x236e19683250c11))))) (q (q (q (q (w 0x205a47cc3bb11f1 0x1a4c18b490780b2 0xc5c3b685569213 0x242e2ca86268edb) (w 0x177a486c3bb0a45 0x6443c7490f8522 0x223e108888e9223 0x244e3be859d0219)) (q (w 0x168248ac6050625 0xe8a2d0c4ed06c6 0x143c22249178c42 0x140a287c5710cce) (w 0x246627486678382 0x16223d9c2110f65 0x13dc3c7491b80b2 0xeec20b44f989f2))) (q (q (w 0x117c064850e923b 0x229e1b188a68a1f 0x247e23784710641 0x1052490c4ed0ad9) (w 0xa54139492387b2 0x249e24984e2924b 0x24a62ab823f0a6d 0x24ae2a083cf0a3d)) (q (w 0x1062494c9290aa1 0x150c290492d813e 0x3741be84528a87 0x88612e8220925f) (w 0xe2e1c5838309b1 0x105232bc5970cad 0x37443b49318676 0x12dc1a884b09267)))) (q (q (q (w 0x148c2be82c2926b 0x24e606f82c2926f 0x24ee16282450461 0x844132493d8592) (w 0x250606d82c4927f 0xb4c2b74943835a 0x1a4e34987d8928b 0x24c454494785a6)) (q (w 0x252e19584049293 0xc424a6c2cb0ae1 0x14c427c82910402 0x14ce2b985710a66) (w 0x253e18e833b1245 0x114a4a8c22d1001 0x8b4138495386b6 0x11ac233832092ab))) (q (q (w 0x13a41c8866692af 0x17440cb466789c6 0x5a425845d18b7e 0x9dc121823292b3) (w 0x234205495b84f2 0x10a4190495d878e 0x10cc190495f885a 0xb4c1894961886a)) (q (w 0x259616987d892c7 0x572459c3711165 0x8c416049678b96 0x163c2e7819492d3) (w 0x1a74339851292d7 0x25be129854492db 0x13924b8c00f017d 0xf0c4a549738912)))))) (q (q (q (q (q (w 0x157429046a18d42 0xe441c7844c8abb 0x252e11682c2889b 0x25d629f822b0a45) (w 0x143a46cc22d11b1 0x4dc08e450f85b2 0x13c1d8497780a6 0x25ee06a811c92f3)) (q (w 0x15c24bec95708a5 0xc7423a497f8a52 0x7f410085969303 0x130c0a984a09307) (w 0x130e04a811082a7 0xeb24c2c2350bbd 0x19f429a437b86f6 0xec1d7460f8c1e))) (q (q (w 0x26261c68878930f 0x147a4c5c04f06f5 0xc7c21b498d8a7a 0x1e841d844378636) (w 0x263e04a87688f43 0x8ba4b3c16f12cd 0xd6c1d84991848a 0x26561f383d89327)) (q (w 0x101a4cbc62b0ce9 0x1a3c29949998786 0x267621187089337 0x47a4cfc09b023d) (w 0x32422249a180a6 0x26963f985529347 0x269e2c785cf0331 0x25ea4d4c1a70589)))) (q (q (q (w 0xb4434949ab8096 0x1c6614987188d27 0x13a24d6c1a90591 0x232c4b249af8926) (w 0x26c605381209197 0xeb24d9c1ad0591 0xb940a549b580b6 0x16524dcc2e9136f)) (q (w 0xb7418949bb8196 0x7c42c749bd851a 0x3342c941ed83da 0x270612282c8937f) (w 0x37c16249c3858a 0x271e1ad83aa938b 0xfc61f883e70a3d 0xfc24e4c1a90589))) (q (q (w 0xf9c1ea43f18926 0x219c0b681e89397 0x273e285889e939b 0x1db24e8c1630961) (w 0x24623b6c1f70976 0x148248cc9270926 0x18c24e9c22b0a7e 0x58c0f048f991f2)) (q (w 0x31c240810e93ab 0x104c00f845693af 0x216c1d287ff0f76 0x19bc28c874893b3) (w 0xb2c3af83110bf6 0x90c1088233058a 0x209c13b827904f6 0xeec0ab84e90e26))))) (q (q (q (q (w 0x21dc22b8701092e 0x84027801f00b6 0xe940a687bb0afe 0x1ffc42d833d0e8a) (w 0x10c436343a593b2 0x1eea4ecc2830fe6 0x119422849db88ae 0x216c3d189da93bb)) (q (w 0x276e42d87bb06f2 0x216a4efc5270ac5 0x1ffc1e9849711da 0x16fc30d49e18f76) (w 0x166e2cd84a493c7 0x1e963dd87a510b5 0x1e924f2c6310e99 0x1e963dd885b06f2))) (q (q (w 0x7624f3c04f10b5 0x1c0432985dd0ebe 0x279c1d2805b094a 0xe9c1d683230076) (w 0x1e5c3a289e1104e 0x1ffc1e9885b0afe 0x1eec4ed87a50896 0x1f62329c057074b)) (q (w 0xa0c36347a59092 0xe9407188388f77 0x255c232881a8fff 0xa0c43048279072) (w 0x91417a48498afe 0xb44424485b8386 0x47409180830db6 0x27436380a10e26)))) (q (q (q (w 0x1f9432987ff0242 0x17ec3b74861874a 0xa0c132876f8bca 0x15fc43081370d6a) (w 0x1c4c08e81230106 0x48404e86c70142 0xe943f286530ffe 0xa0c169876690c3)) (q (w 0x149c2ba84590e9a 0x1d241e9852308a2 0x15fc43082110436 0x284389811d0246) (w 0x48404e86c71072 0xe943f286530ffe 0x218610888488ecf 0x276e16282c90596))) (q (q (w 0x1b1c3b38721100a 0x28404e81230e26 0x1ffc090811d0106 0x194c1d281cb0fca) (w 0x1d9c1bc887a8ecf 0x9bc16449e1874a 0x1b1c43082c893cf 0x28404e8713100a)) (q (w 0xe940e58083022a 0x38409048618246 0x27843db886113d3 0x21861d287210ca6) (w 0x27a639089e90749 0x27a408a88050589 0xe9439086530396 0x1f9e14187e693d3)))))))) (q (q (q (q (q (q (q (w 0x218643082cb13d1 0x4724f4c7e9062d 0x27ae39083a501c2 0x8ba430c65310c2) (w 0x27b6292851f0492 0x1d9c1d287a30241 0x940f449ef8ca6 0x7a4014887a93e3)) (q (w 0x21ee32983a50ece 0x99a4f9c4f50add 0x48c35a82830ede 0x15fc06a811d12ee) (w 0x1c4c04e86c70106 0x27843db83a50142 0x534329876713de 0x1fa4189476f90f6))) (q (q (w 0x1fa62bf82d10506 0x27436380830246 0xe944f780a10e26 0x1b6c43d814d0f6e) (w 0x1dbe43089e10ede 0x94444833d1399 0x2843b7811d004e 0x1d9c4f087b713de)) (q (w 0x472329c3a50ca6 0x20e41d2876781c6 0x105c1a783408edf 0xedc35a48618836) (w 0x22261e9852490f7 0xf4c28f82490a49 0x27860da883c92ef 0xf4c4bb822f0a49)))) (q (q (q (w 0x27d60d3893c93df 0x9da3f3c57f0fcd 0xa0c4f449f782ce 0x122c2cd826893d3) (w 0xe9402c87a08b37 0x1e863db8839067a 0x12bc25b817d02d1 0x1b6c09687e8895f)) (q (w 0x1b1c38980d502ae 0x27ac041809d0142 0xe94437811f023a 0x1d1432987010f6e) (w 0x276438947a18f42 0x47442383a48fd3 0x38c3d04847874a 0x1f9a423c847074a))) (q (q (w 0x7d4098874910a2 0x8c01086b510ee 0x27438986c70096 0x1ffc08d80830142) (w 0xe9442387e50ede 0x1dbe32987010f42 0x13723d0c3910a05 0xc8c252465b8cb6)) (q (w 0x211e19d83208fcf 0x9ca19ec33d095d 0x5ac0a381790466 0x54441e485192b6) (w 0x86c28b415182b2 0xd6c27584e682b3 0x27662e7858e90df 0x1c4a4f5c1f713d1))))) (q (q (q (q (w 0x27e61d287a30f82 0x7524fdc6710a2d 0x15fc4f549fd8bba 0x55c3b780830246) (w 0x194c363870113f2 0x98a4f5c3a5013a 0x27ac09049f98436 0x276a4f5c7a3074a)) (q (w 0x7dc48249db8246 0x27ac40b8744920b 0x103620683ae93d7 0x7622eac5d503a9) (w 0x1ffc09049ff807e 0x1d723ffc9eb074a 0x1554190841d0676 0x844291852707e6))) (q (q (w 0x15fc3a585b504ca 0x114405087130106 0x4544f588391136 0x15563b783a50ffe) (w 0xfcc29187c90ac5 0x1d74253833b0642 0x17bc343855512be 0x125426f86610cba)) (q (w 0x114405089ef0912 0x64c153835b1136 0xdf43a386530e02 0x1ffc3b7811508ae) (w 0x15564f58839074a 0x17ac43184ed09b9 0x27743a6828304ca 0x20c41c857f0676)))) (q (q (q (w 0x274363876f022a 0x86c32987010326 0x1ffc05087130e92 0x27ac4af8415074a) (w 0x1d140ab859a8cbb 0x257c20a83230cba 0x20c32987010afe 0x28438987490436)) (q (w 0x12ba2cdc3a50ffe 0x122c3a288270676 0x218c3ef84df0566 0x16d413285eb0bce) (w 0x1d2424c821b0b36 0x1c042bf81930aaa 0x28438980830ca6 0x1d1c1ad889b08a2))) (q (q (w 0x1dbc08a845706fa 0x27ac41c83a50ffe 0x15544ed87208aab 0x20c41c84570052) (w 0x284389876f022a 0xe943ff809d0d8e 0x55c33b455593d6 0x12bc3a2459b8afe)) (q (w 0x166e3a384990b36 0x8c412282c5035a 0x20c32987010422 0x284389876f022a) (w 0x1ffc20983bb074a 0x20e42aa83d30e92 0x179441b423193d6 0xb2c3b781230afe)))))) (q (q (q (q (q (w 0xb9c267814a8bcb 0x1a142a944cf88ca 0x133c3a6852912fe 0x99c0a684b30972) (w 0x15fc3a585b50bca 0x133e22c82cb1072 0x1d122bec57d12dd 0x16d426785e5109a)) (q (w 0x133e32987010afe 0x92c269c4d30ac5 0x133c25782f5028e 0x15f42bd847b0636) (w 0x68424c845301e2 0xb2416181ad0052 0x45404186530462 0xe9405087130ede))) (q (q (w 0xf343ff8413081e 0x20e42aa83d30e92 0xdf42cd423193d6 0x20c329870108a6) (w 0x104c1dd876f022a 0x1d2411887210436 0x1c4c41c855507a6 0x27ac1d287ff0142)) (q (w 0x133e4128744822b 0x1d342bb84af09c6 0x145c28c85290912 0x16d413285e70ce2) (w 0x20c329857f0e96 0x1c8410d84130776 0x1c4c1e987490462 0x112c1d287ff0142)))) (q (q (q (w 0x27ac41c8555022a 0x1d341698848822b 0x4543b781230b06 0x1d2411887210436) (w 0x20c41c855507a6 0x27436380a10e26 0x4564f583a50ffe 0x140a118c66708a5)) (q (w 0xcec20c444b838e 0x1ad41db87e28aab 0x45608a83a50096 0x114a2bfc46d08a5) (w 0x166e32283d707d2 0x1d122dac3e907ad 0x246c3db45e582ae 0x45608a83a50fca))) (q (q (w 0xe9619083d113b9 0xbfc10982d50565 0xbfe01d811e85ab 0x13a21a1c3510685) (w 0x1aba2f3c4e5071e 0x1aa2329c71d076e 0x1ac232ec03f008e 0x197632e86e7007a)) (q (w 0x1c4a33bc0470f05 0x25420345e58bca 0x1a1617086da880f 0xe403646b18e9a) (w 0x1ede43887008edf 0xb12301c0850c05 0x112e2f384e50896 0xb4c3e4c86d0b01))))) (q (q (q (q (w 0x1f962c985d28fc7 0x3941644195832a 0x209600f81e48fff 0xb12413c0e10589) (w 0x52c0cd8837904a 0x1fee17e87fa9073 0x78413588250591 0x1b8441c814b037e)) (q (w 0xbdc3728299052a 0xedc37348398ff6 0xbdc3fc86e49093 0x52c0e186e10ff6) (w 0x1fec14c82951072 0x1484461824e8ff3 0x1fe617e87f8849f 0x12c219fc935067d))) (q (q (w 0x92c16048398926 0x5fc0bc81e0909b 0x21c619184b690db 0x67c4b7c4ff09c9) (w 0x66c43282c493b7 0x280640587f893d7 0x1bec08d81390d55 0x280417d87f900b2)) (q (w 0x472355c7f90242 0x1aac04d80b10dee 0x2c617c82fb0ff2 0x1c4a355c2431099) (w 0x5e40ef46f785f2 0x38439046fb82fe 0x2c4500c2f7109b 0x17432940b18ff2)))) (q (q (q (w 0xbdc50087c100a2 0x193424746538df2 0x194e32987b48ff3 0xa8c121824b057d) (w 0x245c31b42a38df6 0x194a15fc4430646 0x1f041514637834e 0x194c31b80e100ae)) (q (w 0xbec38042a38162 0xb12151c2a30c6f 0x84162465381ca 0x1c523dac0e1023a) (w 0x8c43b49178916 0x2436293890c9403 0x1bc243dc87b0e59 0x28c20b4a0389da))) (q (q (w 0x69c02681e4940b 0x8ec1c3868a940f 0x15bc2b681b902e6 0x374229468b8a12) (w 0x282e25d85089413 0xbb44e24a0d83ee 0x8d40398220938b 0x283e1b184468443)) (q (w 0x88a491c3411245 0x17342f1815f0282 0xadc00380770b26 0x17c40ea81d70566) (w 0x64c18885fb0eee 0x28460c984da8283 0xd561aa834f0ee5 0x12c2509c165045d))))))) (q (q (q (q (q (q (w 0x158413b4a15899a 0x28660e584ae942f 0x1e5624587950d3d 0x1d2c50dc4230d8d) (w 0x78250fc739143b 0x8cc1384a218042 0x1f1e0d587c69447 0x1462510ca2103cd)) (q (w 0x265e1e18999132e 0x5f60c1817d03cd 0xeba512c0e10f81 0x1efc37643438686) (w 0x289e023870e8f7f 0x15f2514c40f1395 0x286c39c457d87e6 0x23d624088f49437))) (q (q (w 0x2662203c485080d 0x11fc3e6499988fa 0x120624087b88f9b 0x130a3dcc48512b9) (w 0x11fc3504485890a 0x1a8617c89048987 0x251a421c2fb1085 0xbe44f4490585ee)) (q (w 0x1f8e17b87e2928f 0x19223b6c2fb0ed9 0xc042404649890e 0x120618284848603) (w 0x122242c47f114d 0x1482024c58d0b46 0x12822a3c8c30a8e 0xcac3aa45a38916)))) (q (q (q (w 0xa41d648a78e6a 0x27a6012882492bb 0x28ae258893509a9 0x213a424c8490d51) (w 0x125a1d2c3a508ca 0x26c08d44658a3a 0x195e32b84c8909f 0x140a516c2290931)) (q (w 0x12da517c4e50bce 0xd8c26f433f867e 0x28c61518272896f 0x9ca519c3570029) (w 0x8b41274a35813e 0x151c0b28494849f 0x255251bc22d12aa 0x52a46cc8d902ee))) (q (q (w 0xfac2a24a39844e 0x28ee0da896a87d7 0xb122fbc5c10bed 0xf4c28f4a3d804e) (w 0xb141748a38947f 0xd3c43c4a418592 0x18421a7c4170836 0xbac0a548798766)) (q (w 0x8b411385449487 0x290e1738a428a8b 0x291651781c509c9 0x9c2523c1831455) (w 0x844ae4a4982ce 0x9dc0b28a389497 0x1a444bf4a4d84e6 0x111448685708d23))))) (q (q (q (q (w 0x1e1c31c868f121b 0x2244224a4f8efa 0x27da144c2890846 0x86c13244238142) (w 0x1aac436814a908b 0xa5c14d814a8d57 0x294e17382c294a3 0x29563be86230745)) (q (w 0x295e012802910ed 0x296627682e10ae5 0x296e39781570e1d 0x43c18080c50db1) (w 0x64c32d87bc8db3 0xd8c39d465b85ee 0x55c4414a5d8e5a 0x297e04184169107))) (q (q (w 0x1b224fcc2f713f1 0x1372530c157010a 0x27f42c04a6386b6 0x226c1a7845093fb) (w 0xe1c3044a6587a6 0x29a617b869e94cf 0x29ae19580470745 0x752536c09504cd)) (q (w 0xbdc2f94a6f93c2 0x13a423282c88be7 0x119632280e7035a 0x1f0c2508527111d) (w 0x1a1c2f4864f0aa6 0x223e11585428d0f 0x22da4b7c1a312dd 0xc52127c24f0ab6)))) (q (q (q (w 0x864134455b83ee 0xe561ca850294e3 0x29ce0b8823f0285 0x11ca53ac0470e59) (w 0x29de07d80f70072 0x1bb20acc3c302b1 0x6041044a7985fa 0x242253dc06900ca)) (q (w 0x8b42914909850a 0xa0c42f86a094fb 0x7240e2806890bf 0x2a0608a878694ff) (w 0x234a541c5ef0f85 0x2a042fd48d385ba 0x29140e38836950b 0x2a1e0d484e5145e))) (q (q (w 0x7941d6818b14c5 0x260c33f4a6380aa 0x2a2e11f85351513 0x752546c37d09d1) (w 0x53c3e14a8f8332 0x2a4e0b38a209523 0x223254ac50b1445 0x59c5234a978f46)) (q (w 0x57a523ca930fa6 0x2a660ea81d7000e 0x572542ca85062d 0x5f45154a9b8016) (w 0x9fc2cb417d8962 0x9c225427f850e 0x2a7649a8320850f 0x2a662c785c91531)))))) (q (q (q (q (q (w 0x215c54fc1ab03c9 0xb741698a3a9543 0x1fb602687ec9477 0x1192551c86309b5) (w 0xde44da446586fa 0x2a9e0b38884954b 0x7a2554c1a70591 0x58c50a4aab80ae)) (q (w 0x149446183d4942b 0x1fc440a890c955b 0x2abe0488586921b 0x14e20f1c18b03c5) (w 0x17242c743df87be 0x2ac6326848c8a73 0x1d82328c2f70ca1 0x32c2c3476186ee))) (q (q (w 0x2aba55ac58f1567 0x64c3e44aaf8116 0x17ec18847c985ee 0x14541ef8518956f) (w 0x170c33f848d07bf 0x284255cc58f0b2e 0x1042c94abb89e2 0x2afe0c681d4957b)) (q (w 0x6ec284834d0991 0x150454e41b98372 0x1ebc0eb44c98926 0x2a76249833e8a83) (w 0x2b060de81c509cd 0x2612561c1930565 0xbdc15b82b300ee 0x2b162458518930b)))) (q (q (q (w 0x9d2472c18511c9 0x8a42a14275829a 0x13f426445438926 0x155c1f185368993) (w 0xbfc3de45378aa6 0x9c217fc5dd05ee 0x2412122c2450496 0xd8c4344ac783ee)) (q (w 0x1b5614286d490d3 0x2502112c6a30449 0x6fc17a46a3834e 0x34a564c2c30592) (w 0x19a069c58d0b4e 0x1c022d3c01b0042 0x5340e88acb83ce 0x892566c1eb0076))) (q (q (w 0x7fc18b422580ee 0xb8e2fb82e2959f 0x17d22fbc01b01fd 0x9f42c74ad18656) (w 0x2b5626684b495a7 0x151256bc041137d 0x8140f24ad987e6 0x1b8a56ec19b15b7)) (q (w 0x1c643614a27944e 0x11c08847198d9a 0x81c0b081e695bf 0x2b8e0fb869695c3) (w 0x176a572c38306cd 0xdf427345db82ae 0x2ba610885f295cf 0x9da575c1651445))))) (q (q (q (q (w 0xc5c576c14d04f6 0x2543884aef83b2 0x33430447378e6e 0x2bc60b289548c13) (w 0xcd2579c66b0a11 0xdc07e4af5868e 0xb40278064806f 0x2be6007806495ef)) (q (w 0x294e0a58a3914a5 0x19257dc18300d9 0x33c3864afd8042 0xde178803695ff) (w 0xe5a580c1eb00d9 0x1f407c4b03804e 0x1ec05c4b0588ce 0x212e42587568173))) (q (q (w 0x2624b8c29912e1 0xd3430740998b4a 0x2c1e0fb89088b4b 0x3f2438c48910e1) (w 0x86c2f94b039606 0x84404186069613 0x1cc627687309617 0x1cca36ac6d50db9)) (q (w 0x2f2586c70f050a 0x1462587c43300fa 0x22fa588c21b0786 0x5ec0b54b138022) (w 0x115622c845482d7 0x52a15cc1930571 0x55c2d14b15837a 0x2c660b48a2a962f)))) (q (q (q (w 0x2c6e39483010de9 0x2c7638e80470dc9 0x1cd2092c1250db5 0x91451147318e62) (w 0x3f41fa807e9447 0x147433343f581ee 0xaa333c45308ae 0x2c6c3a14b1f871a)) (q (w 0x1ca406787429637 0x113e06e844e9643 0x2c8e39481930eb1 0x13a2575c14715d5) (w 0x1e1c4194b25835a 0x8ca593c4bb1067 0x104444a42338492 0x1b5c063871e9653))) (q (q (w 0x2cae276869a818f 0x2cb60b281830961 0x46a3fac0d50fe9 0x1641bd4b2f81aa) (w 0x1d9e02587669663 0x47a53fca7f0a01 0x2992599c04b0142 0x240c08d4b3581c6)) (q (w 0x61c51949038142 0x7260e483949467 0x1fb21cac0a11461 0xbdc15a47ed840a) (w 0xade17b82b6856b 0xaca158c2f70561 0xbdc3de42b385ee 0x26ae09b89aa8f7b))))))))) (q (q (q (q (q (q (q (q (w 0x1b62241c48314d5 0xc0c2ed46d985ee 0x28c61818b068bb7 0x220a467c2f7119d) (w 0xc0c42f48838606 0x242617c890890bf 0x19da09fc13f0371 0xbdc47541b9890e)) (q (w 0x143e17b850e890f 0x28da33bc2f70d25 0x11fc52a4693828e 0x50617d814091d7) (w 0x211251bc30514d9 0xbec3d6484585ee 0x23f618288fc8f5b 0x2b0a23fc47f141d))) (q (q (w 0xbdc15c4a0f85ee 0x11f623e89968573 0x166a0dcc3070371 0x7040a549978046) (w 0x295627687468383 0x11f2535c2110569 0x117c36b4a6d8916 0x71c5174ac38e3e)) (q (w 0x20260b08808945f 0x1bb2583c1671455 0xdea092c6b5024a 0x15c5124b3780b6) (w 0x13e627c868a9673 0x1a2e16c80c50569 0xc8259dc5dd0f79 0x40af49319262)))) (q (q (q (w 0x57e2de85df0b96 0x16f639e8a0b0e81 0x52a2e5c0c908fd 0x584510419b8336) (w 0x7944128a00967b 0x13454f482594ae 0x1db6149876c9403 0x22d259fc1f703a9)) (q (w 0x3744be48b580a2 0xb141758a529683 0x58437d89549687 0xb9c175801f0296) (w 0x8b40d387ab0592 0x2d0c0d08a5285cf 0xcdc1b583208df7 0x17562ea831486d7))) (q (q (w 0x2a32529ca890a6d 0x1e8c3974a898356 0x2d0e17686a2951b 0x1925a2c46d08a1) (w 0x91c07f4b478022 0x91e09a884e81ff 0xf6418e83e711b9 0x29140f243e790c2)) (q (w 0xf0c56248dd90ae 0x2b161488ace948b 0x166a46ec1ab11b9 0x194e329859b8052) (w 0x177a2cdc59b0589 0x4dc59945df8366 0x2cce24584b6959f 0x283a5a4c89708e5))))) (q (q (q (q (w 0x7dc2844b4b8422 0x8b40708802969b 0x23945754803944a 0x289609786a491cb) (w 0x1a9a575c09d1169 0x1af25a7c12d0262 0x2bcc3004a25944a 0x2bce0d389cc8c03)) (q (w 0x28925a8c8570239 0x11fc3a14a25969e 0xdfa5a7c7590e6a 0x21d439f437f871a) (w 0x1fc440a8b4f088a 0x33c222473f822a 0xbdc4b14b4f822a 0x2d4e09b86b492c7))) (q (q (w 0x293a35ec1290d79 0x293e08a82f715d2 0x2412535ca6b1219 0xc742394ae9822a) (w 0x2745974b558636 0x1b1c09886b496af 0x2d625adc9ab16b3 0x26ac5abc12316ae)) (q (w 0x18ce319847e96bb 0x23fc24983911691 0x17f42f88a6a9693 0xb4c5274a6b8bf6) (w 0x274025811896bf 0x168608a85a08233 0x1fc41698a550ae5 0x116408a82f7118a)))) (q (q (q (w 0xb640648a4e96c3 0x293e08a8a6a85b3 0x258a535cb4916c1 0x181409181350f76) (w 0x1eee08a82f70b02 0x139c3dd80210239 0x237c221835b0e26 0x235c1dd84450186)) (q (w 0x45417b88c5102a 0x235c1f484730722 0x2d5423b8b6108b2 0x2d3c37647bb94d6) (w 0x1eec46b84590776 0x29ac462881516aa 0x1eee39d811505ee 0x1d323bfc77f1345))) (q (q (w 0x49c35e47bb8f76 0x46c0618b5e8d7b 0x1bb2535c135013a 0x29ac5af8b63819e) (w 0xfbc21c847708b2 0x10e639d87bb16aa 0x7f44b182831309 0x24143ef86050402)) (q (w 0xb4c17b88c50b02 0x142c273818b022a 0x10c45ad84310d8e 0xe3421c8b6108ee) (w 0x1eec1f784730722 0x7dc3e38700920b 0x4a4527896503d6 0x1bb436382d3019e)))))) (q (q (q (q (q (w 0x11cc1c884590e76 0x2d84482843107de 0x21a221cc7bb0872 0xd8c31847bb89da) (w 0x10e621c874c8f8f 0x241620b80a113d9 0x1164527c4850e8d 0x1b6a5afc73b14d7)) (q (w 0x20543a385cb8b96 0x1cb408a82f7118a 0x32436d4b618e76 0x2d8622c8b6096cb) (w 0x11bc49883bb14d5 0x1cec17b872d08e2 0x1cb2535c43916c2 0x24141dd82f716be))) (q (q (w 0x24161538a6b092a 0x1d1c36d87cd0dd9 0x1bb23e6c8c5102a 0x1bb2535c6db024e) (w 0x20543a38a5d11ea 0x2d7e08a82f7118a 0x241639d890508b2 0x243a5b0c57711fd)) (q (w 0xc4c11e806f050a 0x18140d980ed1346 0x121c34b85ab102a 0xb4446285810be6) (w 0x11643a586db0192 0x1be08a82f70a16 0xc5c166876514a5 0x1d2c2b282f70626)))) (q (q (q (w 0x1b1c09a8b2e81db 0x3b43f982930142 0x16043c386050d06 0x241417b850b16c2) (w 0x3b608a84390e96 0x2054041891d169d 0x1bb406788c51226 0xbdc22c806f01da)) (q (w 0x24ac23a406f822a 0x3b647f84930722 0x2602037c06f0e75 0xa342c7423d8636) (w 0xbdc3bf86da8b57 0x235c1dd877f822a 0x10e45b0823d08b2 0x2d8421c4787920a))) (q (q (w 0xc8c47989ec923b 0x1b1c20b8415013e 0x1bb45a781290776 0x1d941db86b51356) (w 0x1df434e86390c9e 0x1e1c396891d0e8a 0x241415382f708b2 0x1be39d811500de)) (q (w 0x1ba3c3c1f70621 0x1cb2037c4390b06 0x231440a87470b96 0x172e08a82f708b2) (w 0xeec3c488b90be5 0x1dfc3a280c905a2 0x45417b874b0db6 0x107422c85cb01da))))) (q (q (q (q (w 0x172e39d806f0872 0x28410886070e25 0x149c1a785230106 0x2d7c24287910776) (w 0x1d1c39682f708b2 0x1d2c3638293022a 0xd5459387448eff 0x1dd436382930efe)) (q (w 0x107417b874b123e 0x10e42e5847100de 0xc5a037c73b022a 0x160c03745cb8e32) (w 0x4b4368406f8872 0x23e221cc6bd0d7e 0x2cac242886b0a4e 0x296235ec363118a))) (q (q (w 0x6b4273477f905a 0x156e17d855a9173 0x156a35ec1150d79 0x15c01547db8fb6) (w 0xb0c115819a91e7 0x18cc087419b858a 0xeec15f4633822a 0xafe08a84170832)) (q (w 0x237c11680a10ab9 0x1fa410887b691bf 0x1a7446b85250bd2 0x1d143898a4f0776) (w 0x252a3dbc115092a 0x1f74061868f129a 0xd8c02384430c66 0x1d3439687470dda)))) (q (q (q (w 0x28a42ae4633822a 0x1f7606b86988abb 0x1d1c3e3882d10e9 0x3c060482d8e9a) (w 0xb2c41648f98542 0x241624484590d46 0x1cb248ec0ef1551 0x25aa482c721120a)) (q (w 0x35c479494d8402 0x26060b18ad491e7 0x1a8c1748a150295 0x1bc390890513a6) (w 0x2502482c4770b0a 0xfc35a49a38342 0xc5c2fd877703ae 0xfd44d5812303ee))) (q (q (w 0x158c13d82a1140a 0x36c400801b0a36 0x1de438089750296 0x25444a081a10316) (w 0x1c8420a84a70e5a 0x16140378477120a 0x1f1c32c87ac9283 0x48c3a687470fd2)) (q (w 0x1cb424480db07ea 0x10c44ba89510e02 0x1c844a0895f0726 0x1bc23b8585120a) (w 0x250606d82c28f8f 0x2502527ca550e99 0x11dc39087c70a3a 0x1224416451d80de))))))) (q (q (q (q (q (q (w 0x147416584590e5a 0x1f1e3ed88748a3b 0x4de3da813710f5 0x68443d813b14f5) (w 0x36c16280a30042 0x1bb41b18047057e 0xe4c09b87010e8e 0x254422c87210e5a)) (q (w 0x2d5c3e342bf8e42 0x1c044d5874d0e8e 0x1efc47c8a048fb7 0x52c2d087c70776) (w 0x274c380874d0e8e 0x1f6e17482cb0fb6 0x274c3ed88e70295 0xafc07980f105d2))) (q (q (w 0x3ce22c87210e5a 0x1b1c0fb80470c05 0x45438987e90dda 0x36c1fa8123057f) (w 0x2544380872d13a6 0xafa09bc1370862 0xafe37686c70252 0x1d3209bc393026d)) (q (w 0x7642eb87f10ae2 0x133429384b3029a 0x28a40a5851f03ee 0x47408d803b0822) (w 0x1c0415f870113a6 0xfd639684310ef2 0xfd4116855d1139 0xb2c07782e901e2)))) (q (q (q (w 0x11cc39080f3026e 0x1614482851d112e 0x1cec23b806f08b2 0x3ce0d388f281df) (w 0x1d1c3a687fb0d79 0x1cb41c9837f01e6 0x1c8424a889708e6 0x116423b80ef00de)) (q (w 0x3cc3bc87b681e7 0x3bc5aa84590e5a 0x8b448e895081e7 0x1b43df8632826f) (w 0x23644a8816b01e2 0x149c22c824f12aa 0x1c0444e83bb116e 0x237c24a81370dc2))) (q (q (w 0x11dc2c2872101e6 0x11cc1c98b5500de 0x1cec0778495112e 0xfa41f788d681df) (w 0x7ac165883681e7 0xa1448481378626 0xe34407424f822a 0xa14343437f8722)) (q (w 0xfbe03787208727 0x11cc1c683911172 0x2d540778b4901e6 0x17bc041893e81df) (w 0xeec2c0834f0a4a 0xe3608a8459090a 0x12da1fac1151461 0x218c244824f0316))))) (q (q (q (q (w 0x160434f851f0c0a 0x1d1c08a84850776 0x11641fa87010aea 0x24dc585811a849f) (w 0x231440a847f0186 0x45422c84850776 0x93c09187470823 0x3bc3a5873b050a)) (q (w 0x1f32127c3ef0e5a 0x93c396873b022a 0x93e37b871308b2 0xe4a076c0ed01dd) (w 0x1d143b285ff02ae 0x1c4c3a582850f5a 0x4de09b831688ef 0x1b1c04e884d0235))) (q (q (w 0x29ac09186db025a 0xdfc380806f08ee 0x3b411e80f308ea 0x1d2a037c3ef049e) (w 0x1d1a076c1151462 0xafa08dc73b071a 0x10441dd8931085e 0x116439d8747090a)) (q (w 0x48c1f780ef050a 0x1c0211ec7010e5a 0x3bc17686a301da 0x93e03783ef0e26) (w 0x23fc48f86a30479 0x1d2c2bb846f08e2 0x93c1f782ed0e26 0x46a11ec0ef00de)))) (q (q (q (w 0x1d2c142872d092a 0x11c4389823d1286 0x3bc03783ef05da 0x46c35187788237) (w 0xfbc077806f05da 0x46e08a88a480df 0x1be077858300dd 0xfbc116857b1001)) (q (w 0x248a037c06f01de 0x432077c06f01e6 0x45408840f3822a 0x44608a8404821b) (w 0x44a087c115021d 0x4542234113822a 0x93e08a8444847b 0x102215fc1150885))) (q (q (w 0x454205437f822a 0xfbe08a8448871b 0x1e0a1d1c1150745 0x45440e4405822a) (w 0x102e08a88a28813 0x2342208c1150c0d 0x4543c84443822a 0x111e08a8580888b)) (q (w 0x2312224c1150d39 0x4543be4471822a 0x11de08a869e88eb 0x244a259c115119d) (w 0x454287451d822a 0x157608a87848a1f 0x1f8a2bac1150cbd 0x4543ca4577822a)))))) (q (q (q (q (q (w 0x160608a896c8af7 0x1e22301c1150ced 0x45434d4607822a 0x197e08a86d88c67) (w 0x17ca33bc1150d21 0x45448445f3822a 0x1a4608a8a688d0f 0x2b1a34dc1150f91)) (q (w 0x45434b469d822a 0x1a7e08a890c8d2f 0x176a35ec11513f9 0x45424345db822a) (w 0x1b6608a8ae2890f 0x2c9a370c1151611 0x4544194779822a 0x1e0608a87808efb))) (q (q (w 0x11d208ac11515bd 0x79438047838c72 0x1e26315837e8f0b 0xe3232dc3630cb5) (w 0xd6c15f47918fd6 0x1ede01680f88f2b 0x7ac3e4ca930e01 0xfaa3e6c3150ab6)) (q (w 0x160c13984170492 0xfae22c88748493 0x29023edc0c5021d 0x150408647e381be) (w 0x1fae0b881d48a83 0x1c4005817113c1 0x43408781d903ae 0x2e11d85b70bba)))) (q (q (q (w 0x13ee0c9896509f5 0x2a623fdc1750cad 0x2c18a47eb8fd6 0x2bba005c605062e) (w 0x158a40ec6050bba 0xb3418842498492 0x6342c9814304fa 0x7640eb814f02aa)) (q (w 0x20b617c86050bba 0x44c419c59d08e9 0x229607089b29147 0x111c54086051335) (w 0x19245cc2f705a6 0x8c03448c58046 0x1fc423848cf872e 0x3e405b806c91a3))) (q (q (w 0x2a0455b48d98072 0x23ce0a384d491bf 0x118236cc2fb0db1 0x64c25944618c82) (w 0x23fe170855a91f3 0x29f2482c0e508a5 0x20541f749098776 0xfae16583ea921b)) (q (w 0x27320efc85b03bd 0x27ac0a549138352 0x21fa48ec1a710ce 0xf0c08d487f8a52) (w 0x24c61e183ee9247 0x24de150829f0295 0xaa175c2eb0589 0xde43d18a4b00b6))))) (q (q (q (q (w 0x250607086fa927f 0xe32127c3c3049d 0x6a409b496d8786 0xb6622f82d89337) (w 0x2b6a34fc45f0d3d 0x18ac1c649b3833e 0x44c20183a293c3 0x27ec23849fd8c46)) (q (w 0xfba502c3c313f7 0x205422e845b0c12 0x11c4242832d064a 0xc961e183630c92) (w 0xe32304c0470225 0x28a61f781130742 0x11da48ac915088d 0x2d1c1904887910e))) (q (q (w 0x51c0a482089463 0x294e43184768413 0x231e2768a81118d 0x164252ac16d03c1) (w 0x99c11b8a5980e6 0x18142f7831304c6 0x2a14223820103fa 0x8de11b859094d3)) (q (w 0xfba2c8c363110d 0x15340ac488786c6 0x17bc04a8407108a 0x18d433986290c76) (w 0x23442b941598786 0x140c8883c8a9b 0x167428e810f056e 0xbdc23887df08ea)))) (q (q (q (w 0x18d61da8878856f 0x18ee195878908e9 0x16aa2a6c2d30a99 0xc5418981fb03fe) (w 0x16ae312811083f7 0x40c53c81270d01 0x7a4026820e8f13 0x29e423848799442)) (q (w 0x1026093840894fb 0x137a549c62b08e9 0xa143934a5394a6 0x22940d6893a956f) (w 0x235646a84469277 0x205a259c21b0965 0xf6c1e54ac780aa 0x14d256ac37f071a))) (q (q (w 0xb4c2a6856f07ca 0x50a29aca810d1e 0x2ad40874adb859a 0x24413e8281059e) (w 0x101454286970b6e 0xb342c74ab5888e 0x2b7e0858aaf056a 0x14742088ab315a5)) (q (w 0x111c2cf883b15be 0xb3c140804315bf 0x17ec18a8317156a 0xc143764ab59502) (w 0xbdc0428780860b 0x7940bb87a695c7 0x6b441341e58352 0x2bbe02383a2904f)))))))) (q (q (q (q (q (q (q (w 0x1e4604a87910901 0x7ac4d482cb0d2d 0x7c1378a2114f2 0x2c2602b804d0f7e) (w 0x2c2e36381290dd9 0x1d2439c847d0e75 0x25b6195896c964f 0x292595c1a309cd)) (q (w 0x1bfa597c95f12c2 0x1bf4382870314da 0x133c59346ff8e0e 0x16440f47038e92) (w 0xc8c1bf873894db 0xbec2248629075e 0x29b405086ff00b2 0x844116808304de))) (q (q (w 0x1bfe17d847486ff 0x1d42593ca4f1699 0x145e28a85170916 0x112433987390e92) (w 0x158a3a8c74705f6 0x1643a885270686 0x2841368211083a 0x29b4380837f045a)) (q (w 0xbc09e434384de 0x216c16240338066 0x28cc08e813d00ce 0x384520437f81c2) (w 0x684019837f0342 0x12c447389410296 0x89c02c811d0686 0x1264070809b04de)))) (q (q (q (w 0x149c28b4033845a 0x1d2459384b90ac6 0x1d1c20e85830e72 0x112454086730cd2) (w 0xcfc38186370e02 0xcc05080830932 0x844116826d04de 0xcc0d38aaa8067)) (q (w 0x2d6436c403384de 0x22321a1c8270596 0x1c041a186d90246 0x221441382cb01c2) (w 0xce04d826f0066 0x194c1a1c2cb0db1 0xcc4cb811d0246 0xdfe07080a1045a))) (q (q (w 0xdfc28bc1e90e01 0xcc32982bb132e 0x9bc11680a101c2 0x166c20786448067) (w 0x16cc577437f81ce 0x6e4396440f822a 0xcc041859b8dda 0x1efc06d87b68b67)) (q (w 0x7a2329c12314d6 0x1d4613781a71612 0x1c02519c3430589 0xb1416587510db2) (w 0x15142b14aab803e 0x2be136807d015e 0x1fc1fb84290ac5 0x9b411380af014a))))) (q (q (q (q (w 0x61c57d40af8066 0x160c32980af1482 0x1d4402f8017003e 0xcc5558a6b0246) (w 0x30407780a480bf 0x1344266818712fa 0xb14040855f1482 0x7c4cb8702815f)) (q (w 0x134404f8b0a89a3 0x2ca425a84970896 0x15f40578563083a 0x2aac0918a6b00be) (w 0x844011801f058a 0x9bc1368083045a 0xaa02fc5830066 0x29ac32980f51312))) (q (q (w 0x2be16282cb0db2 0x228207ac0470ddd 0x36c53586d90d0a 0x10b4214807f015e) (w 0x1c0a057c549013e 0x134624b80e710a6 0x1c0c22889890c89 0x10d41eb84d10896)) (q (w 0x125c05780a50866 0x20c20e8b29096a 0x194a057c7010b06 0x2b642a285b307ee) (w 0xcc3a887010b06 0x61c0c1806287ef 0x1efc06d8a41005a 0x1c02219c12314d6)))) (q (q (q (w 0x17c3a884331466 0x1474376444b8066 0x20c219844b0186 0x10ce02f803314f2) (w 0x17c21980af0ac5 0x9b4113822d0422 0xfdc3a8803304de 0x4c0c4814a80bf)) (q (w 0x29dc53540138416 0x1fc009859b0246 0x1c0c04f842d0852 0x158c258841d06fe) (w 0x4e24c87010106 0x18e09180630f7d 0x7dc32e85411091 0x61c0c180630b4e))) (q (q (w 0x6c01480130296 0xaec15e81a1035a 0xfdc02f818b0042 0x160c53c87510e02) (w 0x20c113822d0422 0x4e019826f04da 0x234443a405f9496 0x2be3d18a3280ff)) (q (w 0x62607380db1051 0x4c02f80af0e01 0x292c162405f8ea2 0x1d441748a7a815f) (w 0xb4009804f0246 0xcc02f8a6b0f7e 0x17c53580db015e 0xc02009c0130066)))))) (q (q (q (q (q (w 0xa6c57840339066 0x14241a687fa80bf 0x5e441a814a815f 0x40c18288a28417) (w 0x9b65258890844f 0x29b215dc7a31021 0x1bdc07081a713ce 0xbdc39086370dda)) (q (w 0xaee31b86ed0576 0x1c7431b880d0dd9 0x1c7215ec2f70576 0x72c40382f7103e) (w 0x279c15d86ed0c6e 0x1c7415e80e1034e 0x1bb431b86f70576 0x40c53c42bb85ee))) (q (q (w 0x2cf40a542bb8576 0x14743d985f2857b 0xdfe25588ee860b 0x9b21fbc01304ed) (w 0x6fc105426d8f46 0x9b4396420b9122 0x9e4105894a84db 0x9c2105c22d04e6)) (q (w 0xf344ee43f787ee 0x2d14535442d863a 0x112e17689388867 0x1ea208ac3070229) (w 0xbdc3ed43078606 0x12c617b86808957 0x1e02268c2fb167d 0xbf4204454185ee)))) (q (q (q (w 0x151617b854c8813 0x24722a6c2fb0ba9 0x4ec46c455f81c2 0x13ee0db84fa8afb) (w 0x2072005c2fd0015 0x15c2af42fd85f6 0x166e0738aa88abf 0xcd22d3c2850dc5)) (q (w 0x1c112449d893a 0x17e451b88fd05b6 0x16dc2f783130902 0xec40b42db8c0a) (w 0xb5e16b89f28b67 0x27fa1a8c35106fd 0x1b6a1bfc6b50ebe 0x1d34390873b05b2))) (q (q (w 0x1756281890085b3 0x6607480190201 0x3a636282930e4d 0x19764e8818313a9) (w 0x1b9c39580cf0e39 0x1cae06788868d03 0x43a0cfc19f14a9 0x238a063c65f018e)) (q (w 0xd643cf465f82ee 0x1d1c527859086b3 0x8923a8c73b0e5a 0x3f45354781846a) (w 0x1d944d2479f8246 0x169c37947a98e96 0x1f6e55b870c8f67 0x258a3fdc06710f5))))) (q (q (q (q (w 0x20463a08807850a 0x1aa240ec2051401 0x5fc4aa481f8406 0x1bb2404c1611012) (w 0xb84394483594ea 0x3ea170c81b0dae 0xcac08840198032 0x114c2da84569037)) (q (w 0x212616988ca8b6b 0x70627181c109d1 0x1fba443c3791681 0x122424b85190422) (w 0x25437748a38a16 0x4bc35a48cb8e2a 0xdf4499412f8db6 0x21e60d5887891a3))) (q (q (w 0x174246cc75f0d2d 0x23be15988e38366 0x247610282070295 0x1340354933940e) (w 0x1ae091891d001e 0x1a8c21c82e51265 0x51c03544398872 0xd6c3b5406b8872)) (q (w 0x26e4351443989ba 0x220a035c06b14d6 0x1d5a499c32b012a 0x29e242cc71710b2) (w 0x1e0c23f42a38546 0xcac24588e08f07 0x2fc12680ba9273 0x9362ce89fc8177)))) (q (q (q (w 0x18924a5c193090d 0x2bfc388497d8086 0xcb61968ad4932f 0x29f437f824d1219) (w 0x24360238a7906c6 0x121a4d2c87700dd 0x163a064c0c905a2 0x9f414081ed157e)) (q (w 0x27760478a7093a3 0x279e1c0838909b1 0x27ce0ba81710941 0x27f61e7842b082d) (w 0x1af42fd825b0f89 0xb4c0c98a810d36 0x28ce09686da93ff 0x2956392848b0e45))) (q (q (w 0x273248bc9170e2d 0x64c1834a6d80ba 0x29d631183a294e3 0x99a53bc833021d) (w 0x193413f877d0802 0x11dc3c984a10922 0xc8213fc4470bde 0x23e21aac3f106aa)) (q (w 0xfba1f8c0c30422 0xe32200c3c3019e 0x278c1b247b18f62 0x2a1b2c3850376) (w 0x27921c2c1f5007a 0xfda4f1c747099e 0x1d7c54245618ac2 0x1db63b686c693cb))))))) (q (q (q (q (q (q (w 0x1d321c2c385088d 0x2e2554c7210d3a 0x8b455640b9852a 0x2aae02d8af2852b) (w 0xdbc0188a4b0055 0x1f52018c04f0f46 0x7dc3c247d58096 0x7dc5424ab783d6)) (q (w 0x3844e1855e957f 0x15e451e4ad9834e 0x135251ec813135e 0x15b21abc357030e) (w 0x1844298844507c2 0x1a3c2fd831111a6 0x19a428484c51502 0x153c27c43119502))) (q (q (w 0x139227cc28d0522 0x1cc15b4531945e 0x17cc28e81ff046a 0xb4c17b8ae9122a) (w 0x157c0d389c083ff 0xf3c46b42359352 0x3fa15bc31d0852 0xcfa07fc22f1322)) (q (w 0x1dfc25b431d82ce 0x69c39286d71586 0x10ec02b82510316 0x29e424482bb05ee) (w 0x1bdc53c8167110a 0x94c48485748853 0x3844488ac90316 0xd8c1168a7912a2)))) (q (q (q (w 0x117c24987050576 0x10a436986f90e0e 0x1bdc17d85650912 0x8b41ca82948853) (w 0xe5617d86f90e0e 0x59c19f82a30845 0x1bdc21483950847 0xaec1cc8a790876)) (q (w 0xaec1cc8422872b 0x106a211ca790c6e 0x9dc44f8419132a 0x1e52151c2a30142) (w 0x209c33a882b0c72 0x9cc52682110a32 0x29e413588a48853 0x2cac528426b8df2))) (q (q (w 0x15cc1ad870909d6 0x1a0c34782bf10fe 0x146433a866f0c72 0x1b0413582790422) (w 0x1224214827b0162 0x1264369845f0e16 0x1be415186fd0786 0x159453c850b0846)) (q (w 0x2c61ca82fb0876 0x844009899d08f9 0x20c04d86c1114a 0x1be415186fd0162) (w 0x122417d8a790876 0xe5428584230932 0x29e42118499154e 0xbe438983950a16))))) (q (q (q (q (w 0x8d606b82348163 0x1c82135c0d50ff9 0xbdc0588637046a 0xbdc39040b194f2) (w 0x221450f8702846b 0x20c108826f0026 0x2244123880b0592 0x1bdc59c80d7034e)) (q (w 0x2c453c843b046a 0xb2413781de8027 0x15c0d380e11352 0x2034009856514f2) (w 0x1c8417c871314f2 0x1d2a009c63705ee 0x2c638986c70512 0x69e3a387830e59))) (q (q (w 0x14340efc67f0a69 0xb5426d85771306 0x167c348886309da 0xbdc16988c7088e) (w 0xbdc4c181de84f3 0x14342d2850883bf 0xb5426d857704f2 0x167c34888630cd6)) (q (w 0xb4c46383e5088e 0x13b42a2838705ee 0x9e41a6891084f3 0x1f142848281070e) (w 0x111c30286910cd6 0xbdc16988c707ca 0x121213cc4ed0a8a 0xa26009845b077a)))) (q (q (q (w 0x2a12151c0d90d31 0xfba147c1f1051e 0x18e4066851d00ea 0x242c1e542d588ea) (w 0xe561c4866285f3 0x24521e5c13504d5 0xa7c12b44238506 0x234514425780f6)) (q (w 0x90c3f7429f878a 0x60c0bb84b48487 0x10a60e186aa878b 0x147448a82ab0821) (w 0x11f602e833e88bf 0xb02286c7a30fad 0x59c0f08a490852 0x14d606781128853))) (q (q (w 0x22ba2a7c1f70f79 0x11b41dd845306b6 0xfac162455f968a 0x136c1ad818b08a6) (w 0x1af21f5c4ed0c62 0x11dc3c985a30a0a 0x15d629488c68adb 0x1696101812b15d1)) (q (w 0x1846243830d0d79 0x86c4fc81cd0565 0x198e4448748839b 0x2c200ac01500cd) (w 0x1d2c2f287450976 0x19be43987128163 0x1d2233ac3231325 0x122428885258a4a)))))) (q (q (q (q (q (w 0x19cc55c45118776 0x14d602385348d23 0x160234cc0e30ff9 0x218c26c84850ace) (w 0x12161b1801308ee 0x1aea355c3b70e65 0x1aae02d86ab009a 0xd5c26a81850181)) (q (w 0x6000832c830b 0x1ca2196c04714ed 0x4a435244d58026 0x4ac35f41298d52) (w 0x1602094c1290262 0xad2098c3c30a52 0x18ca352c0cf05a6 0xa7a319c45d09ee))) (q (q (w 0x9f4477429f819a 0x22ea360c1730436 0x255c22746d3809a 0x74c46a444f86f2) (w 0xc0e18184b30436 0x1d2236bc8130e91 0x8a43a443d387a6 0x8ae11587488453)) (q (w 0x1d2229fc53f0e91 0x147c3a445218a42 0x148e29187488a3f 0x1262249c4930e91) (w 0x146c3a444998a16 0xf6628583d88a37 0x1d221e7c3cf0e91 0x142c1eb43d187a2)))) (q (q (q (w 0x8b6116874887af 0x1d2229ec53d0e91 0x142c24b46f790ee 0x1be644e8748892f) (w 0x1d2237ec8fb0e91 0x23c43a44703917a 0x1c1e49587488e0b 0x1d22384c7730e91)) (q (w 0x230c3a4470b912e 0x1dfe49387488ee7 0x1d223c1c50b129d 0x27bc3a4475d8eba) (w 0x1fbe28588508f2b 0x256a3fec9770e91 0x24643a4480d8a16 0x20ae4e987489027))) (q (q (w 0x1d22428c50b13e9 0x151c3a4453b8a76 0x21ce51f87488a8f 0x1d221d2c3a50e91) (w 0x1eac3a44877916e 0x21fe4aa87488f57 0x1d22349c6930e91 0x27b43a4488992ea)) (q (w 0x227652b8748912f 0x1d2223cc4790e91 0x223c3a4489f94ca 0x22de4748748911f) (w 0x1d222a1c5430e91 0x26bc3a448bb955a 0x13262648748917b 0x1d22461c50b1445))))) (q (q (q (q (w 0x2cd43a446678cce 0xf9e28583e691ab 0x1d22173c2e70e91 0x142c4724825904a) (w 0x200e401874891cb 0x1d22037c06f0e91 0x25443a447998f32 0x66e0cd874891d3)) (q (w 0x1d221c9c3930e91 0x142c12448919122 0x23c628589688493 0x24ea41cc8390e91) (w 0x9b43a448fb8a16 0x17e02f874884db 0x1d2234fc69f0e91 0x142c49e420b8416))) (q (q (w 0x244628589949213 0x1d2216cc2d90e91 0x142c2da4919931a 0x249e4d287488b6b) (w 0x1d22468c8d10e91 0x28f43a448099012 0xd561aa87489257 0x8ca49dc9fd0e91)) (q (w 0xadc3a442338a16 0xa5614a8748856f 0xc52285ca9d0e91 0x163c16782b10366) (w 0x1814140827d04ba 0x143c16c42b18b3e 0x20543ef872101d6 0x1cec00984710fe2)))) (q (q (q (w 0x4c3a642d98e9a 0x29744f140138e76 0x1d2620e85628a1f 0x24f602b81ab1399) (w 0x17da4a7c0d51015 0x122c55145f7804a 0x135438f495188ee 0x15ec39142f785ee)) (q (w 0x12ec2d144d58e4a 0x1c8c58b870c8b47 0x19ec1ef49558e4a 0x25a610d841092b7) (w 0x44a4bac21b11f1 0x2a4c4cc49778086 0x2de05b8064931b 0x147a179c1c305e5))) (q (q (w 0xdc43cc49918776 0x26562498a868f33 0x1cea01ec03d0bb5 0x2a6c131499996ca) (w 0xc0c113499d84ca 0x269651986c68607 0x51c0b48057153d 0x156c0fb860082d3)) (q (w 0xefc1f285808c03 0xb6616c86da877f 0x2ae2009c0130ea1 0x21c428c4751859e) (w 0x26a604182fc90e3 0xc4a0bec47d02f9 0x278423a447d850a 0x248c2b589fa935f)))))))))) (q (q (q (q (q (q (w 0x15ae10d83c30dc2 0x6624e0c4ed12a1 0x20c46649d3836e 0xf60fc803c93c3) (w 0x10120fcc04f0f7d 0x27b61cc82bb130e 0x27be00e802701f1 0x1eda4fac26f1175)) (q (w 0xaec4d7413b8276 0xe3439c42bb8732 0x1ce41dd82ba8f6f 0x1e6c20983230106) (w 0x1adc58b86b88577 0x277c35d479b8d5a 0x122c2d184b90b02 0x193c01e86b90f36))) (q (q (w 0x29aa01ec1570892 0x28c235cc12313de 0x13c4bc836f003a 0xdbe3d98abe803b) (w 0x1eda0fac1f50c05 0xeec04183230826 0x16444046038c56 0xd458f80fc8d77)) (q (w 0x154c294874c806b 0x1ede03d80f68f37 0xbe2440c5270a3d 0x18ec4d783db00f2) (w 0x101428e80430656 0xbe63f988fc80f3 0x245434b83e51515 0x1f624f7c8c700fe)))) (q (q (q (w 0x1ac3df481f903e 0x27f612f8a8480d7 0xf4c37e870b1155 0x269e0da89a68e17) (w 0x52a511c18b0bcd 0x6a4447896f0cba 0x235232ec493132a 0x124c523488f8142)) (q (w 0x51c114895891ab 0x284c0e0496f8926 0x25be249883912de 0x22aa4cac49311d9) (w 0x26dc0cd4a1388f6 0x80c0958a84936f 0x3d607a8a5a9453 0x7944f589c30295))) (q (q (w 0xfa41a741a98352 0x5140cf41e588e6 0x9a43c08a36833f 0xd3e2db85ef0bf2) (w 0x1a121f4c4cd1071 0x1a8e165874d0d46 0x28be36380890821 0x1552096c12d0961)) (q (w 0x1dfa2aac32106aa 0x1c1c2aa84fd06ea 0x23cc4b747078926 0x51c58c48f3845e) (w 0xe3c0d588f30a8e 0xf3c2aa831b0bce 0x105a479c493112e 0x15561aa8555079e))))) (q (q (q (q (w 0x124c1c78b2511e5 0x61c3fd438f8aaa 0x151c0a5896f165a 0x31a0c3c49310ae) (w 0x1cb402381db0f5e 0x222c12a879f0bee 0x8a45158521029a 0x1f043768187028e)) (q (w 0x249c38082f7071e 0x1dfc47688570036 0xa40d581a5035a 0x179c0c5831f004a) (w 0x52a063c4930aaa 0x61e24988e7116e 0xfa40bb817b0ff5 0x5de24988570296))) (q (q (w 0x3fc53582e10c01 0x256429084b90242 0x61c0bb81470a7e 0x249c271870109d6) (w 0x6ac0d281ad102e 0x214c42b801b06ea 0x31c24985550bce 0x15542f3889d0e0e)) (q (w 0x3b438940c78926 0x116022858681ff 0x2a1402081d1069d 0x25417d8405088e) (w 0x43456b80f282ef 0x127c1a38550830f 0x292438042558982 0x29e456c863685ef)))) (q (q (q (w 0x149c2904235846a 0x299c15f42fb8422 0xf0c210841f1152 0xd3e11a8832857f) (w 0x17e401d80c30351 0x16c4079438f8902 0x23c2132c23504ca 0xa1a0d1c2e90346)) (q (w 0xa1e0d688bd0926 0x26121f4c1cb0d11 0x167c3ec831302e6 0x164a260c2350c0a) (w 0x23f41348a7302b6 0x11c2271c235012a 0x8d42114471846a 0x151e11a8a808847))) (q (q (w 0x11122a8c2351245 0x8d40ec4445846a 0x75e11a81d683b3 0x76a0eac23503a9) (w 0x8d418b41db846a 0xc5611a8314862f 0x432079c23501e5 0x8d4087410d846a)) (q (w 0x44e11a8112821f 0xc4a133c23504cd 0x8d41314313846a 0x9a611a826884c7) (w 0x102a202c2350809 0x8d4208440b846a 0x110e11a84428823 0x111a2aac2350c91)))))) (q (q (q (q (q (w 0x8d42244447846a 0x11d611a84748893 0x147223bc23508ed 0x8d4299451d846a) (w 0x130e11a84c28a67 0x275a2d8c2351379 0x8d42bd45e7846a 0x160611a85808af7)) (q (w 0x2a3a2fbc2350c0d 0x8d45374601846a 0x18de11a86768c0f 0x1a5a324c23511d5) (w 0x8d435e4677846a 0x1af611a87788d2f 0x1df2383c2351531 0x8d42e54779846a))) (q (q (w 0x4de11a81368b97 0x1faa08dc2350235 0x8d43e6477d846a 0x1ebe11a8a848eff) (w 0x2b7a3e6c23514d1 0x8d456247d9846a 0x7ee11a81fa8fd7 0x2ad231dc2350c75)) (q (w 0x8d419247fb846a 0x20ce11a88c6864b 0x164244ec23514a5 0x8d44cd4591846a) (w 0xb6e11a82da9153 0xdfa182c2350609 0x8d4207437f846a 0x231e11a89fa881f)))) (q (q (q (w 0x245246cc23511b1 0x8d44ee48eb846a 0xce11a803291e3 0x2162126c2350499) (w 0x8d44e84859846a 0xa3e11a828e91e7 0x69a1c2c2350709 0x8d455f41a7846a)) (q (w 0x248e11a89e4922b 0x27fa188c2350621 0x8d416a496f846a 0x9fe11a827e85ab) (w 0x18ca29ac2350a69 0x8d43084633846a 0x1e9611a87a48c23 0xcb22b6c2350ad9))) (q (q (w 0x8d4158432d846a 0x2c611a80b08563 0x4c222fc23508bd 0x8d414f4131846a) (w 0x15d611a8574853f 0xdba3c3c2350f0d 0x8d423e436f846a 0x261611a89c088fb)) (q (w 0x25a24cdc235135d 0x8d44c64969846a 0x182611a8608931b 0x1fa4bbc23512ed) (w 0x8d44a8407f846a 0x135611a84d492a3 0x267246fc23511bd 0x8d42b5499d846a))))) (q (q (q (q (w 0xefe11a83be8ad7 0x1e201ec2350079 0x8d44f74079846a 0x26f611a89fc935f) (w 0x28ba4e0c2351451 0x8d450249d1846a 0x61e11a818693af 0x8d622385ef04cd)) (q (w 0x43a4eec0db1121 0x16b62fd80c30b5a 0x279638081eb03cd 0x24aa4f7caab0e01) (w 0x5240d1492b835a 0x27ee00f85888347 0x1a9a255c34f0955 0xe1435746a7870a))) (q (q (w 0x1b42255c6a70956 0x12ac35486e503ea 0x75a0fac70114d6 0x17740878315055a) (w 0x1bfc223859d0c0a 0x2c2c0fc8b128957 0x48c53588870f7e 0x19c0de81ae8d4f)) (q (w 0xb41a9802b127e 0xde4027898b12f2 0x1c84424874c80cf 0x1d7c1cc826d149e) (w 0x204c3338688835f 0x19c2c4805b035e 0xaec1cc826d08da 0x114c22b86a708b2)))) (q (q (q (w 0x19e18d891b06f2 0x9b401d805b03e9 0x19c2c4804f0732 0x1f1c3a340679236) (w 0x13c3af88431646 0xde422984590076 0xe443b183ad0e02 0x221c190881905c2)) (q (w 0xe641368067074a 0x115c1e886a70dee 0x27ec48d837908a6 0x48c08e8a6a80cf) (w 0x13c02c8124835f 0xb8436c4125835e 0x27ec092805b0e02 0x217422741258b12))) (q (q (w 0xaec3f741af86f2 0xde42da8067035e 0x16d20d7c0dd00ce 0x49406e806706f2) (w 0x49455281af0f2e 0xb2c46c412586f2 0x13c01081f9058a 0x39c1bc891b075a)) (w 0x4961bc89b5024a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,26910801926),(5,15975096566455256473614),(9,1135035763589234730),(10,60452784991333714511380620),(12,544759510679549847462653173908),(14,7822351841238105399441),(24,13893214353),(25,409860003831472142),(26,61964384996721368115658894),(27,76472675437228434505547921),(30,2609500283898538471159565690899091956814962719),(34,1751943688910684175),(36,2877899250978227609606),(47,9187518983037898793074),(49,6493965560761608634401),(51,120410416275570),(53,102816082542625),(55,995415378846400626),(60,282281462117727569246406565910),(63,68726658138172),(64,14832607381),(76,118477903405421912725274630),(87,911160140673584439623822999596),(88,9150620988539992203311),(91,65590129361329886120231052),(92,55315034689386229911437448),(93,7969808679346279465096),(99,1058472920454709362),(100,50031738830877),(105,3320675157441081655302),(116,1116994972370288697),(118,136343133216800),(119,69521389070625237620080840),(121,1288047087694594070),(122,569514684466311547505743290383),(127,136351656042528),(134,1288047087694561294),(135,1288047087694594062),(136,1540279456911474758),(137,1288046537603203086),(138,10551893420373096783894),(139,716157013416132753),(140,7932820615056996901009),(141,50583642456090),(146,138553163636919),(148,86871620321313),(150,1441184320109912089),(151,10470162465),(152,4612231017210795745367),(155,11806758476523107713056),(157,8117274542246364086417),(159,13578425000093626638381),(160,2312459644814519774913872125100079),(161,222104838832168),(168,3800263492206267260946),(169,13208413748962376736809),(172,859166961513258265664530341919),(175,282281158557949450902709796903),(180,8670789469293285531807),(181,126455515504777),(187,282276625233717865230715060255),(190,74961924229800237919944863),(194,74961997971732838896312468),(195,122414291183444772564230166),(196,138551015727197),(202,2140029502325308669958),(205,6936818041063652671602),(207,8671005642625155195053),(209,8670811987840976789619),(211,1053955568677117978),(212,1058448728514576526),(220,355810211233259542),(224,1058470170803470504),(228,16913375373),(230,6369444173129812637842476311650351),(234,1360113478899417126),(235,1360113478899417102),(236,1360113478899384334),(237,1360112928808026126),(239,37783359595004587109941297),(241,792729752825872427),(242,9298154428528460398742),(246,213308745850927),(249,1657391190573965353),(252,113810057846817),(253,14316114619603850887185),(255,37782879731918907835105297),(260,12148154542),(261,842273745968218226),(262,3023159),(272,1378133375638200343),(274,4206118886174890352646),(275,247715023680618510),(276,100617462112370),(277,102816485367922),(278,102816619585650),(280,9298217483321558515866),(281,134702658117747),(282,30790016876566),(283,34456636623030742931537938),(286,1558296054712582170),(289,8523229028602338467990),(290,103916131229862),(291,824246153520562329),(292,616564265231618840321659682931),(294,1062178850905948235338357096462),(295,12765664863547799822362),(296,1040432130981970062),(298,113652235457531251960594505),(299,75264635128894884081279129),(305,1396146674501828646),(306,16926990841650492131721238),(307,1396146674501730326),(308,1396146124410372118),(309,96218006151325),(310,102816619053134),(314,828762948696719399),(316,37783359563452451415031856),(319,20106885893416393068330141798646513702),(323,1135036314217308274),(324,4612167953621134778447),(327,25841274978329),(330,8338910223695779127410),(335,856757880895007686586643243027),(337,986406526565720217),(338,136351858475181),(344,1072173342002614473207792746519),(345,1414163272303001642),(346,1414163272303001626),(347,9187514494833447780466),(348,94904624852840169098043423),(350,824257699667894444),(351,7018013339112960050922479337750534),(362,409868250168680467),(363,14020088509751536082989),(364,138553096355996),(365,8782565635006407011434389515264029),(368,138550948626493),(369,37478951172067865624117276),(371,1139513522344288370),(373,1139513521673158810),(377,1135011022429913265),(379,1040432681274720302),(380,93700901424897285605965855),(381,124252666609715),(382,130872972157180921396854798),(383,1072104436920664117441204715567),(384,10551947470165694996494),(385,34758794277445106609111062),(386,55617339480852335115362330),(387,11142297321521979711530),(392,37783396461453544377417768),(393,175925887434784),(394,175925887369248),(395,175925618933792),(396,216059672625224),(398,8523413693231168676015),(402,37783175096029308653264927),(406,355810211233259546),(414,8523413693780991590574),(415,1040455773099507878),(417,12683960352),(423,287),(424,15637995687),(426,1058472920589369458),(427,16644907145),(428,4787223137138912663617736597930120),(434,32946549349753919445041192),(435,3911061066183835009030),(437,76472638732920062094139546),(438,129206509478030),(439,9150404802556692004894),(445,15772278926),(447,11142617126025870827558),(450,25840670990353),(453,1630361895557636173),(454,1540278906820018198),(455,708172733763010338040922243103),(457,127243907139973097386860582),(458,4575283480916958478376),(465,1504245711217672206),(469,113813011087375),(476,378345254753468432),(479,517967839459205205),(482,127006882013353),(485,96217939026073),(487,118211795902578),(488,120410819158130),(489,120410953375858),(491,117661972979827),(492,119860996235379),(495,921139219441970303187357696050),(499,8486484176836486152307),(500,1035928531555762223),(501,940943845724080294949532033122),(503,1558295504352788506),(504,806229552631603247),(506,66524144853024),(507,1121499123901980838),(508,73752592532275843088703636),(512,104576326557677776622018591),(514,17594266599438),(515,12617969311018801094687),(516,68722698215453),(517,563016481593032760),(518,977399330801049742),(519,23879015370789649801011222),(520,30790016974870),(529,32989040082969),(532,8523238035801391882410),(534,1139531116678127770),(537,9335038905074752634913),(539,136354006221005),(540,109415424415380112696762410),(545,544983387359035417),(546,66528238829624),(547,432),(548,420),(549,1139531114798792861),(550,130306826453197),(554,986403780672307293),(559,2176968032515577339926),(560,15052962048396000591900),(562,129208053096635),(564,1139531116342493384),(568,416),(570,428),(571,424),(572,986407080079573106),(574,1441218405239021600),(575,12765628834750780792858),(576,10551929453568162258958),(577,100949106358957323512569887),(578,37783175096033157212422223),(579,32989308600346),(585,129208120270962),(587,15436898419),(588,15705333875),(590,98531328466168114862940166),(597,2176931999320511864846),(599,1040455772025569454),(600,1441184320109936669),(601,517946396431958042),(603,13355924648408021327914),(608,1072090530620873365907048841248),(609,4243215057748501389391),(612,76473598062703732787036274),(615,128658296430691),(616,166029410254886),(617,75264635318065311360942248),(618,70730646787462470421659686),(625,6287836686234260446678971253514258),(636,7708226811039945298471771345322041),(637,7383589410300383433029353218596896),(645,8671010163818981802098),(646,113811198836895),(647,896344759403363214935930593387),(648,97863179329587),(651,93469629595694),(653,134705409581170),(654,17594266632214),(655,134155586912370),(656,134155586650226),(657,134154512908402),(658,124258908258418),(664,1135036313881780394),(665,114859759342613425759518780),(666,86441553765684210439544854),(667,931043344219167655751412285492),(668,162181455118376),(669,1139547610090455154),(670,136905641074802),(671,136905640812658),(672,409860003831472150),(673,9335110974215340597362),(674,68726725247035),(675,413),(678,2213825487468602114080),(679,1360145915297783822),(680,517964540790104090),(682,27506272499040244306853919),(685,175925887361056),(686,3383355),(687,503678055741790088286143465109240276279323),(688,1121524412870746278),(693,37783175023969513712836634),(694,34760639186070445586989094),(698,563016481593188412),(699,68723436568618),(701,517972787932479526),(702,544759209075239204665674637457),(703,1139531115805253786),(704,63779392733266),(707,26105495558),(708,14698537102),(709,26373931014),(710,26642366470),(711,213308745809960),(712,486447589735653418),(713,27179237382),(714,27447672838),(715,224853617901608),(716,1896072624640409638),(717,120409074057391),(718,3514655),(719,3547451),(720,37782879880570134554337340),(721,13208413755560050876454),(722,68723436412945),(723,819742001720664094),(725,846778493180615152771462119430),(726,1445740694684819470),(728,1441220608355901472),(729,127008023109647),(730,986405979695562867),(731,3547423),(734,111230326025554212321706032),(735,218256548134952),(736,220455571390504),(737,3187043),(738,3187015),(739,113811198918822),(740,3186983),(741,11807033199947459985440),(743,3186987),(744,3910943956098768789544),(746,1135036313881903276),(749,463901001410535438),(750,3547439),(751,282266651374322594358569009170),(754,126456051392551),(755,10551947455322220896270),(756,3449143),(759,3547447),(760,3383611),(761,32989308665882),(762,13208332681418425950255),(763,66528238952536),(764,10551929453568162258970),(768,747805852612901954708832616486),(769,235859405758615),(770,3547457),(771,6125438744705404038538038238920710),(772,10551893420373029634070),(773,3252597),(774,218258695880776),(775,36272091640008665385730100),(776,2176927492972508094490),(777,3285347),(779,3318087),(782,1693419987324829721),(784,3481935),(785,3514703),(786,3357699280217553043462),(788,3449175),(789,3514711),(792,1630371791766306890),(793,68727262109773),(794,27381104719),(795,563016481593065532),(796,3514715),(797,463919145969901590),(801,396364600662482975),(802,120410617757883),(803,1824024375511933004),(804,409871001766641678),(807,3449191),(808,11585073225236054728730),(809,990894732963119137),(811,36271648864101102147436584),(812,2974017),(813,267427390608980068933149515790),(814,1058472918575865970),(815,100617193595030),(817,1017933926738837618),(821,3481969),(822,2072696),(823,100065759387671),(824,3416435),(825,3449203),(826,113808983547975),(827,4026925088),(828,1418702609883955260),(832,8043708259925788049435),(834,10470006845),(835,66524144861216),(837,11585118260681968443421),(838,36573880323514957748928556),(840,69953138594112420575669741950050074664),(841,623996741834566266351730892914),(843,26391433527334),(844,120408268603551),(845,481918149437308975),(846,68723436544032),(847,1032495794575179479080858001434),(848,1441182120482701337),(849,138551015891005),(850,11585118278274758623263),(853,136351187067000),(856,16912711741),(860,990903529056141345),(861,13892845727),(862,66527366414392),(864,6368961373794408245402899765927982),(870,136349642858551),(873,7453272829182474403985),(874,1116992773615460380),(875,1062978720179241074),(876,4026916896),(880,517946946456313882),(891,986406529451376754),(892,1017928977057505394),(893,1139513522344231066),(894,9298276030116244635762),(895,3506223),(897,1058448729051447410),(898,1121511768218574962),(899,6125540256393235927987932551790632),(900,1058473471284658290),(901,9298276030116714438770),(908,136351656902713),(917,104576031409769848825667615),(920,1135035762783133774),(923,8043744286519219970071),(927,8458388797232750554108603306311706),(932,1121530463204606041),(936,503638508511097502809358146676074482122792),(942,986407080079966322),(944,129207784661199),(945,15839617231),(946,16644882537),(947,120407261962385),(948,10551947470165694996502),(949,113813010899089),(950,5608355190593370316832),(951,7563957791726800871560),(952,102260688543771),(953,124259109585010),(954,119311441690777),(955,3383599),(956,66527433523256),(957,1693419988130259032),(958,6125540257300004097690147737665578),(959,1441278886632980512),(960,4206118888923669422086),(961,8523377665534265466995),(962,96768432914478),(963,175925887434799),(964,1441184320109928477),(965,3088695),(966,13893189647),(967,3099395317540793450536),(968,26297162157928485549760526),(969,3481959),(970,8338914727845095194738),(971,127008023109834),(972,8670960626972464095346),(973,13873086517063852032056),(974,15503909071),(975,8117414156033902870561),(976,138554371711148),(977,1695899),(978,2213875027614258954266),(979,1058448728514674830),(980,1693489814769680500),(981,846779546565165170),(982,175925618925600),(983,3758489632),(984,103370795438902506085302294),(985,1116992773749678110),(986,103366643679391),(987,56826191963904516446953612),(988,12618090908207934595091),(989,109412398843077560908603439),(990,11142315338119512449038),(991,10604380193),(992,968374535870169230),(993,1396182408629731366),(994,1441220604195176496),(995,4612167954169078341664),(996,127005875372078),(997,2629947),(998,4206118888374182133792),(999,191870416814152),(1000,3431499767861029175324),(1001,1044962122311065775),(1002,968361891486441617),(1003,932341340871843994),(1004,146093548989188213655050772486),(1005,1116994974383554617),(1006,968376734893449369),(1007,3416379),(1008,3481903),(1009,8080516178031825715357),(1010,20065697798),(1011,1612398074918617126),(1012,119311441510457),(1013,1441218403963764753),(1014,11745468561),(1016,3416445),(1017,16644489273),(1018,113810192195741),(1019,213310893555784),(1020,224308023312483),(1021,2914851306263915266079),(1022,1017933926738862194),(1023,986391134678106271),(1024,12617998514),(1025,968376736504078450),(1026,12550758446),(1027,11806479223651947700256),(1028,8670811988390866919538),(1029,96217939001494),(1030,837770147146154099),(1031,1062978718233223343),(1032,792356586586802898517040226336),(1034,3416411),(1035,127008023109774),(1037,12618036865563303231567),(1038,129204361732241),(1039,96719895388848961844674590),(1040,1612355193964904486),(1041,8633787858466026315806),(1042,986406527706718322),(1043,129205234262175),(1044,138553096110173),(1045,1121520564580032626),(1046,130868396936808676827742222),(1047,120410080493651),(1048,8486484158686758821927),(1049,68727262240828),(1050,113260301246479),(1051,846779546095444138),(1052,1058473471284396146),(1053,2176963526717732093958),(1054,234211372563578886),(1055,32340684347767820887670790),(1056,1612380482732572742),(1058,11437499272096421175318),(1059,1040449725651321031),(1060,4612172457768638611488),(1061,9150639005139001606187),(1062,10671579194),(1063,824246703410593945),(1064,842273197621723251),(1065,15772434587),(1066,129207314800782),(1067,15772434575),(1068,96723216208173269390852128),(1069,1135011021960126620),(1071,2029367053930090143766),(1072,1035946125889749142),(1073,3481963),(1074,103915594293390),(1075,96218677321870),(1076,109411771653779054783848495),(1077,3416427),(1078,101716571013289),(1079,129204025663563),(1080,111834161457776018038775858),(1081,1099002568590942322),(1082,1711436585058926652),(1083,1099002566443196530),(1084,1058442131243597990),(1085,1687696),(1086,118211594494102),(1087,842274297670320242),(1088,124258907758706),(1089,31435871654542306642878486),(1090,129204361674911),(1092,1121511768487010418),(1093,1135043461982617789),(1094,87971601793169),(1095,986406528176349298),(1096,842273747041992818),(1097,1103503417425625244),(1098,119311374598343),(1099,1017928976990388338),(1100,129207314800838),(1101,120410617782426),(1102,58830449360938),(1103,986406526230118514),(1104,1015928),(1105,111834013960417611940257874),(1106,129205167079583),(1107,9298194954321929101383),(1108,11806974655902626807840),(1109,14765744338),(1110,986391685037965471),(1111,7505387856700126030729720984199195),(1112,1040449725517127830),(1113,1139539913509396685),(1114,788217356233130129),(1115,1121520564311597170),(1116,563016480049397819),(1117,1017933376915914866),(1118,1058472919582457970),(1119,720662261774008456),(1120,126455716888743),(1121,6973707030560253460595),(1122,914318695018365064),(1123,63779392602162),(1124,113810125045910),(1125,8486322015906839584791),(1126,87421510402081),(1127,71334740847990244883177612),(1128,1058466323385000050),(1129,224858516987944),(1130,9150643533478245032050),(1131,8486475169637500305608),(1133,3210111814629971255314),(1134,138554237534383),(1135,4026990640),(1136,1612355193965133894),(1137,3910943957748170448936),(1138,8523413677836462268531),(1139,1121523315976364201),(1140,103366643867762),(1141,4026990624),(1142,15772434639),(1143,6368939076971017257972522568499240),(1144,11437373171306787553299),(1145,117276946601783268303298598),(1146,12765561280205473407007),(1147,1058466873409683661),(1148,481917599077490714),(1149,8670811987840037240947),(1150,11437373169657520209951),(1151,1441220603389673501),(1152,15839617250),(1153,118209782218911),(1154,990912328102273183),(1155,127008023109791),(1156,842273197286178931),(1157,22750052358),(1158,391221394537554136215129939994),(1159,299615945996093090830559313938),(1160,119861331779699),(1161,8671005645374336917646),(1162,3758481440),(1163,8634112154473641828406),(1164,1121520566325100658),(1166,98967926202513),(1167,139103053611165),(1168,1711436585663029340),(1169,95667175751712),(1170,824258249557745814),(1171,8154429267762761384050),(1172,931043344219167655751412547668),(1173,1139539913844678770),(1174,972895730301067417),(1175,129207382007965),(1176,12765664862997775466522),(1177,257522661221303457866307723295),(1178,127008761258150),(1179,136901614207129),(1180,108203325485547936780312655),(1181,968391028141899890),(1182,1058472368484507807),(1184,1139513522344231071),(1185,129205234262173),(1186,1711436585663037499),(1187,2029358041783033077782),(1188,1845914700889494800027447644577810),(1189,481918149437284378),(1190,2140056526672053501995),(1191,96217939026070),(1192,517973337956999210),(1193,120960977158219),(1194,7261682063565781206096727329161263),(1195,121510733349021),(1196,8560329705972183711912),(1197,990463861641951598581708652594),(1198,13892935822),(1199,136903762043084),(1200,136903761952921),(1201,1441220604195176480),(1202,1441220604195110944),(1203,14462706747891402465286),(1204,517946396499173398),(1205,2140056525022651834408),(1206,103367400792108542871592982),(1207,4612167936026800947247),(1208,65288746528717261354746001),(1209,129758144053347),(1210,4243233054552609906714),(1211,10551893411576601034759),(1213,87971601817742),(1214,225331384349031170608812253199),(1215,14020088512500852293692),(1216,1121523314097250473),(1217,27447951409),(1218,563013182521401386),(1219,13893156879),(1220,121510599155912),(1221,15772278929),(1222,517963990832963606),(1223,86441553801713007995387935),(1224,134155586125907),(1225,113812742193227),(1226,129208120107122),(1227,8043618185727237677083),(1228,119857236893723),(1229,47834259308566),(1230,767611684168065468537604784168),(1231,824246703410585742),(1232,932333094467453073),(1233,103366643785885),(1234,10470228001),(1235,3910984495093021761576),(1236,130872971697813208642543630),(1237,10671595665),(1238,1058448728716075162),(1239,4612226513062016286752),(1240,7896026206101379940494),(1241,1058442131310518414),(1243,56523739202121217682391154),(1244,103916399558813),(1245,1842004685268148230),(1246,247724370401951767),(1247,1824007878944710662),(1248,3758350353),(1249,102816485294234),(1250,1139531114798727325),(1251,113812741644303),(1252,1058449279075868826),(1253,119861331804371),(1254,1035927981598785678),(1255,124807925784691),(1256,684594975874670642),(1257,1342132619454136363),(1258,1040428282691272873),(1259,522480784801194034),(1260,164380478373928),(1261,1139539913509036205),(1262,842273747042017394),(1263,1121523865061097589),(1264,87421509443607),(1265,13356577745130109165642),(1266,91268994965550),(1267,199018786078797),(1268,11812593819),(1269,842269349196808334),(1270,932353976664580118),(1271,1035941726299537454),(1272,96218408771726),(1273,1612345298024603689),(1274,68312352552513622515048562),(1275,1040432681274695830),(1276,11437499272096421175334),(1277,14698537115),(1280,129204428857489),(1281,1053929182612791326),(1283,102816149790865),(1284,120960977551517),(1285,1657391190574424112),(1286,1657391190574424111),(1287,11585037196439035723823),(1288,13355929156955920621615),(1289,9298145418030335230108),(1290,1121523315976298665),(1291,1121524412602171542),(1292,1040455772025569327),(1293,117657945710681),(1294,136349643120727),(1295,136353804386393),(1296,11812593830),(1297,129207784546347),(1298,85772108693537),(1299,7600878300365559554063),(1301,1117019716348870822),(1302,1053967119656853683),(1304,64080595431817482507239564),(1306,968375087236792473),(1307,11437373169657520111647),(1308,842273747646120104),(1309,562983491613319208),(1312,6899906535768945041562),(1313,139100906021032),(1314,111829881547431942942285874),(1315,1117019716348993711),(1316,1040432681274720431),(1317,1695915),(1319,16913350765),(1320,136901614297260),(1322,8634112156672665083962),(1324,34456525915544702910005271),(1326,119860592730187),(1327,118761685925911),(1328,69518842685763405895426071),(1329,109415424419900207481585771),(1333,10604478497),(1334,8486434619096563007647),(1336,91277847448039477437923375),(1338,1932087675817869326),(1341,6420241644757493858444),(1342,3408030),(1343,9298226494914899878030),(1345,1950125162796302374),(1348,129207784661167),(1350,126454239903822),(1352,11437526291494759424041),(1354,6863017558368784269427),(1355,113810192195729),(1360,129207784308911),(1362,14698537135),(1364,138550947733536),(1367,213858702843927),(1368,224307486441571),(1369,1751932692720738310),(1371,11409670193),(1372,61479310120983581885907971940762877992),(1373,13355924648405873582125),(1374,1823983689688825871),(1376,129206173704365),(1379,1040449725315539089),(1381,96768164479022),(1382,3288653839),(1383,968374535870193809),(1384,108202661326189092844003375),(1385,1747427995192492072),(1386,846853145309220564801958363154),(1388,12550791327),(1389,1819487788522111016),(1390,842269349196734606),(1392,824254950418817166),(1393,3357573164031870754841),(1394,3911128621277757194246),(1395,129758144454826),(1396,68723436552224),(1397,968370137823649937),(1398,100615380738087),(1399,12322780866295170981919),(1402,12027736552154121953286),(1403,932333094333194376),(1404,6235720156976579199116),(1406,770203506942509192),(1408,720655664368648241),(1409,71334740847996841953042572),(1410,66196547657538609962229900),(1411,9150625516330956480680),(1413,10604445729),(1414,1117005969499996217),(1415,75263491412736369298186390),(1416,111829881506892948957519927),(1418,98967926169768),(1419,108203104088588605979025455),(1421,708177872841491411418101317646),(1422,7600896314764337471503),(1424,9298140900131283918875),(1426,129207784521915),(1427,1657463217041768495),(1431,1121515617918369943),(1432,15772278943),(1433,109412029908202684592807978),(1435,15772278959),(1437,15975362285431414972430),(1440,120410080870557),(1441,139100771704989),(1442,1139531116342124698),(1445,11585361481450796834863),(1446,202317388120111),(1448,1058470167984726170),(1449,88521357631504),(1450,138553297944777),(1452,10201727009),(1453,87421711745057),(1454,118208171581473),(1457,86867525984283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d4216836b074d 0x1e8c092806706f2 0x9ec3f4803c80cf 0x1c0449186ed0e8a) (w 0x201c3ab403d8e26 0x4963ac87170e4a 0x6be2c4805903f1 0x162402c804f0079)) (q (w 0x2a9424b88ed035e 0x1e5c03383790dee 0xde422b83bb06f2 0x13e2ee8446807b) (w 0xe9c19187910e25 0x1ce40d785890076 0x115c1dd803d00ce 0x162402c86ed06f2))) (q (q (w 0xf4c228403d93f6 0x13640db819480cf 0x111a0cac363096e 0x21040f4400b8016) (w 0x2a240d581af8912 0x6bc46e41f58076 0x149c4c841af8356 0x147215dc77b1036)) (q (w 0x225a1b5c5f304ba 0x258406043918926 0xc2c15940c18542 0x111c2f4859f108a) (w 0x111a150c21b0892 0x15b44a843a58bde 0x10b605480be874f 0x113e1958a7508e9)))) (q (q (q (w 0x27da25bc1ab15cd 0x1f2c23e42438486 0xcbc1d1456d8ca2 0x162c04c45898086) (w 0xc043b480430133 0x199e10287be8603 0x9a2344c07d0641 0x213444646a78bde)) (q (w 0x1a9c22346a9854e 0x162c30a46a78bca 0x3c3b787748c2b 0x1d7e55782268da3) (w 0x1d7a3b4c5e50d2d 0x53c0aa858f1566 0x17740eb81d9031a 0xdd4560475f888e))) (q (q (w 0x1e464ab87988edf 0x1d1c3908b3b088d 0x1064488841a8f33 0x1fbe1d083ee8f97) (w 0x2c5237ec4950df9 0x204e0f381e902fe 0x1c0240cca0914d5 0x1b4c11f830f0ebe)) (q (w 0x4140c5857112d2 0x17cc2bb868f020e 0x1bb4169821b0aba 0x8fe3df872114d6) (w 0x7ac27387990e01 0x6f40e2803b009a 0x25c40a5806500da 0x8fc389809f0172))))) (q (q (q (q (w 0x11ac3ba84590246 0x2c2c4ab8011005a 0x206401e89270f7e 0x1d3205cca6b01ba) (w 0x29ac05c80dd0afe 0x3f403d82f28173 0x28c20dec02d0276 0xb40118373160a)) (q (w 0x1efc5358b0b0246 0x2e653580b901ba 0xa8c091876716b1 0x464097423f8172) (w 0x2e4091823f134a 0x76205cc0b901c6 0x46622385dd1602 0x4ba11fc2e10dc1))) (q (q (w 0x2d7409189a50faa 0xb8616986368547 0x25a21b9c1f712dd 0x52a235c6e10616) (w 0x4ea178c2f105de 0xf3c20a457f80fa 0xd6c0fc83ac879f 0x1d7e23a863911ea)) (q (w 0x1d9e13d8a350fe5 0x2adc3eac0550e01 0x62c3b388df0f0e 0x17ec2f984870422) (w 0xf841dc48198a8e 0x142435e83890696 0x1d9440c830d0616 0x151c33480610732)))) (q (q (q (w 0x1d2c3df80cf0ebe 0x1cec39086ed0e8a 0xa8c58582a30172 0x20661518b0a8ebf) (w 0x2512420c04d0e01 0x125c48048438a52 0x1a3c3a6884309d6 0x2136390874b0a8e)) (q (w 0x85c34687670aa5 0x121428a83c10422 0x1d1c24584f309ea 0x1d2c2948a7d0ce2) (w 0x1d2c3478843109a 0x1d142a386830e9a 0x2e439d875f0e5a 0x85e15188190e42))) (q (q (w 0x1454296852b0f1d 0x24b4389821b02a6 0x13c44708323064e 0x1124327848b09de) (w 0x54e245836309b2 0xf8c21283190c59 0xecc1da86bd0aa6 0x24042758a0b061e)) (q (w 0xfec25d81530e8e 0x1d2c39d84970156 0x21ac2a386830cd2 0x1cb43a28a7d0ce2) (w 0xa8c3af88190e42 0x247403441538172 0x2c0c1cb82ef0046 0x13640c984eb0e02)))))) (q (q (q (q (q (w 0x1d1c24583631666 0x1cb439d87210246 0xe653587bf0072 0x247c01c84fd1201) (w 0x85c0a9842f0eea 0x29ac3a28a7d10d6 0x1d7c15180b9092e 0x13f42c240399032)) (q (w 0x1bb20a9c375072e 0x1dd40a987470e56 0x1efc01684750c72 0x52c01b81bc82a7) (w 0x19405d817f003e 0xd041a980bf00da 0x21841dd81530832 0x1cec390806f0246))) (q (q (w 0x2064016872d0172 0x1efc01c8a6b0ebe 0x176c38040378546 0x1940f5891d0076) (w 0xb403d80ad00da 0x1bb41ce822682a7 0x18e439d83bb07de 0x2d446b421788ea)) (q (w 0x7c0328011042e 0x1c4c0a980f90186 0xb401b8083013e 0x48c3df872d0e8a) (w 0x2e403782a314d6 0xde3af88190072 0x4ec179801f00d1 0x1c4a01cc02d0032)))) (q (q (q (w 0x2d6091809f02a6 0x1b4032801f0379 0x2d420c4153805a 0x7e400f834101f2) (w 0x4401684310e8a 0x2c2c535858302a6 0xa8c09180370f7e 0x7a41048038816b)) (q (w 0x24b420c816d015a 0x6f43d180250682 0x3c00880b500d2 0x2c2c21880b902a6) (w 0x1efc535802d0b06 0x2d61518123006e 0x3c1f980b309a5 0xc457b832103ca))) (q (q (w 0x2e405a8b5501de 0x2c2c21887bf14d6 0xdc2c182a30246 0x1d3431b874a806f) (w 0x9241a8880c8167 0x1c4c04f892d053a 0x116439080b30dc2 0x1e740378783123e)) (q (w 0xa8c53580370172 0x1c84169873b019e 0x1bc3c1891f0e9a 0x29ac01b80b90f3a) (w 0x2ce15186ed0546 0x6412582f10071 0x105c1ec807d017a 0x2e4091809f12e2))))) (q (q (q (q (w 0x2cc15187bf14d6 0x30c16586e08073 0x3f205ac0f90032 0x8c00f83970af2) (w 0x105c056806502a6 0x48c03e83d90642 0xa8c3df8a6b005a 0xdc05c87830166)) (q (w 0x48c01c8713016a 0x29ac01687210172 0xe605982a30f7e 0xe5a05ac3f9079d) (w 0x2f405a832114fe 0xbc40a582530496 0x22f400780110386 0x7c012806500d2))) (q (q (w 0x48c07c86b90032 0x29ac01680370172 0xe405982a30f7e 0x1c0445e87988033) (w 0x247401d80230042 0x2b4036806503d6 0x1efc01680370246 0x29ac00c807b0072)) (q (w 0x5fc05f40398546 0x233a056c00f00da 0xbc40a582f3038e 0x106419d8321015a) (w 0xb401b81230072 0x1f403d80b30f7e 0xe61518a6b0032 0x52c19081c51605)))) (q (q (q (w 0x194034800f0022 0x1f401c879f003e 0xb4059801900f6 0xa8c0918a6b0f7e) (w 0x40400f80b68033 0x1efc53581230f3e 0x1d34170806e8073 0x11644c4891f0f2e)) (q (w 0x1c8421780370072 0xb4218874b0172 0xa8c00c87bf14d6 0x247c4bf874c8073) (w 0x1d1a034ca6b08b2 0x6f427584fd10d2 0x1fc403483970afa 0x1c840918a7d10d6))) (q (q (w 0x1a63df8a6b005a 0x1d1c27581eb0cb5 0x1bc45e83970afa 0x7c396870100d2) (w 0x7e40118021009a 0x1cec39080370076 0x10ac21783210172 0x29ac01684310e96)) (q (w 0xb2c15180190f7e 0xbc42c240378072 0xe401b8065001e 0x10c453587bf005a) (w 0x2c2c15181230032 0x8c45f40198546 0x19c37b89570022 0x29ac585812301be))))))) (q (q (q (q (q (q (w 0x3f2008c0190f7e 0x36c4c5802d00de 0x46201bc0190246 0x1c0401d874502ae) (w 0x48c369802b117a 0x23143df8a6b005a 0xba4172814b001e 0x445858123006e)) (q (w 0x1c4c0d687bf005a 0x6453580db0e06 0xd6419d8744806f 0x60c3ba83210bb6) (w 0x48c036839703d6 0x1b4c38089dd0e26 0x3c329807d0076 0x1e7c17482e50296))) (q (q (w 0x4401581f900de 0x64535802d01b6 0xdc28087bf1616 0x1bc3cf82ed05d2) (w 0x36c008802b03f2 0x29ac00c87bf005a 0x1ec17280f68057 0x8457c814a806f)) (q (w 0x1efc01680370342 0x645858a6b01b6 0xcdc19040398246 0xd4037807d003a) (w 0x52c17480fd01ee 0xe4015802315f2 0x4406d802d006e 0x29ac58580190246)))) (q (q (q (w 0xba44d140118f7e 0x6200eca6b0032 0x197c368402b858a 0x29ac3df8123013e) (w 0x1fa420540359616 0x10c43a58035083a 0x2c2c00e814b0022 0x29ac00c82ed0e9a)) (q (w 0x36c4848010806b 0x25c2008c01914d6 0x740a58011013e 0xd40918b0b0f7e) (w 0x29ac06d80370056 0x2bf409180191616 0x36c01b814b001e 0x29ac58580190246))) (q (q (w 0x1efc016801d0f7e 0x1aa4097400f94d6 0x4600c800f0246 0x3c00887dd16b5) (w 0xa0c11a400f8032 0x660fb800a8023 0x7620c840d0835 0xae13f85990891)) (q (w 0x23cc0c6825b0565 0xc2c41680450b1e 0x1774187828104fa 0x163430d8368806b) (w 0x1fdc2e28334806f 0x116066851c8073 0x19600380090af5 0x752034c21b04d1))))) (q (q (q (q (w 0x23aa036c17302e2 0x27ac380406f84f6 0x2ce4c08700815b 0x9a405ac2110a21) (w 0x1df205bc15715a2 0x11b436d40b9859e 0x3be1c78700817b 0x1c0207cc1370e01)) (q (w 0xba40cd40fd8352 0x19743804101936e 0x54e1e88918826f 0x15ba0b6c8a90e01) (w 0x164c2e6417f949e 0x1dc439d418382ba 0x68618486c08337 0x1a20d4c8e5160d))) (q (q (w 0x6844b14069812a 0x1f7c2a385fb15d2 0x263c39441a188e2 0x6820dec7430e36) (w 0x66c2fc41c58d3a 0x1ce423a859d0e26 0x79640989f6838f 0x1d1c0f4c2d3135d)) (q (w 0x8140cf42178e9a 0x8d60ef8278833f 0x1932124c5391339 0x762125c4910b2a) (w 0xb4c4a5425383ee 0x59c12181e484ff 0x4b6149812c83cb 0x43c041803b03c9)))) (q (q (q (w 0x90e23a859d0a3a 0xb4c46f896704cd 0x2544bb87f30b16 0x111c2f780cf0e26) (w 0x167453e8815053e 0x1ce408184750c56 0x84445d42a3801e 0x254063873885c3)) (q (w 0x2b9449842ef8106 0x205c39c8551011a 0xcc31c803b0082 0xbc606784750a82) (w 0x1cd2179c79d0e71 0x1c74399870f100e 0xcd62d980328633 0x7ec3f582cf15b5))) (q (q (w 0x1c020fdc5870b26 0x1cb419dc32d0486 0xd06390873b019e 0x8041a8caaf0b1d) (w 0x1f621acc2cf059a 0x24401986870402 0x86c2b68265059e 0x33c38987f30e96)) (q (w 0x99639d83410e42 0x1df21b4c4e104a1 0xbc414682cf0326 0x1c043d6855b03ee) (w 0x111c12186050bba 0x33c12c83990936 0x1cec39082650e96 0x9943ce81c685e3)))))) (q (q (q (q (q (w 0x20c13a41c785e2 0x1c0441a860903b2 0xc3c2f982111492 0x1774081827b0616) (w 0x266a132c4470b6e 0x228c1df808311b6 0x3c39c81a90912 0x1654558851884eb)) (q (w 0x1e1c0eb80930552 0x1c0441a81f70c12 0x126c081826504ea 0x16dc2ee86050e72) (w 0x11aa132c00f088e 0xd741328713012a 0x19c414f83ef0e56 0x15442db862b0c72))) (q (q (w 0xf0c223847514fa 0x1cb4390873b0336 0x71c00787390206 0x18f4004858684cb) (w 0x118c10f899b0226 0x4c41df85190106 0x16dc0d484891146 0x18e41f78383088e)) (q (w 0x33c2a883c308ea 0x2420f803884eb 0x266c4c68113068e 0xe0c22385b70c12) (w 0xf0c23a863907de 0x1ef41b340398aa2 0xe40848093011a 0x9d41c1870103ee)))) (q (q (q (w 0x177431c867107de 0x111c23a8a7d0aa2 0xf0c093849b0206 0x1c841cc800f0e72) (w 0x1543d840398e96 0x17b4380835b0c56 0x564422830307de 0xe438987f3012a)) (q (w 0x1cec3df819b0786 0x1ce408187210e96 0xe613281c7001e 0x1eba0acc1e50e01) (w 0x1fcc38988eb06b2 0x1cec1a087210a82 0x1d2c148883c838f 0x20c0638739011a))) (q (q (w 0x150411d82cf0082 0x1c0448a86d90066 0x57a132c72111aa 0x1a5c03682cf059a) (w 0x1dfc3d682b903ee 0x17742cf87011096 0x1d5c22382430c0a 0x1b606782590936)) (q (w 0x205c39c808d1079 0xa3414882cf0076 0x7dc25580410a82 0x90c38089150db2) (w 0x99439080cf00da 0x1b639d81c70072 0xb5439c823711f9 0x1dac02a835b102e))))) (q (q (q (q (w 0x17bc0fe82010d5e 0x1a1c47589c10e02 0x1c343ed83f5088e 0x1b40e380390e4e) (w 0x1c4c04a8540846f 0x1b40e383350e72 0x2b1c3594237846e 0x117c4e087010e6e)) (q (w 0x1d04388828507ea 0x71c03682370e3e 0x71e0a6850a80db 0x11c22385dd03b2) (w 0x2354396870103ee 0x1ec09d4237801e 0x79c128891d004a 0x1c0412681670076))) (q (q (w 0xd8c486872b08b2 0x2c2c3df8747034e 0x3c39c81030e5a 0x4ee23a8639019e) (w 0xb405282450f6d 0x9440f2891d004a 0x134052c16703ce 0x1c8411b813a83cb)) (q (w 0x1b401c810314d6 0x71c51b413b8e76 0xe43f984470bde 0x1b400787390e26) (w 0x118c247838a838f 0x16541ee864b0c82 0x25dc39582a30b26 0x1d1c0d3829f0a6a)))) (q (q (q (w 0x3ac39687210336 0x1ce4389809514d6 0x18e431584470b6e 0x40c53e886b08ea) (w 0x71c01c849b001e 0x4ee39d806d0276 0x3c18582e10be5 0x24d43448184838f)) (q (w 0x6161aa84931072 0x52c0c584ff0dad 0x150c0a6816509a2 0x1f140c2874d03cf) (w 0x18142ee81c70062 0x66c38081f7088e 0x235458587210f7e 0x40c53581230926))) (q (q (w 0x61609d806d0072 0xee202ac0550149 0x1de42778421083e 0xb340af84c703e6) (w 0x252c308830b059e 0x154380819311f2 0x66c3a385470cd2 0x126c390874b0f7e)) (q (w 0x29ac00787390246 0x1b409580390206 0x61409d82590732 0x2960e580488073) (w 0x1e1c0a782cf1075 0x28dc00380a50e02 0x104430285ef0432 0x66c3f98227088e)))))))) (q (q (q (q (q (q (q (w 0x1c4c04a812b0e42 0xe41cc800f0e72 0x1c6a01cc06d0276 0x6a2036cae90d0e) (w 0xec023870106d2 0x57e0d487008277 0x146409d84890032 0x2d1423683bb08a6)) (q (w 0x30c155874d0db6 0x1dfc19d82d305a2 0x92209dc55d0bf6 0x61616782cd0402) (w 0x86c1fa847d0ff6 0x19c409d87130fe6 0x111c53e85fb0bde 0x1c843a5872d0aba))) (q (q (w 0x4ee01c849b0206 0x7f410080430fb1 0x23aa0e3c7fb080a 0x11c00c42378fe6) (w 0x93646a8701048b 0x93438982ef038d 0xf4396813b0e42 0x9ec3d7413b8072)) (q (w 0x9961e88390849b 0x11b41a288b90e99 0x24bc535845912ae 0x29ac3a587210072) (w 0x25a209dc13b0206 0x9d638987f3012a 0x1c04151c8350031 0x4ec24c81030352)))) (q (q (q (w 0x6160c2847c8573 0x1fcc1fa86870436 0x17a43a587210e26 0xae42a384490bf6) (w 0x9d439c42b98936 0x1e6213ac00f0e42 0x1c0402382f183ee 0xae439682750352)) (q (w 0xe401e813b0932 0xb441b587888353 0x9d62a385fb018a 0xab423689531139) (w 0x30c062877f0db6 0x12242a382430bf6 0xa8a121c747148e 0x90c2c242a38206))) (q (q (w 0xe439082a30e02 0x20d417842438276 0x29ac3df81e50e02 0x40c1218123001e) (w 0x24408641e58276 0xab6166883c8487 0x1fec0e3835911d5 0x1c8439687130fe6)) (q (w 0x131c29b42b983ca 0x25dc2ca883b0cfe 0x151c34182cf0556 0x84c10c84750b3a) (w 0x1e1c0ae42f18822 0x163c31385c90002 0x237c0fe82011306 0x11d431585470bf6))))) (q (q (q (q (w 0x416982f08003 0x10442f48213146e 0x1c4c04a87f30892 0x3c39c87210e5a) (w 0x10ec24d81e50572 0xf43a581a90072 0x91439940018072 0x40c58e80188073)) (q (w 0x11c34e873482bb 0x69e0d3873a8353 0x30c062855f0db5 0xf0c15f881a83cb) (w 0xf9c39c42b9811a 0x150402180830572 0x1d2c3a2872d0066 0x11d431c862b0e76))) (q (q (w 0x93413b42b98002 0xc8c410814d159a 0xec224864f003a 0x10040468ae4849b) (w 0x1742178c0050aa2 0xfd429681fd0402 0x1c4c3d486870966 0x20c1788739049a)) (q (w 0x1d2c3a280330a82 0xae41cc873b0336 0x151c23a86830c72 0xae639084d70002) (w 0xd6c4cd810b089d 0x11b45a284530776 0xcac06180c50db6 0x1c0424b8a888217)))) (q (q (q (w 0xf400082b90546 0xf043fb42b98572 0xc9c1c582d50b0e 0x1cb40d38a5d0e56) (w 0x1d1c39d84750c72 0x168c191800d130e 0x1d2c3a288e10066 0x1cec0cd87470e42)) (q (w 0x21ac224864f099e 0x415c810314fa 0xa141fa818485e3 0x17ec38a821b0d0e) (w 0x61622485e90a8e 0xf4181c39f0e59 0x1d140f288e1021e 0x133c3a387210e96))) (q (q (w 0x193c339886b05e2 0x11d42248a7d0b3a 0x79600081030572 0x136a0f6caaf03d9) (w 0x1e3a0c8c19109ea 0xb5c0b9838b07ba 0x23ac31b85b104aa 0x1a0c347864f10d6)) (q (w 0xb4c57485810bf6 0x14a42ae844914fa 0x1c843a587450e9a 0x79415c84cf0e8e) (w 0xe520f2c0010206 0xa441848a0b0376 0x237438041bb851a 0xae6500870084ab)))))) (q (q (q (q (q (w 0xb5e36c81bb1229 0x2d1436d42f18e02 0x1c4c04a845e864f 0xf439643358fe6) (w 0x43a2810b0677 0xc9c0f283d30e72 0x66c39080c3018a 0x19fc29b410b8e9a)) (q (w 0x7f43ec43278b2e 0xc821a0c7fb0402 0x2abc158435986da 0xac628e84471382) (w 0x1cb41dd839d07dd 0x11d431c88610e76 0xd3c079810f0106 0xc1613d830486cf))) (q (q (w 0xd9e085800106cd 0x1cb4195824b11c1 0x112432784d70e8a 0xda628e808d0126) (w 0x1cec39583ff0575 0x12543a387450e5a 0x1a0c315863906d2 0x1ce42a384750a3a)) (q (w 0x1d2c0f2800106ce 0xd021b3c10b0e42 0x9343a2436d800a 0x8a4492438b8106) (w 0x26cc570814a871f 0x7ec35a838f05e2 0x19a42fd87450d8e 0x20c26b803b0a8e)))) (q (q (q (w 0x1ce40468087000a 0x11d42ce810f0716 0xe6405242f18a3a 0xb34167890e814b) (w 0x1c0436c891511f2 0x9643a381fb014a 0x43c00285470bf6 0x1ce404684750b3a)) (q (w 0x43c1c582f10a3a 0x423a851d0b3a 0x42c390874b03ca 0xac402441fb86ce) (w 0xe640e587130116 0x11d42ce810f000a 0xfd438942b18a3a 0x1ce2158c2b10e02))) (q (q (w 0x7ec15842f1866a 0x1d2c390810b06ce 0x6bc1dd87ee83f7 0x11d431c803b10c2) (w 0xf22158c4490c9e 0x62c55b43359216 0xe2e1e9886086cf 0x227c43e802708d1)) (q (w 0x1474041839587a6 0x1c0419581f4873b 0xda43a980390e66 0x167408784490c9e) (w 0x107c31a403988ea 0x1d140fac2bb0b2a 0xe43a584950e5a 0x1431585470d06))))) (q (q (q (q (w 0x23423a859d021e 0xf428e839d0e72 0xe3c40982768073 0x21c41086cf029a) (w 0x1c041c58739114e 0x1d54224864f0352 0x43c01e803b0106 0x1d6c23a851d0b3a)) (q (w 0x79400087210072 0x1af201cc1fb0216 0x17e438941a9883a 0x7ec1ca87390577) (w 0x11d42ce808303ca 0xda608580390a3a 0x21f424a87910ee9 0x1b3c1e9879508f2))) (q (q (w 0x25404286df0e72 0xda4394871b04ea 0x401c851d0106 0xe60fd810b03ca) (w 0x1aba085c03b06f5 0x27040f587011402 0x27c07487af122a 0x2cdc38041fb849a)) (q (w 0x1c04158810e86d3 0x1474196859d0106 0xe64391871f08ea 0xc1618288ea8563) (w 0x1594158837b85a6 0xac600080390336 0x11d42ce81fb021d 0xdec0cd87230e3a)))) (q (q (q (w 0xe4000819b0562 0x262c35741fb8e96 0x50c0ad89be8563 0x1c7c16f82010f9a) (w 0x201c142847d0e46 0x17ec2d889970d0e 0x8042c7438b8a8e 0x1a1c23e8aaf05be)) (q (w 0x151c2fd85b10e1a 0xa44471438f8072 0xb4c0368963090e 0x16c426b832d071e) (w 0xe2c28e85470bf6 0x40fd81e50e96 0xd621c7c0390aca 0x21436283599276))) (q (q (w 0x20c00e83370e1a 0xa4c0398098810b 0xb4c4b188070be6 0x141c78319010a) (w 0xe2c28e810f0076 0x151c23a85fb0b3a 0x159400083fb03f6 0x2163a581e50072)) (q (w 0xcac0d7c1af0e01 0xec224864f065a 0x7ee23a859d021e 0x1c8c0fd810b0e39) (w 0x159423a859d021e 0x2140cd837b0e72 0x8920fdc0390002 0x17e451b88fd02b6))))))) (q (q (q (q (q (q (w 0x4391870d0fb6 0x2342ef422583ca 0x265c28e85f3090e 0x1b44b188070522) (w 0x16c40fd822505a6 0x11242fd859d0bd2 0x21439c854708ea 0xe42b281e50e96)) (q (w 0x16440fe894c80db 0xe640ae84ed1416 0x16c433487250e46 0x1c7c39385470bf6) (w 0x1c0453186ae810b 0x282c50681eb0406 0x40c042868109da 0x19a439287230e4e))) (q (q (w 0x116c19a40858a8e 0xd8c23f82d507de 0x167408780050c72 0x1c720aec51d08ea) (w 0x43c041815d049a 0x167443580850a3a 0x1c7c392847514fa 0x408187270e46)) (q (w 0xfec0f2806d0072 0xb4c0cd8304810b 0x21601c808502bb 0x10c0fdc5950c69) (w 0x3341b18289089e 0x25ac21c86ae819b 0x1c040fe82010406 0x1a042768a0d1416)))) (q (q (q (w 0x1c7c3348103019a 0x151c2fd87270b62 0x7ee14481fa819b 0x282c38082030149) (w 0x7ec38e84ed141a 0x1474087808d0126 0x1c8c38f8725019a 0x151c33487390e4e)) (q (w 0x21ac0ae84750b3a 0x4081808514fa 0x2042042c06d0072 0x1c42052c997019e) (w 0x1cc00280490602 0x17cc087894b06d6 0x2ac05281ff0a3a 0x1c8416989630e32))) (q (q (w 0x49423a859d07f6 0xe42b285470bf6 0x892036c08500da 0xaea066c7270b62) (w 0x1b439c80cd014a 0x11242fd859d0bd2 0xe4042854708ea 0xe8c1c0803680db)) (q (w 0x119c1be86fc806f 0xa4c47540858dba 0x19c04f80850d8e 0x30c1e9889f0dee) (w 0x27e03c8744810b 0x88c2bb81b30285 0x24c00185930bc2 0x2ba40b98259013e))))) (q (q (q (q (w 0x1cb416988eb051a 0x1ce4065843b007a 0x159406280850e96 0x1b40f2800105a6) (w 0x177a042c0390e42 0x121c0b9828d00e6 0x2ba4475851d0be6 0x21416982590e96)) (q (w 0x21601c81e50e42 0x9d424a88d10da9 0xb4c47587130f2a 0x1b4042872105e2) (w 0xe600081e50072 0x7600e833706b1 0x9dc11481610295 0x24c15f406d84e6))) (q (q (w 0x1674261829f12da 0x21623a86390c56 0x44a04fc98b0f7d 0x18f42c380650126) (w 0x4c41df821f08c6 0x27c3a384cf148a 0x24c41c180850e5a 0x15442ce86390ce6)) (q (w 0x1d1409384750892 0x40c3a587210002 0x66c01c800f0e72 0x107c27c40a58e76) (w 0x21bc2b940cd8842 0x10843124131847a 0x113c08480430c76 0x426007873907de)))) (q (q (q (w 0x206c4cd84211291 0x117422d8109087a 0x18e42ce862b053e 0x3c39c832b08ea) (w 0xd74323892882bb 0x1a0c08d823d077a 0x192c23a86390a8e 0x206a0f2c6130cf6)) (q (w 0xe1c0848647087a 0x18e4315864b03ca 0x796007873908ea 0x11fc1b183870211) (w 0x5741da85328213 0x42424881e505a6 0x1cb419584bb11c2 0x17ec39d800f0e72))) (q (q (w 0x11d431c85470d1e 0x24a2084c4490c9e 0x18fc305860d0842 0x8f41ee838708c6) (w 0x1f3c231415d87de 0x151c341815c83cb 0x20820aec4750c72 0xff40898625000e)) (q (w 0x1dea089c3ff0842 0x44e1dd81131102 0x7ee210841f03c9 0x4441f2832903c9) (w 0x44c08d81fb0ef6 0x12543a3815d06c2 0x1efc09387391316 0x18ac2ce85470d06)))))) (q (q (q (q (q (w 0x3c224864f08ea 0x43a2874b0976 0x282a088c1030072 0x1dec35e8567061e) (w 0x44c21083b88227 0x1fc098874682bb 0x117422d815c8263 0xb4c243818b0262)) (q (w 0x18e408483990222 0x11d433486830d1e 0x4ac00787390a8e 0x43a2873b014a) (w 0xe40cd874b0e42 0x1f441f08112814b 0x19a41da83b31172 0x133a084c5470d06))) (q (q (w 0x49c05e8a6b125e 0xcac224864f11c2 0x3c39c81030e8a 0xeec06e8432817b) (w 0xcac23a862b071a 0x40c535800f0e72 0x24c04681f48223 0x238424480bd0222)) (q (w 0x1a0c39c872d0656 0x193c23a862b0a8e 0x1d2c3a2800f0892 0xf405280390002) (w 0x422046c0a50e9a 0x23419d8745024e 0x29421d87210e96 0x2b5201cc0010072)))) (q (q (q (w 0xdc313861f0c52 0x41408380cb1376 0xde00787390656 0xca046c5830071) (w 0x1cec38981c706da 0xc5a019c7210e5a 0x90a049c2810402 0x1fb415e40a58086)) (q (w 0xdec3a640bd923a 0x66c39080390b06 0x214c11840338066 0x22dc1be81c0820b) (w 0x9ca084c49311ce 0x146410882ab00de 0x43c04188610776 0x19cc23a859d080a))) (q (q (w 0x19e415a41118892 0x114410885270186 0x1d72089c5250a3e 0x20c597840f0646) (w 0x115c44f889b06b6 0x2282095c3d30206 0x151c2fd877f05a6 0x57639080390a92)) (q (w 0x1d3457483671309 0x44401d808d03eb 0x1c045448747099e 0x125c3968033048a) (w 0x2360ae87450e42 0xd7c1df84bd0fa1 0x133c4f18875093e 0xc140628a890e8e))))) (q (q (q (q (w 0x1c042c1874d05a6 0x23439c832b048a 0x112453e864f10d6 0x1d1424b855d0d1e) (w 0xcc21d810302ba 0x23639687210072 0x183c3e882390d15 0x15bc1f283b50766)) (q (w 0x17f42f887f110ea 0x293c169877f0bf6 0x4243a385830e9a 0x1cb4390843b0a92) (w 0x11ec3b787a0818b 0x234441284b71156 0x1340f1411187a6 0x218435a84c104de))) (q (q (w 0x1a540f5820303fa 0x149c22c856f1092 0x293c43986630226 0xf4c12c8111092a) (w 0x160c3a682d3056e 0x16b42ad404d8e42 0x13438088350256 0x40c2c1874d05a6)) (q (w 0x136062872d0e42 0x1b42c1881d042d 0xedc36386b5053a 0x91404180870e02) (w 0x1d14026873900f2 0x1c84396808d018a 0xcc21d80390a92 0x1360d087588067)))) (q (q (q (w 0x43a036c5770ea9 0x167405283411376 0xb3c3ec408788ea 0x24c00c86d90082) (w 0x60a046c5470bf6 0xf3442340a582e2 0x9a2062c4170832 0x86c42280cb014a)) (q (w 0x32e04a82f2814b 0xc82088c32313d9 0x32c2024113868a 0x4ae21b83548197) (w 0x53413482af03b5 0x8c41b88321126a 0x17a404a80c3020e 0x1ce422385dd0892))) (q (q (w 0x20d4113415d801e 0x254081815d0307 0x3c39c84930e02 0x266c19184ae82bb) (w 0x9a410885250776 0x22cc1908935029a 0x25422485e902ba 0x124c00787390e26)) (q (w 0xeec22a415d84ca 0x1014004882083c7 0x1124327809102b6 0x22c30a833283f7) (w 0x20fa0ffc0950122 0x87410a83a70662 0x255413484d5097e 0x1c94386872302ae))))))))) (q (q (q (q (q (q (q (q (w 0x87e224864f0bd2 0x104134878104cd 0x17bc079810d02ae 0x9453642238b6e) (w 0x214c5a840258fae 0x38c1be85b4844b 0x25c05b899a8453 0xcac56888f10496)) (q (w 0x111c2f784d702ae 0x146211ec4490c9e 0x8bc2904243891a 0x5860b08700848b) (w 0x1c020d5c1ab0e01 0x59c38041e183c2 0x15e02b870082cf 0x1c02028c0510e01))) (q (q (w 0x16c38041dd83ba 0x17602e870080b7 0x1c020b1c1630e01 0x8143804207840e) (w 0x6760ce8700840b 0x1c02125c8650e01 0x219c380424d910a 0xa360e5895884cb)) (q (w 0x1c02155c80f0e01 0x214438042af939a 0xade0e5833c856b 0x1c0215dc9d50e01) (w 0x21b438042bd906e 0xbc63d38700857f 0x1c02179ca210e01 0x1f4c380425184a2)))) (q (q (q (w 0xc160e58a7a8603 0x1c0218cca470e01 0x281c38043319542 0xcd657087008667) (w 0x1c0219bcadd0e01 0x72c460433d9016 0x5ae0e5816a8683 0x1c021a2ca150e01)) (q (w 0x27a438043559392 0xd864d6870086b3 0x1c021b6c7d70e01 0x72c104437b93b6) (w 0xe0657587008413 0xdfa1c3c59b0e01 0x22d4380437f8396 0xe3e2e387008717))) (q (q (w 0x1c021cac8790e01 0x29b4380439d9012 0xc7618e8700873f 0x1c021d1cad90e01) (w 0x10a4380426b84d6 0xf063558700877f 0x1c02173c2e70e01 0x5f438043c99686)) (q (w 0xf2e1e5870082fb 0x1c021e6c93d0e01 0x27c438043cf929e 0x1ae035870087b3) (w 0x1c02080c1010e01 0x1a8c38043e39226 0xfe6409870087e7 0x1c021fec4b70e01))))) (q (q (q (q (w 0x72c0ae43ff8cce 0x72e286870082bb 0x1c020cfc19f0e01 0x1a643804025804a) (w 0x2f605e87008803 0x1ce202ac0550e01 0x2c44249440b801e 0x93c39c440d8912)) (q (w 0x106e01c86ec881f 0x2b2a210c4970ec1 0x1f0c0a6815700ba 0x1a1c0c285ef03d6) (w 0x1c8410d8259088e 0x24c42de44258836 0x139427484eb06b6 0x12cc328818b061a))) (q (q (w 0x167c04188cd0186 0x111c20886690c72 0xa1424b855d08ea 0x1c84214c21b0816) (w 0x108620d8421084a 0x27e43d7814d13c9 0x1fd2212c4470bde 0x10843a5442b826a)) (q (w 0x10be028887a8843 0xa1412c80ff084a 0x10940078228884b 0x8a421484248453) (w 0x1d2c210841b0e42 0x106c12c83cc8453 0x6340f781d48843 0x12ec223802b0bba)))) (q (q (q (w 0xb34193402b82ae 0x23ac341820103fa 0x75614285470d0e 0x106a015c02b0e89) (w 0x3b421041ef9662 0x102c01587208403 0x108411484d70402 0xb2c33b402b8e96)) (q (w 0x8a617d82628403 0xaa17dc1230801 0x25c30343278b06 0x10060ab826911e2) (w 0x108639189a7060d 0x86c16784011571 0x24c48a823b0842 0x151c2fd81f70db2))) (q (q (w 0x19cc22385ef0bba 0x1cc3f244018892 0x99c00281b50332 0x176c18389f904c6) (w 0x53c55c442582ae 0x86c16789f9059a 0x7dc3c384250e46 0x7dc21287868853)) (q (w 0x24c13e8420884b 0x17ec48a81f70db2 0x108622385dd0a8e 0x23c413480050b0d) (w 0x2ae42c781570bb6 0xa0413e82b3031a 0x102c0fb84290616 0x12e44ef44298436)))))) (q (q (q (q (q (w 0xc8c1dd84a3118e 0x9a40418419082e 0x112432784470bde 0x10ce0d0874c882f) (w 0x10de390832709ae 0x105a21cc69d0de9 0x1b3c0ab87390862 0x1a8413d87550802)) (q (w 0x17ec2a489150d3a 0x1084200c21b0a8e 0xc9c01584d7086e 0x1cec5b1856a882f) (w 0x1e7a210c74d0816 0x13ac0e4854508b2 0x62c06184e50a62 0x1d3416985770dc2))) (q (q (w 0x125c19387210436 0x9641e681c9882e 0x151c2fd84288863 0x111c2cf85ef0bba) (w 0x90a21bc4490ce6 0x161c121c64d078e 0x55421ec5970b1e 0x9a4140827d02ae)) (q (w 0x63406189e10822 0x10dc16985770dc2 0x19cc0e487210436 0x10c422384490bde) (w 0x152426b84170816 0x25c2c341c98056 0x105e479826911e2 0x1b3a218c7e71131)))) (q (q (q (w 0x2b8c39c8083003a 0x1d0c0de803b0a3a 0xc9c37a8b1b1642 0x111c2db81c904b2) (w 0x2600484a2803b 0x258c169819b06d5 0x7437685470bf6 0x1cba00ec721007a)) (q (w 0x71c02485050012 0x112432785a503be 0x258c202827d15d2 0x97412d85470bf6) (w 0x167c13e88ef0432 0x258c5748173088e 0x1bb416985470bf6 0x152400e84d70e9a))) (q (q (w 0x1c840e4802b064e 0x9641e683271552 0x44a004c3271552 0x13dc22c87d111ee) (w 0x149c29e856f0ae2 0x56c01b401d8876 0x148c10885f304d2 0x266c1dd83db003a)) (q (w 0xb4c37680950c86 0x151c34784d70876 0x3ac3a684470bde 0x1cb43a2832b14d6) (w 0x12f4213401d8816 0xef42ca849f0c5e 0x190c4cd8977016a 0x2540cd86a5053e))))) (q (q (q (q (w 0xcac00e873b0dda 0x1d34585872d0156 0xc9c2a487450e42 0x16dc004840b0392) (w 0x18e431584470b3e 0xac224864f08ea 0x7612c83cd06d2 0xae3b084890861)) (q (w 0x63414080411075 0x13443c386a50bb6 0x1cec16986ed03ee 0x55c11e872d0056) (w 0xc9c3a287210e9a 0x17ec004840b0392 0x111c2cf85dd0a8e 0x2cc400e84490c9e))) (q (q (w 0x1d1411e872c8057 0x72400e802b0e42 0x1e2004c0090816 0xc2d4401d812a) (w 0x17cc047809701a2 0x4ec37640038822 0x80c3d7402b8012 0xb340b78248806f)) (q (w 0x23ac3d789f9059e 0x12610d84470bde 0x17bc3e1814d0499 0x1c843a5821b088e) (w 0x2a4441e402b8056 0x25c04782cf059a 0x104420588df0bde 0x24540fb821b088e)))) (q (q (q (w 0x96437985a70dca 0xac1fa872680f3 0x2d61fa802a8157 0xa0413e82cf0d21) (w 0x245434e86d90892 0x2424d84d7016a 0x2ae055821b0056 0x12cc18681d31059)) (q (w 0x27e446680c30be6 0x10442f78083011e 0x2d610d840b088e 0x4ec01580790e42) (w 0x34614280ab0012 0x17bc2cf81cd0f89 0x1462089c2d30c0a 0x5542468593078e))) (q (q (w 0x50c2c782690b86 0xacc061818d13c2 0x17bc2cf86730be6 0x1124185828104fa) (w 0x1c9c10d80b5088e 0x1e4055840b01a2 0x2409d849b09ae 0x554134402b8056)) (q (w 0x63421e4079812e 0x2d408986f48157 0x83428440b5888e 0x7ac27584b904ce) (w 0xcc44808709029a 0xe4438c8413049a 0x9640638083013a 0x4ec01586ed0926))))))) (q (q (q (q (q (q (w 0x4e4053409d8012 0x214c112820f067a 0x5f40b1814b02d2 0x1bb404e849306f6) (w 0xac12c80090276 0x29e3a583f5013b 0xfd4068c49304a9 0x4ee05380090056)) (q (w 0x4ec393869d0eb5 0x2401580a701a2 0x11142f78228814f 0x12e441c413b888e) (w 0x124c09d8779029a 0x20e40bd828c8277 0x52a0b4c49306ae 0x2fc05d82a502f2))) (q (q (w 0x286430185ec8177 0x2ec04182670722 0x5a40538123029a 0x24015809d0926) (w 0x1324122409d84b2 0x27451581471202 0x964004802b0926 0x27450f813a813b)) (q (w 0x29c007812b050a 0x2763a5802b0012 0x151c16985fb0f0d 0x34414287210e9a) (w 0x1d2c004802b013a 0x2762d980ca8057 0x1754053c5830055 0x32c1b881048197)))) (q (q (q (w 0x30c41740cb814e 0x19cc10d84b30a32 0x129c20a41058892 0x9ec29383bb0ac6) (w 0x86c42285150a32 0x19cc22385ef0912 0x32c390813b8892 0xac4af80c50106)) (q (w 0x138408240c58012 0x44a082c4890316 0x2aa43a6872d006a 0x1c8410d8519078e) (w 0x111c2cf8489014e 0xff401e84490ce6 0x140c06287390196 0x41439040c5814e))) (q (q (w 0x3141b880cb09ce 0x146410d8720820b 0x11341dd84490ce6 0x3140658489020a) (w 0x257c52f813a818b 0x86c24485190776 0x1d0a065c4490ce6 0x32c39c83c30342)) (q (w 0x2426b84890a32 0x86c2248673014e 0x1c8405385d50056 0x103439d40cb818a) (w 0x19cc20580091202 0x29c28180c50892 0x1c82065c0cb0e42 0x41605384d70866))))) (q (q (q (q (w 0x15da09dc0a70841 0x1cec206874d1446 0x86c20584490ce6 0x2406581050e42) (w 0x1d42065c0c5014e 0x245436c809304fa 0x108439041058436 0x2ac159416f814e)) (q (w 0x2d4185827d0502 0x17bc2cf867300f2 0x86c20584470892 0x2ae0b781030e42) (w 0x135c390869d0209 0x17ec2a480090936 0xac22486730a8e 0x126c26b80cb0156))) (q (q (w 0x2d606280a70012 0x135c39081c50e99 0x5c456940c5814e 0x1bb42e7806911fa) (w 0x102c26b82fb032e 0x165c12140cb8436 0x1e1c13e8281006a 0x17bc2cf86730196)) (q (w 0x151c22384490bf6 0x1d3439682d30aee 0x126c26b87210436 0x102c05a81b1014e) (w 0xd601e8009018a 0x1c8409d826b05b1 0xd40628123014e 0x2424d84d70156)))) (q (q (q (w 0xd601a80c5014e 0x24015858301a1 0x160c55480a7806a 0xc7c2ea40ab8056) (w 0x22ec11783d50292 0x160c01e80b58722 0x160c12a40c58926 0x18240ae819a8197)) (q (w 0x1bb4390872d05de 0x31405384470b6e 0x9640048035001e 0x8c2053c0ab0056) (w 0x124c2c1837d01c6 0x2d624980b4818b 0x3c05a80c5014d 0x2401585830156))) (q (q (w 0x106a004c03504b2 0xf74230402b8b06 0x1514043851906be 0x1d3439684cf13c6) (w 0x11c44358275149e 0x1124339821b0876 0x1c8401586ed0012 0xf4390802b009a)) (q (w 0x1a9439d40358012 0xd4223859f0e9a 0x1bb401587210436 0x111c2f784e2806b) (w 0xa043c21b0816 0x21c1698279061e 0x21ac29481910a5e 0xf1c28a8b1108e2)))))) (q (q (q (q (q (w 0x1124339848b0a32 0x1d32001c40b0436 0x29ac07580030056 0xd43a387450e42) (w 0x25741cf40038012 0x1d4a015c25900ba 0x7f41564035830a 0x1ebc475815b00ea)) (q (w 0x111c2f789f9108a 0x1fcc2a385fb0126 0x1d1c01a848b0a32 0x86c224867304b2) (w 0xd639080090b06 0x21e06180d9047d 0x151428c835b03c5 0x293c3a684cf13c6))) (q (q (w 0x21ac2248673010e 0x86c001800908e2 0xa043c0350e42 0x143c026402b8056) (w 0x1c8401a80870056 0xae004847110d6 0x474061808308d5 0x10bc043c123023e)) (q (w 0xac0918721004a 0x207a001c2590006 0x19da012c6f505a6 0x11f43a5402b8406) (w 0x256a053c5470bf6 0x2ae41f85c1043a 0x55c538830913f1 0x160205ac21b0d36)))) (q (q (q (w 0x100c41f85190472 0x12fc04b808f09a2 0x1c9410f81570bea 0x9643918a5512aa) (w 0x19cc32784470bba 0x25e00180090892 0x1d3c21482850849 0x17bc2ee85470bf6)) (q (w 0x112433984470b3e 0x25c2b280030012 0x232a062c0350816 0x2d415080c313c2) (w 0x25c062819312ea 0x177412c80350816 0xd600184470bde 0xe8401d83a90e39))) (q (q (w 0x18c4129832306b6 0x1c9439481570bea 0x111c2ee872314aa 0x11c443584490c9e) (w 0x25e01a80030012 0x17ec12c84010249 0xd400180090a8e 0x2d403640c5812e)) (q (w 0x102a036c21b0326 0x3140898157082e 0x86c03687590e9e 0x17bc0018035012e) (w 0xe00484470bba 0x12042fc80070149 0x1b72003c069012a 0x1b343d982d10796))))) (q (q (q (q (w 0xa1412c8001014e 0x1ad201ac49b0092 0x160c01a40698716 0x1bb201ac0030e42) (w 0x1b62c180030002 0x1b4043c057010d 0xd4201ac0350e42 0x1cb413c81c703fa)) (q (w 0x9f414286ed0e9a 0x1f541b3406d8502 0x1bd40128ae90aee 0x1b43ce8739000e) (w 0x17bc2db85470bf6 0x24026821b088e 0x1c8424d8049006a 0x14435a40078006))) (q (q (w 0x7ac101818b0f0a 0x86c3a68ae90aee 0x1e3908007006a 0x1bb2012c0350b09) (w 0x14bc13c830f11fa 0x111c2f7840b1066 0x152410d874d05a6 0xd40048747004a)) (q (w 0x1c82012c0070e42 0x1e0038025010e 0x1c2c1800106dd 0x10e2000c2590006) (w 0x1c0008721011a 0x1eb42c187da8003 0x2ba012c5470bf6 0x1ca401ac4ed05be)))) (q (q (q (w 0x1b641fa827d004a 0x96439281f70f5a 0x19a42fd80030936 0xe00480070a8e) (w 0x472012c1f710b1 0x172c36a803b026a 0x17ec0fb87ad0f7a 0xb4422385dd0a8e)) (q (w 0x25d406182590db2 0x151c2fd8259004a 0x400480070b06 0x60038aa90006) (w 0x2d1407d83ed07ad 0x53c41e400388da 0x134416682cf011e 0x1d1c0c9869b0542))) (q (q (w 0x17bc10d80790bba 0x1c842058009088e 0x181a000c001000e 0x19a405740078116) (w 0x1b642a3827d05be 0x961fa81f7122a 0x1bcc024c4bb03a9 0x12435b404d8dde)) (q (w 0x1b6a024c6870406 0xa1425880491356 0x1343a585470bf6 0x439085650072) (w 0x148429387a88093 0x414284110422 0x242a38683092a 0x48c02b811f0106)))))))) (q (q (q (q (q (w 0x1d2c12c80390dda 0x7dc3b440498092 0x1240c98259009b 0x12600487470e42) (w 0x80c36d89ab0d69 0x17ec14286870962 0x106c390874b0a8e 0x5343f9826680a3)) (q (w 0x47c08e808307b2 0x48c12c86ed00ae 0xe402884470bde 0x16fc2478aba80db) (w 0x1e62dc85bb0b86 0x13bc32385ab06c9 0x284426f84c5093a 0x186433f848f0a6e))) (q (q (w 0x1a0c2cb81430c9a 0x11c443584750c56 0x64c2688155029e 0xb3c16684470bba) (w 0x151c2fd82850f0e 0x20ec2218132810f 0xb3c04383b700f2 0x53c0aa82d1059a)) (q (w 0x159414284d10f0e 0x151c2fd840b0936 0x11c443584470bba 0x1b43a587470326) (w 0x402480390e42 0x1262c1800900a2 0xdcc3a640518b0a 0x1c84000821680db)))) (q (q (q (w 0x1442a480090092 0x20c03486ec80f3 0x10444e888fd0406 0x8d413e82130f8a) (w 0x17ec2f78a4f0e9a 0x102c3a38547088e 0x152403c874700da 0x4004804900a2)) (q (w 0xce419040018e42 0xb740f88a588013 0xc4c3d7826304ce 0x111c2f785470bf6) (w 0x14600087128093 0xb4406483670ced 0x286c3bc40698db6 0xf3c36380a10526))) (q (q (w 0x1a439d406d8856 0x1d2c3b2806d007a 0x106c02e80510e42 0x1b6525825080d3) (w 0x1a420d805d00a2 0x24c2034c58300bb 0x19cc23a8639115e 0xf0c238886b0892)) (q (w 0x1d140fa874680f3 0x16c1b480690e42 0xda410b872080d3 0x17403485830a92) (w 0x14402d806c80bb 0x72c20d405d80ba 0x1cea034c05d0246 0xeb41ad807906f2))))) (q (q (q (w 0x1efc3a287d50916 0x48c0e5406d8816 0xffc4ae878480f3 0xcd403688b70296) (w 0x1e424a87bf0faa 0x1c841b4874700d2 0x1a6000805d0e26 0x48c3df805514d5)) (q (w 0x1560008713001e 0x15402b83d906d9 0x48c389806902ce 0xda02ac00100ba) (w 0x57a01bc6af01d2 0x1f54565405d8932 0x1b634e82d680d3 0x151c33487210e8a))) (q (q (w 0x282c275876280f3 0xe437986ef03ee 0x2cc402a85470cd2 0x1c94036874e810f) (w 0xfa2036c5470cd2 0x2843e0808d87e2 0x2360468120811f 0x1d5a04bc03b0a9d)) (q (w 0x287c3b6406d80da 0x26c04780a58e8a 0x21c0368721011a 0x1d2c028841b00aa) (w 0x11b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523767),(1,626463856463079548295373340787),(3,411071235719622812321058979655455657353222),(4,1040448076048335047),(5,216198622784774158),(7,1761313),(8,30239120105494),(9,1135035763589234730),(10,60452784991333714511380620),(12,25840670990350),(14,282281462117727569247950077983),(18,4612172463265928306720),(21,4026794001),(24,13893214353),(25,927843790100889631),(26,7464236255425358712152663261610032),(27,9150422813663176376352),(28,16644522015),(30,1794255),(34,409845160357314579),(36,2535583468316906537168282895826976),(38,126456051392554),(39,303),(40,1523894),(42,13893058606),(43,10671480878),(45,13892706350),(46,74962034932767285687771182),(47,9187518983037898793074),(49,6493965560761608634401),(50,517972787932028935),(51,990912328974418034),(52,932341891030196270),(53,102814940774433),(54,74962034928263680892461088),(55,12415631392),(60,8486340009964652060704),(63,68726658138172),(64,14832607381),(66,36574249258400280969076767),(67,1117021915640881338),(70,9150621002286169702432),(73,175925551767584),(75,1360165709728407599),(76,3173083188253604069382),(78,8523364149776842227743),(79,129206509092897),(82,74961887282234806487080992),(85,33798608172834084827045338062267115496124772057094),(86,842268248410013742),(88,9150620988539992203311),(89,1121523314097201198),(91,7261870192064704909931283600498710),(92,50180425797706665224329715836525076522),(93,614083548195174838264646516872),(94,100617394724910),(96,75263159303789047847223432),(99,1058472920454709362),(101,136904970092590),(102,940945655644524572567354925113),(105,3320675157441081655302),(118,136343133216800),(119,708172733762614003680923615263),(121,1288047087694594070),(122,569514684466311547505743290383),(124,11806758473766678151200),(126,1058448727105191982),(127,136351656042528),(128,6899838974626769027118),(132,9187537021628080119922),(133,15772278799),(134,1288047087694561294),(135,1288047087694594062),(136,932284157676216342),(138,10551893420373096783894),(139,716157013416132753),(140,48362382970945260535201806),(141,50583642456090),(148,86871620321313),(149,9150643533480527052914),(150,1441218405171699737),(151,10470162465),(152,940939008212741659945257631770),(155,1058472918575366190),(159,13578425000093626638381),(160,2312459644814519774913872125100079),(161,222104838832168),(168,3800263492206267260946),(169,1121520566727778418),(172,1040432129304018990),(176,100616656707630),(177,127004935774254),(179,127005875298350),(180,74962071826253230996602927),(181,126455045496879),(182,11806974655894640771104),(187,282276625233717865230715060255),(191,14020660531776606601276),(193,62265509129004514824896534),(195,122414291183444772564230166),(196,138551015727197),(202,7342497225312352008643822783447046),(206,11611234350),(207,8671005642624953622574),(209,8670811987840976789619),(211,1053962173397303322),(212,119305132630072),(213,15771983918),(215,108208159072946445420642350),(220,355810211233259542),(221,111225750742069999982583865),(224,1058470170803470504),(235,1360113478899417102),(236,1360113478899384334),(237,1360112928808026126),(238,94019452526638),(240,96768433111086),(242,4575211411229903487004),(243,747792256957470458108305096751),(244,4612226513062016278560),(246,2029376062229863194647),(247,136355214123194),(249,1657391190573965353),(252,113810057846817),(253,4464575966838048153607),(255,2878016373708214755351),(256,12683968544),(258,97318390079534),(259,97318121644078),(260,12148154415),(261,842273745968218226),(272,1378133375638200343),(273,8782565639842110285384908540207126),(275,247715023680618510),(277,102816485367922),(278,102816619585650),(281,134702658117747),(283,136351656149024),(291,824246153520562329),(293,103915459821614),(294,129203757637678),(295,12765664863547799822362),(296,1040432130646196270),(297,166029410222094),(298,138554237534254),(299,75264635128894884081279129),(305,1396146674501828646),(306,93469830922286),(307,1396146674501730326),(308,1396146124410372118),(310,102816619053134),(319,563008781253206042),(323,1135036314217308274),(324,4612167953621134778447),(327,25841274978329),(330,8338910223695779127410),(335,856757880895007686586643243027),(337,113252852039711),(341,1062978718233223214),(343,1035927981263011886),(344,1058459724368265232),(346,842273196212117550),(347,8523413693780991590447),(348,129204428611630),(349,1040428282355720238),(350,846779546095403054),(351,101716235460654),(362,409868250168680467),(365,8782565635006407011434389515264029),(368,1017933376915390515),(369,37478951172067865624117276),(371,1139513522343788590),(373,1139513521673158810),(376,1058448727910498350),(377,11812519982),(379,1040432681274720302),(380,93700901424897285605965855),(382,130872972157180921396854798),(383,1072104436920664117441204715567),(384,1044962122311065646),(385,13825007631),(386,6346400617020588654639),(387,11142297321521979711530),(392,37783396461453544377417768),(394,175925887369248),(395,175925618933792),(396,1117019716348993582),(398,8523413693231168675886),(402,37783175096029308653264927),(406,355810211233259546),(409,102816149545006),(411,842268247806033966),(413,1794126),(414,87421510402094),(415,1040455773099507878),(416,126455716831279),(417,12683960352),(418,1121523315976249390),(423,287),(426,1058449279075696686),(428,11812429870),(432,1058448728715903022),(439,9150404802556692004894),(447,1360166257605074982),(448,968361341327908910),(450,25840670990353),(451,120409074057262),(453,716156463458951214),(454,1540278906820018198),(455,113810863341614),(457,127243907139973097386860582),(458,1058440481707704366),(462,8670811988390463815726),(465,12550660142),(466,311),(467,4243233078741328805926),(469,113813011087375),(476,378345254753468432),(479,8523238035801391841326),(480,136349039394862),(482,127006882013353),(484,139100771557422),(488,120410819158130),(489,120410953375858),(495,921139219441970303187357696050),(497,8671005645374336647214),(499,8486484176836486152307),(501,940943845724080294949532033122),(503,1558295504352788506),(505,138551014957102),(506,66524144853024),(507,1121499123901980838),(508,833264898251276334),(511,797232252403957793),(514,17594266599438),(515,12617969311018801094687),(516,68722698215453),(517,704545),(519,12766110732555360362522),(520,30790016974870),(525,16644522142),(529,32989040082969),(530,6491138687271034080913202864381999),(534,534854781291855223646099546248),(547,432),(548,420),(549,1139531114798792861),(551,463918595677175822),(562,129208053096635),(570,428),(571,424),(577,100949106358957323512569887),(585,129208120270962),(587,15436898419),(588,15705333875),(609,4243215057748501389391),(615,128658296430691),(616,166029410254886),(637,7383589410300383433029353218596896),(645,8671010163818981802098),(651,93469629595694),(653,134705409581170),(654,17594266632214),(656,134155586650226),(664,1135036313881780394),(669,1139547610090455154),(671,136905640812658),(675,413),(678,2213825487468602114080),(680,517964540790104090),(682,27506272499040244306853919),(685,175925887361056),(686,3383355),(688,1121524412870746278),(698,563016481593188412),(701,517972787932479526),(703,8117526745474831425681),(708,12322888955435275247623),(711,213308745809960),(712,486447589735653418),(713,27179237382),(715,224853617901608),(718,3514655),(719,3547451),(720,37782879880570134554337340),(721,13208413755560050876454),(730,986405979695562867),(731,3547423),(743,3186987),(749,463901001410535438),(750,3547439),(754,126456051392551),(755,10551947455322220896270),(756,3449143),(759,3547447),(760,3383611),(761,32989308665882),(763,66528238952536),(768,747805852612901954708832616486),(770,3547457),(771,6125438744705404038538038238920710),(772,10551893420373029634070),(775,36272091640008665385730100),(779,3318087),(782,1693419987324829721),(784,3481935),(785,3514703),(788,3449175),(789,3514711),(792,1630371791766306890),(793,68727262109773),(796,3514715),(797,463919145969901590),(802,120410617757883),(804,409871001766641678),(807,3449191),(811,36271648864101102147436584),(812,2974017),(821,3481969),(822,2072696),(823,100065759387671),(825,3449203),(826,113808983547975),(827,4026925088),(834,10470006845),(835,66524144861216),(841,623996741834566266351730892914),(843,26391433527334),(846,68723436544032),(847,1032495794575179479080858001434),(851,8486321959278500765718),(856,16912711741),(861,13892845727),(876,4026916896),(892,1017928977057505394),(893,1139513522344231066),(895,3506223),(897,1058448729051447410),(898,1121511768218574962),(899,6125540256393235927987932551790632),(901,9298276030116714438770),(908,136351656902713),(920,1135035762783133774),(923,8043744286519219970071),(927,8458388797232750554108603306311706),(932,1121530463204606041),(942,986407080079966322),(946,16644882537),(953,124259109585010),(955,3383599),(963,175925887434799),(965,3088695),(966,13893189647),(969,3481959),(973,13873086517063852032056),(974,15503909071),(975,8117414156033902870561),(977,1695899),(978,2213875027614258954266),(980,1693489814769680500),(981,846779546565165170),(982,175925618925600),(983,3758489632),(986,103366643679391),(988,12618090908207934595091),(989,109412398843077560908603439),(991,10604380193),(995,4612167954169078341664),(996,127005875372078),(997,981902929555538035),(998,4206118888374182133792),(1002,113809185431598),(1008,3481903),(1009,8080516178031825715357),(1010,20065697798),(1011,1612398074918617126),(1012,119311441510457),(1016,3416445),(1017,16644489273),(1018,113810192195741),(1020,224308023312483),(1022,1017933926738862194),(1023,986391134678106271),(1024,12617998514),(1025,968376736504078450),(1026,12550758446),(1030,837770147146154099),(1034,3416411),(1035,127008023109774),(1040,1612355193964904486),(1041,8633787858466026315806),(1043,129205234262175),(1044,138553096110173),(1045,1121520564580032626),(1048,8486484158686758821927),(1050,113260301246479),(1052,1058473471284396146),(1054,234211372563578886),(1056,9731956782),(1063,824246703410593945),(1065,15772434587),(1066,129207314800782),(1067,15772434575),(1069,1135011021960126620),(1071,2029367053930090143766),(1073,3481963),(1077,3416427),(1080,111834161457776018038775858),(1081,1099002568590942322),(1082,1711436585058926652),(1083,1099002566443196530),(1085,1687696),(1087,842274297670320242),(1089,31435871654542306642878486),(1092,1121511768487010418),(1093,1135043461982617789),(1094,87971601793169),(1095,986406528176349298),(1096,842273747041992818),(1097,1103503417425625244),(1098,119311374598343),(1101,120410617782426),(1102,58830449360938),(1103,986406526230118514),(1104,1015928),(1106,129205167079583),(1110,986391685037965471),(1112,1040449725517127830),(1115,1121520564311597170),(1117,1017933376915914866),(1121,6973707030560253460595),(1124,113810125045910),(1129,224858516987944),(1133,3210111814629971255314),(1136,1612355193965133894),(1140,103366643867762),(1149,8670811987840037240947),(1150,11437373169657520209951),(1151,1441220603389673501),(1153,118209782218911),(1154,990912328102273183),(1155,127008023109791),(1156,842273197286178931),(1162,3758481440),(1163,8634112154473641828406),(1168,1711436585663029340),(1171,8154429267762761384050),(1173,1139539913844678770),(1176,12765664862997775466522),(1177,257522661221303457866307723295),(1179,136901614207129),(1180,108203325485547936780312655),(1184,1139513522344231071),(1185,129205234262173),(1187,2029358041783033077782),(1192,517973337956999210),(1199,136903762043084),(1202,1441220604195110944),(1206,103367400792108542871592982),(1209,129758144053347),(1213,87971601817742),(1214,225331384349031170608812253199),(1218,563013182521401386),(1225,113812742193227),(1226,129208120107122),(1228,119857236893723),(1229,47834259308566),(1231,824246703410585742),(1232,932333094467453073),(1234,10470228001),(1236,130872971697813208642543630),(1237,10671595665),(1239,4612226513062016286752),(1240,7896026206101379940494),(1244,103916399558813),(1246,247724370401951767),(1247,1824007878944710662),(1248,3758350353),(1249,102816485294234),(1250,1139531114798727325),(1251,113812741644303),(1253,119861331804371),(1255,124807925784691),(1257,1342132619454136363),(1259,522480784801194034),(1260,164380478373928),(1262,842273747042017394),(1265,13356577745130109165642),(1267,199018786078797),(1271,1035941726299537454),(1273,1612345298024603689),(1274,68312352552513622515048562),(1281,1053929182612791326),(1286,1657391190574424111),(1287,11585037196439035723823),(1288,13355929156955920621615),(1289,9298145418030335230108),(1291,1121524412602171542),(1292,1040455772025569327),(1294,136349643120727),(1298,85772108693537),(1299,7600878300365559554063),(1302,1053967119656853683),(1307,11437373169657520111647),(1308,842273747646120104),(1309,562983491613319208),(1312,6899906535768945041562),(1313,139100906021032),(1317,1695915),(1319,16913350765),(1320,136901614297260),(1326,119860592730187),(1328,69518842685763405895426071),(1333,10604478497),(1342,3408030),(1345,1950125162796302374),(1350,126454239903822),(1354,6863017558368784269427),(1355,113810192195729),(1364,138550947733536),(1371,11409670193),(1374,1823983689688825871),(1382,3288653839),(1383,968374535870193809),(1396,68723436552224),(1398,100615380738087),(1399,12322780866295170981919),(1402,12027736552154121953286),(1413,10604445729),(1414,1117005969499996217),(1415,75263491412736369298186390),(1419,108203104088588605979025455),(1421,708177872841491411418101317646),(1426,129207784521915),(1427,1657463217041768495),(1440,120410080870557),(1445,11585361481450796834863),(1446,202317388120111),(1449,88521357631504),(1452,10201727009),(1453,87421711745057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc01b809b05f9 0x23401d8053012e 0x1b420d84470bba 0xde02a808700a2) (w 0x267c4bd8a971449 0xdc01c86ed0246 0xe4376805900a2 0x2d341c484fa806f)) (q (w 0x199424685150a96 0x1c1c2cb82a90c9a 0x17ec33485dd0ce6 0x112416682cf0522) (w 0x1b6448a8547088e 0xb3405c403983ee 0x111c36c89150bba 0x354123405383ee))) (q (q (w 0x1d1c0c9805280b3 0x154029c7210002 0xde0f780370936 0x2692036c2d10f49) (w 0x26c4d04087933e 0x1fd4091812f134a 0x7c4cf408d8246 0x40468712811f)) (q (w 0x160c20d8037011b 0x1b941c282b0806f 0x42c58d409780aa 0x15423a869d0b3a) (w 0x27c01b8097007a 0xdc5548054812f 0xd611d8034813f 0x261d780310011)))) (q (q (q (w 0x15439d80cf04fd 0x1d3404b87470e42 0xc6376803d006e 0xc6018808d013d) (w 0x14401880330dd9 0x284071833c8067 0x14604d838a806f 0x20340b3803707cd)) (q (w 0x438980310142 0x287430e86c6806f 0xedc3b286b500a2 0x93402e40518e96) (w 0x4389805102ce 0x1ce42a386830e5a 0x1560188033006e 0x7ac10182b90d69))) (q (q (w 0x1762c1874d15d2 0x160c3a6850715d1 0x1d1419584cf093e 0x193c018872d0e42) (w 0x126418e408d8892 0x1ce402a805d011a 0x43898721006e 0x1b6a01bc0330062)) (q (w 0xb4401f890316a6 0x7dc22386d905fa 0x160c3a6403f8142 0xbfc0dd803880ab) (w 0xa4c363809b026a 0x111c34e81f70e26 0x1b6c2ae8669122a 0x2aa433686d905a2))))) (q (q (q (q (w 0xcc00080370e42 0xe602b8158806f 0xc42c281e70a15 0x25e018887a811b) (w 0x27e02588530241 0x124c08489f50a15 0x1b6c09686c6814f 0x1ad439c8acf0702)) (q (w 0x181434183b700a2 0x1c4c3a584470a8e 0xc439687210002 0x7a402e874680a3) (w 0x152439085830e9a 0x146019803700a2 0x29443d813905fd 0xcc01f8079088e))) (q (q (w 0x1cb439080010e26 0x1d2c02881f70062 0x28404d80a4807f 0x1c4c019874b007e) (w 0x2aa201fc0510002 0xfe01f80510b06 0x1b1c3a582930f5d 0x259432c84da80a3)) (q (w 0x1442c1874d149e 0x122412881eb0316 0xcfc02b82f30e8e 0xe4050809b0a16) (w 0xcc018872102ce 0xfc01b80010e26 0x1b6c4cc806c8073 0x1d1c0c9887b159e)))) (q (q (q (w 0x7dc050888f018e 0xfc24d805280a3 0x13c04640538072 0x14402980010e26) (w 0x1c4c390803f0072 0xc401980370002 0x14e1698054809f 0x14c0a08aed0a99)) (q (w 0x1c4c08487470326 0x27c1bf40578936 0x285c41c405d8e5a 0x17ec3bb805d029a) (w 0x7dc24988a112ca 0x19643dd405d8a92 0x1d1c02a81f712ca 0xdc02b873b00ba))) (q (q (w 0x1c4c018872d0e42 0x7dc01f80330002 0x9c202ac04f0072 0x9ec0a685f11696) (w 0x156c0a0854d0bf6 0x1d1c029819303ee 0x1440278055014e 0x1c8401f849b0072)) (q (w 0x401980370e26 0x26ac04340338062 0x1c4c20d81230096 0xde04b80010066) (w 0x6ba01cc08f109d 0x1d14195803f9082 0x1e4c39685830816 0xcc01b803108ee)))))) (q (q (q (q (q (w 0x8cc3a4863a809f 0x9dc13884b90106 0x15ec245814d093e 0x2c2c14e804f0e8e) (w 0x11dc3c9872d0656 0xdc018840b0e8a 0x13e00080330e26 0x2f201fc583007d)) (q (w 0x1e4c01f8495116e 0x102c396832b08ee 0x438980310e8a 0xfe01b804f0066) (w 0x13e0b5834100c5 0x5ac027803b0231 0x1bb2027c123029a 0x115c39d40518906))) (q (q (w 0xb4c2f980c30882 0x266c1dd85830e9a 0x9dc13880830422 0x102c1958b0b053a) (w 0x20d40ec405386b6 0x15e0fb803100ab 0x14402b814d00a5 0x11dc3f08621007e)) (q (w 0x102c39687210e8a 0xdc00080330e26 0x1efc019403f8062 0x52c1ca8a2c80a3) (w 0xbdc19f83ff040e 0x3c01881670f92 0x2c2c14e8051007e 0xdc00080330e26)))) (q (q (q (w 0xf0c06e873a80a7 0x84428c802d01ee 0x2a54138848900f6 0x48c018833f1186) (w 0x102c14e8a6b001e 0x15e00087131616 0x15c0a681f700a9 0x14401f84490ce6)) (q (w 0xc401b84770fc2 0x1e7a02ac03300a6 0xdd4587853108e6 0x29c429802f034a) (w 0x59445b814b0382 0xc428581090926 0x160c14e800f0246 0xfc5858a6b00aa))) (q (q (w 0x4019871300a2 0xb4c507402f806e 0x122450886610b3e 0x1c843a385830e9a) (w 0x3c138833f0422 0x13b4029829d0062 0x160c3a6802f0e8e 0x1c4c5858051007e)) (q (w 0x15601980370002 0x11642b185271241 0x2d0422984cb086a 0x137439d835b01ba) (w 0x175c43587f10f76 0x13b402a814d09a2 0x1c8401787470326 0x14c14e80310e5a))))) (q (q (q (q (w 0xfc53585830e9a 0x43898b0b00a2 0x2692017c033006e 0x48c01c803196b6) (w 0xbc0008713006f 0x1645ad40018066 0xce1538000805f 0x201cc9ef0001)) (q (w 0x2014000403f88ca 0x29ac3f980f880a3 0x151c2fd8051138a 0x293c4a840538002) (w 0x14c2c240558e8a 0x15e15a800080a7 0x202ac0550e8d 0xb9400040598456))) (q (q (w 0x1b60d6800080bb 0x203cc0e70001 0x394000407b81be 0x2360708000810f) (w 0x2047c0db0001 0xb04000409781ae 0x2961628000813f 0x2053c2c70001)) (q (w 0xbb400040af8586 0x2e61648000816b 0x205ec0330331 0xba400040c5845a) (w 0x32637c8000818f 0x2067c8010001 0x250c00040d18e06 0x35e155800081ab)))) (q (q (q (w 0x206cc6450001 0x1ed400040db9056 0x37e15e800081bb 0x2070c0330441) (w 0x2b400040e385e2 0x3964e28000815b 0x2073ca390001 0x21dc00040e99482)) (q (w 0x40e3d5800081f7 0x2082c87f0001 0xcc30041098d26 0x44e44480008217) (w 0xb8a08cc3330001 0xcc069411f8066 0x49619b800081a7 0x2096c9b90001))) (q (q (w 0x23a4000412f8df6 0x3e607c80008267 0x209dcb250001 0xd5400041419122) (w 0x56645280008293 0x20adc3610001 0x2414000415d8fc6 0x5be4a0800082bf)) (q (w 0x20b8c0330f99 0x23ec000416d82da 0x5e6413800082e7 0x20bec26d0001) (w 0x112c0004185870e 0x6465218000831b 0xb6a02fc05f0001 0xfdc00041938066))))))) (q (q (q (q (q (q (w 0x6661058000832f 0x20cdc9090001 0x22b400041898312 0x6961ce80008343) (w 0x20d6c92b0001 0x158400041af8746 0x6ee14a80008363 0x20dec8030001)) (q (w 0xefc00041c187d6 0x71e4e18000838b 0x20e4c2e70001 0xf2400041cb8ffe) (w 0x75601989d2839b 0x2035c06b0001 0x4040004137826e 0x77e4ee80008203))) (q (q (w 0x20f1c3e30001 0xfcc00040fd81fa 0x5de019817683cf 0x20f4c2eb0001) (w 0x68c00040ef81de 0x614380008347 0x88a0cac0330329 0xcc02441ef8066)) (q (w 0x126132814a8067 0x1462015c02b0d59 0x22c0398075122e 0x71c056804880e7) (w 0x1b6c55b840880eb 0xec03d85830e9a 0x30c22385b7021e 0x14c02886ed00ae)))) (q (q (q (w 0x1ec24581c0815b 0x1d1c53587450e9a 0x218c0298583015a 0xfc2a384770d1e) (w 0x64c439873880a7 0x1fcc3d486db0a4e 0x111c37686830e26 0xfc24a85830a8e)) (q (w 0x2b602880e500a6 0x1d740a583530181 0x257c19080c701e2 0x226c05180811426) (w 0xf4c052889f00ce 0x1ff4385815300f2 0x144029803f092a 0x743964081815a))) (q (q (w 0x10ec38986ed0e8a 0x14c01e80810e72 0xa4c0d4401d80d6 0x1c404180990832) (w 0xc8c181810f080a 0x24e4470800d0e72 0x1cb43a384cf0b46 0x1e4c376874b0e8a)) (q (w 0x96422384770b6e 0x14e0628184801b 0xfc00e803d001a 0xa6c0b08196801b) (w 0x7a40e0874c80e3 0x218c0c280e700f2 0x133c2a384770d1e 0x144038803f0e8e))))) (q (q (q (q (w 0x74029801d001a 0x29ac0c68584801b 0x31449c833a80a7 0x1e4c3a3874b00a6) (w 0x343a2840b08ee 0x572029c03f003a 0x29ac029807100a2 0x1c6a006c01d001a)) (q (w 0x29aa00ec715130a 0x7ac0344053839a 0x5c43d786b5029a 0x1c4c37687f31382) (w 0x20f2034c05700a6 0x7ec16a80930482 0x1d143a58713046e 0x14c040c4470c0a))) (q (q (w 0x151c27886830f52 0x1d1c39d8a5d0b22 0x62c0d586ed0e5a 0x8da029c069001a) (w 0x29416580b514d6 0x2082029c58500a6 0x1fcc19187af159a 0x1e4c087803b075e)) (q (w 0x30c22384770b6e 0x14c3a2874b0dda 0x2660478a6a80d3 0x202034c05300d2) (w 0x1a0c18b87a903fa 0x111c2a387f30c0a 0x20639d874714ba 0x128401d814d01c5)))) (q (q (q (w 0x11dc2db8793021e 0x2044298489088e 0x2643b287450186 0x3402986ed00d2) (w 0x30c01d80fc80a7 0x78a034c0f3021a 0x1f9c20c40818faa 0x1ce404187e904be)) (q (w 0x1e4c077806902da 0x111c23b86050b6e 0x14c2c182550912 0x1a63a286ed0e26) (w 0xec43a843f021d 0x278c0c582af1476 0x28e3a6874700aa 0x1d3405181e7135d))) (q (q (w 0x1bb402985490b06 0x1a3c2db87470e76 0x24c23b88630a8e 0x3403484470c0a) (w 0x2043df40698e26 0x81c0f0408180d2 0x1294089814d0296 0x11dc4cd87930776)) (q (w 0xcac12a8489092e 0x2040cf872d0b06 0x1d1402981ab0f7e 0x1bb4034840b012a) (w 0xecc4be40538e26 0x18ec22785550696 0xe43968a5d0656 0x102c04a80530e8e)))))) (q (q (q (q (q (w 0x1bb43a2873b00d2 0x15ea01cc00d0e26 0x215c07e40538222 0x1612034c49710a6) (w 0x1a40d281030322 0xeba034c0390356 0x1e4c470832300b6 0x1d143a584cf08ee)) (q (w 0xcbc324408180d2 0x102c16a81950086 0x133c52e872d010a 0x1d1439d87470e96) (w 0x20423b88630dda 0x222a021c00d00d2 0x3ec3b981330392 0x1a424a8043018a))) (q (q (w 0x20c02940438072 0xa5c0cb8273029a 0x1f54092814b01ce 0x1e8c05c405380e2) (w 0x1f5409280e700a2 0x65a034c7bf00e2 0x6740ee814b052e 0x27cc51d408180e2)) (q (w 0x1e4c10189c10cee 0x133c3a6805508ee 0x1d1c02986b50e8a 0x160c03486ed0e8a) (w 0xe402184970196 0x122c2c4819480a7 0x11dc311886306c6 0x2974396847505aa)))) (q (q (q (w 0x1bb43a2873b0e8e 0x125c065805300d6 0x2ada029c043001a 0x16bc18a85e70076) (w 0x30c165869f0bfa 0x40c0ef874d0db6 0x3140d5858302b6 0x5040c485a080d3)) (q (w 0x1d341dd819d03ce 0x36c29d80c90296 0x1cec03484950e8e 0x314038800d0dda) (w 0xe4021805302fa 0x29ac0478100801b 0x10c0388053001a 0x1c5a006c1af0072))) (q (q (w 0x5ec0f0401d803a 0x62c05240398302 0x43c002851c8087 0x2e2002c4750b3a) (w 0xbe4389405380a2 0x111c541802a80d3 0xf0416580530422 0x78403a8119029a)) (q (w 0xae02880a50386 0x58c1c7820710f5 0x164015814b0576 0x144006805700a6) (w 0x4a444a842c8057 0xe41c78207078a 0x52c0b182bb057e 0x48c0078a6b018e))))) (q (q (q (q (w 0x15c02c80a50056 0xae006805300a2 0x12201cc4891175 0x1fcc07c4049803e) (w 0x14e02884470c0a 0xae02980990055 0x8c06b85790b09 0x126407181ab014a)) (q (w 0x3401581670632 0x59c24c80e3003e 0x14e006802b0632 0x14c06280510389) (w 0x21ea015c00d0056 0x160c17a824b1082 0x154439d40538056 0x1e43ce87391052))) (q (q (w 0x340158583011e 0x1f2a035c0570186 0x43c01d80e3139e 0x11d428e859d0106) (w 0x103c39b40a38186 0x29f428e80a3102a 0x20a412a80c30dda 0x20a40d340a38b06)) (q (w 0x1e404780a30186 0xac2c1805700d6 0x1ac04c805680d7 0x257c493839680af) (w 0xafc28d8563112a 0x14041a280b3099a 0x2942c180c7025a 0x2e402d80170046)))) (q (q (q (w 0x16c029800d00ea 0x1d405281370056 0x5e02b800d00a2 0x81443d40238f46) (w 0x16c02980de80b7 0x14400b808f0092 0x1440e340178046 0x17f418a4023802e)) (q (w 0xb2c25683b10e7e 0x33c0c4851703d6 0x1e4013801f06b2 0x36c006858300a2) (w 0x44c06183bb00b2 0x4dc01580170046 0x95a011c00d00ae 0x8c5358b0b00ba))) (q (q (w 0x15c00b80590a7e 0x3a442d40178056 0xc02011c15b0292 0x78401184990362) (w 0x2040a0858300e2 0x59c0cb829707f2 0x7c00b800d0056 0xac0cb829707f2)) (q (w 0x6bc006801702ce 0x29aa00bc0ff001b 0x3d200fc12301ee 0x7dc26881d7060e) (w 0x1d143f984248047 0x1f842f48713001a 0x151c23b84490bf6 0x1d143b28b16804f)))))))) (q (q (q (q (q (q (q (w 0x11dc3c98027001a 0x276408540278e26 0x27640ea402b836a 0x160c0134049836e) (w 0x1cf44df814280a3 0x1d5401e851d05be 0x1a5c1838023137a 0x9f42fd80930db2)) (q (w 0x7dc00c8041122a 0x10c23b87e10a8e 0x8e38986d90596 0xb742c785cf0179) (w 0x1b6404984d105be 0x1bbc37186f502ae 0x11dc2fd87e10046 0x1d52011c4d70a8e))) (q (q (w 0xc1a029c74f006a 0x245416580530086 0x151c33481f70db2 0x289a021c4770fc2) (w 0x74c2bd803b0cea 0x7438b80190c62 0x10c38a871b122e 0x1b9a00cca7d10d6)) (q (w 0x7641ad80438756 0x7dc31883230736 0x1bd40ab88230af6 0x6437786e30de2) (w 0x29f423b886b0fc2 0x98a00cc5490046 0x62011c21504fa 0x66013800d00a2)))) (q (q (q (w 0x32013c18b0171 0x84401340518bca 0x254028826909a2 0x11dc3f087130816) (w 0x1bb400684490bd2 0x2d400140198032 0x8c0f682668007 0x11242f48b0d0d0e)) (q (w 0xac2684027808e 0x7dc36c87ad0502 0x15ec1a481fe8057 0x264c44e4051962e) (w 0x168c47081d30646 0x15e01d84770f26 0x75a02cc1570d2d 0x2f202dc4770fc2))) (q (q (w 0x125c429406b8fca 0x2dc1c640718032 0x9f412f860680eb 0x1eb42ad81f70126) (w 0x11dc3f085470bf6 0x30c28e800d000a 0x64061851d00e6 0x1e603884490ce6)) (q (w 0x176c1ad83a10085 0x15ec19181f70c62 0x1bc441186f502ae 0x11dc43180790dde) (w 0x142021c00d00e2 0x8c015405182ae 0xcb4546815700a2 0x151c2fd80c30a3a))))) (q (q (q (q (w 0x193c22385ef0bba 0x2aa028c00d0892 0x73c34387af02ea 0x193c58b867300ca) (w 0x8c1d3818f0892 0x94c22385ef02ae 0x208c0ab84470bba 0x159402886ef0de2)) (q (w 0x1c400680190086 0x8ec02b83de8047 0x17ec3d686d901c2 0x245c22486730a8e) (w 0xcb438787170e2a 0x1cc55e867d0bc6 0x43c22486730a3a 0x111c2db80190186))) (q (q (w 0x8c3718071001a 0x8ec30340438aca 0x1b640fb81d313e6 0x151c2fd801d0f5a) (w 0x112432784470bba 0x1cc0218715122e 0x1b8c28e8005021e 0x11242db86730046)) (q (w 0x6403880c3088e 0x4fc0a14005801a 0x744343401d8caa 0x8e0238733004e) (w 0x94a013c2b70019 0x10e00684470bba 0x17ec021825f0f59 0x10e00684050a8e)))) (q (q (q (w 0x146006858306dd 0x3402880230086 0x2bd420340238b06 0x185c55e83c70f72) (w 0x9f43158669003a 0x1b6423a85470502 0x1202bc041122a 0x1960118051013a)) (q (w 0x1c639c80950809 0x15a039c05100ca 0x34039805787ea 0xe6402880050936) (w 0x1c4c03287390046 0x62c4b985148047 0x15a402d81d904b6 0x7dc48a86d909d6))) (q (q (w 0x19cc22385dd004a 0x10c37a80518892 0x14011849b001a 0x76c0d9806a80cb) (w 0x20d4006406b83b2 0x1cc4012406580ca 0x126c02180470e6a 0x1940068023000a)) (q (w 0x126c50180248087 0x1940068073800a 0x10e02180230dea 0xeec28c826100d5) (w 0x1ce401388b10912 0x20c04580950122 0x112420285dd0ce6 0x19626b800d088e)))))) (q (q (q (q (q (w 0x19424c802700e1 0x1440b8042804f 0xe6402b40658076 0x126c0328739001a) (w 0x9e0028043004e 0x3424d878d00a1 0x9c00280230dea 0x275a028c04306ee)) (q (w 0xb742b4802b04b6 0x1814012855b122a 0x14437584470bba 0x126c006879d0dd2) (w 0x1401186f50086 0x1bd403984d7004e 0x1c4c0068023004e 0x8e05a80d4800b))) (q (q (w 0x9e14d8165032d 0x11c22389a90371 0xa8c006404383ee 0x10e021872c80a3) (w 0x245436c86690069 0x10c00240358a8e 0x2e2002c6ed001a 0x292021c4570052)) (q (w 0x23c05240578f46 0x534268818b0db6 0x23fc13d82cb032e 0x19600689150db2) (w 0x15a035ca4b0149 0x3436c82cb1496 0x8440674005800a 0xf1c43887b880af)))) (q (q (q (w 0x5340aa80d3043a 0x1cb441a860903b2 0x11d4315859d012a 0x112433984470bba) (w 0x7dc093843b0816 0x1422038c00d000a 0x12d42e984b903aa 0x5340aa83230b26)) (q (w 0xa7c02d81d91336 0x1cb439d88350786 0x18e4315859d012a 0x19a422385dd08ea) (w 0x7dc038840b0a8e 0x135c00680050e26 0x29ac03d800280e3 0xe002800f0246))) (q (q (w 0x53c02d81b5023d 0x28dc0fb8787042a 0x15943f9883500d2 0x17bc30281270e26) (w 0x1ce2c2840b088e 0x1e602d818b0335 0x7dc535883500f6 0x1cea040c00d000a)) (q (w 0x160c3a6872d064a 0x1cc002840b0e8e 0x1400680710102 0x1c4c04a818280e3) (w 0x30c00680050816 0x1612038c0710032 0x16c0c5815d004e 0xc535883503ee))))) (q (q (q (q (w 0xe0068071000a 0x792039c29d032d 0x46c4eb835d07ca 0x27c061821107de) (w 0x18e42b280b5014a 0xed42c283c308ea 0x7640c5814d00e6 0x1cec41a81f700b6)) (q (w 0x1774535872d1616 0xc093840b088e 0xe006800500e2 0x11c227835b0b69) (w 0x1d14535872d00f6 0xc002840b001e 0x5ac05f407b801a 0x20c20e829d00e6))) (q (q (w 0x2144b684c30e96 0x1d143968b0b0e76 0x102c23a862b0246 0xc038800500f6) (w 0x1c601e8003801a 0x1742b184cd0295 0x149c10880af126e 0x286424485130a32)) (q (w 0xc8c22486730346 0x17620583c31336 0x18e411389c707dd 0x126450c407b88ea) (w 0xc8c03d80c300ba 0x254203899b083a 0x2c2c53580030e26 0x11d4315873b0786)))) (q (q (q (w 0x1c4002840b001a 0x23c03e801e80bb 0x4b40fc8009005a 0x1efc001805d004e) (w 0x7e0028b0b14d6 0x8e53580230b09 0x24047846f0afd 0x2c2c53587bf03f2)) (q (w 0x7dc185831080bb 0x13b42ba863303e6 0x1d1c02e874d0a52 0x1d2c2a386690046) (w 0x14006873b003e 0x1ea00fc00300e2 0x792011c99b0646 0x24c41a383e10706))) (q (q (w 0x101c061899b049e 0x18ac3898019012a 0xf0c00f84750c72 0x18a02ec0050816) (w 0x5ac1a081f9005a 0x254061802280c7 0x7c00187130032 0x102c038873b0786)) (q (w 0x18c0394019800a 0x7c001800d0032 0x145858a6b0f7e 0x4bc0a283048033) (w 0x1740fc808f005a 0xc091800d0aca 0x3ac038873b0f7e 0x17da001c00514d6))))))) (q (q (q (q (q (q (w 0x1d343cd8529019a 0x643a584bb0006 0x1a3c34186690e8a 0x14205801f0a8e) (w 0x12c4d840038dda 0xa002c88d0272 0x104c50c401982e6 0x62c014801301b2)) (q (w 0x12c09084990336 0x640018583001a 0xfec00240138e72 0x4e43d80030026) (w 0x160c0cd818b00a9 0x1b62009c0130032 0x4c04b80198d62 0x4e2c18003001a))) (q (q (w 0x18142ee80650e99 0x4e2c18013088e 0xc8c4cd83c30e75 0xf404184991432) (w 0x241c39c88c902e6 0x7e0018013001a 0x340cd818b0099 0x7e001808d003e)) (q (w 0x9bc268818b014d 0x9ec0cb88c9029a 0x3436c89150596 0x4c00184470bba) (w 0x4e001808d003e 0x47401d81f700f1 0x7e001800d0246 0xc04680370026)))) (q (q (q (w 0x3407f80138026 0x1ad404d81168047 0x1d2c14983b70d8e 0xc00689150e5a) (w 0x1aa009c0230026 0x4c00686d90596 0x7a009c003011a 0x7e0018013011a)) (q (w 0x8e091884f0061 0x4c001808d003e 0x4e09186ba8007 0x66200fc0030359) (w 0x45408780830186 0x11c001817d001a 0xd3c001817d001a 0xde0f784468063))) (q (q (w 0x2c2c018c0310dd9 0x11e48a800c8077 0xca025cb0b00a1 0x2452019c42305be) (w 0x1afc371804d8506 0x34585804b00a3 0x15614180468097 0x1201dc03b0095)) (q (w 0x12e4d28b59012e 0x34007834302f1 0xc000405d8076 0x1c4c2f2801080c7) (w 0x46337800d0d8e 0x17439c85830002 0x1d941c940018006 0x1c4c2f287450e96))))) (q (q (q (q (w 0x17fc00f8003001a 0x1614006800f0f5a 0x2c202ec0010e32 0x1ce4000800d003e) (w 0x6000858500ba 0x1164414808700cd 0x1ad44d586850f8e 0x343a3874d076e)) (q (w 0x42c18003001e 0x1d3200fc72d0076 0x1760fb8747006a 0x160c02e849b0021) (w 0x42a4803b0096 0x600f8739001a 0x340fb800f0f5d 0x2452008c0010e32))) (q (q (w 0x438c80110096 0xca000c03b001a 0x1c4c2f2874d0506 0x46001800d0d8e) (w 0xc249837d0275 0xce38c8046803f 0x5bc0b2806f0209 0x82400a40478006)) (q (w 0x11ec17a831b028e 0x224c07d8495008e 0x4741e880f1027a 0x6c165804302be) (w 0x3440df80290042 0x21c0e581a10046 0x4062803b001a 0x3140ac40158006)))) (q (q (q (w 0x6e000803b0006 0xc00081bd0075 0x4cc0b281908043 0x125448a827b020a) (w 0x3400d80210376 0x6e00a80030002 0x1b6c39d86850d3d 0x25c13d83170bfa)) (q (w 0x66413981f70186 0x1d34062800d0142 0x272c2b140218006 0x52c254853f0e0a) (w 0x6ec5288027020a 0x50424a81bf0b0a 0x6ec099808d02b2 0x31401d801b0042))) (q (q (w 0x5600a80030002 0xec00a802f1349 0xc4ca40018002 0xe640be8032802b) (w 0x2c2c2c180030002 0x863ce80008037 0x34001828302ed 0x9e01e80008047)) (q (w 0x1bb438980230d8d 0xe640be80210e72 0x1b22010c0030002 0xc006804d006e) (w 0xb7c0a886068047 0x1142ee80410516 0x101414789150db2 0x1c54388871b088e)))))) (q (q (q (q (q (w 0x340fb80230d86 0x22c14086068047 0x104389823b14c2 0x245436c800b0bba) (w 0xe640be8023088e 0x340fb80030002 0xe640be800d00a2 0x8400d80030002)) (q (w 0xe9451b401b804e 0x6e585801a8043 0x53429085591071 0x7dc42f89470422) (w 0x2240018493001a 0xd2011c7390d8e 0x15436786cb03ee 0x160c2a4849b0046))) (q (q (w 0x6c389800d120e 0xc000839902fa 0x41cc817d0066 0x9f401540238006) (w 0xe640be8010804f 0x401185830006 0x41cc817d0066 0x400d80130006)) (q (w 0xc01b800c8003 0x1f842fd80268023 0x8e2c180628037 0x6a00fc01f007d) (w 0x151c23b891502ae 0x61c00e401b8dde 0xac12f81571062 0x19a43f0828104fa)))) (q (q (q (w 0x245436c859d0bf6 0x135c37f854708ee 0x7c389800d0a92 0x6c371401d8046) (w 0x135c0068023003a 0x3b40064017802e 0x5e01880168037 0x762ab878b04cd)) (q (w 0x2ea00fc0030a15 0x4ac0b4801f0152 0x48c000800d002a 0xc00b8583001e) (w 0x28341c483b8802b 0xca42f5841f0cd6 0x220c133801d1266 0x543a285e50eca))) (q (q (w 0x1efc0308095050a 0x160c3a5840b0e26 0x56376800d002e 0x76314864f00e9) (w 0x7200fc01500c5 0xcac0ec85d90bd2 0x34205872d106a 0x5c0fc8854803b)) (q (w 0x117425e860e8047 0x4c42b78b4d08b6 0xa0413e830b0092 0x17a4083818b146e) (w 0x16431c87f10cd2 0x29f42a384490bb6 0x74011873b08ea 0x1d3426b800303ee))))) (q (q (q (q (w 0x1c4c2058095002a 0x5c00f87450bca 0x8200ac549001a 0x7c2f280150fe6) (w 0x5c2058713001a 0x1b40ef40158dda 0x5c53580150006 0x293c012874c802b)) (q (w 0x126c00a800d0b06 0x55c0038010802f 0x19a43f0804100a6 0x11dc005828104fa) (w 0x7dc48a86d90a8e 0x5c2a48583001a 0x6c3768713002a 0x2c3a003c0310e26))) (q (q (w 0x7e4054800904f6 0x1042004c21111fa 0x195c069827d00ee 0x7640c78155029e) (w 0x1cb441a860900b6 0x167423b87e1012a 0xd3401e840b0dfe 0x3ac24d8b2703ee)) (q (w 0x160c2a386690a92 0x1c4c00a874714d6 0x2e21d800d000e 0xc2c290852702fd) (w 0x17943538a370422 0x1a3c04a800b092a 0x11242f4874d0a8e 0x5400680030b06)))) (q (q (q (w 0x2e003840b0e26 0xa7c1d988db15dd 0x1d1c3968a5d0512 0x18a453e88150e9a) (w 0x167423b86210892 0x4639d840b0dfe 0x29c22d82cb00fd 0x136c4f3818b0772)) (q (w 0x23c00480030072 0x2c9c1a680110732 0x3c0918001149e 0x151c33487bf00c2) (w 0x29f443587470e9a 0x29ac2c184490bd2 0x102c3898015001a 0x26003800b0e76))) (q (q (w 0x2424a82e10d4d 0x3400780950016 0x1c2058713002a 0x279a004c6ed0006) (w 0x1e1c18888d30ff2 0x1d1c0018a4f03ee 0x151c2fd8a7d10d6 0xa143a68015001a)) (q (w 0x2e38980090e96 0x29ac05a805700d1 0x102c22485e90012 0x55c0054011800e) (w 0x441428a37029e 0x1c4c00684490bd2 0x1c004874b0816 0x2d409940098dda))))))))) (q (q (q (w 0xc0038a6b0012 0x17c14c81088017 0x4ca008c0010006 0x13c08240178006) (w 0xb400082990022 0x29ac00a800d0012 0x2c00387bf0006 0x2c09680168017)) (q (w 0x1e0038a6b0012 0x340fb820101b9 0x4d400c4009800e 0x160c000800d0012) (w 0x2340024009800e 0x3400480fe800b 0x21ec00780048013 0x1c0048013000e))) (w 0x26c0468198800b 0x40018007000a 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h48 h55 h56 h59 h61 h67 h69 h95 h96 h112 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 (R u32 Z1200 32) 56),Z2179,Z3617⟩,⟨(R (R Z510 u66 66) u73 73),(R u32 Z1399 32),(R u63 Z2398 63),Z3854⟩,⟨Z723,(R u63 Z1569 63),(R (R Z2801 u114 114) u120 120),(R (R Z4025 u48 48) u112 112)⟩,⟨(R u82 Z1008 82),(R u40 (R u34 Z1906 34) 40),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u82 Z1008 82)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R Z1256 u17 17),Z2231,Z3684⟩,⟨Z557,Z1440,(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨(R (R Z776 u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2960 u123 123) u125 125),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u69 Z1057 69),Z1971,Z3341,(R u69 Z1057 69)⟩⟩,⟨⟨Z317,(R u18 Z1306 18),Z2294,Z3749⟩,⟨Z617,(R (R Z1495 u95 95) u125 125),Z2655,Z3922⟩,⟨(R u18 Z891 18),(R (R Z1795 u67 67) u97 97),Z2997,Z4131⟩,⟨(R u82 Z1109 82),Z2070,Z3491,(R u82 Z1109 82)⟩⟩,⟨⟨Z353,Z1355,(R Z2351 u48 48),Z3809⟩,⟨(R u69 Z658 69),(R u32 Z1516 32),Z2745,Z3963⟩,⟨Z948,Z1860,(R u128 Z3115 128),Z948⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3559,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1230 u96 96) u120 120),(R Z2195 u59 59),Z3632⟩,⟨Z522,Z1404,Z2488,Z3861⟩,⟨Z729,(R u32 Z1617 32),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4032⟩,⟨Z1021,(R u40 (R u34 Z1917 34) 40),Z3318,Z1021⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1265,Z2252,Z3719⟩,⟨(R (R Z564 u67 67) u73 73),Z1452,Z2624,Z3897⟩,⟨(R u32 Z783 32),Z1754,Z2966,Z4064⟩,⟨Z1064,(R (R Z2006 u104 104) u111 111),Z3446,Z1064⟩⟩,⟨⟨(R Z323 u5 5),(R u82 Z1323 82),(R Z2302 u61 61),Z3771⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),(R Z2671 u50 50),Z3934⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z3071,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u82 Z1121 82),(R Z2088 u33 33),Z3498,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z403 u104 104),(R Z1367 u59 59),Z2363,Z3826⟩,⟨(R Z667 u73 73),Z1534,(R (R Z2752 u119 119) u125 125),Z3970⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z1877 u5 5) u33 33),Z3195,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3575,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z185,Z1235,Z2205,Z3641⟩,⟨Z529,(R u32 Z1412 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3874⟩,⟨Z749,(R (R u32 Z1628 32) u64 64),Z2932,Z4040⟩,⟨Z1032,(R u98 Z1948 98),Z3324,Z1032⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1285 u73 73) u81 81),Z2259,Z3733⟩,⟨Z597,Z1468,(R (R Z2642 u119 119) u123 123),Z3906⟩,⟨(R u32 Z794 32),Z1766,Z2977,Z4109⟩,⟨Z1076,(R (R Z2010 u111 111) u119 119),Z3463,Z1076⟩⟩,⟨⟨Z334,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3789⟩,⟨(R Z640 u5 5),(R u32 Z1503 32),Z2693,Z3940⟩,⟨Z924,(R u98 Z1828 98),(R (R Z3092 u59 59) u64 64),Z4155⟩,⟨Z1135,Z2096,Z3521,Z1135⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),Z2375,Z3835⟩,⟨Z713,Z1546,(R u56 Z2757 56),Z3976⟩,⟨(R u18 Z972 18),Z1886,(R (R Z3200 u61 61) u64 64),(R u18 Z972 18)⟩,⟨(R u32 Z1187 32),(R u98 Z2157 98),Z3589,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1247,(R (R Z2221 u111 111) u123 123),Z3651⟩,⟨Z536,Z1428,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3881⟩,⟨(R Z772 u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2938 u59 59) u61 61),Z4048⟩,⟨(R (R Z1048 u5 5) u17 17),Z1958,Z3333,(R (R Z1048 u5 5) u17 17)⟩⟩,⟨⟨Z288,(R u18 Z1297 18),(R Z2275 u112 112),Z3739⟩,⟨Z612,(R Z1473 u61 61),Z2647,Z3913⟩,⟨Z808,Z1778,(R Z2991 u50 50),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u18 Z1087 18),(R (R u40 Z2033 40) u48 48),Z3469,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 Z341 69),Z1341,Z2329,Z3801⟩,⟨Z648,Z1510,(R (R Z2721 u55 55) u61 61),Z3951⟩,⟨Z936,(R Z1850 u104 104),(R u128 Z3108 128),Z4161⟩,⟨(R Z1154 u55 55),(R (R Z2115 u73 73) u97 97),Z3539,(R Z1154 u55 55)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),(R Z2379 u112 112),Z3845⟩,⟨Z719,(R u63 (R u32 Z1560 32) 63),(R u56 Z2768 56),Z4018⟩,⟨(R u82 Z998 82),(R u69 Z1893 69),(R u128 Z3218 128),(R u82 Z998 82)⟩,⟨(R u56 Z1192 56),Z2166,Z3613,(R u56 Z1192 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u56 (R u32 Z1202 32) 56),Z2185,Z3618⟩,⟨Z512,(R u32 Z1400 32),(R u63 Z2399 63),Z3858⟩,⟨Z724,(R u63 Z1571 63),(R (R Z2805 u114 114) u120 120),Z4028⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),(R u128 (R u127 Z3291 127) 128),(R u82 Z1009 82)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R Z1259 u17 17),Z2233,Z3686⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1441 u96 96),(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨Z777,Z1746,(R (R Z2961 u123 123) u125 125),Z4059⟩,⟨Z1058,(R Z1984 u55 55),Z3385,Z1058⟩⟩,⟨⟨Z318,(R u82 Z1316 82),(R Z2297 u61 61),Z3756⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),Z2656,Z3923⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1796 u67 67) u97 97),Z2998,Z4132⟩,⟨(R u82 Z1113 82),Z2076,Z3493,(R u82 Z1113 82)⟩⟩,⟨⟨Z400,(R Z1363 u59 59),(R Z2355 u48 48),Z3813⟩,⟨(R u69 Z659 69),Z1525,(R (R Z2747 u119 119) u125 125),Z3964⟩,⟨Z950,Z1866,(R Z3121 u123 123),Z950⟩,⟨(R Z1178 u119 119),(R u34 Z2131 34),Z3560,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1232 u96 96) u120 120),(R Z2196 u59 59),Z3633⟩,⟨Z524,(R u32 Z1406 32),Z2499,Z3866⟩,⟨Z735,(R u32 Z1618 32),Z2912,Z4033⟩,⟨Z1023,(R u34 Z1922 34),Z3319,Z1023⟩⟩,⟨⟨(R u69 Z244 69),Z1268,Z2253,Z3722⟩,⟨Z565,Z1453,Z2630,Z3900⟩,⟨(R u32 Z785 32),Z1763,Z2968,Z4104⟩,⟨(R u69 Z1065 69),(R (R Z2007 u104 104) u119 119),Z3452,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 Z328 69),(R u82 Z1325 82),Z2307,Z3773⟩,⟨Z630,Z1500,Z2681,Z3935⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u40 (R u34 Z1810 34) 40),Z3086,(R (R Z4139 u48 48) u112 112)⟩,⟨Z1129,(R Z2089 u33 33),Z3500,Z1129⟩⟩,⟨⟨(R Z404 u104 104),Z1369,Z2364,Z3829⟩,⟨Z671,Z1535,Z2753,Z3971⟩,⟨(R (R Z966 u67 67) u81 81),Z1880,Z3196,(R (R Z966 u67 67) u81 81)⟩,⟨Z1182,(R u98 Z2151 98),Z3577,Z1182⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1236,Z2211,Z3642⟩,⟨Z530,(R u32 Z1413 32),Z2525,Z3875⟩,⟨Z750,(R (R u32 Z1629 32) u64 64),(R (R Z2933 u59 59) u61 61),(R (R Z4041 u48 48) u112 112)⟩,⟨Z1038,(R u98 Z1949 98),Z3325,Z1038⟩⟩,⟨⟨(R u69 Z281 69),(R (R Z1286 u73 73) u81 81),Z2265,Z3735⟩,⟨Z599,(R Z1469 u61 61),(R Z2644 u123 123),Z3908⟩,⟨(R Z799 u48 48),(R Z1768 u33 33),Z2978,Z4112⟩,⟨(R u18 Z1077 18),(R u56 (R u40 Z2014 40) 56),Z3464,(R u18 Z1077 18)⟩⟩,⟨⟨Z335,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3792⟩,⟨(R Z643 u5 5),(R u32 Z1504 32),(R (R Z2696 u114 114) u120 120),Z3943⟩,⟨Z926,(R u98 Z1829 98),(R (R Z3093 u59 59) u64 64),Z4156⟩,⟨Z1141,Z2102,Z3524,Z1141⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),(R Z2376 u112 112),Z3837⟩,⟨Z716,(R Z1548 u96 96),Z2761,Z3979⟩,⟨(R u18 Z981 18),(R u69 Z1887 69),(R (R Z3201 u61 61) u64 64),(R u18 Z981 18)⟩,⟨(R u56 Z1189 56),(R u98 Z2160 98),Z3591,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1248,(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨Z544,Z1429,Z2594,Z3882⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1735 98),Z2947,Z4049⟩,⟨Z1051,(R u40 Z1959 40),Z3335,Z1051⟩⟩,⟨⟨Z300,(R u18 Z1299 18),Z2276,Z3741⟩,⟨Z613,Z1478,(R u56 Z2652 56),Z3916⟩,⟨Z814,Z1780,Z2992,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u18 Z1094 18),Z2064,Z3471,(R u18 Z1094 18)⟩⟩,⟨⟨(R u69 Z342 69),Z1343,Z2335,Z3803⟩,⟨(R u69 Z652 69),(R u32 Z1512 32),(R (R Z2722 u55 55) u61 61),(R (R Z3952 u48 48) u112 112)⟩,⟨Z937,Z1852,(R u128 Z3110 128),Z4167⟩,⟨(R Z1155 u55 55),(R u34 Z2119 34),Z3540,(R Z1155 u55 55)⟩⟩,⟨⟨Z497,Z1394,(R Z2381 u112 112),Z3847⟩,⟨Z720,(R u63 (R u32 Z1562 32) 63),(R Z2778 u50 50),Z4022⟩,⟨(R u82 Z999 82),(R u69 Z1894 69),(R u128 Z3219 128),(R u82 Z999 82)⟩,⟨(R u32 Z1196 32),Z2170,Z3614,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1211,(R Z2191 u59 59),Z3619⟩,⟨Z518,(R u32 Z1401 32),(R u63 Z2401 63),Z3859⟩,⟨Z725,(R u63 Z1572 63),(R u56 Z2872 56),Z4029⟩,⟨(R u82 Z1011 82),(R u34 Z1911 34),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u82 Z1011 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R Z1260 u17 17),(R Z2245 u48 48),Z3691⟩,⟨(R (R Z560 u67 67) u73 73),(R Z1442 u96 96),(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨Z779,Z1751,(R (R Z2964 u123 123) u125 125),Z4060⟩,⟨(R u69 Z1059 69),Z1997,Z3424,(R u69 Z1059 69)⟩⟩,⟨⟨Z319,(R u82 Z1319 82),(R Z2299 u61 61),Z3763⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),(R u56 Z2664 56),Z3924⟩,⟨(R u82 Z906 82),Z1799,(R Z3016 u114 114),(R (R Z4135 u48 48) u112 112)⟩,⟨(R u82 Z1115 82),Z2077,Z3495,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z401 u104 104),(R Z1364 u59 59),Z2361,Z3817⟩,⟨Z660,Z1532,(R (R Z2748 u119 119) u125 125),Z3965⟩,⟨Z952,(R (R Z1874 u5 5) u33 33),Z3177,Z952⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3572,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1233 u96 96) u120 120),Z2198,Z3635⟩,⟨Z525,(R u32 Z1407 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3868⟩,⟨Z747,(R u32 Z1620 32),Z2921,Z4034⟩,⟨Z1025,(R u98 Z1936 98),Z3321,Z1025⟩⟩,⟨⟨(R u69 Z275 69),Z1274,Z2257,Z3726⟩,⟨Z593,Z1455,Z2636,Z3901⟩,⟨(R u32 Z789 32),Z1764,Z2969,(R (R Z4105 u48 48) u112 112)⟩,⟨(R u69 Z1069 69),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3460,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1328 82),(R (R Z2323 u111 111) u125 125),Z3774⟩,⟨Z631,(R u32 Z1501 32),Z2682,Z3938⟩,⟨Z917,(R u40 (R u34 Z1811 34) 40),Z3087,(R (R Z4140 u48 48) u112 112)⟩,⟨Z1130,Z2091,Z3505,Z1130⟩⟩,⟨⟨(R Z405 u104 104),Z1370,Z2365,Z3830⟩,⟨Z694,Z1536,(R u56 Z2755 56),(R (R Z3972 u48 48) u112 112)⟩,⟨(R (R Z967 u67 67) u81 81),Z1881,(R (R Z3198 u61 61) u64 64),(R (R Z967 u67 67) u81 81)⟩,⟨(R u32 Z1184 32),(R u98 Z2152 98),Z3578,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1239,(R (R Z2217 u111 111) u123 123),Z3644⟩,⟨Z531,Z1423,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3879⟩,⟨Z751,(R (R u32 Z1630 32) u64 64),(R (R Z2934 u59 59) u61 61),Z4044⟩,⟨(R (R Z1044 u5 5) u17 17),(R u98 Z1950 98),Z3327,(R (R Z1044 u5 5) u17 17)⟩⟩,⟨⟨(R u69 Z282 69),(R u18 Z1290 18),Z2269,Z3737⟩,⟨Z600,(R Z1470 u61 61),(R (R Z2645 u119 119) u123 123),(R (R Z3909 u48 48) u112 112)⟩,⟨Z804,(R Z1769 u33 33),(R Z2989 u50 50),Z4113⟩,⟨(R u18 Z1081 18),(R u56 (R u40 Z2017 40) 56),Z3465,(R u18 Z1081 18)⟩⟩,⟨⟨Z336,(R u82 Z1334 82),(R Z2327 u125 125),Z3799⟩,⟨(R u69 Z646 69),Z1507,(R (R Z2699 u114 114) u120 120),Z3944⟩,⟨Z934,(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64),Z4157⟩,⟨(R Z1151 u55 55),(R (R Z2112 u73 73) u97 97),Z3536,(R Z1151 u55 55)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1391 u123 123),(R Z2377 u112 112),Z3840⟩,⟨Z717,(R Z1552 u96 96),Z2762,Z3980⟩,⟨(R u18 Z985 18),(R u69 Z1888 69),(R u128 Z3215 128),(R u18 Z985 18)⟩,⟨(R u32 Z1190 32),(R u98 Z2161 98),Z3596,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1251,Z2223,Z3670⟩,⟨Z545,Z1430,Z2604,Z3883⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1736 98),Z2958,Z4053⟩,⟨(R u69 Z1052 69),(R u40 Z1962 40),Z3337,(R u69 Z1052 69)⟩⟩,⟨⟨Z308,(R u18 Z1302 18),Z2281,Z3742⟩,⟨Z614,Z1490,(R u56 Z2653 56),Z3918⟩,⟨(R (R Z829 u96 96) u112 112),Z1789,Z2994,Z4127⟩,⟨(R u82 Z1103 82),Z2065,Z3488,(R u82 Z1103 82)⟩⟩,⟨⟨Z346,Z1344,Z2337,Z3805⟩,⟨(R u69 Z653 69),(R u32 Z1513 32),(R (R Z2724 u55 55) u61 61),Z3959⟩,⟨(R Z940 u17 17),Z1854,Z3113,(R Z940 u17 17)⟩,⟨Z1167,(R u34 Z2122 34),Z3543,Z1167⟩⟩,⟨⟨Z498,(R u32 Z1395 32),(R u63 Z2394 63),Z3848⟩,⟨Z721,(R u63 (R u32 Z1563 32) 63),Z2787,Z4023⟩,⟨(R u82 Z1000 82),(R u69 Z1898 69),Z3222,(R u82 Z1000 82)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2172,Z3615,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1214,(R Z2193 u59 59),Z3620⟩,⟨Z519,Z1403,(R u63 Z2402 63),Z3860⟩,⟨Z726,(R u63 Z1573 63),(R u56 (R u40 Z2878 40) 56),Z4031⟩,⟨(R u82 Z1012 82),(R u40 (R u34 Z1916 34) 40),Z3317,(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1262,(R Z2249 u48 48),Z3706⟩,⟨(R (R Z562 u67 67) u73 73),Z1447,Z2623,Z3896⟩,⟨(R u32 Z780 32),Z1752,Z2965,Z4063⟩,⟨(R u69 Z1063 69),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3445,(R u69 Z1063 69)⟩⟩,⟨⟨Z320,(R u82 Z1322 82),(R Z2300 u61 61),Z3765⟩,⟨Z622,(R Z1498 u125 125),(R u56 Z2665 56),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R Z3017 u114 114),(R (R Z4136 u48 48) u112 112)⟩,⟨(R u82 Z1120 82),Z2080,Z3496,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z402 u104 104),(R Z1366 u59 59),Z2362,Z3823⟩,⟨(R u69 Z664 69),Z1533,(R (R Z2750 u119 119) u125 125),Z3969⟩,⟨Z961,(R (R Z1875 u5 5) u33 33),Z3194,Z961⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3574,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1234 u96 96) u120 120),Z2200,Z3639⟩,⟨Z528,(R u32 Z1411 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3873⟩,⟨Z748,(R u32 Z1623 32),Z2922,Z4038⟩,⟨Z1027,(R u98 Z1937 98),Z3323,Z1027⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1282 u73 73) u81 81),Z2258,Z3732⟩,⟨Z595,Z1464,(R (R Z2641 u119 119) u123 123),Z3902⟩,⟨(R u32 Z791 32),Z1765,Z2972,Z4108⟩,⟨(R Z1071 u81 81),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3462,(R Z1071 u81 81)⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1329 82),(R Z2324 u111 111),Z3787⟩,⟨Z634,(R u32 Z1502 32),Z2683,Z3939⟩,⟨Z922,(R u98 Z1827 98),Z3091,Z4153⟩,⟨Z1132,Z2093,Z3517,Z1132⟩⟩,⟨⟨(R u1 Z415 1),Z1381,Z2374,Z3833⟩,⟨Z707,Z1545,(R u56 Z2756 56),Z3975⟩,⟨(R u18 Z971 18),(R u69 Z1882 69),(R (R Z3199 u61 61) u64 64),(R u18 Z971 18)⟩,⟨(R u56 Z1186 56),(R u98 Z2154 98),Z3579,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1242,(R (R Z2219 u111 111) u123 123),Z3649⟩,⟨Z532,Z1424,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3880⟩,⟨(R Z771 u95 95),(R (R u32 Z1631 32) u64 64),(R (R Z2935 u59 59) u61 61),Z4045⟩,⟨(R (R Z1046 u5 5) u17 17),(R Z1955 u104 104),Z3328,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨Z287,(R u18 Z1293 18),(R Z2270 u112 112),Z3738⟩,⟨Z606,(R Z1471 u61 61),(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨Z805,Z1777,(R Z2990 u50 50),Z4114⟩,⟨(R u18 Z1083 18),(R u56 (R u40 Z2021 40) 56),Z3467,(R u18 Z1083 18)⟩⟩,⟨⟨(R u69 Z340 69),Z1337,(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨Z647,Z1509,Z2700,Z3945⟩,⟨Z935,(R u98 Z1841 98),(R (R Z3096 u59 59) u64 64),Z4160⟩,⟨(R Z1153 u55 55),(R (R Z2114 u73 73) u97 97),Z3538,(R Z1153 u55 55)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),(R Z2378 u112 112),Z3841⟩,⟨Z718,(R u63 (R u32 Z1557 32) 63),(R u56 Z2767 56),Z4017⟩,⟨(R u82 Z997 82),Z1892,(R u128 Z3217 128),(R u82 Z997 82)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u98 Z2163 98),Z3602,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1254,Z2226,Z3683⟩,⟨Z548,Z1436,(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z4055⟩,⟨Z1053,(R u40 Z1965 40),Z3339,Z1053⟩⟩,⟨⟨Z310,(R u18 Z1303 18),Z2285,Z3745⟩,⟨Z616,(R Z1494 u95 95),(R u56 Z2654 56),Z3919⟩,⟨(R u18 Z890 18),(R (R Z1794 u67 67) u97 97),Z2995,Z4128⟩,⟨(R u82 Z1107 82),Z2067,Z3489,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z351 u67 67),Z1349,Z2339,Z3806⟩,⟨Z654,(R u32 Z1515 32),(R (R Z2726 u55 55) u61 61),Z3960⟩,⟨(R Z941 u17 17),Z1855,(R u128 Z3114 128),(R Z941 u17 17)⟩,⟨(R Z1176 u95 95),(R u34 Z2125 34),Z3553,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1398,(R u63 Z2396 63),Z3849⟩,⟨Z722,(R u63 Z1566 63),Z2788,Z4024⟩,⟨(R u82 Z1007 82),(R Z1899 u97 97),(R u63 Z3246 63),(R u82 Z1007 82)⟩,⟨(R u32 Z1199 32),Z2174,Z3616,(R u32 Z1199 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
