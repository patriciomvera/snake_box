import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123159127523406) (lf 155655) (lf 155655)) (lf 792729753094504590) (lf 5973385299) (lf 3490079)) (node (lf 47832446984211) (lf 101167352135830) (lf 51133398278171) (lf 3424599)) (node (lf 88521357615247) (lf 4094107697) (lf 8634112179769926238370) (lf 83572547584016)) (node (lf 127005875314855) (lf 99740291179273090748661770) (lf 133605898215603) (lf 11678277678))) (node (node (node (lf 2885902347) (lf 128657491050586) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 48934106587207) (lf 3359023)) (node (lf 7969714099905612644488) (lf 136901614297269) (lf 53332555817045) (lf 3490145)) (node (lf 53328528777233) (lf 1728707) (lf 1612345298024710182) (lf 128652524994576)) (node (lf 15637815465) (lf 14832738507) (lf 2039929) (lf 1876131))) (node (node (node (lf 43433863667727) (lf 133056342933606) (lf 43433863667727) (lf 43433863667727)) (lf 1089971177462849698) (lf 118761685926038) (lf 3391803)) (node (lf 85232590957988797898440714) (lf 103916399583387) (lf 123709890863261) (lf 3457387)) (node (lf 123705863905425) (lf 56630687948871) (lf 1925227) (lf 126454038577176)) (node (lf 129205167038635) (lf 13893189774) (lf 7315628093) (lf 119858981978166))) (node (node (lf 5570224147) (lf 12685058197) (lf 66526963769369) (lf 3342661)) (node (lf 121506572181645) (lf 499757) (lf 105784551419033653416149022) (lf 3449251)) (node (lf 1482921) (lf 7047028807) (lf 892973) (lf 133051376877596)) (node (lf 15906218155) (lf 63227757764691) (lf 3326211) (lf 13825065027)))) (node (node (node (node (lf 2617368583) (lf 128656685744206) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 7852466261) (lf 3195173)) (node (lf 47832446984199) (lf 1515577) (lf 12765570287955624935450) (lf 3359067)) (node (lf 87971601793166) (lf 1441185969646010416) (lf 860261) (lf 10939924496)) (node (lf 1035927981128999074) (lf 129207314800843) (lf 1099011914909499570) (lf 12483584058))) (node (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 63225610018867) (lf 47834326425623) (lf 3506479)) (node (lf 1269787) (lf 136901614280857) (lf 6241869909) (lf 3309923)) (node (lf 6509830169) (lf 1679555) (lf 127558852591782) (lf 86871619387416)) (node (lf 1400875) (lf 1062970472097464460) (lf 66527500640313) (lf 15704809578))) (node (node (node (lf 113811198713999) (lf 136355683172466) (lf 113811198713999) (lf 113811198713999)) (lf 4094074931) (lf 53332287348821) (lf 3350935)) (node (lf 120409073901723) (lf 103366643761306) (lf 995415378645057692) (lf 3457393)) (node (lf 417827) (lf 98530627489893313900199942) (lf 1630362445917274154) (lf 86871887822876)) (node (lf 1053944578930204834) (lf 647245) (lf 208914457788476) (lf 128655075131446))) (node (node (lf 117108525703317) (lf 31339772796951) (lf 119311441764505) (lf 3162443)) (node (lf 8117414157133615939724) (lf 103916332548268) (lf 6510321697) (lf 3375485)) (node (lf 1368103) (lf 15638012103) (lf 7315726385) (lf 100066161770526)) (node (lf 15906349229) (lf 63227757748243) (lf 3514795) (lf 14631329882)))) (node (node (node (node (lf 4765048839) (lf 123159664394326) (lf 4765048839) (lf 4765048839)) (lf 3288719401) (lf 14832804051) (lf 3326245)) (node (lf 118209782210711) (lf 8120639543) (lf 121510733373595) (lf 3490139)) (node (lf 2214846493) (lf 1441184869865881632) (lf 1908965) (lf 9664225296)) (node (lf 3825606697) (lf 1053962173398212802) (lf 66528306159669) (lf 13825064995))) (node (node (node (lf 17043571204103) (lf 15436914790) (lf 17043571204103) (lf 17043571204103)) (lf 63225610002451) (lf 12617996333166656798742) (lf 3309875)) (node (lf 32437673615379) (lf 33539064487963) (lf 6510321741) (lf 3424615)) (node (lf 88521357631633) (lf 1876169) (lf 7047274537) (lf 102264782405656)) (node (lf 32438747488267) (lf 5302214671) (lf 1693419987324829752) (lf 13087653934))) (node (node (lf 720655664502898824) (lf 7852204085) (lf 53332287348761) (lf 3473729)) (node (lf 119859250970779) (lf 4094124085) (lf 6510338127) (lf 3424627)) (node (lf 1466531) (lf 127008023060679) (lf 129758144512170) (lf 13087506460)) (node (lf 7315234859) (lf 6510206993) (lf 2031840) (lf 117660227125306))) (node (node (lf 17044108140563) (lf 11437260579666835849238) (lf 136903762043081) (lf 3457359)) (node (lf 18144022454287) (lf 516143) (lf 15101304993) (lf 3539325)) (node (lf 30239724199943) (lf 1663051) (lf 1990771) (lf 117658348077086)) (node (lf 26941189316623) (lf 120410953392339) (lf 3424537) (lf 15436636262)))) (node (node (node (node (lf 109962438312073) (lf 136353804124246) (lf 109962438312073) (lf 109962438312073)) (lf 401453) (lf 16443449557) (lf 3162411)) (node (lf 1253401) (lf 3825541145) (lf 120960977551514) (lf 3211615)) (node (lf 6509830175) (lf 680003) (lf 56631493189671) (lf 123154966773776)) (node (lf 11342766217) (lf 761933) (lf 8121131061) (lf 14631067738))) (node (node (node (lf 25840603750411) (lf 16242221170) (lf 25840603750411) (lf 25840603750411)) (lf 102816619602099) (lf 119311441649815) (lf 3473719)) (node (lf 50031738740763) (lf 11584834534455803985946) (lf 123709890978005) (lf 3342697)) (node (lf 123705863954577) (lf 1026937276964864194) (lf 8121032745) (lf 119856968712216)) (node (lf 90067113590792198824411146) (lf 113813078204559) (lf 16712016089) (lf 102266795671606))) (node (node (lf 1543675923) (lf 12148170901) (lf 53332287332377) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 4094124085) (lf 6376087583) (lf 3252619)) (node (lf 1384611) (lf 1035945575462789314) (lf 893035) (lf 123155772080156)) (node (lf 7315365933) (lf 794641) (lf 3227907) (lf 15369453626))) (node (node (lf 47830433718279) (lf 101717107859607) (lf 123709622395033) (lf 3195219)) (node (lf 86441664369572614550798350) (lf 4228309039) (lf 106993846205060452603936802) (lf 3441023)) (node (lf 88859811084653856798556166) (lf 58829979639883) (lf 1666395641519816786) (lf 126454441230366)) (node (lf 11142112670088899641358) (lf 981902380739748034) (lf 3490077) (lf 16643981379))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825253454) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96768768688270) (lf 6241820755) (lf 3522847)) (node (lf 30238650327047) (lf 828762948696850582) (lf 50033349713947) (lf 3473751)) (node (lf 88521357582479) (lf 4094107681) (lf 8929260084949279064226) (lf 85771570872336)) (node (lf 127005875364007) (lf 120410416455883) (lf 134156727894226) (lf 12214255651))) (node (node (node (lf 5033385995) (lf 133055537627226) (lf 5033385995) (lf 5033385995)) (lf 97318457409704) (lf 48934106587159) (lf 3408175)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 53332555817037) (lf 3514795)) (node (lf 6509830173) (lf 1859779) (lf 127008828350631) (lf 133050571571216)) (node (lf 12416524425) (lf 15906480331) (lf 66528306077785) (lf 15435874339))) (node (node (node (lf 81605370723237347941498886) (lf 136354877866086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1089973376486105250) (lf 118761685827734) (lf 3473723)) (node (lf 102815008792731) (lf 102816351084699) (lf 1008927827197329612) (lf 3285391)) (node (lf 1335331) (lf 47834057990151) (lf 58830516477995) (lf 128653061865496)) (node (lf 129205167055019) (lf 13893157006) (lf 208914994790492) (lf 123157516910646))) (node (node (lf 3422773267) (lf 16443220149) (lf 66526426767385) (lf 3162439)) (node (lf 6936696433977169445004) (lf 499741) (lf 1843297) (lf 3539321)) (node (lf 1482925) (lf 729161) (lf 130307833233580) (lf 136349911810076)) (node (lf 12685025453) (lf 63228026200147) (lf 3350935) (lf 13826023502)))) (node (node (node (node (lf 4764852231) (lf 133054732320846) (lf 4764852231) (lf 4764852231)) (lf 3288719405) (lf 5973385237) (lf 3227941)) (node (lf 100615985504407) (lf 3825655861) (lf 12765570287405265141786) (lf 3391835)) (node (lf 87971601760398) (lf 1441185969646010400) (lf 893029) (lf 95667175669776)) (node (lf 1384489) (lf 981897982156300482) (lf 133605831098546) (lf 1597475))) (node (node (node (lf 94568470151309) (lf 128657893703776) (lf 94568470151309) (lf 94568470151309)) (lf 63225878454323) (lf 12617996333166656897094) (lf 3522863)) (node (lf 32437673631771) (lf 1116994424494424216) (lf 6241869901) (lf 3342691)) (node (lf 6509830161) (lf 1745091) (lf 127008761233574) (lf 10200834072)) (node (lf 32438747504683) (lf 1695823) (lf 1693419988130267224) (lf 16241680498))) (node (node (lf 113811198828687) (lf 7852171315) (lf 66526426882133) (lf 3375425)) (node (lf 102265185861787) (lf 846779546229620890) (lf 1008927826794610844) (lf 3482023)) (node (lf 811043) (lf 98531217785703672605851654) (lf 1630361895557480490) (lf 10940022812)) (node (lf 1053944579064422562) (lf 6510207049) (lf 778303) (lf 136351656640566))) (node (node (lf 116560313385109) (lf 31339772698647) (lf 123709622509769) (lf 3293515)) (node (lf 8117414157133615890572) (lf 103915929829532) (lf 6510288929) (lf 3391869)) (node (lf 30239724216359) (lf 13490512009) (lf 892977) (lf 102265185058846)) (node (lf 1433647) (lf 102157552558725185994768402) (lf 3547567) (lf 15033983072)))) (node (node (node (node (lf 92919001391241) (lf 14362124374) (lf 92919001391241) (lf 92919001391241)) (lf 3288719377) (lf 16443416787) (lf 3162407)) (node (lf 100066162573463) (lf 66524279136281) (lf 120410684874907) (lf 3539291)) (node (lf 2214846489) (lf 1597507) (lf 1941733) (lf 13087408144)) (node (lf 7046897705) (lf 1679437) (lf 7852679253) (lf 13825761358))) (node (node (node (lf 25840603766799) (lf 15704342629) (lf 25840603766799) (lf 25840603766799)) (lf 92484965266054652776169490) (lf 12617996332616565440534) (lf 3326259)) (node (lf 50029859659795) (lf 33539064422427) (lf 6510321693) (lf 3457383)) (node (lf 123705863954589) (lf 1745101) (lf 66527500755017) (lf 13087473688)) (node (lf 58827831894059) (lf 5302181903) (lf 16712114409) (lf 113261375242286))) (node (node (lf 792721505079378060) (lf 7852236853) (lf 66526426882121) (lf 3506497)) (node (lf 1286173) (lf 4094124077) (lf 6510338079) (lf 3506547)) (node (lf 1859747) (lf 127008023109831) (lf 129758144315562) (lf 113260167282716)) (node (lf 4094042157) (lf 647185) (lf 3162371) (lf 119859250413626))) (node (node (lf 47830433718291) (lf 11437260579116744491030) (lf 119311441666201) (lf 3490127)) (node (lf 18144022421519) (lf 516127) (lf 123709823844512) (lf 3359103)) (node (lf 56628540203047) (lf 50033081294923) (lf 64329148555315) (lf 119857371365406)) (node (lf 25841409253391) (lf 133605092925651) (lf 3522841) (lf 15704342595)))) (node (node (node (node (lf 1812062219) (lf 123159932829786) (lf 1812062219) (lf 1812062219)) (lf 401449) (lf 16443482325) (lf 3244331)) (node (lf 48932092911641) (lf 8120639529) (lf 990912328639266970) (lf 3318163)) (node (lf 2214830105) (lf 811075) (lf 1612345848116297798) (lf 9664503824)) (node (lf 15637749927) (lf 893005) (lf 112434528969722038816768052) (lf 15033172003))) (node (node (node (lf 43432789794827) (lf 16643981413) (lf 43432789794827) (lf 43432789794827)) (lf 133603213615283) (lf 118211661586583) (lf 3506487)) (node (lf 50031738707987) (lf 11584834533905444192282) (lf 123709890977997) (lf 3359083)) (node (lf 88521223381137) (lf 1630279) (lf 108807751456828358694338600) (lf 123155503644696)) (node (lf 90068884478223274941366282) (lf 13893189830) (lf 16712016057) (lf 13087719478))) (node (node (lf 1812111379) (lf 16443154611) (lf 66526426865689) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 4094124077) (lf 6376054863) (lf 3375481)) (node (lf 1417379) (lf 1646665) (lf 7315742797) (lf 15369207836)) (node (lf 11879686315) (lf 12396644405983100600336) (lf 3260675) (lf 126456320278586))) (node (node (lf 47832447000599) (lf 100617327796375) (lf 136904298930329) (lf 3342675)) (node (lf 86441664369572614550765582) (lf 4228309023) (lf 106994141352965631956762658) (lf 3473791)) (node (lf 88859811120682653817520134) (lf 50033081278475) (lf 1666395641519816754) (lf 128653464518686)) (node (lf 11142112669538808283150) (lf 1089988771796639938) (lf 3359007) (lf 16644595832))))) (node (node (node (node (node (lf 1589410) (lf 15369617486) (lf 1589410) (lf 1589410)) (lf 96768768655502) (lf 7852433491) (lf 3293473)) (node (lf 47830836371463) (lf 101167352037526) (lf 12765570287955625001034) (lf 3490135)) (node (lf 87421577519247) (lf 4094042145) (lf 8929278099347788546210) (lf 86871082516496)) (node (lf 819750800968704162) (lf 129206509478091) (lf 134156727894194) (lf 12215148598))) (node (node (node (lf 5033517067) (lf 136354072559706) (lf 5033517067) (lf 5033517067)) (lf 1466419) (lf 52232775721031) (lf 3440943)) (node (lf 7969822190145161576584) (lf 136901614297257) (lf 6510321755) (lf 3539297)) (node (lf 2214797329) (lf 11953940565911115726914) (lf 127558852821190) (lf 136349106503696)) (node (lf 15637881001) (lf 13758980237) (lf 66528306077753) (lf 15436374118))) (node (node (node (lf 96217938927759) (lf 133056611369066) (lf 96217938927759) (lf 96217938927759)) (lf 1482805) (lf 118211594469526) (lf 3506491)) (node (lf 120407194837147) (lf 103366643826858) (lf 1008927827197329564) (lf 3375473)) (node (lf 319523) (lf 56630151012359) (lf 1630362445917470794) (lf 133051108442136)) (node (lf 837765199746654370) (lf 113813011087502) (lf 208914994790460) (lf 12214640694))) (node (node (lf 5570453523) (lf 1499191) (lf 123709622509781) (lf 3211591)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 6510321753) (lf 3187075)) (node (lf 1876141) (lf 860233) (lf 130307430383788) (lf 10603487262)) (node (lf 15906250925) (lf 63228026216531) (lf 3449251) (lf 14362894422)))) (node (node (node (node (lf 2617434119) (lf 136353267253326) (lf 2617434119) (lf 2617434119)) (lf 3288719405) (lf 7852499029) (lf 3260709)) (node (lf 118208171548823) (lf 3825655849) (lf 121510733439179) (lf 3440987)) (node (lf 87421510402190) (lf 1441185969645944864) (lf 958565) (lf 100065222246416)) (node (lf 3288670247) (lf 1053955576194228418) (lf 2007157) (lf 1335363))) (node (node (node (lf 1171471) (lf 136354475212896) (lf 1171471) (lf 1171471)) (lf 32439284424723) (lf 103366625961301253300994070) (lf 3162419)) (node (lf 50029859676187) (lf 1531963) (lf 6241869853) (lf 3359079)) (node (lf 87046200935750735069642768) (lf 1679561) (lf 1908841) (lf 10939990040)) (node (lf 58827026571307) (lf 5302214727) (lf 1693419988130267192) (lf 16643981347))) (node (node (lf 95668115996815) (lf 4094107701) (lf 53332287348809) (lf 3408193)) (node (lf 119857371906203) (lf 102816283967642) (lf 6510338139) (lf 3359091)) (node (lf 1368227) (lf 118211393167559) (lf 129207851638955) (lf 100066027552796)) (node (lf 3288703019) (lf 647241) (lf 25636356158) (lf 13087752250))) (node (node (lf 116560313417877) (lf 11437260579666835947558) (lf 136904298930391) (lf 3342667)) (node (lf 1302559) (lf 516155) (lf 12986944728738600517664) (lf 3416479)) (node (lf 56628003282983) (lf 15638143177) (lf 860209) (lf 13087522846)) (node (lf 26941189349415) (lf 102158438002440724053245970) (lf 3383707) (lf 1597541)))) (node (node (node (node (lf 110511187435657) (lf 126458199326806) (lf 110511187435657) (lf 110511187435657)) (lf 401455) (lf 14295916693) (lf 3211559)) (node (lf 117659959230615) (lf 3825639449) (lf 120960977617098) (lf 3244381)) (node (lf 53328528793625) (lf 581699) (lf 2007269) (lf 113259361976336)) (node (lf 11879653543) (lf 630859) (lf 7852679221) (lf 14362632278))) (node (node (node (lf 43432789811215) (lf 15705350250) (lf 43432789811215) (lf 43432789811215)) (lf 92487031301390908245950482) (lf 119311441748167) (lf 3359031)) (node (lf 32437673615371) (lf 11584834534455804051498) (lf 6241755165) (lf 3539303)) (node (lf 88521357598865) (lf 1876173) (lf 66527500754985) (lf 113259898847256)) (node (lf 58827026554891) (lf 43435743043599) (lf 16712114393) (lf 123156980039726))) (node (node (lf 792721505079378056) (lf 12416622771) (lf 66526426882073) (lf 3522881)) (node (lf 51131384602653) (lf 4094124061) (lf 6376087639) (lf 3309941)) (node (lf 368681) (lf 963883583378350274) (lf 129207784521898) (lf 117658213859356)) (node (lf 3288702989) (lf 794701) (lf 3187075) (lf 123157785346106))) (node (node (lf 30238650343447) (lf 101717107957927) (lf 136903762043033) (lf 3244369)) (node (lf 17044242358287) (lf 4228341815) (lf 1859683) (lf 3383707)) (node (lf 56628003266567) (lf 58829174317131) (lf 64329148424243) (lf 123155906297886)) (node (lf 11142112670088899674150) (lf 133605361361107) (lf 3244315) (lf 15705071722)))) (node (node (node (node (lf 2885804043) (lf 14630559834) (lf 2885804043) (lf 2885804043)) (lf 401425) (lf 1761367) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 8120639513) (lf 120410617757850) (lf 3375457)) (node (lf 53328528777241) (lf 1630403) (lf 1612345848116297766) (lf 15369109520)) (node (lf 12416589993) (lf 630797) (lf 136905641320629) (lf 15033720928))) (node (node (node (lf 25840603750407) (lf 16644874360) (lf 25840603750407) (lf 25840603750407)) (lf 133603213631667) (lf 118761685926086) (lf 3522871)) (node (lf 85231410240267290920763402) (lf 103916399648939) (lf 123709890977949) (lf 3391851)) (node (lf 123705863938201) (lf 47834058006599) (lf 136904835915945) (lf 10201374744)) (node (lf 90068884532266470469812234) (lf 113813011087502) (lf 7852630109) (lf 113261912113206))) (node (node (lf 1812127763) (lf 12685090997) (lf 66526963769417) (lf 3227973)) (node (lf 103914386186381) (lf 4094124061) (lf 6376054815) (lf 3408249)) (node (lf 1482915) (lf 598087) (lf 7315742765) (lf 126454307012636)) (node (lf 12684992683) (lf 1728595) (lf 3285391) (lf 128655343566906))) (node (node (lf 30238650327059) (lf 828762948696850582) (lf 1794139) (lf 3359063)) (node (lf 86441664369572064459407374) (lf 4228243487) (lf 106994141370980030466244642) (lf 3506559)) (node (lf 100617059377319) (lf 58829174300683) (lf 1666395641519685682) (lf 133051511095326)) (node (lf 96218744414351) (lf 1089990970819895490) (lf 3408159) (lf 117661569302606))))) (node (node (node (node (node (lf 1543626759) (lf 126457662455886) (lf 1543626759) (lf 1543626759)) (lf 96218677297294) (lf 6241853525) (lf 3178789)) (node (lf 47832447049751) (lf 100617260679318) (lf 12765570287955625000986) (lf 3539287)) (node (lf 87971601793174) (lf 3825606689) (lf 827491) (lf 9663963152)) (node (lf 1035923583082487970) (lf 129207314784459) (lf 134156727763122) (lf 12482723875))) (node (node (node (lf 95118293082253) (lf 15033213024) (lf 95118293082253) (lf 95118293082253)) (lf 32439284441139) (lf 52232641470535) (lf 3457327)) (node (lf 7969822190145161560200) (lf 136901614297241) (lf 53332555816989) (lf 3162467)) (node (lf 53328528744465) (lf 1646787) (lf 127558852821158) (lf 85772107743256)) (node (lf 15637749897) (lf 15906611405) (lf 66528305946681) (lf 15704342563))) (node (node (node (lf 113810124972175) (lf 136355146301546) (lf 113810124972175) (lf 113810124972175)) (lf 3825639475) (lf 1777753) (lf 3522875)) (node (lf 120409073885339) (lf 103366643826842) (lf 1008927827197264028) (lf 3441009)) (node (lf 352291) (lf 56630687883271) (lf 1630362445917470762) (lf 136349643374616)) (node (lf 1053937981860438178) (lf 6510207053) (lf 208914994659388) (lf 126456051843126))) (node (node (lf 99516339658901) (lf 31339772796967) (lf 136903762043093) (lf 3342663)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 53332555800609) (lf 3219847)) (node (lf 1026919682631073954) (lf 14564270279) (lf 893033) (lf 10940039198)) (node (lf 12684992653) (lf 50033618214931) (lf 3482023) (lf 14630469699)))) (node (node (node (node (lf 4764917767) (lf 119861129461846) (lf 4764917767) (lf 4764917767)) (lf 3288719401) (lf 14564368595) (lf 3309861)) (node (lf 118209782161559) (lf 3825655833) (lf 121510733439131) (lf 3473755)) (node (lf 1318945) (lf 1441185969377509408) (lf 1876195) (lf 102264245534736)) (node (lf 3825541159) (lf 1053962173263995074) (lf 8121131123) (lf 1597603))) (node (node (node (lf 17043571204107) (lf 15435874405) (lf 17043571204107) (lf 17043571204107)) (lf 63225878470707) (lf 12617996333166656897046) (lf 3277107)) (node (lf 50031738724379) (lf 33539064487979) (lf 6510321749) (lf 3408231)) (node (lf 88521357631641) (lf 1745097) (lf 8121032807) (lf 100065759117336)) (node (lf 58827831877675) (lf 6375989323) (lf 1693419988130136120) (lf 16644333688))) (node (node (lf 113261375783055) (lf 3825639445) (lf 66526963769431) (lf 3440961)) (node (lf 119859250954395) (lf 1548349) (lf 6510338135) (lf 3391859)) (node (lf 1400995) (lf 127007486189767) (lf 129758144512202) (lf 102265050841116)) (node (lf 4094009387) (lf 794703) (lf 2040033) (lf 113262180548666))) (node (node (lf 1237015) (lf 11437260579666835947542) (lf 123709622509721) (lf 3408207)) (node (lf 18144022454295) (lf 516151) (lf 15101305049) (lf 3441021)) (node (lf 56628540153895) (lf 15638012041) (lf 202317388120112) (lf 113260301500446)) (node (lf 26941189349391) (lf 102158438020455122562727954) (lf 3244303) (lf 1876163)))) (node (node (node (node (lf 109962438246537) (lf 128657222615126) (lf 109962438246537) (lf 109962438246537)) (lf 3288719377) (lf 14832836821) (lf 3309863)) (node (lf 117659959279767) (lf 8120639541) (lf 120960977617050) (lf 3342685)) (node (lf 2214846481) (lf 614467) (lf 1892455) (lf 119856431841296)) (node (lf 12416524455) (lf 6241755211) (lf 8121131093) (lf 14630469667))) (node (node (node (lf 43433863553039) (lf 16241279077) (lf 43433863553039) (lf 43433863553039)) (lf 92487031319405306755432466) (lf 119311441748119) (lf 3424567)) (node (lf 50029859659787) (lf 11584834534455804051482) (lf 105180088500219139439820828) (lf 3309929)) (node (lf 123705863954585) (lf 1876181) (lf 8121032777) (lf 117657945423896)) (node (lf 58827831861259) (lf 12322848423038629232654) (lf 16712114361) (lf 136351119769646))) (node (node (lf 792721505079361672) (lf 12685058227) (lf 66526963769429) (lf 3547567)) (node (lf 51131384569877) (lf 499771) (lf 6376087631) (lf 3342709)) (node (lf 10773348927599370633250) (lf 1035941177416278210) (lf 1941613) (lf 119857237147676)) (node (lf 7315267629) (lf 794697) (lf 3195139) (lf 12483076154))) (node (node (lf 47830836387863) (lf 101717107957911) (lf 123709622493337) (lf 3162451)) (node (lf 86441664369572614550798358) (lf 4228341791) (lf 63229100089443) (lf 3408255)) (node (lf 56628540137479) (lf 58829979623499) (lf 63228563054643) (lf 10604027934)) (node (lf 11142112670088899674126) (lf 133605361377491) (lf 3277083) (lf 16241942642)))) (node (node (node (node (lf 5033287691) (lf 126458467762266) (lf 5033287691) (lf 5033287691)) (lf 97318524526737) (lf 52232775721043) (lf 3326251)) (node (lf 119307280507029) (lf 101717107974297) (lf 1810525) (lf 3440993)) (node (lf 2214830097) (lf 1663171) (lf 1612345848116068390) (lf 126453501706256)) (node (lf 11879653513) (lf 7315628109) (lf 1117027413064843444) (lf 1335397))) (node (node (node (lf 43432789794823) (lf 128658296356966) (lf 43432789794823) (lf 43432789794823)) (lf 837769598330101922) (lf 972895731106496662) (lf 3359035)) (node (lf 85232590831888008332066826) (lf 103916399648923) (lf 123709890928797) (lf 3441003)) (node (lf 123705863938193) (lf 56630687899719) (lf 1117020815994978472) (lf 15369175064)) (node (lf 102816082665643) (lf 113813011087502) (lf 7852630077) (lf 117659958689846))) (node (node (lf 3422740499) (lf 16443187381) (lf 53332287234073) (lf 3293509)) (node (lf 121508719730843) (lf 499765) (lf 6375989279) (lf 3424633)) (node (lf 1417385) (lf 5973286983) (lf 893005) (lf 128653330300956)) (node (lf 11611234445) (lf 50033618231379) (lf 3293443) (lf 136351925076026))) (node (node (lf 47830836371475) (lf 101167352135846) (lf 51133398278219) (lf 3408215)) (node (lf 88521357615255) (lf 4228358193) (lf 133606435250403) (lf 3539327)) (node (lf 127005338443943) (lf 58829979607051) (lf 1666395090623021106) (lf 136350046027806)) (node (lf 96768768688294) (lf 1089990970954113218) (lf 3473695) (lf 119860592590926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2a425c3f70879 0x2032426c21d042a 0x1472427c82d079e 0x1ab2428c1450296) (w 0x1bd42fd46ad8dea 0x1892429c64b0bf7 0x14bc41648558dc2 0x1bd432548579052)) (q (w 0xbcc05c80f690b3 0x217602483c090b7 0x194a32ac5eb0ca9 0x217e300830f0bd2) (w 0x1b7a430c0a9058d 0x219632788638dc2 0x1b1e36f86e10d8d 0x1f52433c21d061d))) (q (q (w 0x13fc29248698172 0x11ce239833890d7 0x1a7a310c6f50c41 0x14bc2d5469f8dc2) (w 0x207c05c87da90db 0x21c637e85cc90df 0x3ec439c6010bd2 0x17b437985cc90eb)) (q (w 0x1bca43cc6db10ef 0x21ee2e6869d0dea 0x21b428d86ad0db5 0x1bd431f487d8a5e) (w 0x21fe1ec87048c7f 0x55c32f869b0c1d 0x16ba441c3251103 0x179c359488590f2)))) (q (q (q (w 0x21b2444c521110f 0xe2424a487990f2 0xc7c191854e9117 0x223e21d83ba911b) (w 0xeea448c33b0775 0x66c29f489386a6 0x225e1fb8494912b 0x1244cc3d90e41)) (q (w 0xf023d4c7f50f52 0x17ac301489b870a 0x22760d485508c07 0x7d244fc1c3040d) (w 0x85418748a182e6 0x189c36585fe9147 0x229e19d83c4914b 0xf0a454c33b0785))) (q (q (w 0x1bc14048ab808e 0x14840b48286915b 0x22c605c80f8915f 0x1c62459c1b303ed) (w 0x1245ac119022e 0x4e408548b782a2 0x18b6372862c9173 0x22ee0ab82350c0e)) (q (w 0x9b245ec0910219 0xb5c18448bf8522 0x97e12f859e9183 0x230e10885390add) (w 0x14bc2d886c70add 0xb3c43046c78ab2 0x231631f864a90c3 0x1a5432ec6d90cb9))))) (q (q (q (q (w 0x149a34ac4b7064a 0x214c07d48c78306 0x42a464c2f3061a 0x1e5400248cb811a) (w 0x1e1400247958fca 0xbb418647858f76 0x1a8635186a0919b 0x19ca338c6cb0ce1)) (q (w 0x179431b46738d46 0x1bac376864c919f 0x1dca469c30d11a3 0x1bd434448d589aa) (w 0x190246cc69d11af 0x1e2400248db8dda 0x1e6400248dd8f9a 0x237406387998fd2))) (q (q (w 0x238646b86e891bf 0x238e3ce87eb0009 0x11ca37cc6f90b99 0x179c313447388d2) (w 0x194632881f911cb 0x239e47184cf0f29 0x13743fe48e9811a 0x136c3b848eb8ede)) (q (w 0x12475c8eb09be 0x23b619c87a18f42 0x1252477c4db0f29 0x18d2478c31f0642) (w 0x21942d746358dea 0x23d631a864a91e7 0x89415b48f784e2 0x23ee370868091f3)))) (q (q (q (w 0x1bea47ec6f50cf9 0x189e2e686270d96 0x17ac31548ff83f2 0x24060c182868c57) (w 0x1802481c6ed0dd5 0x216433e45e98bd2 0x1f0c148882c8c03 0x241602582028cfb)) (q (w 0x183411b85dd0c5d 0x183632c83248bbb 0x178e0ab85e30c21 0x93e192824f1101) (w 0x1e62308c2ef0ed1 0xa1a440c8e3099a 0x1e62483c14d02a2 0xc8422249098192))) (q (q (w 0xbbc3c2490b863a 0x243e0e18552921b 0x1a2a488c4ff0aa1 0x19fe33f868b8dda) (w 0x1482489c3530785 0x19c42ff49158aee 0x24664438682922f 0xd6231bc8550c6d)) (q (w 0x23543b84855863a 0x137426c880e91ab 0x60c10348d591aa 0x24761f2881e9237) (w 0x173418688590de5 0x1d7a42cc2e30de7 0xc8c295491f85c6 0x14bc28f4921863a)))))) (q (q (q (q (q (w 0x1dfc26e88189247 0xbcc42f80fa924b 0x1e043d88004924f 0x1ec648380048f03) (w 0x1e4c00249079216 0x13dc3bd47938fc6 0x20aa495c77d1253 0x964036492d89ee)) (q (w 0x1e742698766925f 0x143c28a85828f3b 0x7e445280fa9263 0x5340c3493385fa) (w 0x1de4055875c830f 0x1a8c37e49358fb6 0x1b262f386c88dfb 0x24de3ac84ad1035))) (q (q (w 0x1b6c35dc6f50d75 0x24ee109830e9273 0x172c1098651061d 0xdc41ee849c927b) (w 0x1b4637086d0927f 0x192c366c6f50d99 0x250609781068deb 0xc8421f4943811a)) (q (w 0xf6438b4945863a 0xc7418f83ba928f 0x252e468830a9293 0x253e171894d8b8e) (w 0x25463e08173103d 0x1ba249ec1731279 0x1b6c2d849538d76 0x171c2f286ee92ab)))) (q (q (q (w 0x97416345e58dbe 0x240c36e425d84aa 0x1b7e2d685c30dbb 0x231618588c5056d) (w 0x174a31bc63703f5 0xc30389578dca 0x6b40da895982ae 0x256e2c7877e835b)) (q (w 0x1aba4aec6ed0d9d 0x1484357c6cf0dda 0xa4442346cf8afe 0x5a4112827c92bf) (w 0x17542e9800292c3 0x17562c7857c8ba7 0x1d1a4b1c1db0391 0x1eda4b2c28f0522))) (q (q (w 0x10fa4b3c7df0366 0x5cc0fd443f8676 0x17ae2f5864692d3 0x1482323c06f0219) (w 0x143c281496b82e6 0x18fc374450382a6 0x179e2f3863892db 0xc3a31cc3890781)) (q (w 0x14bc2d8496f8522 0x172c16a88c492e3 0x25d60e1820292e7 0xf024b9c22f12e5) (w 0xa443fd49778202 0x25a62e5896892f3 0x1447184d30ed9 0x23d4137479d8f3a))))) (q (q (q (q (w 0x1b024bec30b12f7 0x78c10146c18d96 0x65410146cb83ba 0x179e2f386b292ff) (w 0x1af2359c22f056d 0x13443c946bd8dda 0x13dc2a544d191c6 0x260e2f582b49303)) (q (w 0x261618f83210939 0x196433bc6e50ced 0x19a63728668930f 0x124c4c07b0e75) (w 0x12c3c0498b8ff6 0x53c1668788931b 0x172c4334789800a 0x263e0b4827090cf))) (q (q (w 0x110a4c8c5590b91 0x1ac24c9c46b069a 0x65c14046b18dc2 0x12ec24c4995830e) (w 0x266625d8338932f 0xce24cdc4bb0929 0x11ac19c499d882e 0x12e44cc499f88ca)) (q (w 0x268e27881089343 0x179e28f85e704e1 0xf124d2c6c10a91 0xc741dd49a78096) (w 0x1e6426a87949353 0x26564ca82869357 0x1cb6399872d0009 0x17b62f686e90b91)))) (q (q (q (w 0xc9400189570cb1 0x89c11689588cb3 0x26b6131859e92af 0x1e4a0acc1590009) (w 0xa1a4d7c79909ae 0xa2413f49b1847a 0x23be47787929367 0x17224dac23d0599)) (q (w 0x14024dbc559095a 0xccc26345018a1e 0xfdc22044c5898a 0x26e620d8582898f) (w 0xeea4ddc3f5092e 0x12f424b49bd8712 0x9bc47a830e937f 0x17762ee81569383))) (q (q (w 0x270e24e83a1092d 0x271626e807701ed 0x22124e3c23d0b15 0x21ec27649c98b1e) (w 0x272e34586f690f7 0x12944e6c5cd090a 0xdec32c49cf899a 0xe3424a49d186e6)) (q (w 0x2756171830a93a7 0xb1a479c8f30615 0x17b434449d78192 0x15642a245ed890a) (w 0x27661b580188d13 0xf6c192865d0ce9 0xf9c1ef865887b7 0x11e423b83388cbb))))))) (q (q (q (q (q (q (w 0xde4056848888ef 0x15e00c80568ceb 0x81a4edc3530889 0x2364276497f92fe) (w 0x68c00b49dd890e 0x1784324866c8347 0x42a4efc0030702 0x278e02389e1826a)) (q (w 0x16124f2c21b0add 0x30c08449e7847a 0x27924f4c0470262 0x31408449e58a72) (w 0x27b604689e293d7 0x1a06340869f09d9 0xc921dfc02d077d 0x21ea34fc6610796))) (q (q (w 0x1bf434249ef894a 0x27c621886fd8b9a 0x1732439c87310b5 0x12cc43d49f38dee) (w 0x1bac37686f693eb 0x170c37bc5cd0dd7 0x1986330832493ef 0x17224fcc6e90b89)) (q (w 0x1bec2e649fb91a2 0xd661ac83ba8df7 0x1a124fec10f020d 0xbec4f846858d46) (w 0x1bac2e449f1810e 0x17ac37f46eb8b9a 0x27524ffc5cd0576 0x422500c6a50caa)))) (q (q (q (w 0x195c31e4a03821e 0x173413786ff0c7b 0xa4e03d8293140b 0x13ca503c12910f5) (w 0x18f41394a098282 0x28361ab843c9417 0x3da507c4470879 0x14bc28d4a11810e)) (q (w 0x28560c085269427 0x225629288950a55 0x190632086ed13e5 0x2e415d46ed8572) (w 0x266e1c3899a942f 0x160a32fc65f0649 0x96c2cf4a1989ea 0xc9250dc5830b16))) (q (q (w 0x1a8c3484987930e 0x2876043826e8d23 0x13b250fc4651419 0xe2c2a74a019402) (w 0x190632082b69443 0x121a511c0a9090d 0x10f24e5c5cd1396 0x25b42e34a2586a6)) (q (w 0x289e147830e92db 0x1402281c3230a05 0x544121450182a6 0x6160a681848487) (w 0x14121fcc32107f1 0xc741aa450582a6 0x9060a8824086ab 0x7121fec32107f9))))) (q (q (q (q (w 0x53c0e441c5829e 0x71e0a781c68393 0xfea1c5c31f0715 0xc841ff43fb8642) (w 0x6260a6818887ff 0x8fa1abc31d06ad 0x145412f415182a2 0x97e28a859e847f)) (q (w 0xe3a0e5c14f0395 0xc7c1c6438f863e 0xe4618f8390871b 0x159229fc5110a7d) (w 0x144c2b145658a26 0x158e0a789628a27 0x6ea2cfc41b1359 0xc5c1c041bb828e))) (q (q (w 0x6f60a381bc8703 0x166a29dc5090a75 0x52411b459b8a1a 0x8d60a48234846f) (w 0xfba119c1490465 0xc641f543ef8632 0xfb618c83ec87d7 0x5ea0dcc1470371)) (q (w 0x5140bc417b828a 0xd2e18a834a82f3 0x13ea1a4c3150691 0x52c27c44fb8296) (w 0x13f60a584fc89f3 0x230242dc4d910b5 0xbbc45f48c185da 0x1ebe3d7898a917f)))) (q (q (q (w 0x22ea4b1c2fb1421 0xc5c4ef48bb8292 0x6b60a381ac9317 0x27ba4d6c31713a1) (w 0xc6432e49d1899a 0x277626689dc8cbb 0xa0adc15b0009 0x178400145df8bbe)) (q (w 0x175e2eb80028bc3 0xa2ecc5d90005 0x181c0ab40038bb6 0x181e30481568bb7) (w 0x55a304c60b02ad 0x196c19241578c1e 0x138634c84e0864b 0x17c22e6c6ff0b99))) (q (q (w 0x1a8c2fc45f18dc2 0x17ce32b85f28bf3 0x198a305c6e50d4d 0x1b94309460f8dca) (w 0x186637286188c27 0x175a32bc6e70cf1 0x1b9c30345d78dce 0xc9637383248c0f)) (q (w 0x18222ecc6d90bb1 0x1b0c00146098db2 0x181634d86048007 0x177a32dc69b0cd5) (w 0x1a6c32f45df8d36 0x187e324861e8cbf 0x1782319c6490c65 0x53400245e18c92)))))) (q (q (q (q (q (w 0x5760ae8004829b 0x120a9c1530009 0x53c00241438286 0x19263c68004829f) (w 0x12331c79f0009 0x1e94002466b8ece 0x1a663d580048cf3 0x1234dc74b0009)) (q (w 0x1e3c0b340058e12 0x13ee18d84fa82cf 0x13f227cc31b09f1 0x141c27d44fd8636) (w 0x13e628384f889f7 0x1e8227ec50709f9 0xc8c28046a38fde 0x141628785048a03))) (q (q (w 0x54a2cfc5150b3d 0x1e2c0a141538646 0xc4e18986488287 0x59a324c7ed0cc5) (w 0x1db433541678fde 0x19ae3f886788cc7 0x1a6a33cc7f70d31 0x1c4c00246998ea2)) (q (w 0x1a6e26e8962800b 0x197a353c4dd13e1 0xeda361c4530896 0x19c4245843301ea) (w 0x1be437d868b11f6 0x53429346d993e6 0x1b9618085ac8dc3 0x240c36d856f0b8a)))) (q (q (q (w 0x1bec4f988770d92 0x1bfe16a830a8dcf 0x21b2384c3631105 0x7740e3474b8dba) (w 0x192a3b3c2cd058e 0x177c318478b90ee 0x1e361c183588c63 0x162a3c7c4111371)) (q (w 0x3e2209c5850826 0xeea3cfc3b7122e 0xb842f147a1871e 0x1eae1b883c08f4b) (w 0x1fb61a1833d0cb1 0xc3a3f7c3dd1431 0x178435549178f16 0xfc1e6865c92c7))) (q (q (w 0x21942d849b98076 0xf742c34865861e 0x27be0d7888293bf 0x3da375c5590dd5) (w 0xc2a4f8c8710bd2 0xde42f64a118caa 0x1e2c18545ed8ab2 0x1bc432a83109433)) (q (w 0x28a62ba85c68623 0x1592515c5570a9d 0x153c2aa8a2d83c2 0x22b611288ac945f) (w 0x12b417185e50b5d 0xcf44d645e58b1e 0x258e4b184f89463 0x13dc43689390d11))))) (q (q (q (q (w 0x4dc46549398b1e 0x28ce037810a9197 0x220e2b0855f1105 0x199e2f086670695) (w 0x110251ac389145d 0x234c4db4a3787ba 0x3aa469c5cb05c6 0x261c1f640eb80d6)) (q (w 0x261e1bc89cc87db 0xc2a4dbc08d0881 0x15642e149cd8252 0x28ee1fe843c9473) (w 0x110a51ec4f50af5 0x13fc50d4a3f811a 0x290e27f854e9483 0x28f2522c08f0885))) (q (q (w 0x1941f54a3d844a 0x1b34523c57b0af2 0x292e19d84429493 0x29361cf83970a89) (w 0x10f235cc5e30d71 0x163c51c4a4f86a2 0x14ac1b4852694a3 0x98e131825e86d3)) (q (w 0x13fc52183a11441 0xb2412b82409443 0x22dc1664a53859a 0x295e325830e94ab) (w 0x13ca52cc6f70b8d 0xa6c4604a5b888e 0x1e2c4664a5d8436 0x26b2530c2d714bf)))) (q (q (q (w 0xd042154a63810a 0xa6c10d830894cb 0x171c2cc85971106 0x7042b24a678b92) (w 0x13ca534c5550a9e 0xd4451d4a6b88de 0x1bc51b4a6d865e 0x29c61c6849894df)) (q (w 0x28b2539c23d04fd 0x28b62a78555074e 0x6ee304861b0375 0x90a304c02d0211) (w 0x186e143828504aa 0x29d61f4807f0865 0x119e23884670671 0xc2a238c3fb0929))) (q (q (w 0xb5c4664a7785ae 0x29ee12082c494f3 0x29f62ed86190371 0x29fe37c86d10af1) (w 0x1a22515c3711455 0xf945324a818d76 0x2a0e054810694cb 0xb1a37ec6fd14c9)) (q (w 0xdc44484a65847a 0x11c0988108950b 0x2a261b883ba950f 0x28d4516833308e1) (w 0x2a361a985249517 0x2a3e1dd836706b1 0x224a548c40f1115 0xe0c2384a938706)))))))) (q (q (q (q (q (q (q (w 0x2a5e0f081c4952b 0x19a630686690701 0x2a2a54cc3331529 0x3c1a54a8b8712) (w 0x2a42007c42f0856 0x163c2e34a91882e 0xc9619286649537 0x2a7610c821b0bc5)) (q (w 0x5be29a816f0a39 0x146a29ac08701f5 0x166a2b3c5670676 0xf0a36ac65f0daa) (w 0x102436a4a9f805a 0x2a862e485c304a6 0x224a551c4350775 0x21c42d4aa5871e))) (q (q (w 0xcb41a687a0954f 0x2aae1b883c49553 0x1612556c62f0465 0x8bc4be4aaf844a) (w 0x2ace0db854a9563 0xff255ac98d0219 0xdb444a4ab7881e 0x1a143694ab98a4a)) (q (w 0x16c42b6830e9577 0x1be443b88630c96 0x2afe1f2842e957b 0x10aa51fc473147d) (w 0x163c4794ac187ca 0x2b1645b82c69587 0x10ca563c6e914cd 0x212a564c4850cfe)))) (q (q (q (w 0xd3421e4acb869a 0x2b3e112827e959b 0x42a568c08b0215 0x165c4414ad3808e) (w 0xf543304ad58b32 0x2b661ec870c95af 0x93a56dc3cf0f79 0x6440ea839d0816)) (q (w 0x7da06dc0db01b2 0xb5452f41d58352 0xe761e787c2849f 0x1d32205c4b31401) (w 0xa743e54a0185c6 0x2b760e182cc94bf 0xf1256fc4ff0aa9 0x14e44414ae18926))) (q (q (w 0x27ec53c4ae38a6e 0x29e656c87c293f7 0x2b6605880b50bc1 0x2b9614b82df0615) (w 0xb7c18582510b8d 0x82c10785da95cf 0x2cc05b85de95d3 0x130425f833895d7)) (q (w 0x2bbe064849c95db 0x2bc616482570599 0xefa500c4c11401 0x103c2c14af386e2) (w 0x70c1644af58832 0x2bd627f8af495ef 0x2be64bf8189040d 0x81a4ccc4171331))))) (q (q (q (q (w 0x4222b1c2050ac6 0x2bf60618afb8266 0x255257fc04b0785 0x23642424b0191fa) (w 0x19fc21548d989da 0xe8c1c54b038916 0x2762582c5550aa2 0x2c1e0288053033e)) (q (w 0x1612432c52f10c9 0x1a222cec23b0b3a 0x11d439d47ef8fde 0x15ea584c28f0cfa) (w 0x1abc2bc4b0b845e 0x172c147897c8d5f 0x78c12b82ea92fb 0x2c3616a897c84af))) (q (q (w 0xc3a4e0c28f1381 0x96c0a84b0f91ee 0xc2a588c58b0b06 0x172c16a828f11ee) (w 0x11041b3835691ef 0xf4c38c4b13888a 0x2c5e1fb858a962b 0xfdc2c1825b0b15)) (q (w 0x2c660e7895884b7 0xfdc12d81510b15 0x27062e589c082a3 0xa1258dc091120d) (w 0x2443ca4b1d8306 0x133e47184cf163f 0x2c860a7814d040d 0x269e18e831f134d)))) (q (q (q (w 0x269c591c04b1641 0x2c9e3ce84d1164b 0x612594c28f161d 0x616292852b0336) (w 0x219a584cb090f85 0x2a5c2a74b2b824a 0x2cb627a8a978aaa 0x19e2597c36d0a51)) (q (w 0x2cc6473815302a2 0x14aa267c4cf0f39 0x24f43358b3386a6 0x239c0a98005029a) (w 0x1e74023802d131a 0x4a459bc28f166b 0x2204082898511c6 0x1e7426884cf0f0a))) (q (q (w 0x133c474872c899f 0xd3400b44cf8f3a 0x1ebc23a8443014a 0x4ac59a82890522) (w 0x564023800511c6 0x1e143ce88e71216 0x1cb448384cf09a2 0x1e12474c4cf11ce)) (q (w 0x242c0938907166e 0x133c47488e7000a 0x238c3ce84d1008e 0x133c085879c899f) (w 0x237408e88f691d3 0x4244f580c90d32 0x14ac08ec66b02e6 0x23de0a681530f0a)))))) (q (q (q (q (q (w 0x1bc47b83530239 0x2443c2808d0e5a 0xc7c1de411d8f02 0x47608e88f7863a) (w 0x13424f5c3510671 0x1e7447488e7023a 0x133c4718881164e 0x133e1a98184823b)) (q (w 0x23a63d483890aa9 0x190c443852109ee 0x54c2e582d5056e 0x1112321c173045e) (w 0x190c3354ae195c2 0x19e4570833b06a6 0x53c483878502a2 0x1e0434c815311ba))) (q (q (w 0x242c05480c9018a 0x2c9c08e80ff1102 0x5b44ac41518f3a 0x13dc2bc416d82ea) (w 0x190e117857c82eb 0x2b861b885570aa5 0xd2259ac6190bb5 0x2ca2192c315064a)) (q (w 0x2ce60b98b37842a 0x1e740a888bd0f09 0x2cf64ae857c9677 0x1cb259fc62b03e9) (w 0x1bc04687811672 0x4740878b270b96 0x9b259ccb3b0f3a 0x2ce40864b3b845e)))) (q (q (q (w 0x20c259cc1510f3a 0x2d062878511151a 0x19ac1a981530309 0x1e7459c8b27117a) (w 0x854513415182a2 0xc6c2838958917b 0x10e621c83c292b3 0x15fa0a8c15109a1)) (q (w 0x1af44ae854b127e 0x188e27b89690c46 0x292a49fc1e90ac9 0x6cc3114969888e) (w 0x289e2c785ac8c47 0x110a525c2250ba9 0x8bc311435186a2 0x19ac46e8b3111d2))) (q (q (w 0x26343c284cf059a 0x241c45b8153029e 0x242c080802d164e 0x544268811d0206) (w 0xb3208ec8810f3a 0x192c112862103aa 0x8542e588bd1382 0x47608e88e682a3)) (q (w 0x17120eac8b704fd 0x10441fd44d18dba 0x188e0b988288c43 0xbd411382d90569) (w 0xbd6016810a85b3 0x2cba36ec4d50f31 0x8bc586479d869e 0xa7422a88649103))))) (q (q (q (q (w 0x13dc2bd48658b96 0x15441d1855491cf 0x1f3c1e9870e8747 0x2706020887491d3) (w 0xf3c311c6230f85 0x2c9e043842e961b 0x1dd2598c2e30eb1 0x265a59cc76f079e)) (q (w 0x30c0834997870e 0xe761ce87bc9687 0xb225a2c3cf0edd 0x24fe1d18551127e) (w 0xb5c4c1c9830b99 0x6e42ef861c968f 0x2d2606482cc8373 0x18425a5c14d03fd))) (q (q (w 0x10441fe461185e6 0xc444c84b4d891e 0xc46171811f095a 0x8fa268c4d10b59) (w 0x198a5a7c5850826 0xda41aa4b5185e6 0x2d4e27f852a86ab 0x14aa5aac4ff0a4d)) (q (w 0x22243474b578676 0x2d6e20883f896b3 0x2d760df86cb0591 0x41c09b83d111c5) (w 0x1144c68793000a 0x2d7e1788b51021a 0x4dc38583d10f69 0x26343d98107026a)))) (q (q (q (w 0x4345af82f116a2 0x22c3c247b396a2 0x1ece1778b510f66 0x1ed600283d10f25) (w 0x1ed25afc1370215 0x2d7c4718b21134e 0x24340458203043e 0x111c2f24b6196a2)) (q (w 0x1b434c80a10fee 0x24240618017138e 0x237419383210656 0x4040a9815b0f5e) (w 0xbb41448b61008a 0xa8c153829f0f66 0x1e045a8890d0116 0x59c3d8401785e2))) (q (q (w 0x22c151829f002e 0x53a00bcb51121a 0xbb446e406d82ce 0x17960df87808203) (w 0xa7c178806d0202 0x5e00b890d0546 0x1ffa14fc90b029d 0x1aac27d42a3879e)) (q (w 0x123d9c5e30f63 0x2444864b61808a 0x2d96483890c96c7 0x270c1c64b6396c6) (w 0x26140a7438d893a 0xbc43c04b678192 0x15f6366857c96d3 0x2dae25284b30ead))))))) (q (q (q (q (q (q (w 0x1c8a5b6c58f1015 0xd043de4b6f8b1e 0x1a063408abe96e3 0x1c025b9c4f70f8d) (w 0xdcc32e4b7587b2 0x2540834b7786f6 0x2c160e18b0496f3 0x20024efc58d13bd)) (q (w 0xf4c3814b15962a 0x1ed458a4b7b8ea6 0x2df617787c0962b 0x2dfe196832f0991) (w 0x1dea49bcb6b126d 0x24c2204b6b8ab2 0x9341cc87089703 0x17142e181d30322))) (q (q (w 0x14bc2b747098ade 0x281a5c2c2151707 0x281e271811d05de 0x12225c3c3790ee5) (w 0x31c24b4b8986f2 0x1abe357851a9717 0x151a5c6c3571475 0x12943b94b8f8366)) (q (w 0xdb41b3886a9723 0x2e4e29e852686db 0x81245fc169117d 0x2e560bf85270342) (w 0x245a5cbc1eb0309 0x1bea5ccc129051e 0x2b22444c4f71112 0x11543974ac987ca)))) (q (q (q (w 0x11543d74b9b8f96 0x115439d4b9d8e5a 0x11444164b9f889e 0x1cda5cfcb9f0e8e) (w 0x2e7c40c881108c2 0x1cd422887fc88c3 0x241e48387949023 0x2e7e41584510e85)) (q (w 0x15fa121c24304fd 0x2aee1f28abf1576 0x6860d0819b0409 0xcb45d0c38f0781) (w 0x13dc5ac848a9747 0x1fd25acc5cb06f2 0xf941a08b59160a 0x271c0c187f70cd6))) (q (q (w 0xc844d387e30f0a 0x5340a9879505de 0x2a4064890916ca 0x2e960868b6582d2) (w 0x269e0a689a70f25 0x22d4382812b0ee9 0x2e9e02087bc916b 0x14124ccc46b1331)) (q (w 0xc840a645058646 0x2eae02487809753 0x2afa593c4dd164d 0x135c33a4abf89aa) (w 0x22c626c88b08ceb 0x14d253ac4dd14e9 0x52c4ac453589ba 0x274e47889d292b3))))) (q (q (q (q (w 0xfb250dc9311435 0x143436a43ed8632 0xc5e18b86688dab 0x6e2334c4d70df9) (w 0xbbc45e41b9828e 0x220608d88808dfb 0x220a3c6c32d0f19 0x135458148838a16)) (q (w 0x2b8e2848ae2917b 0x298256ac50b15a9 0xbbc5944a6185da 0x2ca61768b469607) (w 0x2e620b6c14502d9 0xbc459b4b4785de 0x1b6626f86d8966f 0x22da5ccc38b0a9d))) (q (q (w 0xbdc4584bad82ce 0x22c626a8ac085ef 0x261a29ac2fb0a69 0x874188498789ae) (w 0x2b0626a8ac88623 0x2b262ec85ef0085 0x16125d7c491071d 0x125a5d8c41304be)) (q (w 0x13dc28e4bb3893e 0x2ede1a0851e976b 0x110a27ec6ab09f9 0x2e8c42a4bb986ae) (w 0x14fa5d1caff10ab 0x1c925ddc52706d2 0x2c042184bbd87a6 0x2c062e583410a5e)))) (q (q (q (w 0x41a5dfc3cf0e31 0x1ae429d4bc18116 0x2f0e0a681d48d73 0x15925e2c0451171) (w 0x21225e3c5510746 0x211a5e4c8410a5e 0x14aa5e5c83f0a5e 0x2c7c485435586aa)) (q (w 0xde42a54bcd8f2a 0x2f460478280979f 0x15e25e9c23d169d 0x13044cf4bd587ca) (w 0x20f42c7883897af 0x1ebc2c7867897b3 0x8e611c8bac97b7 0x29f25eec1670299))) (q (q (w 0x2e6c3df4bdf839e 0x26a64d48a8e9737 0x29a2547c52f0b59 0x2f86191831f0652) (w 0x12625f1c3f70b05 0xb9c11c4be5818e 0x1dd25f3c2cd0592 0xd9c4ce4be98b9e)) (q (w 0x267622084451216 0x15425f5c3c90cc1 0x9fa0f2cbc703ca 0xf745d945518306) (w 0x2fb637b8a9a9767 0x277e24389df0b8d 0x21c443b86910dd2 0x2fc61a0876e97df)))))) (q (q (q (q (q (w 0xe244de831d06b1 0x2b8c22985aa97e7 0x8bc1374bf59106 0x2fe60d281d497ef) (w 0x2fee4388673076d 0x2ff62ac82e30b91 0x123621e848d0775 0x1ef2587c5cb161d)) (q (w 0x1d5a5ffc80702e6 0xde440d4c018156 0x2e46004c039002 0x21c03a87369803) (w 0x179e0b985e68e6f 0x48634c81210009 0x1d2259dc2ed1675 0x1efa602c0af0172))) (q (q (w 0x1cde39b872f00ee 0x1efe0b980750e81 0x1732603c6bd0a91 0x5cc4214b3f967e) (w 0x267424b4c098f96 0x19624e1c3f71386 0x137c3cf4c0b8732 0x303617686fa8f3f)) (q (w 0x303e1a08041076d 0x2c62608c08704e1 0x304e0fc81f5003a 0x279a320c2ed0c81) (w 0xc322dbcbd30b6e 0x8b41394c15842a 0x63c1288156982f 0x1044004c198a1a)))) (q (q (q (w 0x24ce02089329837 0x198a321c3e50c85 0x18cc36b4c1d85fa 0x18ce12582350b36) (w 0x1de260fc559171d 0x245a610c7410226 0xcac50d49178522 0x161a611c3230642)) (q (w 0x25ec37e4c25847a 0x12bc32f497b851e 0x1e9616f87a48cbf 0x296a613c0c31589) (w 0x2a7436b4a5b893e 0x29ce5d48a729853 0x1982615c01d0379 0x166a616c4b1095e))) (q (q (w 0x2f0a614c2511852 0x16345574c2f8b6e 0x7560c181d4955f 0x30ae0fa8c2b03f1) (w 0x13ea32fc4b10cbd 0x16643d94c318d52 0x240bd47b38b1e 0x13ca619c1f503ee)) (q (w 0x296c5284c35893e 0x30e60068178986f 0x231c0c18bf91775 0x30ee1448bc297f3) (w 0x16962b785a50b89 0x16fe2d685bf0add 0x30ce2ed86131865 0x30f60c180490ac5))))) (q (q (q (q (w 0x42261fc02d0f55 0x2a7456b4c41808a 0x310e360854695af 0x2b3e0c18289159d) (w 0x174a622c1fd1749 0x5fc5c94c47816a 0x15646218c0c9727 0x134c08c8a189893)) (q (w 0x162c20983f889a7 0x240c34589de9897 0x3136016820493bf 0x2a5619984bb1529) (w 0x802627c0830ba5 0x184c2ed42018352 0x314e35584f898a3 0x2302359c2ed0d65))) (q (q (w 0x3d41394c55842a 0x2c46234c5783f6 0x5ac62cc5db188f 0xb6462b82db02e2) (w 0x18f431589ff056a 0x315e17685cd0bd6 0x260a627c07d189d 0xc224c1c2ed0366)) (q (w 0xe42ef4c5b8c96 0x6ac0fa4c5d807a 0x15bc1b2853a8357 0x1dc20e9c1d303b2) (w 0x22940fb453b8e6e 0x129405c89de914b 0x2d3e5a7828098bf 0x317a630c4ff06a9)))) (q (q (q (w 0x23e617680b911f2 0x15fa62fc0470781 0x69450a4c6389ee 0xa0e0b48282942b) (w 0x18ac17682f51165 0x319610a8a6085eb 0x2d7a633c04105ed 0x1b945c14c698116)) (q (w 0x30fc2a446e58a5e 0x31ae2c78760987f 0x8da636c2910e99 0x129441246318c62) (w 0xb340ee82ea98df 0x17d40604c71858e 0x8143c040c18bb2 0xb40b481f118e7))) (q (q (w 0x18c3184c758412 0x12942e346318292 0x31e6171875298ef 0x176a63dc34112d5) (w 0xfc0604c7d8516 0x129452c4c7f8076 0x6fc10f820294b3 0x2e9e5d387689903)) (q (w 0x297e4b28a5f0e5d 0x107439b807b0e51 0x321602080fa9907 0x121a643c2150de5) (w 0x23fa644c6910846 0x32244f848ff82e6 0x10ba644c87b10e2 0x21ec4f886850902))))))))) (q (q (q (q (q (q (q (q (w 0xd04444448190e2 0xa443864c8b82e6 0x129438b4c8d8e4a 0x2eb403682cc991f) (w 0x1f9c4c387f29923 0x2e464443198632 0x90e0c082428fcf 0x1bb42f481ef05ed)) (q (w 0x2e416b887114c2 0x143428485aa83df 0x5a414482849913 0x203c04387c09927) (w 0x19660598658992b 0x325e191831d0a49 0x27cc34583950911 0x1e946164c998946))) (q (q (w 0x327617187629937 0x211a64fc02901c9 0xc740c2496792ce 0x328e1e58c2c9943) (w 0x245a652c3650da9 0x18dc1394ca7842a 0x7be17981ee8c6f 0x3a2654c4f516ad)) (q (w 0x8bc3204cab81a2 0x17642fa80bc995b 0x17d60b98bb6817b 0x20225dbc3410a41) (w 0x31b43b14caf8ab2 0x1ef4148880c98db 0x32ce14887ae9963 0xf3c3e74cb58f0a)))) (q (q (q (w 0x8bc1f2857e996f 0x61e0cc81869973 0x3920ccc4a51041 0x1e4a0f3c2e903ce) (w 0x13dc3674cbb879e 0x111c05146cf8682 0x126e24f849a997b 0x285a65fc22504e5)) (q (w 0x129c33a4a178366 0x2dc1bf848a894f 0x330e0ed806c9983 0x312a662c1731769) (w 0x2a3c4234cc7975a 0x2a3c3ef4cc9907e 0x22cc4044ccb8fb6 0x1043b54ccd8f9e))) (q (q (w 0x13dc5c74ccf8f9e 0x4640948728971f 0x114403b848099a3 0x12060a98cc680ef) (w 0x331e41280b90fbd 0x290e56f81e11485 0x172256fc4b30ea5 0xf3c4034cd3995e)) (q (w 0x2ae45d48a2499ab 0x2eec28b83531682 0x90e0b08242944b 0x1c8c3878559171d) (w 0x14442924b8f8e42 0x255643b895499af 0x10544974cd98a5e 0x23c5e884410146))))) (q (q (q (q (w 0x336e2ac89f6925f 0x2f0a66ec14f0aa9 0xc745e14cdf863e 0x2552670ccdf0776) (w 0x1ebc46e852f05da 0xe845d74ce38cd6 0x33960258662975f 0x1cb2673c1050cc5)) (q (w 0x22c3964ce9811a 0x30660a28c1899d7 0xada641c2651905 0xbb415c42b785da) (w 0xaee17682ba8573 0x22ca15ac2ed0569 0x136466048b385da 0x1e36194878c9983))) (q (q (w 0x24ca607c4db181d 0xbc449d493389be 0x1ae628486b89277 0x2f7a53ec14714f9) (w 0x52c3d94bdf828e 0x23fe17c88fe8f67 0x27fa653c2f9194d 0xbe42f349ff85da)) (q (w 0x25ee17c897a8bcf 0x74a48bc2ef122d 0x5244ab415582aa 0x255e26f89c083a7) (w 0x1a02376c2ed0dd9 0x136c6454681899a 0x18de17c863689b7 0x2fea127c2ed049d)))) (q (q (q (w 0x133447c49c189ae 0x2fee17d8c1091f3 0x228a5fbc2ed17ed 0xbec50e48a385e2) (w 0x135e26b8b88943b 0x285a3d9c50d0f65 0x135455d4a1785da 0x134e17984d289ab)) (q (w 0x102a266c4cd14b1 0xbf44ab440b8246 0x136e17c84da92af 0x29c252cc3d90009) (w 0xe341fd84110666 0x29560a78a5494e3 0x20aa0edc1db038d 0x2fc43bc4abb8ab2))) (q (q (w 0x2afc1a0881e9713 0x163c5e44bf18862 0x30460c18bba9793 0x1f463e8844f0fa9) (w 0x2f860e18be11695 0x16b2556c0031559 0x24840ea4c8b8e12 0x441924ced8306)) (q (w 0x14bc33540118a3a 0x1c22192cbdb0b5a 0x66c51247099106 0xada512ca8d1666) (w 0x1e4a5edc2dd0156 0x33c60028cef87a6 0x5ea527ca4f0671 0x181c45d86150002)))))) (q (q (q (q (q (w 0x32ec471417b8292 0x1f463e887de99e7 0x2f1a67ac1bf00d9 0xa743964bc7829e) (w 0x33e610a81f499ef 0x1cb267dc12b16c1 0x5741754cfd8252 0x340642a83c299ff)) (q (w 0x13dc19d83dd0d5d 0x198a681c52f0b1e 0x2f4c5e14d058232 0x2782683cc2302a6) (w 0x138c2e849e1808a 0x342e06186989a13 0xf041b888a91179 0x48c08c87489153))) (q (q (w 0x343608c876e917b 0x2f02687c1190ef1 0x1e2c49d4bc1825e 0x103c5dc478b85e2) (w 0x2ee658983fd065e 0x15fa688c33b0f41 0x318a689c1490296 0x2d8c5a84c6387ca)) (q (w 0x57445b8bb09a2b 0x22ca68cc1531a2f 0xa242694d1b8082 0x33764788cdc89a7) (w 0x1a6268ec1231a15 0x13dc5e741238246 0x34863c784c29a3f 0x205a691c1330215)))) (q (q (q (w 0xfea692c77b09ba 0x10943574d27881e 0x44c39a441f883e 0x81c0ce8cf4884b) (w 0xb8c56146af840a 0x1bd637a85d49587 0x33d63ca84dd0cc5 0x3382694ca390f51)) (q (w 0x104c2c285cf047e 0x252445b8501023a 0x54c51a423f91de 0x8fe477823f0f1a) (w 0x125425c85cf1435 0x162c08e827719be 0x242c45b427787ee 0x9de1fb858b04ee))) (q (q (w 0x137e33184df0f25 0x8fe11f815304ed 0x9de33184d90f31 0x1b1436d85bf0611) (w 0x136635a86ad0caa 0x8fc4d5809104ed 0x8fc36e89068d6b 0x13743bc423f8d6a)) (q (w 0x1b340ba46b5902a 0x21b443e86db084e 0x1df4495895b083e 0x1e5449284dd0a5e) (w 0x1ad411f811d0b9e 0x1ba464544279a4a 0x1afc35d88630d8a 0x14bc49c868908b6))))) (q (q (q (q (w 0x109a26ec4f70ab2 0x235411f85031516 0x223c24a442791d6 0xcec1ee8a0e8d6b) (w 0x218c50981750b56 0x1ba437786ad0d9a 0x13720bac52f09ee 0x23c35a872d06e2)) (q (w 0x163c18986490286 0x5d4694849f120e 0x1ad63d4841d0b1e 0x137c35a85cf0f5d) (w 0x8fc08e86790cd6 0x1592213c277084e 0x153c0a781e10652 0x15961c481e18aaa))) (q (q (w 0x8fc28186b589be 0x2942213c277084e 0x2f6441e86bf82ea 0x1bbe4188839106a) (w 0x2f6441e81750b85 0x1afa0bac5591072 0xdc44d446bf8b1e 0x21f240ac4471272)) (q (w 0x2f6427b8939150a 0x10f243ec839106a 0x19e221ec321063a 0x1ebc3d4866b102a) (w 0xa1c04582aa902b 0x5640a688b71786 0x109c47882ab82ba 0x13dc20f874a911f)))) (q (q (q (w 0x163c2ac85c30a5e 0x1ebc3d4866b0cf2 0x140c545841f8f2a 0x2c6c447849f047e) (w 0xaaa11fc8ef084e 0x109c11f841d179a 0x8fe4d5811d0b9e 0x8fe11f8b1b084d)) (q (w 0x14bc28f896912e1 0x193c431864b0d5a 0x228c10a8650884f 0x1ab666b8ab88ca3) (w 0xaac193831d1129 0x4742e781530d46 0x223e67a874b847e 0x23560a681531665))) (q (q (w 0x223c11f8893063e 0x8542b7423f89be 0x8fe3a5823e911f 0x2ac2121ca150485) (w 0x252c2e2474b8b96 0x5341b448938b96 0x1b6c1ee857c91d7 0x111c4cf85af1336)) (q (w 0xf742ea457d823a 0x1bc32584410d9a 0x13cc087874b0616 0x172c11782d70afa) (w 0x15f6148858f023a 0xa4411786f51181 0xc7c1c1899e8deb 0xa440b98b0e8e97))))))) (q (q (q (q (q (q (w 0x20c443e883c920f 0x289408e84470e96 0x2a8c24a48318a0a 0x4742e78831124b) (w 0x10d4445483189be 0x10d626f8831137a 0x19ac33c8d030f51 0x20c624a83bb0f5e)) (q (w 0x1372445c23f1701 0x19243d4872d0b1e 0x19ac33c81430626 0x137647884df11aa) (w 0x1bd2495c0cb092d 0x1e1433c8005043a 0x50409e892b07ba 0xab408e823f09ba))) (q (q (w 0xb140ad8cfe8deb 0x23c449588b7029e 0x124c45b87889257 0x137437a813d1256) (w 0x173c41883710f5e 0x10d426f88d509e6 0x140c35a88f1023a 0x33d447884df11aa)) (q (w 0x4f4495443584ee 0x137c3a584f31116 0xfdc24a8931023a 0x14ea21accf5086a) (w 0x10d413b44dd9906 0x14ee56e8780886b 0xce235ac43d11a9 0x11b4235883d0ff6)))) (q (q (q (w 0xce451a86ee8deb 0x123435a834d0a06 0x127c2e784ef087a 0x123608e84b90976) (w 0xce23c4c43509be 0xfdc498899f1596 0x24ae236843c9117 0x1e2426f888b1846)) (q (w 0x47421a84b90976 0x1d7213bc27719ea 0x2dba21ac8411586 0x23cc26fcb6d07a6) (w 0x47c38047898b96 0x10d429686e09083 0x193c43189710b62 0xb8c08d85cb0616))) (q (q (w 0xebc49c494b888e 0x5343d48bbb0cd6 0x111c3c9867902b2 0x286a1d7c50511e2) (w 0x1ebc1d783f702a6 0xebe4d7811d08ca 0x154c1d481df0055 0x54c4a586988057)) (q (w 0x265c1fb80c50e5a 0x23c408e846f1336 0x5945e3494b84ee 0x23c44a5899f0a1e) (w 0x47411f846f14be 0x1d8c08d897282cb 0x32406288490fbe 0x266c4cb83f70152))))) (q (q (q (q (w 0x1e140b286f50e8e 0x11bc13b823f14be 0x26bc1d7811d08ca 0x1e120b2c11d09de) (w 0x1e221d7c23f0522 0x9dc09c810f05c6 0x291c42246f5823a 0x182c33b855909f2)) (q (w 0x168c297860d1126 0x137c2d647898a12 0x157c3f987889297 0x252c2d188930ab2) (w 0x192c32786cd10c6 0x10742e589d505c6 0x1bd422d846308fa 0x47413b8139021e))) (q (q (w 0xb8c2c7889288b7 0x1d0c3a284638ab2 0x9dc09b810f08b6 0x3fc24b445b823a) (w 0x116c1fb84c701ff 0x13cc099813916f6 0x5941d78277023a 0x26dc247810688b7)) (q (w 0x43c08d873f011a 0x2f8c1718bd9129a 0xce428785150eb6 0x127c25d84b9097a) (w 0x9dc08e85cb08b6 0x116e0b2843d075e 0x47427981391779 0x20f43fd89a104ee)))) (q (q (q (w 0x47422d848f901a 0x137c449445b82ca 0x47413b8139021e 0xae1c3802a89bf) (w 0x3fe13b80ff0881 0x137c2ab802b11d9 0x4cc47883af05c6 0x13cc07f83f10272)) (q (w 0x59422d811d04ee 0x265c064874e8057 0x1d6c3b083390afa 0x8fc3c288f10056) (w 0x3fc1f882770266 0x59422d811d09e6 0x47427980ff07ee 0x2204674402b82ca))) (q (q (w 0x237434c878500de 0x25143fb89851212 0x9dc11f86a30672 0x2904506438788fa) (w 0xe1c1fb8c231262 0xac25d84b9097a 0x123c0b2845b023a 0xae4d78165023a)) (q (w 0x2344db8b4d020d 0xccc1fa89d282cb 0xebe10e8864870f 0x1c7a015c02b11dd) (w 0x494381445b8622 0x1bc213448f8236 0x297c4ea4427920e 0x4742e5810f026e)))))) (q (q (q (q (q (w 0x208a26fc277047e 0x163c5b788450622 0x14bc36f457d98d6 0xb8c3af875d0ab2) (w 0x168e2e5857d129a 0x1b364a48b2304ed 0x116e40f845b0eb9 0x9dc3c0898d1641)) (q (w 0x109c45146df9292 0x8fc3c28173042a 0x109c22d883e884f 0x259409c8133021e) (w 0x8fc13b8785026e 0x109e4a4811d11aa 0x209442388d30ec5 0x43c36f8215084e))) (q (q (w 0xac08e82770266 0x168e25685a2884f 0xb8c32a88670e05 0x15f42d684d10dc6) (w 0x116e22d852f0ab2 0x116c3af85a31041 0x1d8c188872488b7 0x3462188c825108e)) (q (w 0x15f601584d19292 0x116a0b2c16504ed 0x8fc3c28291091e 0x4245d783c08b47) (w 0x168c18846df84ee 0x1cb436f8965008e 0x25242798aed02ca 0x109c11f82770f0a)))) (q (q (q (w 0x141408e802b144a 0x210439341658afa 0x116e2d1845b0623 0x168e2d78bc90b61) (w 0x16c63a186c70e81 0x2cac38f8b8f0e15 0xc241678c270b62 0x9dc2e5884d08b6)) (q (w 0x10e4085445b9292 0x1aec22d443984ee 0x168c37186db0caa 0x1e144b28505144a) (w 0x49449e445b847e 0x1d1c39288430f6e 0x10e4016804708b6 0x111c23786cd12ca))) (q (q (w 0x15f42828a2502ca 0x8fc13b87850056 0x21f20b2c427023a 0x2a9426886ef14b6) (w 0x59419a883d1682 0x596015811d084e 0x172c5b7894f0e05 0x10e60ad8bc6884f)) (q (w 0x252446a8d190a06 0x596015816508b7 0xfc4418838311d9 0x13cc07f88d51a32) (w 0x5944a4845b1342 0x292207fc02b023a 0x2f6436d840709ee 0xc940ba887d1072))))) (q (q (q (q (w 0x32d45f187a9151a 0x144441e8b41146a 0x8fc2878515066a 0xeac23e84e10cae) (w 0x3b420e811d09c6 0x1d2c492417584ee 0x5940ba89a101fe 0x3fe015811d1292)) (q (w 0x59613b89770931 0xfd44dd80c91621 0x2eea0bac277047e 0x19e2192c14d02b2) (w 0x2e743d787a91272 0x54c0ba83250cd6 0xdc41c483830672 0x25244d0813702ca))) (q (q (w 0x3fc3ca86dd023a 0xc9219ac2770056 0x5d419c432582a6 0xc945f9878d0a02) (w 0x3fc3ca86dd1292 0xc9440a41758056 0x5d454a83391522 0x4744d0833509e6)) (q (w 0x1e5436e802b1292 0x3462015c6a301fe 0x116c3d040ff864e 0xac1968795069a) (w 0x33c20bac9af0dba 0xcd608e82770272 0x19aa1fac1530871 0x53433c83690d7e)))) (q (q (q (w 0x141419387af0f52 0x13cc1fa849f01fe 0xc9c08e846b066a 0x264a07fc8ef0056) (w 0x47413b83c30206 0x40e01580ff069a 0x222c081848d09e5 0xcb4193811d08d6)) (q (w 0x3fc0ba802b065e 0x1d541d7875c8207 0x9dc099810f05c6 0x4cc1718703023a) (w 0xcd608e82770272 0xcd44be8aaf11e5 0x43c2e5807b08aa 0x1cb411f87850f2a))) (q (q (w 0x8fc09b8a5f0206 0xac193832502a6 0x10e63d78277023a 0x8fc1a78aff0309) (w 0xd3e07f802b04ee 0x23cc21a83af16dd 0x43c2e58455066a 0x47413b81390266)) (q (w 0x1d142318726866b 0x4cc08783350e86 0xcd608e8277026e 0x137c27b8a810c95) (w 0x21243b18843108e 0x10e4282834f066a 0x13c40b283710712 0x40c07f81750f2a)))))))) (q (q (q (q (q (q (q (w 0x9dc09b8a5f0266 0xd3a0b2c23f023a 0x494002433582a6 0x345a1d7c72d069f) (w 0xcd401583270a02 0x10d6015832707ea 0x11c2478b2b084d 0x28d437186df0caa)) (q (w 0x115419a85030b46 0xac19682770f2a 0x10d40b2810301fe 0x5d408e84bd093e) (w 0x12c0a887b6884f 0x1f7c0648109005a 0x1d8c03d88810236 0x109c40c87cb1092))) (q (q (w 0x3fc13b823f14be 0x12f421a81650206 0x5463968175023a 0xd9c19a89bd1029) (w 0xac08e815109e6 0x59408180ff02ea 0x28d420f4151886a 0x13cc192849f0a06)) (q (w 0x59421a815108ee 0xcc40ba80ff0206 0x4740158327065a 0x212c21e89ea8057) (w 0x1d3c5fe87dc81ff 0x4742e7802a8207 0xc8c1908b108057 0x54618d8962823b)))) (q (q (q (w 0x20820b2c48f0621 0x1a2c24381759322 0x1c0a11fc02b1206 0x1dea13bc1170222) (w 0xc463b9876f130e 0xc6e01580b9090d 0x20aa198cd0d1001 0xf3c47143358232)) (q (w 0x109e02f88ba883f 0x8fa21ac2ed14ed 0x1dca11fc06f146e 0xcd43bd44398232) (w 0x116e05484d6866b 0x118e39c811b0ead 0x2642246c1130e4d 0x1ba42a484d70566))) (q (q (w 0x21c443b86c10d22 0xac2ac82ed181a 0x134616b8174891f 0x132226fc3cf0fa9) (w 0x288427f83a70f1e 0x14460158a6089c3 0x1456196832f0985 0x238a2bec3dd130d)) (q (w 0x189c0fd45a38252 0x206a2d8c02b02e6 0xe9c69044398872 0x319a2e5ca2109fe) (w 0x334a313c64b0bf6 0xde4247465785ae 0x1afe10e8720891f 0x240c32b848f0f51))))) (q (q (q (q (w 0xac24f82ed13e6 0x1b1e4988a4e8caf 0x13422f6c02b0bd9 0xbb424f86570dee) (w 0xa8c40d46578056 0x1b761e7881a8d9b 0x135a32bc3f50cad 0x23e236fc99111c2)) (q (w 0x44424646e391b6 0xde01b8004891b 0x1dd2377c3790d11 0x1bd645e87590222) (w 0x1cd2385c2150611 0x20d239fc7bd140e 0x15f640289310afa 0xcac611892b0985))) (q (q (w 0x195e32b87458652 0x1d8c42386750efd 0x192c48b88d7101a 0x127c52f830f1402) (w 0x13d437746758056 0x1ba41ee86bb1436 0x1d3c17181030bda 0x2862081c7cf0fba)) (q (w 0x327235dc02b14be 0x1d6e0158a01194e 0x1a643c4c11b0e59 0x1ca408d87488f6f) (w 0x261c3af448d891a 0x1a2c24380ad0ea6 0xac308831113e6 0x2b141718d0a8623)))) (q (q (q (w 0x2c6c48686bb059e 0x156460389f28fef 0x31e4171875f06f2 0x8243c08b4b0352) (w 0x243435d86750eb6 0x13243fb8d070056 0x131424f86570206 0xb8c36f46758f6e)) (q (w 0x2a468587a90f26 0x1aee09b808d020e 0x334a278c4f10989 0x27c236fc02b0dee) (w 0x8fe01589f3047e 0x8fc05686eb0ebd 0x1a2211fc02b0cc6 0x336c10d86bd0f66))) (q (q (w 0xb8448b837913e6 0x31e417187630ebe 0x127c486823f1402 0x2d3a375c02b098a) (w 0x23c14384430a46 0x11bc28b86eb047a 0x1bae24f84c50d76 0xf741888bd3125d)) (q (w 0x13c43758501141a 0x1aec23784c916fe 0x131432b81030cea 0x1bdc5fe4311893e) (w 0x13c601581110ef6 0x261c35e858d0fdd 0x1bae1bc89f319b6 0x243427887530ebe)))))) (q (q (q (q (q (w 0x148c1ab44f18056 0x23c1438443169e 0x1aec18884f1047a 0x127c081867508de) (w 0x40e2628b7f0cae 0x1d3c377895317f9 0x2e02188c7cf0fba 0x28143a645238fee)) (q (w 0x1aec11f82e318da 0x8fe015890d0a46 0x8fc27889b70f6d 0x1bc1128311184a) (w 0x11944ce858709ea 0xccc208841b0f1e 0x195c24f8103066e 0x104450f4103898a))) (q (q (w 0xe840a78552847f 0x8fc2648311874e 0x40c5bf84c509c2 0xcde1788c148207) (w 0x1ce40468909020d 0x106e088811b0ee6 0x5d44818d1513e5 0x40c3ab82e3093e)) (q (w 0x43c64344f18056 0x321a291c02b05e2 0x1e0417885230836 0x13241d383a1121e) (w 0xb8c27884e1047e 0x195c08187d30eae 0x40e01584c516fe 0xcda11fc02b0dd5)))) (q (q (q (w 0x5cc38643a791a2 0x173c081441b8e3e 0x22dc3b34103898a 0x10fe1ee843e898b) (w 0x250a013c027038d 0x27943d944e18186 0x1b0437486ef0b86 0xb8434788d70d92)) (q (w 0x15641bc85ed090a 0x2f5c36344f18056 0xf7426f84bf0982 0x1f3c3ee87df09e2) (w 0x148e28b849f0fb2 0x27cc163868b1445 0x19d601586df059e 0x192c243886114cd))) (q (q (w 0x27cc43b868b1206 0x1fcc3d38833108e 0x2bb41ad8675130e 0xf7424f850f0b02) (w 0x233c45f450f8056 0x2bb437c822506d2 0x201440687bd0cea 0x2bb233ac02b093e)) (q (w 0x13c441e46bb91d6 0x143c33a86bb106a 0x13bc48686c707ba 0x12fc28b849f1a0e) (w 0x40c29185d10982 0x137c3e744ef8cae 0x2024657854689e3 0x22dc0a782c48a1f))))) (q (q (q (q (w 0xb9c5c98c908a47 0x54c2ce852301be 0x13bc2e7865709e2 0x33a408346758206) (w 0xe9e1d389908d77 0x1b1e2e7852309e1 0x13c436380df0989 0x195c27786750b9e)) (q (w 0x2e0a277c7990206 0x121434786c905fe 0xde42ac85ed130e 0x1f3c3ee87df0fb6) (w 0x148c17fc02b093e 0x14043c78a1b07ba 0x211a33ac65709de 0x17242e387a715aa))) (q (q (w 0x240c4c3835b0316 0x1b7c18c8aed175a 0x279c486857d13e6 0xb94173859f1762) (w 0x286c1ee849f059e 0x19d401585010f1e 0x1e3c50d83dd05fe 0x40c32b84ef0a02)) (q (w 0x2df443b42ff8ba2 0x167c0ba89e70dd2 0x148c015849f059e 0x195c17f87d30a02) (w 0x173c278417589de 0xc662e7817485ff 0x1cfc43d84e10661 0x27cc48183d71542)))) (q (q (q (w 0x1f8465787bd05de 0x15f601588011006 0x8fa2cfc0c314a9 0xf3c415423f8c22) (w 0xe4c2be859f047e 0xc64280878f0986 0x5d42d0865705fe 0x127c2b8810309de)) (q (w 0x40c2808c2e8207 0x13bc32b817505fe 0x1ffc18c86dc8207 0x105c50641038206) (w 0x14bc2df41758822 0xbfe2e78d18847f 0x172c0ba83110985 0x40e17f85150206))) (q (q (w 0xbfe3a4811f0e09 0xc4641681190efd 0x1dea18cc02b1395 0x1d140814417970e) (w 0x9de13b82fe8207 0xbfe08181751719 0x29b2261cb6d1019 0x2312277caed17ae)) (q (w 0x2c741438289044a 0xac07b45158306 0x3ee01580fa81ef 0x13b2215c02b0855) (w 0xac07c44ed8056 0x3f601580fc81f3 0x121a244c02b0911 0xac24244878056))))))) (q (q (q (q (q (q (w 0x10c60158430890b 0x10ba219c02b0865 0xac245442f8056 0x10b6015842c8917) (w 0x23221dbc02b076d 0xac43a457d8056 0x171e01589268b3f 0x21ea2e5c02b10b1)) (q (w 0xac4e446118056 0x19d60158a048caf 0x21da149c02b0525 0xac44246c78056) (w 0x1b7e01586e68dbb 0x1be22e6c02b0b99 0xac4f946e78056 0x1bde01588708dd7))) (q (q (w 0x27fa37cc02b0df5 0xac4f846fb8056 0x3e015800e8e7f 0x22223a2c02b1651) (w 0xac53f474d8056 0x1e3e0158b468eb7 0x21e2127c02b049d 0xac4fb47d98056)) (q (w 0x1fbe0158bec8fc3 0x2fba320c02b0c81 0xac48b47f38056 0x20160158c0c8fef) (w 0x260a40ac02b1891 0xac63248198056 0x1bce01586f29047 0x315a418c02b13bd)))) (q (q (q (w 0xac59f48358056 0x1f9e01587e69073 0x102a41ec02b11fd 0xac64c440b8056) (w 0x1bb601586ec9083 0x1da0f7c02b03dd 0xac65340778056 0x21260158c86908b)) (q (w 0x3362425c02b1959 0xac5f848598056 0x21960158ce290c3 0x27d2433c02b12a9) (w 0xac3c548718056 0x21d60158abc8f17 0x3212439c02b10e5 0xac46c48778056))) (q (q (w 0x21e634886f68057 0x1e0217fc9a105fd 0x1a14218487b8406 0x1cdc26e876890fb) (w 0x1cde0b9863689bb 0x13ba440c3dd0865 0x117c33044ef897a 0x7543c0445988b2)) (q (w 0x75619b830b0512 0x13b222fc49f1321 0x2f9a329c6530d42 0x229407d46a1818e) (w 0x22260c781f4910b 0x84006818f1631 0x3e40fc81f700ba 0x934301862b01f6))))) (q (q (q (q (w 0x30c0988106801b 0x1ae60c986b880bb 0xc32444c8891865 0x3632a830f001a) (w 0x1c404e805b01ed 0x1c62f486f680b7 0x1954563488b81fa 0xbb416b85cd0d8e)) (q (w 0x229648186ea9127 0x212245ec6c718b5 0x1a5c25b484985e2 0x231610486f2917f) (w 0xcda464c1b30df5 0x307403b433785c6 0x234e0998b4291a3 0x117a46cc68b0915))) (q (q (w 0x534142445f859e 0x23ae0e18af891c3 0xc62477c1830a55 0xf9424548f387ca) (w 0x23fe1d0838a91f3 0x7660ec81d10571 0x295a483c43d0fc9 0xf94243490f8d8e)) (q (w 0x245e1f28432890f 0x2c0a3c5c1250f15 0x2872492c0750226 0x44c4e24927844a) (w 0x24be34284329257 0x19cc07e8429076d 0xf9459e86ea8853 0x122c66086589263)))) (q (q (q (w 0xcf434584ab0952 0x1b6437589870686 0x141c3ad465986f2 0x52c2a549398a1a) (w 0xc5432c493d828e 0x24f41f286d91272 0xc561bc86eb0d7a 0x10ca32cc04101f9)) (q (w 0x24e624580fd076a 0x1be249eca110b99 0x130464f494b934a 0x253e25284ec929b) (w 0x88a42fc85f01f1 0x1be24a9c16102c6 0x1b1c4fc49558d82 0x85449249638ab2))) (q (q (w 0x259602f85dc924b 0xc2c13682710492 0x86c10c86550c7a 0x17724b4c90f0b9a) (w 0xde44a549718492 0x1dcc64a80fc9297 0x25de1bc848a92e7 0x1ef43e4897d87ca)) (q (w 0x25f43be49838f82 0x1df63b787730ef6 0x2c9c5fb85a70c85 0x23ec349863d010e) (w 0x190e1f2868d0da2 0xeea349c8a50b91 0x113433043a18742 0xf345f5497d8892)))))) (q (q (q (q (q (w 0x21f643e86f6932f 0x874288499b8682 0x1a4e16b8692933b 0x3b45a881110dfd) (w 0x26865a886ea8dff 0x1bda4d2c0491641 0x25542a549ab8d0a 0x255623b84f28a97)) (q (w 0x243a4d7c2910fbd 0x56411149bb96a2 0x26964d289bd82b6 0x17324e2c1110ec5) (w 0x163c2bd49c99416 0x27560d487449397 0x10d24efc22f0df5 0x244a47acbf711ea))) (q (q (w 0x10041f749e58092 0x166a1f7c4310866 0xb5c34985c5081a 0x3e2200c6c70dd2) (w 0xa2c14682d318b2 0x243c37986030106 0x176a2cdc5cd0b3e 0x3d462782b705a2)) (q (w 0x19d46238c7c93cf 0x17ac0e989e70e7e 0xec01f89e78b9a 0xc3c2cd82d3051a) (w 0x166e363864b061a 0x171a17dc2fb0cc5 0x227a4f5c28f00ea 0x6560e18203032a)))) (q (q (q (w 0x179a4f8c10f0215 0x1041db45e78a5e 0x82410a8c7293e7 0x27de2cf866293eb) (w 0x34144fcc5cf0fd5 0x22dc0378b5113ee 0x114426a49f7805a 0x173c4c288e30f32)) (q (w 0x894490866b09ee 0x19e445b827b00de 0x2c7c6758105047a 0x135453487a889ab) (w 0x22dc194831f02a6 0x173c20f44d593ee 0xc7c18e83c50f26 0x1ff226ac4d5116e))) (q (q (w 0x202c404880718c6 0x44c3ba49f78ffe 0x20a24ffccd10e76 0x2ecc217492d925a) (w 0x280637388fb0c22 0x245a502cb6b0add 0x239c41049178682 0x282e17886f6940f)) (q (w 0x1de2507cb910ee9 0x22944c84a118082 0x28561a98794914b 0xbda50cc3cf1021) (w 0x25243f14a1f80e2 0x15bc1b286b89443 0x65c12e806c8d73 0x3b417d888a9447))))) (q (q (q (q (w 0x222e03d843085f7 0x1e4c5b48b250cc5 0x28d40768b50946b 0xc6c2ba8c76946b) (w 0x1cfc45686408637 0x135626a8284915b 0x1dba51bc3dd0855 0x7745114425884a)) (q (w 0xc844e341dd936a 0x29ca511c14f02a6 0x16de0a989c70b6e 0xa0414381dd14c9) (w 0xb045a541dd847a 0x135626a827e9483 0x41a51bc341146d 0x291e064808d026a))) (q (q (w 0x228243bc2fd10ed 0xbcc49548a185f2 0x253609f894c9257 0x27aa1e8c3d11469) (w 0xbc467c49eb8226 0x283621e8a0c9493 0x2d421acc94906b1 0x2c0451a4a4f96ca)) (q (w 0x295e51a8ccc94ab 0x5d2439c2ed10e5 0xbf44424175865e 0xcbe0b38b2085fb) (w 0x1a4a0ddc1470375 0xbc4328469385da 0x22165ac8a348ca3 0x1f9a52dc04b1745)))) (q (q (q (w 0x45403b47e785da 0x234607688d080ef 0x145217fc43d05fd 0xbcc006451585da) (w 0xbce2d08d08801b 0x5d22d8c2f90b61 0x45446841758656 0xf3c1ec8042822b)) (q (w 0x234602087808087 0x1da24a0c0c51281 0x31d45fd4a618522 0x29a61048c4c94cb) (w 0x29b62458577179d 0x248a539c58d0db9 0x1dc43bf87791712 0x1ce403a87c08ee3))) (q (q (w 0x79e0f380e694ef 0x29fe398829d0fbd 0x1dbc3ff80b90f9d 0x25de05c89769503) (w 0x20044158abb1295 0x91c3184a859036 0x2a36530877e9517 0x1dfa4d7c9af0f71)) (q (w 0x97a548c779151e 0xa4421a44198832 0x2a8e10e8704952b 0x1d3a552cc1b0ee9) (w 0x1ffa557c2d705c6 0xd042154ab1894a 0x1264310849c9573 0x27ee16b89fa8c43)))))))))) (q (q (q (q (q (q (q (w 0x140c2bf82251201 0x227a55ec57109ea 0x21c3bc49a7934e 0xf742174ac38f8e) (w 0x2b2e2758430958f 0x2b0a56ac02d076d 0x10bc2158b2716e2 0x1bca215c42b1712)) (q (w 0x328c276484d909a 0x2b9c0eb85da95ff 0xc3418581910b92 0x840e681ba9603) (w 0x36a0ddc2b7056a 0xe7c34a40db86c6 0x2c6631e85cc961f 0x2b72591caa30de5))) (q (q (w 0x2cae3c08b29916e 0x25be3e4896f108d 0x284a599c87909ad 0x1d3a59ec34109ee) (w 0x30043e980ad180a 0x1d3e0d98808815b 0x1d42214c5e90851 0x6cc3764b3f8222)) (q (w 0x2d0e1cc84849683 0x2c8a5a3c1170e2d 0x24c44054b2396a2 0x2362405c7fd0ffe) (w 0xde44d08a0b0852 0x207a214c04116a2 0x2094410880f167a 0x1dfc22a8728901f)))) (q (q (q (w 0x46008851a91b3 0x2bc498c2d50dd9 0xc8c18f855496b3 0x6ac2ed4b658386) (w 0x6ae145828d15d2 0x1512574c081182d 0x14721cac3950736 0x11020c9c193031e)) (q (w 0x2302234c3f308d2 0x206441c864b04ce 0x99e16b81b30d8e 0x1f6a28ec11b0eb1) (w 0x1f225b6c7dd09ee 0x12c57c4b6f96e6 0x25b64b682b896e3 0x1be25b9c673076d))) (q (q (w 0x1ac463d4b7b8ce2 0xedc2d886e70a86 0x6f25bdc34116f6 0x1c407c4b818c3a) (w 0x2b2e0438aca970f 0x1c3c53382cf0a45 0x1b1c449864b0dd2 0x1c1c388871b0e26)) (q (w 0x127c1ad81170e4a 0x45c38e871315da 0xd6e13b88b516a2 0x1ab223cc47909e5) (w 0xce2292c5250b72 0x3a219ccaf506da 0x2e424540e984c2 0x229c219426187ca))))) (q (q (q (q (w 0x84c019800c86db 0x28620780a08b73 0x1ab6415892d0d11 0x12f42798d27092d) (w 0x16ee2dd84d48e3b 0x207441b8bd51025 0x1d5a409c50d0a0e 0x1dca3abc8f90b96)) (q (w 0x256c5484837968e 0x1c7c631872094cf 0x1dcc631877a95eb 0x44c3bf4b478ef2) (w 0x16e42e64b8d8e8e 0x10d4429885a8b73 0x28620a80a090a7 0x53a5c7c23d1895))) (q (q (w 0x44434c4b919442 0x14442b586929747 0x2ece0948cea975b 0x2ef6104821510f5) (w 0x13325e3c215121d 0x133649e86110b4e 0x169e29381a51775 0x69e1b781a70a7d)) (q (w 0x18f41878a650a69 0x170a1b7c6550c06 0x19842cb86dd080e 0x1ba432583090f4a) (w 0x1b142b785370d8e 0x15a42e245978d8e 0x16a438445c38612 0xf0a2d4c2970536)))) (q (q (q (w 0x31746184709942a 0x28560d988b31142 0x182c62e85b109f5 0x83410885db02ae) (w 0x8360d98c1f142a 0x12108c0a913f9 0x1d6a093cce9024e 0x26b4354859309f2)) (q (w 0x28561bd83790bbe 0xd52532c18306a9 0x28d41d581831a2a 0x1e140a982f10f02) (w 0xdec05e4bc985de 0xac4ee807300f2 0x1c4422883e50d02 0xf4439187010e0e))) (q (q (w 0x2d440768a3505da 0x2d8c0698795094a 0x41c087805d1782 0x2d4408080c303ba) (w 0x30c083813311c6 0x2bf2015cb510202 0x1a0c471867115aa 0xf945608433094a)) (q (w 0xd043d4867906f2 0x54c58f8b05171e 0x28d41d5802b00de 0x11f45a8810116c6) (w 0x1e662282cc8057 0x2f24486802b0cd5 0xb8c25685ec8057 0x4e462040bd946a)))))) (q (q (q (q (q (w 0x19bc35e86ee87a3 0x13dc086802d076e 0x2d4451a83790682 0xa1e52782868bdb) (w 0x1ea433c83e50179 0x54c58f8b05171e 0x2d8c51a83ab08fa 0x2f6015869916a2)) (q (w 0xde436986910909 0x19e43d48c6307ca 0x19be112866b0f2a 0x97413e81fd0219) (w 0x2c1433782cd18e2 0xeac23e81dd0a06 0x9f65a88b63146a 0x26c4582866f050d))) (q (q (w 0x11f413e8a4f02a6 0xac5e48a350756 0x12b405e8b5116c6 0x2c142f6875e84fb) (w 0x11f40ee85030ec2 0x2d445b187550756 0x9f46858a350eba 0xac5e48b51017a)) (q (w 0xae08082ef0f0a 0x2da205ec0cf020d 0x2f3c3d3402b8056 0x2002067c1470296) (w 0x10020eec82b1666 0x2a742b9827d8dae 0x156416c85470e8a 0x17342f588050d82)))) (q (q (q (w 0x100617682d712c6 0x9f61768a9d04f9 0x10d432080ef04dd 0x18f432a828b044e) (w 0x17b616b82ed0b9a 0xf5c5ed80b9096d 0x1a5c330822f0d66 0x17342f58a9d04fa)) (q (w 0x1a4c1cc82d705da 0x32942b744b78bda 0x151c3a284010ae6 0x201436086c905b2) (w 0x258c20685cd0bd6 0x1a4c1cc82ed05ae 0xd944f742d98ab2 0x15bc146839905b2))) (q (q (w 0x195440286c91182 0xb5c4b1840d0b9a 0xb662ac869305da 0x265c3bf89051019) (w 0x2a743c081a9096e 0xb6410482150802 0x103441d87f90f5a 0x1a4c17682d712c6)) (q (w 0x10063ef88470ab2 0x19043bf806f0421 0x89c2f6843504de 0x18f432a84010516) (w 0x1f7c16b82ed0b9a 0x12a41ef89868423 0x7945f043df8056 0x115452a41e58386))))) (q (q (q (q (w 0x1b0461f4401853a 0x250a25bc6f90b3e 0x1d443b4573818a 0x1844250869e8bdb) (w 0x243a337c3c708b2 0x29a14cc20f0532 0x18424540e181c2 0x1bdc34880b30e7e)) (q (w 0x24f42fc80da8d03 0x36e25986f710e2 0x1bb2259c4551115 0xa9c140468385ae) (w 0xf9c03f89388d2f 0x95612a89008d3f 0x1e944b182511279 0xac433a4251953a))) (q (q (w 0xfba369c73f127a 0x117c16443ef8cf6 0x151c1b881a90932 0x258a22fc5590d12) (w 0xa2467644998b1e 0x1b5e27b86ee8cf7 0x19e216ec2dd0c81 0xc1441c470796a6)) (q (w 0x128c30643058dda 0xa458344a38942 0x7b415a47118786 0x20d2391c22f1676) (w 0x8b410647558366 0x18ac360822f044e 0x8362e686f90eaa 0x19e2116cb170cf1)))) (q (q (q (w 0x26243e146e38dc6 0x1ce422a88248eab 0x1156218843307ca 0x2aaa3afc0750e59) (w 0x162c33c47618676 0xf7427a85770b17 0x20d62368a0c8ff3 0x2562438c321064e)) (q (w 0x45c2cf488b8686 0x2a3455189ba920b 0xc643748a289273 0x1bd24acc6c70c82) (w 0x69405349898b9e 0x334a053c1a70a7e 0x220c2d241a598f2 0x69e18482970536))) (q (q (w 0x69a184cba30cc5 0x2e1a0d3c661153a 0x1ec39649b18082 0x277608b871e9377) (w 0x1c024f7c8c10ed5 0x1ca2380c7050226 0x1c063808125022e 0x51c0a481450c6d)) (q (w 0xf942c7875a8293 0x2e416b82b68c6f 0x12ac2af87e08e0b 0x2dc1bd848a941b) (w 0x1a7e059869e9453 0x644117828b0375 0xde01b879294ab 0x277c11781f31391))))))) (q (q (q (w 0x244433c42f985f2 0x1db402087e29223 0xfde1fb86789393 0x19e211dc23b0cf1) (w 0x160c33c45858b0a 0x161e2c386788b07 0x19e22c4c5890cf1 0x15c428244ff89fe)) (q (w 0x16062c086788a0b 0xff2120c5710481 0xfcc33c43fd8ae2 0xfee2b883fa87e7) (w 0x19e21ffc57107fd 0x15c4281423d847a 0x271e4e386788a07 0x28ea50dca1b0cf1))) (q (q (w 0x21ac33c4a3b8ae2 0x104e209867890d7 0x19e2238c57108e1 0x15c430d425b84b6) (w 0x16762ce86788c37 0x19e2555c5711699 0x308c33c4ac19762 0x2c1e588867895ab)) (q (w 0x19e23f9c7f30cf1 0x270c33c44c7898e 0x2c4662586789387 0x19e2418c8310cf1) (w 0x290c33c4b17969e 0x2d3668c86789487 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(2,1179664),(6,8782530966338077492384473463119886),(7,846849518089030855946956030024),(8,59485062437019639940397353020015870024),(11,12416393279),(19,8633859946850014077069),(21,745535),(27,113259361722383),(33,9961678674256786964486),(43,60452784991338113027678348),(45,5801462419665033234209012604674067),(46,842260552030011537),(54,98967590625448),(56,2351166),(59,3579078225698660540441),(60,463043378348817688168171225151),(80,7859263322892843270280),(83,74961997971732838896312468),(86,8043618172539943247899),(94,8043618173639657226390),(96,1825580289944514897476308764278790),(103,1630431714076123171),(109,16617317504469828373032918096504135706),(112,547234786147519752868272906376),(116,66497598520821549844570252),(117,544757697290793403921059741836),(123,10551816850933027127318),(124,10551816850933027127310),(125,10551816850933027094542),(126,10551816850382935736334),(127,601708682971479263127449272524),(128,1523775),(129,1094496220117393614),(138,3579078225697653907481),(142,133603750527158),(144,85771571437601),(145,10469777441),(147,7932816107058651471905),(161,35),(164,247723820377620494),(166,1589415),(167,1589419),(168,32040297801453765893636102),(169,227),(170,13578425000093626638381),(171,14905419600110310195234),(172,1589417),(173,1589421),(174,1589429),(178,85772108693537),(179,107214464712872),(182,2089335797133173826439968242941962),(183,13208413748962376736809),(186,1035949424760234190),(188,10847144907794660253702),(189,2312447264809442618846977190068263),(194,1040455772025569454),(195,126455515504777),(196,126456052383911),(201,1612345298024603689),(202,1058448728514699406),(204,1053962166686457949),(208,128104850071694),(209,109963579097225),(210,14020579451592231321678),(211,34714767659307010202681994698885243986936519360546),(213,64473683330875471024555292341729280034),(214,2170465435547780508135207559380998),(220,163425616307353245215308726278),(221,52174349017582079009859655311515041832),(222,10994736881380184383498),(226,102266259734699),(227,128654538801323),(228,128655344107691),(229,128655344124075),(233,2028404386284037923462673126735878),(234,96722588838731324974399520),(236,1414190210337841178),(237,128654740144299),(238,579423645831947342402778808346),(240,15772434634),(242,129207784399023),(243,66497783078335928956305556),(247,409860004838113311),(256,792729752825872427),(262,2170465435548149497066474818519071),(264,1117021362931564599),(278,1017933926738837618),(281,11289668611578937106450),(282,11289920813158069854226),(283,11289920815357093109778),(284,842273747646120104),(285,102816485367922),(286,102816619585650),(287,113652604392405576507129904),(288,100067639189619),(289,8929264587446643253417),(295,32438814507037),(296,1012667294590743821057433813024),(298,8523229028602338467990),(299,103915862761628),(301,1017933926738862194),(302,102816753819802),(303,136355885252788),(304,104576326557677776622018591),(305,136355885252797),(307,3947882487390025416751),(315,86871888756769),(318,297140067799297395230352220194),(321,828762948696719399),(323,56524034377051842955886655),(329,4464503913093844582425),(332,279249018171949081),(335,14429806742),(337,119860592648282),(341,136352462463135),(346,1414163272303001642),(347,1414163272303001626),(348,1414163272302936090),(349,1414162721943142426),(364,2434154101832188248578575670050850),(366,32438948700186),(377,991329),(378,1072104436920664117441204715567),(379,10551947470165694996494),(380,34758794277445106273533967),(381,247715023680618510),(382,14508844018487257410486286),(383,569521335145023207765188395208),(386,18740527131519724716040218),(388,10604478497),(392,1117015863494377505),(393,67),(394,34760565327027762765479967),(395,262473514573395310948597170186),(396,414381199000584218),(397,63145347798261896322271409214503411743),(402,16644890818),(407,810744151738220686),(408,1008919576832491553),(410,1053965468711075873),(411,175925014822941),(412,73450914551760238665105602),(420,12027664488512367419398),(421,12027736546106405347334),(423,9663946777),(424,1040450275608436886),(426,1040455773099507878),(427,126457663258823),(428,1035945575932575944),(429,9150580442948669022239),(436,127008761258150),(438,103370795438902506085302294),(439,130869429986006400537722911),(448,12175328513094859710474),(451,8966171583096624423118),(453,119860593524939),(454,1053962723422486682),(455,128657491853515),(456,128657491869899),(458,199018786078797),(462,123159128227894),(464,121509928083654),(465,129207784546474),(467,481935741690437664),(471,10201727009),(475,1504245711217672206),(479,113813011087375),(488,1013406134097363089),(493,247617025176151133020431597584),(495,481935193746874447),(501,12470404365078758055954),(502,282280555275775397087943393298),(503,1010262439420710375717817466898),(505,118211795902578),(506,1925314),(507,120410953375858),(508,119861130461395),(509,117661972979827),(510,119860996235379),(511,119861130453107),(512,4464575984432314523670),(517,436897546527768605),(521,124259109585010),(523,8634058098081557733406),(524,136355885293748),(525,8486322008206566809616),(527,1835087),(530,927828394858102817),(531,282280554095039643588122443799),(532,391221394537554136215129939994),(533,846820507706706249576388157522),(534,12617969311018801217558),(535,1540279456911474710),(536,1540279456911376406),(537,1540278906820018198),(538,175925820325920),(540,1008926173902356513),(542,14497276099),(543,972895727079022663),(554,846825948315481241548315213846),(556,123314123386405014953541657),(557,12765845015779298992207),(559,114861309292490270379434082),(560,1117015867252736089),(561,981870490875019297),(563,9187505488733838868674),(564,1094492921246458006),(568,8117553798412569755763),(569,8412692696941886718105),(571,8412728726838417309849),(572,1013430875927609497),(576,8966099522201434030248),(578,1558296054712647754),(579,12765664863547799822362),(580,1558296054712582170),(581,1558295504352788506),(582,86871888822305),(583,481935743771074619),(588,544998784011583548),(589,986403780672307293),(593,117269494288334069109948482),(595,104576031436796394391986205),(601,12618117929805699014681),(603,512539821209159506838587432982),(609,1117025762320228430),(610,1053948977983373466),(611,986407080079573106),(614,36573585126074029846265888),(615,8523413693780991590574),(616,14020579458185006104635),(617,101711335620639),(618,1121499123901980838),(619,12765628834750780792858),(620,13245307237657135743024),(621,34760565381070958293868591),(622,963870386419859479),(623,123157785206842),(624,968376734893449369),(630,1585320401323098144),(631,599232802892935526924194168989),(632,123159128260666),(636,194620672491619),(637,194621209362531),(638,224308023345251),(639,129208120270962),(640,15705358563),(641,15436898419),(642,15705333875),(647,13356496664934795034666),(648,3959816224),(649,15906717868),(650,571983612963129055019895357466),(654,1008892084880678937),(657,13020659899),(658,127008761389254),(666,10551929453568162258958),(669,1058448728715903022),(671,136355079848104),(677,481939041164967978),(680,1040432681274720431),(689,1053944579131490446),(690,129207784661199),(691,1612398075321311330),(697,986406526565720217),(702,2213825479221526577166),(704,124808731189362),(705,134155586912370),(706,134155586650226),(707,134154512908402),(708,1099002567986659442),(709,124258908258418),(715,20106764184095026840974072720128278562),(717,16616952421096962606098828193041743903),(718,1121520564580032626),(719,279240771163570190),(721,15032655897),(722,114861530212022954393804848),(723,1117019716349010086),(724,517290344662091364951878697095259794907170),(728,463901001343385614),(731,16308986039),(732,247607957420707649377523720209),(733,1121524412870746278),(735,113652604392406126262943792),(737,114859759302072231006797880),(739,2066251526631850164238),(741,34088081948701),(742,3539006),(745,14351864145614343323654),(746,1666398390298755122),(747,14499438098204019736582),(748,14647012050793696149510),(749,14315123789751604543522),(750,2312442300355490579888528234397714),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,102815948431406),(755,36573806387904480635379734),(756,3514655),(757,3547451),(758,86441110935733452277014553),(760,3449113),(761,3547417),(762,108202698242195238399959087),(764,3514653),(765,3383583),(768,2810177),(769,3547423),(770,3318049),(771,14499591230488700059682),(772,87971601793039),(773,3187043),(774,14315123807345938333762),(775,3187015),(776,436899747295903776),(777,3186983),(780,3186987),(781,837770147146154099),(783,3350827),(784,1089991520709853338),(785,8486511180284925698087),(787,97019654687312215718232095),(789,3547439),(790,3186995),(792,282270278373146871828672757766),(793,36272091640008663909163026),(794,3383607),(795,4464630033677036478526),(796,129207314800782),(798,3547447),(799,3383611),(800,32989308665882),(801,859166961513258265664530341919),(803,87421510336535),(804,101),(808,252227420206399502),(809,1445708812874612768),(810,3547457),(811,544998782736515128),(812,86441110967258649601458198),(813,3318091),(814,2028466291749516060052333485178886),(815,14942313113000029519938),(816,15052993570294320398402),(817,1294366),(819,2068998919981883390543564107759622),(820,34760417753075723381891134),(821,1884262),(823,8275470735617547397922289581555737),(824,3481935),(825,3514703),(826,279253966913945622),(827,3187027),(828,1982578),(829,127005875363897),(830,1117015865104793657),(831,2842967),(832,3357640721874572009491),(833,3959767066),(834,3514711),(836,199018786078794),(837,3416411),(840,3514715),(841,7248511035),(842,2028478672963555933725056765018140),(843,1121496924475826326),(844,1277980),(845,10551929453568162258970),(847,7018560560291902968517783527350291),(848,8080516178031825715357),(849,229),(851,396364600662482975),(854,109416420787301503696896074),(855,6899915548466227757198),(856,3449191),(857,11585073225236054728730),(858,127008090284239),(860,7464223872398003729398358012690466),(861,968361891486449688),(862,3416427),(863,128652524994609),(864,3481963),(865,122408203798455938494070850),(867,3383358),(868,3481969),(869,103915594293390),(870,123159933730906),(871,284758551601733291994249576486),(872,3449203),(873,18740527172059267785285654),(874,297140974714950986839901093940),(875,13355960682153648021583),(876,225331384312137681361747558431),(878,544999332492329016),(879,544999333834850366),(880,127558852821186),(881,126034722989373092901904415),(882,113652604392412726487212093),(883,3440702),(885,3407934),(886,32989308600346),(887,1630361895557619791),(889,34088887386144),(890,123155906789409),(891,3506238),(892,3473470),(893,32438948806682),(894,1441182120482701337),(895,1441184320109928477),(896,86871620321313),(898,1414180314733232159),(899,1058472919313989746),(900,127007485706326),(901,1441185969646010415),(904,62569475050789542951002254),(910,73148314107924211244966042),(913,6369444173129812637842476311650351),(918,1245208),(923,31131869222130632009891854),(927,279240771163602966),(930,3959832618),(933,68917073739274662092333259),(934,4243233078742872473638),(935,8634004010904221769771),(938,8264961083723387428887),(939,57493532769263259651661411501174161434),(941,522480785270915134),(943,83566574952471),(944,113808983547975),(947,1053945129088696474),(952,886440030015614541323556929566),(958,7018312956572696246439134701535258),(960,1425454),(962,1490998),(964,10200817693),(965,30789479899153),(966,1035948325181448397),(967,53330005327897),(969,1687630),(970,1753174),(972,1785946),(974,1040450824827379878),(975,195616893917576365164294520846),(976,1053962173465329862),(978,1842027227269890082),(980,1917034),(981,13892698187),(983,2031736),(984,224308023312483),(985,4464639043075850993704),(986,13825605729),(987,10470228001),(991,69518842685763405895426071),(1000,9150593984536695742522),(1004,544999333499174974),(1008,63778922922046),(1011,29319845736439718850330655),(1014,16617114724944771795730637837180223498),(1015,544998783004950588),(1017,53801405244881001710583834),(1019,66524144861216),(1020,97863179329587),(1026,3473467),(1029,599228873367427319189033435186),(1031,7261716727097430492021553269260367),(1032,7896134288640320413774),(1033,1666464917665529957),(1034,58830449238058),(1036,481918149437308975),(1041,3959808032),(1048,126037084249176273226006554),(1050,75264118786712700272099528),(1051,981871589849776161),(1052,279249568330498086),(1054,463901001410535438),(1056,436899196801892378),(1058,66524144853024),(1060,4026916896),(1061,517946946456313882),(1062,783705504160907296),(1063,136354475917432),(1064,196819561537571),(1065,3357573164581626568726),(1066,70730646931632093518160014),(1067,1117019166458323040),(1068,544992185666748472),(1069,10551947470165694996502),(1070,113813010899089),(1071,18740416455553384058142734),(1072,846820508149126327687409426454),(1073,3449209),(1074,1117019163908046904),(1075,544992735422562360),(1076,8264979067335235330075),(1077,1058473471284658290),(1078,1693419988130259032),(1079,8486484160886587252763),(1080,9187514500331140137155),(1081,409860003831472150),(1082,544983937584660512),(1083,10551893420373096783894),(1084,2842686),(1085,96768432914478),(1086,396364600662540310),(1087,86871083065374),(1088,1540347076876484630),(1089,32946327961798488759795746),(1090,2332742054721546701964535277076506),(1091,3481959),(1092,3367551376800435435113348226649338853659590690),(1093,2008173976207255637397375845285898),(1094,15839617219),(1095,202317388120111),(1096,13893189703),(1097,36573695806528027011538978),(1098,9150625517433353994438),(1099,1094495670428688586),(1100,128652524994657),(1101,129206509478030),(1102,129758144512043),(1103,1058448728514674830),(1104,11142297321521979711530),(1105,175925618925600),(1106,58830046609468),(1107,113813010628679),(1108,62567150450249943745183770),(1109,113812742332561),(1110,455617245100933824002987909146),(1111,108205613165563492789141574),(1112,12618090910408166268998),(1113,11142315338119512449038),(1114,123155906691105),(1115,1589427),(1116,1013397337400287374),(1117,282280554095039643588122443794),(1118,34088887451696),(1119,123313975794438577060413468),(1120,175925820325936),(1121,1657391190573965353),(1122,97310940299296),(1123,1044962122311065775),(1124,481917599077490714),(1125,1013428124329910414),(1126,1441184870067208224),(1127,3449143),(1128,95662813470735),(1129,1013412731167154326),(1130,127008023109826),(1131,3383643),(1132,9150296712869919252510),(1133,3416379),(1134,1523770),(1135,86322065391674),(1136,106664977424534),(1137,1835104),(1138,3481903),(1139,13651113095330943262770),(1140,113262181089338),(1141,8671005645374336917646),(1142,116561924391106),(1143,1040455772025577647),(1144,14765744323),(1145,4243165518152533000218),(1146,4243016880121228558358),(1147,13893132430),(1148,12765664862997775466522),(1149,3449175),(1150,3383639),(1151,121510666289355),(1152,1040432131183337622),(1153,3416445),(1154,279240220803735566),(1155,14497112150),(1156,102815008776282),(1157,14430003350),(1158,1491007),(1159,34088618950688),(1160,1062978720179241074),(1161,127008023109774),(1162,108203104070562660382826534),(1163,103367400792108542871592982),(1164,2941271),(1165,1040432130981970062),(1166,8486484121853924925523),(1167,128653330300989),(1168,15503745190),(1169,1612355193964904486),(1170,247723820579020825),(1171,11437787517865735675935),(1172,8633787858466026315806),(1173,1288077324264357913),(1174,8634112177563386011744),(1175,1932092074401251350),(1176,32438411829274),(1177,23878056036510077672480790),(1178,8486340030308973068315),(1179,123159933321309),(1180,9150404802563201564702),(1181,1441182670238515217),(1182,34088887451680),(1183,1058470169796755610),(1184,986375740105891990),(1185,968361341596418201),(1186,118761685803158),(1187,119856431898714),(1188,1695939),(1189,3984978655114472964138),(1190,8301958157414907936913),(1191,1585320401255989280),(1192,8486484158686758821927),(1193,12148154542),(1194,68917073743771113484451993),(1195,355810211233259542),(1196,34760011924691806308491290),(1197,1116979576859156510),(1198,3416435),(1199,1117021357562339383),(1200,828762946816860199),(1201,63778855567420),(1202,2312442300355490579888528234397719),(1203,9150639005139001606187),(1204,2312442301564637782956087240310816),(1205,13208332681418425950255),(1206,4280058989255642660890),(1207,792356587177355422850800287776),(1208,2312442301262406305528384630046738),(1209,5801308953185752842892484318281742),(1210,1058448728581857422),(1211,104576031409769848825667615),(1212,136352528539703),(1213,2029367053930090143766),(1214,123314123386405015691821122),(1215,96218677321870),(1216,13355960682153647882282),(1217,7018293144695921571928420030791706),(1218,14698438810),(1219,3948017612972844769342),(1220,136899802136609),(1221,262466865186225991416331452422),(1222,113810124955694),(1223,11437733460926311882774),(1224,208914390679612),(1225,1013428127551529110),(1226,1035928531555958934),(1227,1837523629186342978),(1228,68917073748282960992985282),(1229,3800425643785434152982),(1230,3959685137),(1231,8412728726839155589314),(1232,3408030),(1233,1013431422864801934),(1234,113812474044561),(1235,8670811983991746445390),(1236,1035947225669820618),(1237,2809918),(1238,2028466290842674116885172300431366),(1239,1116994974383554617),(1240,2914864812663677116442),(1241,100617260679225),(1242,1094477526070542490),(1243,972895731106177177),(1244,2028466291749516073565331390717967),(1245,83568722632727),(1246,13020569774),(1247,1013430326775750810),(1248,3357663246472329019406),(1249,8412701704137785655410),(1250,1116978477548183583),(1251,1017928977057505394),(1252,927848736225615887),(1253,1666398390298886194),(1254,11806353090426855424025),(1255,436899197137535038),(1256,436899197540089888),(1257,8634067138824709456076),(1258,11476099122),(1259,986391685037965471),(1260,109412682498185),(1261,1040449725517127830),(1262,1035907085977788447),(1263,517946396431958042),(1264,788217356233130129),(1265,932332544308986001),(1266,1040449725315539089),(1267,9135121242309525917839832591471040145752812765190),(1268,932347937874485393),(1269,247724369865023502),(1270,968387730009694353),(1271,11806753963569981030430),(1272,87421241901089),(1273,12322780866295170981919),(1274,11141234737),(1275,7505090787060779112545627602010162),(1276,16711704672),(1277,486439341250707488),(1278,87421510402081),(1279,123155906756641),(1280,542264284430116438528821035030),(1281,87421510336545),(1282,13577857567431432994846),(1283,916146359274931756155043266610),(1284,1013430876934185105),(1285,3506223),(1286,63777781948478),(1287,1008926173902381086),(1288,8486213898727913283599),(1289,1612355193965133894),(1290,10505680492449058186549846555844124087914210672646),(1291,94904624852840169098043423),(1292,963883580156289113),(1293,1117016966630621298),(1294,11437373169657520209951),(1295,3357586677029776121870),(1296,1597518),(1297,133603213631659),(1298,1117019716349255887),(1299,1693419988063158328),(1300,12765556771658379026443),(1301,129207783759947),(1302,129207784677578),(1303,129207784538314),(1304,16617195862012337906097615151594356742),(1305,87971601694743),(1306,639039),(1307,12618523262569463603279),(1308,208914994782300),(1309,8043753311868605218931),(1310,1666456668710273139),(1311,68916704736828746720600217),(1312,7158187983745028841627),(1313,1058472919582482546),(1314,972895730301067417),(1315,8080642281019677024401),(1316,166029410254886),(1317,1666430276538884178),(1318,1630361895557636173),(1319,6899870505321786163263),(1320,1711434386572664924),(1321,1089973926376063130),(1322,52174531574135881641439197620817240110),(1323,747786513489713412628992614414),(1324,1179745),(1325,70730646931632093517963423),(1326,175929981100073),(1327,136351656902713),(1328,819742001720664094),(1329,136128068501605072126751667825461470355474),(1330,8523413693231168676015),(1331,113648177664750485791768606),(1332,96218407903247),(1333,1013430876867133593),(1334,60154584807748857885839356254906302490),(1335,118761684885527),(1336,8929278094399113904282),(1337,1103448435065339960),(1338,12618090908207934595091),(1339,8043600154838469697559),(1340,123157517303862),(1341,8929070911221921120426),(1342,247605539200129040543652315146),(1343,1116994972370288697),(1344,8043708259925788049435),(1345,87971601760283),(1346,70730425570698803506823210),(1347,932332544577454225),(1348,13893156939),(1349,282270278373169389826809610246),(1350,1116992773749678110),(1351,1693419988130259000),(1352,113648177664750485858877470),(1353,1040451924875927757),(1354,1441218405171912736),(1355,1058470170803519662),(1356,8929215044004330725581),(1357,1711434386572542012),(1358,1842027226665984034),(1359,13893156879),(1360,63140763971218915807341201539184787522),(1361,86871082672158),(1362,8265069173412978876431),(1363,86441553801713007995387935),(1364,1053962174002225353),(1365,121510196109427),(1366,1338782651207984607975840436797446),(1367,12483526717),(1368,981897974974750798),(1369,13355924648406880313355),(1370,932332544376094766),(1371,133055538471123),(1372,12618036865563303231567),(1373,128657893728352),(1374,111834013960417611940257874),(1375,12618090910408166268950),(1376,1117016964482875506),(1377,8486322015906839584791),(1378,106665245892762),(1379,1540347076943732758),(1380,1582191371073917348503010435743750),(1381,103366736637252748269854751),(1382,972895731106570441),(1383,1040432130981044275),(1384,824246703410585742),(1385,932333094467453073),(1386,16644595826),(1387,247617327407579009581060595746),(1388,123615100291544634567647238),(1389,113261912268854),(1390,1058448728716075162),(1391,927827291655610446),(1392,129204025663563),(1393,36574027906474746008993826),(1394,1441218405373222944),(1395,14020966698481713848352),(1396,93694961032858202682998803),(1397,122407096840658888262115334),(1398,8412728729037172129949),(1399,986403780672577695),(1400,102816485294234),(1401,113812741644303),(1402,7505070978808051422927532427984912),(1403,1058449279075868826),(1404,1035927981598785678),(1405,1013397337870123150),(1406,1013412731167154318),(1407,1010265461218782103974638534688),(1408,7870515857364460345850787325558816),(1409,2029358041783033077782),(1410,8670987648019868377263),(1411,1017928976990388338),(1412,8265118744350733107257),(1413,13651113095330338922551),(1414,8486511180283784847399),(1415,2211030263823540322784191168659484),(1416,1017933376915914866),(1417,1035946125889749142),(1418,15034073232),(1419,9150602974692983881842),(1420,2547774),(1421,14429905055),(1422,1040432681274695830),(1423,100615985487958),(1424,13020553358),(1425,711647909988532254),(1426,13892968607),(1427,12617969311018801094687),(1428,1058452577610752154),(1429,1058452577610580014),(1430,1058456975590146147),(1431,1040450824424702118),(1432,123155772080189),(1433,3948017612972643303450),(1434,11031603344631304355874),(1435,2029353538183405707286),(1436,123159128031262),(1437,11437499272096421175334),(1438,108203325485547936780312655),(1439,107212852961311),(1440,481918149437284378),(1441,1558295504352813130),(1442,113260301656094),(1443,7505070978810781734718419558088734),(1444,986391134678106271),(1445,106664440488106),(1446,16644587634),(1448,1294399),(1450,1094503917638443174),(1451,127008760971335),(1452,50031738830877),(1453,121510666354899),(1454,842269349196808334),(1455,1013397337601654926),(1456,96217938911248),(1457,14429708351),(1458,129205704024239),(1459,120409074000031),(1460,1425471),(1461,128653464543262),(1462,8634112156672665083962),(1463,8634112154473641828406),(1464,8486434619096563007647),(1465,1932087675817869326),(1466,83572548182040),(1467,2028466291749516073564784185065478),(1468,7896026206651471315096),(1469,264950301457015742814237351950),(1470,119858981978175),(1471,121510666248348),(1472,14905446625006609326090),(1473,1657391190574424112),(1474,1657391190574424111),(1476,8486430102296889712670),(1477,990912328639144093),(1478,1116979579208007713),(1479,8966135553199758074039),(1480,1400910),(1481,1121523315976298665),(1482,1040455770481959054),(1483,1040455772025569327),(1484,8707921672962785788108),(1485,9150548930945954291766),(1486,136349643120727),(1487,8634085116382599127127),(1488,1053962173465329806),(1489,10469253151),(1490,56523739179598271273353279),(1491,7600878300365559554063),(1492,1728679),(1493,113809185431598),(1494,6174498848),(1495,128657693171867),(1497,824246153117442081),(1498,13208386729564038815782),(1499,13208332681419566997542),(1500,8929260079450915717270),(1501,1117019716348870822),(1502,11409670193),(1503,123154966634512),(1505,13020627127),(1506,1013406134097330321),(1507,34088618942496),(1509,1117021365884239977),(1511,13355924648408021327914),(1512,968375087236792473),(1515,68917073748281861346967709),(1517,1414162721943052317),(1518,98967590600871),(1519,247606446115881703097323814922),(1522,990912328102273181),(1523,6899906535768945041562),(1524,136899801645086),(1530,62476170260688123431504759353724174370),(1531,11437499272096421175318),(1532,9150625516331694743727),(1533,11437373169657520111647),(1534,208914390679581),(1535,8486430115490425069607),(1537,8265123242997524987979),(1540,9150620988537844391975),(1541,2028471242602572963435951522136070),(1543,100949106358957323512569887),(1544,9150625516330956480680),(1545,27586958531725566733702461551460960173513735553030),(1548,1819518574713471015),(1551,1630361895557357615),(1552,1035914785915191329),(1555,873801694353547421),(1556,297140974715023048830978760738),(1557,6126025544605040431963892701560870),(1558,15052993577442286829634),(1561,3367551376800435427685103380448792050972033058),(1562,123709554950237),(1563,114856254618865409446469721),(1564,10847144907794660253719),(1565,13020618809),(1566,70730683775565250262589585),(1568,788217906391629969),(1569,1914089222441812010),(1575,117570471175457090184601610),(1576,10884029392041627942946),(1577,224307486441571),(1578,175925820325935),(1582,122406174417886809864421391),(1583,113813010768017),(1584,8966176092743230144678),(1585,111829881547431942942285874),(1588,1013410532143865998),(1590,1116992773615460380),(1591,1117012562409168989),(1594,3288653839),(1595,1711431636585504828),(1596,113260167282749),(1597,108202661326189092844003375),(1599,14955417426364607916704153666395979791),(1600,842269349196734606),(1604,206716307021912),(1606,1116992772810154000),(1607,981863890114289680),(1609,100615380738087),(1610,8043744286519219970071),(1611,15571148995),(1613,247617327739620402908436430882),(1616,1040455771824242862),(1620,127004733890631),(1621,544759510679549847462653173900),(1623,128656685768782),(1624,1117005969499996217),(1625,16643465271),(1626,16644489273),(1627,113262180704314),(1628,111829881506892948957519927),(1629,1687649),(1630,6789122479188201341017),(1631,11437787504121773080598),(1632,12765628834200420605963),(1633,98967926169768),(1634,108203104088588605979025455),(1635,9150566947541339070491),(1636,113648177682804466787369016),(1637,113648177664765879021682744),(1639,7600896314764337471503),(1641,14020579451587936239676),(1642,126457662455905),(1646,1058470172011749578),(1647,13624606903),(1650,113811198697502),(1651,85222285762590),(1652,118208171532312),(1653,100615985487896),(1654,127005942538415),(1655,1687569),(1657,1835214),(1659,10201538617),(1661,788217355561607201),(1662,10201341985),(1663,106665312878748),(1664,8634112174271495790734),(1666,10603995169),(1669,102815008776220),(1671,1035914782559707169),(1672,1053962173465329735),(1673,203417369329699),(1674,1761343),(1677,91277847339953085911261215),(1678,842260551895359521),(1679,109412029908202684592807978),(1681,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90a5a7c5711771 0x40c33c42438ae2 0xe1e1c386788207 0x19e244bc8970cf1) (w 0x47433c40ff81fe 0x130e2b884c2823b 0x29c24dac9b50cf1 0x120433c4a718ae2)) (q (w 0x29ee2b88a7a8903 0x1df25a9cb550cf1 0x15c454c477d8ae2 0x16de2db86789533) (w 0x19e24fbc57113ed 0x15c45294a239446 0x2ade2b88ab694a7 0x202a310c5710c41))) (q (q (w 0xce433c480b8ae2 0x204e2b888128673 0x19e238ec5710e39 0x2e3c33c446988d2) (w 0x13be2b884ee96ab 0x2df22b8cc610cf1 0xde453646798056 0x2df660186ac94db)) (q (w 0xae01584ad1665 0x56c0ae80c305d5 0x2cce0a788b7058a 0x10f2082c1051215) (w 0x54c0828af90a4a 0x41658d8b33063a 0x29b2292c28f0ce9 0x1be433a86910d82)))) (q (q (q (w 0x1bc674828f0dee 0x6a4161890b0b16 0x24243c980a9020a 0x3245928b050f52) (w 0xbbc599832102a6 0x14aa082cb1b0f0a 0x33a4335828f131e 0xc7448584f700de)) (q (w 0x294c0d4814f0a96 0x54c132810506f2 0x2c943c986e7119e 0x2d9c529498f85de) (w 0x994082898f0f32 0x1bc2928ce8931f 0x149611288b71216 0xb342c58321029d))) (q (q (w 0xbbc082898f0a4a 0x2d94594452582a6 0x41608285250f52 0x414292cb1b0f09) (w 0x263e08d8698820b 0x310a536c90b0299 0x2024594c6f909ee 0x2b5a599ca35100e)) (q (w 0x8bc33a4ad787ae 0x2e1e11788c896cf 0x3f2539ca730b0d 0x103c2384b8f807e) (w 0x2c3c2e24471892a 0x2afa54dc58f1536 0x103c1fd49ab9356 0x11dc07084f2961f))))) (q (q (q (q (w 0x2bb4014895481c3 0x6740704015802a 0x4c02880550052 0x25561258aac81c3) (w 0x7925d8c1a91779 0x47c0024bb989fe 0x1d4408d8732977b 0x2f26019883c9783)) (q (w 0x2f365fd8b3b0ed5 0x2f4e1378c3904d9 0x2cba5eacd050fd5 0xbe417d436786ce) (w 0x1cb4094851c85f3 0xf84206875a8a3b 0xd9419f851a965f 0x3e1f2800e86cb))) (q (q (w 0xb1c07382590481 0x2f6667d88e284b3 0x1e1250cca190c21 0x14125f0c15d12f2) (w 0x4ac4714be3913e 0x54c1aa412b800a 0x2fb6654857e97d7 0x24ea408c8111001)) (q (w 0x286454246018c02 0x31bc4164a19926e 0x1ea41bc8792905b 0x2a44848a8591f2) (w 0xc2a43cc87917df 0x24bc37b4bf18522 0x2e9443c810c925f 0x2fce6778b60974b)))) (q (q (q (w 0x2fca600c3d30e25 0x2f8449e4bf3964a 0x4241c6810f0cf2 0x25d410182c11752) (w 0x22f2101c2cf040a 0x2d9443c42c197c2 0x82416046799642 0x2c9448682cf0406)) (q (w 0x5fc46282048407 0x4240878203065e 0x1e5459282cf0cf2 0x14142934203921a) (w 0xcbc0ca817f0342 0x21e4501893c82ff 0x227a0d0c90d17c2 0x5fa160cb65029a))) (q (q (w 0xb043ca8b250342 0x1e1458c827082ff 0x2e945f0806f02d2 0x686160890d0f2a) (w 0x2f84471844f0cad 0x2d5c43e45278f5e 0x2434293879490fb 0x275c5ab84548a4f)) (q (w 0x21f45cd8675044a 0x1e5437388fb14be 0x4dc43c810888ab 0x24343ca852708aa) (w 0x209222ac2c10a0a 0x1fdc3ab8c7906f2 0x30c087898312de 0x43408580a90192)))))) (q (q (q (q (q (w 0x173432a86eb0d16 0x149c03784548a4f 0x824160890d0f2a 0xcba0d0c1a1040a) (w 0x14140bf81a1172a 0x2fcc59282030582 0x1414592835482ff 0xb1c65f87848343)) (q (w 0x4d450c420382d2 0x6a42e782e5162a 0x1b9c4678af10406 0x43c3ca890d10f2) (w 0x21e45d48109071a 0xcbc0d08ba500de 0x24343ca85051726 0x19e457841a1964a))) (q (q (w 0x70c44f819517ba 0x1e54486817f0342 0x29920bfcbf3164a 0x2fcc0bf818317c6) (w 0x1e020bfc781164a 0x156459441a1820a 0xb060e881bc8407 0x11564608c7505f5)) (q (w 0x26da293c06f13f9 0x12f45c5467988de 0x21e625e84f28eaf 0x21f6148844f10e9) (w 0x23c210bc2171791 0x238a065c0cb097a 0x8242e348c59a0a 0x1345e181ff0512)))) (q (q (q (w 0xf0c0168ba9029e 0x198c190806f0e02 0x8542e3404d811e 0x44c1e1802d1756) (w 0x23c331806f0e5a 0x167a026c289009a 0x1345e14975953e 0x28d44ba404d8642)) (q (w 0x198c03789758756 0xffc249871c936f 0x238c2e78ac10776 0x54c45b815d1746) (w 0xc844db810f0232 0x24ba026c04d0cc6 0x1e5238ec3ab146a 0xf7438e49b78866))) (q (q (w 0x10ec19d806f0f2a 0x25c026c04d0e3b 0x3394482800493af 0xeac51a802d0092) (w 0x275c21d83c300de 0x2a43b388dc920b 0x19ac2d882fb0366 0x1ea433188b70f0a)) (q (w 0x1e041e1802d11aa 0x134190806f120a 0xc841fa89d70876 0x24165468bc6809b) (w 0x19ac29784d91989 0x1e0410a8cb51582 0x1ea40a987af064a 0x28d459288b702ba))))) (q (q (q (q (w 0xfd402683210756 0x136619087850b9e 0x136419085cf0555 0x2c7c02644d9809a) (w 0x27f619d892e93af 0x35c02a81310d31 0x24ec04e8209000a 0x1a74276830f139a)) (q (w 0x1a1c47e86550be6 0xcec4ec83b9085a 0x56404583dd00de 0xeac51a8b250f02) (w 0x26cc09489d708a2 0x2ea46758321116e 0x1e2c002409d809a 0x2c943c0809d1156))) (q (q (w 0x33ac19088b71366 0x10b204ec04d1752 0x11c19d80050c02 0x1bc04e83c10776) (w 0x1144592878107ba 0x22dc4d9812913ae 0x1345d48ceb0642 0x25404ec4d911c6)) (q (w 0x1e040b98b36812b 0x33a459287850cd6 0x274190806f11aa 0xfe204ac095009a) (w 0x120206bc3330706 0xe0e0ad815902ba 0x234190838907fe 0x24ba1fcc04d012a)))) (q (q (q (w 0xf741d58a351a22 0x23406b879500de 0x35e1fc804d012a 0x237445982130009) (w 0x4245a4802d008e 0x93a1ffcb250f02 0x237409a80050426 0x1e040a78b4907fe)) (q (w 0x1ea42e6862b0926 0xfe419088b7164a 0x28d4026809501ae 0x4bc1ff41358756) (w 0x173431581350d32 0x124c0a788b70f52 0x28d404a83f901ae 0x25602683210756))) (q (q (w 0x1bc19d843b136d 0x1c741dd40d787ba 0x24dc18c4095812a 0xb343cc80a90186) (w 0xd1c0e9412f9692 0x7340d88191125e 0x49c2d8883d0f2a 0x9cc1e188ab005a)) (q (w 0x1a1446780d704e2 0x4bc46e86f70dce 0x1e141ee806f02e6 0x238c45b809d012a) (w 0xc840a7831309b2 0x13459287810c92 0x61204ac3ab146a 0x1bc1d58a3513fa))))))) (q (q (q (q (q (q (w 0x19ac267879507ba 0x54c0268b25012a 0xf64311404d813a 0x13456640958836) (w 0x35e1fe8102813b 0x267a093c6a308e5 0x1a8c44a412f8d46 0x6c63518476826b)) (q (w 0x28fa109c6a308cd 0x1a8c4e1424f8d46 0xfe6351874a868f 0x2f5a07fc6a301fd) (w 0x1a8c57643fd8d46 0xbfe35182fe87ff 0x13ba19cc6a30671 0x1a8c00a441b8d46))) (q (q (w 0x38635180e0802b 0xb1a216c6a31331 0x10ee1678303124e 0x24f4379840d1851) (w 0x2332233c963114a 0x9ac48744739546 0x84e10986b488ef 0x1ad2116c8b70459)) (q (w 0x54c5fc448188da 0x136627f8bf88927 0x3ea276c1311881 0x1954301830f14d2) (w 0x14fc193814c89df 0x173c383886b0336 0x17cc18e83f48be7 0x58429e825e8be7)))) (q (q (q (w 0x14f626589d284bf 0x180601d80b701f1 0x78e02b81e30445 0xa419681eb02b2) (w 0x15a111c329027e 0x88c075816112a6 0xccc19681eb027e 0x24ac3fe40578052)) (q (w 0x45c48740eb8e6a 0x10fc2bf4223843a 0x2c84468443f8a36 0x1a8e01687930cc6) (w 0xcba383ca1117fd 0x70c0ca8b5d15e2 0x2fec00d8a8a832b 0x18f434d853504e6))) (q (q (w 0x1cca38ec3130c06 0x1eea3a5c76d0226 0x1f0a3c5c76d0a6a 0x1ec33a486b93a2) (w 0xc4c56b48958e76 0xd4c35387949157 0xce41a843538676 0x11021a8c90b11da)) (q (w 0x242c19c835107e6 0xd4414f83a286a3 0x32c45e3429f89fe 0x11dc3e2800c86a3) (w 0x255c02081f9028a 0xc4c37c88e50b9a 0x30243fb878487e7 0x85437c88e503f2))))) (q (q (q (q (w 0x1f7c57e8c6c919b 0x21144278823066e 0x2a34466802d0f0a 0x192c5e3821507e6) (w 0x1c72427c3510d8e 0x1734487803d03e2 0x233604382f10b3e 0x6c059800b0ccd)) (q (w 0x167c39f892f089a 0x199e18983e51356 0x14cc28d835f0b55 0x14ce6768b688a37) (w 0xe3436783e50fd1 0x89411e87a9149e 0x1f943f88b6502d2 0x238414282810642))) (q (q (w 0x34542998a350756 0x245a367c10116d2 0x13dc3f485211232 0x1ea44e3838d0682) (w 0x2ea458f866b1786 0x2d440378a350756 0x2da456e850102d2 0x14cc367827b0202)) (q (w 0xf9444287f484f7 0x2f0c58289c70682 0x54c5d48b1f0cd6 0x9ec05480c91212) (w 0x14cc51a83ab02d2 0x2d44367810116d2 0x33ac200866a84f7 0x1bc29987af163e)))) (q (q (q (w 0x40426a8b510d9e 0x19fc5f7427b84f6 0x242444f8b55122e 0x1bc13c8ce702a6) (w 0x2d8c0768a350756 0x2d4408080c904f6 0x7403989548803 0x10cc6318579000e)) (q (w 0x23ec36883b7179e 0x1a3c34686710d82 0x2fbc1f2837909ee 0x24240a1872d0f52) (w 0x40417783ab05da 0xc4c51a834116a2 0x5c1d58503160a 0x2d4408080c904f6))) (q (q (w 0xa1a00bca350a2e 0x4042008017047a 0x19aa00bc2f10f02 0x28d41d5815314ca) (w 0x5c5b48b5116c6 0x5e5a88b630f2a 0x402039cbf316a1 0x1abc00b827b04ba)) (q (w 0x2da413d810100e6 0x9d403c8b5080e7 0x40413d807304f2 0x24341788781002e) (w 0x1ce2728484802f 0x302a03cc58d0b09 0x2704242848b0036 0xf94229844b135a)))))) (q (q (q (q (q (w 0x1e8a080c0170626 0x9760a2814b176e 0x128a038c01700e1 0x17a41e58601189e) (w 0x5c18986f70c22 0x9e618987ec84eb 0x1a6c01680a90329 0x5c4e741958a6a)) (q (w 0x1ad423a8a2484f7 0xb7611782dc850f 0x9cc60c81770bbd 0x5c1898087143a) (w 0xbbe16b881885db 0x1b1a178c0170dd5 0x5c3084401802e 0x148600b88f289cb))) (q (q (w 0x269402a801500a5 0x14ce00b86dc802b 0x7da0fcc01703f1 0x5c0fa41f7802e) (w 0x7ee00b81fa83eb 0xc32187c017061d 0x5c07b430d802e 0x3ee00b80fa81ef)) (q (w 0x3f207cc01701f1 0x5c13740fd802e 0x9c600b827084df 0x9b2185c0170615) (w 0x5c139426d802e 0x167e00b859e84e7 0x6b22e5c0170b95 0x5c32b41ad8626)))) (q (q (q (w 0x195e00b89d08c23 0xa4a338c0170ce9 0x5c36c4293802e 0x19fe00b86de8ceb) (w 0x1b9a2e6c0170b99 0x5c37b468d802e 0x1abe00b86f88d1f 0x1b0a363c017130d)) (q (w 0xc4c2ec46c38626 0xe18980028bb3 0x17822efc3130bbd 0xc4c30645e18626) (w 0x198618986608c1b 0x175a2e9c3130ba5 0x5c39f45d78626 0x1b661898aa08d9f))) (q (q (w 0x1a5236ac3130da9 0xc4c44146958626 0x19a600b86688dbb 0x2baa36fc31315c5) (w 0x5c57346e78626 0x1bde00b8ae48dd7 0x6e237cc31315b1 0xc4c0b641b98626)) (q (w 0x1cfe00b874c82db 0x1f623a6c0170eb5 0x5c615475b802e 0x1fb61898bf48fb3) (w 0x1f8232fc3130cbd 0xc4c60947e1802e 0x5c3f74883802e 0x1e7e00b879e8fdf))))) (q (q (q (q (w 0x30b23f9c0170fe5 0x5c37948858626 0x227e1898c5c8de7 0x74a468c313189d) (w 0x5c41c41d38626 0x30618980c09073 0x2102205c0170815 0xc4c3184841802e)) (q (w 0x23561898c7e8c63 0x216203bc01700ed 0x5c6194859802e 0x219e00b886691c3) (w 0xc6243ac01710e9 0xc4c0064319802e 0x222600b8888801b 0x11620eac01703a9))) (q (q (w 0x5c48744598626 0x224e189889291e7 0x25a202dc01700b5 0xc4c4f348fd802e) (w 0x5c4b9490d802e 0x246600b899a921f 0x166e18980170b35 0xc521edc31307b5)) (q (w 0x5c4b14315802e 0x24ae189897c924f 0x152a49dc313132d 0x5c4a5454b802e) (w 0x254e00b8a009297 0x22b24aac3131591 0x5c42648ad802e 0x24f600b893c909b)))) (q (q (q (w 0x287a4b1c01715d1 0x5c4054969802e 0x25ce1898afe9017 0x25ba4bec0171601) (w 0x5c0d5496f802e 0xa6600b82988357 0x16e600b83130b71 0x2f1a0eec01703b9)) (q (w 0x5c5bd4987802e 0xb6618982d8932f 0x13322d4c3130b51 0x5c33744cd802e) (w 0x5c2e1466f8626 0xc4c00b85968b87 0xc4c00b8a148b2f 0x266e1898aac9333))) (q (q (w 0x36a133c01704cd 0xdba06dc313002e 0x5c25b436f802e 0x1a0600b8680896f) (w 0x8324acc01712b1 0x2832106c313002e 0x5c182499f802e 0x269600b89b0860b)) (q (w 0x326a128c01704a1 0xc4c25149ad8626 0xc4c00b81a68947 0x1b4e00b86d2834f) (w 0x1a7a31bc0170c6d 0x5c24c469f802e 0x1c2e00b870a8933 0x21f2482c0171209)))))))) (q (q (q (q (q (q (q (w 0x5c5f8487d802e 0x80e00b82029363 0x24ba189c3131535 0x5c5b3492f802e) (w 0x26ae00b89aa9367 0x2e3a32cc0170cb1 0x5c45249b7802e 0x270600b8b28914b)) (q (w 0x22f24e1c01714e5 0x5c5e948bd802e 0x273e00b8b2e939b 0x11da233c01708cd) (w 0x5c2774477802e 0x180600b860089df 0x217a111c0170445 0x5c38e485f802e))) (q (q (w 0x21ae00b886a8e3b 0xd4244ac0171129 0x5c1f94351802e 0x213e00b884e87e7) (w 0x9c200bc0170ccd 0x24a333c5cd0c7a 0x3b405649d188ea 0x274e68e8d04815b)) (q (w 0xd6a06bc0d716b5 0x2adc4ed435b81da 0xacc0fb49d78d6a 0x195431580f9061a) (w 0xc3650585cd0bd2 0x28a4ecc15f0311 0x103c20a80a10346 0x1f7454a88468143)))) (q (q (q (w 0x1a1434740a38f92 0x105631585cc8347 0x125a4edc15319b9 0x174c30649e787ee) (w 0x15140e881b893fb 0x1e02500c379179e 0x221c3574a038ac6 0x342e64a0d976a)) (q (w 0x16bc2ba826e9423 0x16fc3ef426f8522 0x22f436286db05ae 0xa6c2ed45758802) (w 0x1bdc37988f305c2 0x10ba2d7c4010c96 0x13d445745bf8346 0xdf455948af962e))) (q (q (w 0xad401082b686fb 0x190413486ce856b 0xb6c0ec85c884d3 0xb6e2e985da83b3) (w 0x1c521c4c38913b5 0x4d2025c0450096 0x1daa4edc327063a 0x8944184a158232)) (q (w 0x28660e181849063 0x1db250fc11d029d 0x28d60378087021a 0x1bc51a890b0f29) (w 0x1a3405488cf04e6 0x237411781a913be 0xc7429581fd02d2 0x72a51ac153029e))))) (q (q (q (q (w 0x54c51a8a3f952e 0x28fa51ac14f063e 0x54c51a87bb11de 0x28d60a7831f063a) (w 0x23bc0e58a430389 0xc740a98a35143e 0x20e20e2c14f063e 0x1e040d481cb842a)) (q (w 0xc74477852b02d2 0x148251ac14f02a6 0x66c5ee4a43893e 0x61464b852b037e) (w 0x173c29f419b863a 0xc9c0cd8c9702c2 0x261447880c70996 0x28d4194832b02a6))) (q (q (w 0x162a0dfc14f038a 0x1bc139423b8476 0x1e5446785771216 0xc54363868d0a96) (w 0x23dc3c983790476 0x14ac3d4816903fa 0x6a450c819b030a 0x53c18e832102a6)) (q (w 0x129451a8785038a 0x132e0df879911c6 0x8ee190823b0335 0x15de21e846f0125) (w 0x29963ca8a4f9216 0x7f41e18793062a 0x28640c2852b0f52 0x8ec0df8799063a)))) (q (q (q (w 0x54c0a781c5146a 0x5fa0dfc4cb01da 0x6140b181eb020a 0x8ec0df876d0336) (w 0x7140a7831d02a6 0x72c3c04163946a 0x6a43c2878102e6 0x7da0bfc1630cd6)) (q (w 0x1e0435788e5042a 0x24dc29041858352 0x17408580a90272 0xf94497806f021a) (w 0x14943cc87950682 0xb44e4803715de 0x9944a48793030a 0xc840a98a3f02fe))) (q (q (w 0x19ac3c0814f063e 0x4e4029405d82c6 0xb44e48037083e 0x71c0ed81df030a) (w 0x4361d5814f0f02 0x5fe08482c30b15 0xb44e480370272 0xc7c51f83ab0642)) (q (w 0x53c3c0805d02a6 0x28fc51187850b62 0x1e0402e8153063e 0x6a40a781630cd6) (w 0xd04565878a830b 0x1bc11287368337 0x66c3ca890b0b16 0x189431488fb0bd2)))))) (q (q (q (q (q (w 0x54c33189c903f6 0x1e043c281730642 0x9ca0cdc8e30756 0x162411282c30c8e) (w 0x1f84346858d119e 0x1e642d8802d094a 0x614471819b15de 0x6a4086854f0aae)) (q (w 0x288c3c281730642 0x54c0a7831f147e 0x1e040b1866b00ba 0x261202ec14f1442) (w 0x2e4341410d8152 0x347c3fa81c311ba 0x53c0d486af0d82 0x58c3358b9100ba))) (q (q (w 0x21c53241858f32 0x24ba0cdc0ed04ca 0x24641cd83630cba 0x1ea43ca894b0682) (w 0x1f345118b65149e 0x50c0d480f50172 0x19ac02e814f0c92 0xec01f80ed02c6)) (q (w 0x8942c541bf9722 0x288c46e81c58df6 0x6fc367819b0f76 0x53c19081530352) (w 0x39a0cdc1850f32 0x2c4c16182bd013e 0xc84081858b087a 0x21c4958918813f)))) (q (q (q (w 0x1ccc09d809f0f2a 0x1a0434c85e10cde 0x1e143d48379094e 0x19240a18a2316ca) (w 0xf1c34883ab02a6 0x19ac0a7805d0d1e 0x27e3cc8b9102c6 0x9d43ca84471289)) (q (w 0xc3178235154e 0x1bb4037805f0492 0x237405c88730df6 0x6a434785e9013e) (w 0x1e645c886490286 0x6140cd88e3029e 0xd401f803b0e26 0x158a04fc14f1722))) (q (q (w 0x2e42073c1c913b2 0x4dc0bf413b879e 0x1e541a084b30e66 0x173c08287850ff6) (w 0x1a1419081531446 0x2e440a7805d0d1e 0x287c09bc1630cd6 0x616054868282ff)) (q (w 0x23745ac869915f6 0x6a409d87eb026e 0x27c3b68799005a 0xec40394137829e) (w 0x1a640378d2311c6 0x2d6433483e5122e 0x1a140168b1b0f2a 0x1cb2039c68f0d22))))) (q (q (q (q (w 0x5dc4a185e10cde 0x191c48b82730f2a 0x2bc34c8afb11c6 0x8bc054801b0176) (w 0x2374039878513be 0x233c68f87f50386 0x1abc34686850d82 0x27c3b681370d1e)) (q (w 0x2e4432481430352 0x1e6401681630cd6 0x1822039c14f00ba 0x277c08e409f821e) (w 0x27c05480c311ba 0x1cc0a781a90f0a 0x2bec27588e2813f 0x288c46e81c50152))) (q (q (w 0xd0448c892f07ca 0x6a404f8b1b0f2a 0x19ac5c8832102a6 0x53c3cc802d02c6) (w 0x31a43f5409f80e6 0x2fba057c1231782 0x5fc3ca83d116ca 0x1fac46587130f9a)) (q (w 0x48c5e0811f16b2 0x1a643cc83ab0352 0x174057868f0d22 0xb404f8b91029e) (w 0x43c0168a3300e6 0x25c052409f80e6 0x65c4bc887108f6 0x5a40c482710026)))) (q (q (q (w 0x25c65e89188027 0x19c0878a4f0f2a 0x25e10f822102ce 0xaa445e823f0ff5) (w 0x8840b380970512 0x4c1028209043e 0x43c3c2874b1746 0x100436d86c50cc6)) (q (w 0xeac5ea868d119e 0x1a0c46e40138cd6 0x2d9468f87a8812f 0x1b0400980971446) (w 0x19ac5c881a90d5e 0x53c02e879902c6 0xd407980f10e26 0x53c039809f0cc6))) (q (q (w 0x2cfa009c02d1722 0x3c404b8bd50eae 0x174a01ac6630642 0x3644be86cf00b2) (w 0x192c37480a9093e 0xe3447882e30bf2 0x1d5c34c868f0802 0x16619086490286)) (q (w 0x1a6417180db0de5 0x16447186490286 0x6a402e803516ca 0x4c331803f0076) (w 0xd60a78b910756 0x11f401a88df1309 0x4340a78013055a 0x261201ac14f0026))))))) (q (q (q (q (q (q (w 0x6a40a78013030a 0x1cfa01ac03511ba 0x32c4c2405982d2 0x314498869880e7) (w 0x23740d489850152 0xc8401a809795de 0x4e0a78013063e 0x53c18f8321012d)) (q (w 0x25e05480f8806b 0x26140548d0501f1 0x198c009868f0bd2 0x53c01a807311c6) (w 0x2614063853c813f 0xeac194832b0642 0x17404f84e316ca 0x3e2057cb91029e))) (q (q (w 0x1d5c4c280a9167e 0x1a3c2f480af0fd6 0xd433180130642 0x1a3a01ac14f013e) (w 0x2a5204fc34116e6 0x149467487fb024a 0x2be1908327106a 0xd0404f8483125d)) (q (w 0x1c4c03780af0f2a 0x1db409983d1020e 0xb5c37680a90172 0x19ac1d584010c96) (w 0x1e540828a4e815f 0xde468f809f1446 0x4c0d48b650f52 0x1fac35786c10f32)))) (q (q (q (w 0x53c02e80350276 0x2ee0b1866b1722 0x23745ac80af0d31 0x1e6409d87eb0176) (w 0x1745c88013006a 0x4e0d4814f02c6 0x266a02ec2551639 0x18042cf8873007e)) (q (w 0x1a92057c68f0bd2 0xd141db40bb801a 0x1a447640cb807e 0x366256869880d3) (w 0x199206dc89f02ad 0xf742c5410d8bae 0x47e2738532823b 0x55a099c16904e5))) (q (q (w 0x47418c41378cbe 0x22dc560411d82a6 0xee41d4413b82a6 0x59e555810682c7) (w 0x3a601480e91299 0x1f520bfcd0f1051 0x6746614185942a 0x12620cbc205040e)) (q (w 0x29ac396419b859e 0x12f408786630226 0x263a0cec309118a 0x41c046872d137e) (w 0x19e439641bf821e 0x6fc06286990236 0x1a6416e8784837f 0x2a40628b1b11ba))))) (q (q (q (q (w 0x1aea0e2c1bf07ee 0x71e08786990236 0x15cc25e806b03cd 0xfc40e281c702ba) (w 0x6fe08781bf0642 0x4a43968ce91281 0x7160ce81bf11c6 0x6fc0e2812311c5)) (q (w 0x2abc4254123833a 0x1e045c38468833b 0x4a45ec87a90e5a 0x41c08580a911ba) (w 0x238c58d8785021e 0x7160468cfc837f 0xccc1c5815303c1 0x238c09181c5037e))) (q (q (w 0x42c0e288e2837f 0x6fe08781bf008e 0x71e0e2804713e1 0x144029819f0031) (w 0x32d408f811c8033 0x6cc3d440518f5e 0x129416b896d053e 0x14423a844306ae)) (q (w 0x2c6c03c89e10f02 0x22dc0a98799065a 0xb5c42540518652 0x2c6c3c2812300a2) (w 0x43c54181c711ba 0xb5c40c87a880a3 0x7140288cfc80a7 0x10043258c5480a3)))) (q (q (q (w 0x49c1b580a50512 0x1e04485824f11da 0x23740878cfd13c2 0x238c02881bf038a) (w 0x28447640518256 0x43c1278441069a 0x1cb203cc127011a 0xc843898679024a)) (q (w 0x104433c81648143 0x1e406b411d8992 0x12fc1a7872d0cf2 0x43c09784f3023a) (w 0x13cc23783ae80f3 0x2f206bc10f0982 0x2f60878165011a 0x28405e80d700f1))) (q (q (w 0x286237894480f3 0x1e6028812300f1 0x278c08181670cf1 0x43c046846f09e6) (w 0x237416b87ee817b 0x173c24f81030f5e 0x2c1a06bc10f09e6 0x10dc0a98a5f0c22)) (q (w 0x11b422380910f5e 0x4bc02b898e823b 0x1e0439681031216 0x2f406b811d178a) (w 0x1ebc52f861080af 0x111c23680571636 0x6202bc0bd01ae 0x43c235812f074a)))))) (q (q (q (q (q (w 0x2ebc4d14019863e 0xc7c00c84f307ea 0x43c02b804718be 0x1e40288123017a) (w 0x14610a82668033 0x15e33181170009 0x1e642583031365 0x35e33181170e41)) (q (w 0x264a08ec21b0bb5 0x47e1ff809d813a 0x9dc23784f3120e 0x43c20e8701116a) (w 0x198c1ff8ba2824f 0x6408784f3013a 0x2764a48019118a 0x23120b2c2d71681))) (q (q (w 0x6404e816788de 0x5840af82e8813b 0x1c44655804903c6 0x57e19684c10052) (w 0x57c097811f09e5 0x2744ff874b091a 0x64091810f024e 0x47e14e8610813b)) (q (w 0x332424f848f09a1 0x111c04d84f31996 0x100448186db023e 0x26e087858f1342) (w 0x34407280e900d5 0x13cc232812f0052 0x1094091809b0206 0x1c04246810f0e5a)))) (q (q (q (w 0x2e3404e89ff0e96 0x1d2c1fa406b8032 0x28b2035c06b0032 0x26f204dc4f311fe) (w 0x38402a81890ac6 0x1e6405c88dc80ab 0x154016866305f6 0x23c3c280570136)) (q (w 0x28ec1b58b4f00de 0xbfc0ba890716fe 0x43c20e846f09e6 0x1ac04e80190246) (w 0x231202ac5d10a06 0x1540818a6b0032 0x48c087809d00d6 0x642e788c480ab))) (q (q (w 0x106c184405580aa 0x48c08784f30206 0x107448386b50032 0x64462806b80aa) (w 0x144a04dc01902ce 0x17cc1c883a903d2 0x57c655829d0c22 0x2e3422383fd0052)) (q (w 0x1cb42e7806b025e 0x27fc3a5848d0e02 0x48c00c80550136 0xb940714019821e) (w 0x10f40ae402980ce 0x1ea202ac8c508de 0x1ebc56082c50336 0x4c45b85cf07ea))))) (q (q (q (q (w 0x6420e890702a6 0x15602a88c508de 0x16b2033c49f0fdd 0x44c331406b8b86) (w 0x2e6202ac0550e5a 0x45c546409b8aae 0x232c396409d991a 0x414002804f024a)) (q (w 0x2f2027c01900aa 0x2f602a8019148e 0x5640a685cf1775 0x19ac65080d182a6) (w 0x85458d8153107a 0xb429281050f02 0x6405e87b715fa 0x33a2027c04f00aa))) (q (q (w 0x13c46989e9069e 0x2ef2027c01900aa 0x13c3db8699017a 0x238c4e98106809f) (w 0x154087851d011a 0x1cb2046c04f0032 0x23427080bd8b46 0x6600c8055009e)) (q (w 0x5cc027c28f0ccd 0x42c335806f19d2 0x2c9402384cf0f02 0x4c465d81530f0a) (w 0x9c202ac8e31636 0x102436a408d851e 0x256426686eb0796 0xb5c252865718ee)))) (q (q (q (w 0x192c17889031082 0x85450840e18802 0x1b3c537831881c7 0x1834307834a81cb) (w 0x40e054895281d3 0x1cfa082c0b30d9d 0x152a083c0090016 0x9ca011c0210046)) (q (w 0x63c0fa411f845e 0x2d743c041238322 0x9cc11287f8824b 0x2092093c17318f6) (w 0x6543c0412f957e 0x1dfc18a880c8263 0xd920acc825108e 0x57e5bb85e109fa))) (q (q (w 0x233c47d826f085d 0x2ee43c0416790c6 0x8e01180f882eb 0x25520c4c16904e1) (w 0x183c25141958016 0x1a14458835d001e 0x1832007c68f09ca 0x177c30b419b8cee)) (q (w 0x206a0dfc179033f 0xc0452a41c590d2 0x23ec0b3812e838f 0x59e1218c10825f) (w 0x78208fc087023d 0xf644aa41c9863e 0x1fc04285e08397 0x3c00b88411256))))))))) (q (q (q (q (q (q (q (q (w 0x207c5618016801f 0x10d20edc7790f46 0x10043258511038e 0x208c0e3c2f111b6) (w 0x3bc52184f283bf 0x43c458892f088e 0x7861f2868f0d0a 0x78e0a3814503f5)) (q (w 0x260a096c6050259 0x65c58e41e78d36 0x20ac16b846683d3 0x283c16b88a483eb) (w 0x8165078bac83f7 0x1e12110c27d05b1 0x31444e64235810e 0x8fe10a81f88477))) (q (q (w 0x1972127cc891075 0x1740f44255816e 0x1bc016805d8306 0x1a3c2f486cf01f2) (w 0x1aac27c863683d3 0x1a042e942678bc2 0x1f2c16b86b284df 0xaa6037851484eb)) (q (w 0x236c4298acf0e09 0xb5c154885b0bfa 0xa7c3ca42a98172 0x23e215ec06f010e) (w 0xb448987950f56 0x3b44d089690d16 0x2a543de42c38172 0x184216ec7cf101a)))) (q (q (q (w 0x1e02174c7df135e 0x1c220f7c1ef0552 0xbdc55382ff805a 0x1f2c13a86450bd2) (w 0x92431842758172 0x1b3c338802f0062 0x1e82018c93d0b3e 0x2b545a643018742)) (q (w 0x1bc45b8900864f 0x1e02194c18309de 0xcae05c82a9134a 0x6cc199c3810d01) (w 0x26940f48780868b 0xd3646885da8697 0x1e042bd84f502cd 0x2cc1328957015e))) (q (q (w 0x28f448040af8696 0x3d4071878102ce 0x163c37b80af00de 0x268432a895d0696) (w 0x1e1c3e787df0b9a 0x2be0f780ed0fae 0x1b6c2c7856d0b59 0x1ee44d787f70802)) (q (w 0x212c3c2434f8fbe 0x2bc1a780b905ae 0xd3e16b81d4815f 0x173432a87d30fd2) (w 0xd7654a87c086af 0x20942e6865506ae 0xbfa057c0af0fa6 0xeac28b859f002e))))) (q (q (q (q (w 0x12402e40178f0e 0x1bc07a80e30f02 0x1c3c3c387d7002e 0x3c3ca401787b2) (w 0x1e0401680391226 0x17a400b81e901f2 0x1f5c1d585170d1e 0x1ad43e8400f8f0e)) (q (w 0x3c3ea4017888e 0x88c33d8780801f 0x1e1c3eb870f0b72 0x14142a6891a85ff) (w 0xd9642e81670092 0x5060a08015155d 0x38c4c3802d14fe 0x75417f83650f02))) (q (q (w 0x1f5c3e685cd0caa 0x2bc3e9800f0f0e 0xd9635a8794801f 0xd3a1b5c1ef001d) (w 0xdac3f485cd0caa 0x9d43ef400f801e 0x10cc1b7868684eb 0xcec3ca83e5010e)) (q (w 0x1c3c02483c31226 0x26bc42287810446 0x2bc00782750f72 0x23d213ac0af0586) (w 0x1c5c0248913192a 0xa4442287810446 0x9d43e988250f82 0x26a007c0af001e)))) (q (q (q (w 0x13d40d485c50746 0x100431b86ed0dd2 0x7e403782828137 0x15443c08aa50cb2) (w 0xc0c1838641044a 0x18ac08c80ed0512 0x24ba057c5cd0c06 0x2af44e7806f04f2)) (q (w 0x643ca816709ea 0x1784629857e84eb 0x1c2c0fb8085055e 0x1e0455282150cb2) (w 0x145c07680af04ea 0x464413879b0f2a 0x1734301862b0caa 0x21c03c40af8032))) (q (q (w 0x28a41b980af0f0a 0x257434f848b12ee 0x148430186850d22 0xf942e6868f1342) (w 0xcc40c28439038a 0x6408c879501da 0xd0c45840af801e 0x13e435486c30bbe)) (q (w 0x18dc4cf869f1452 0x1a14348858f062a 0x1f7c2e6868f0c06 0xf943eb87870f9e) (w 0x12a413c81e084eb 0x180c406869f1452 0x1a3c34886850b9a 0x3b44d0895d1a26)))))) (q (q (q (q (q (w 0xa0e00c879507ca 0xabe0b384f50c6d 0xd7c005844b01d1 0x196449789ab01fa) (w 0x122c1cb85cd0c06 0x14841f2868f0d22 0x22cc01282668017 0x3cc042807f03ee)) (q (w 0xabc3c082150016 0x204c68983970506 0x18ac348895d0916 0x173434789a10a42) (w 0x9d405c83e501da 0x3c00c8795015e 0x1e2057c7990a2e 0x1e5404382750172))) (q (q (w 0xa444d940e98032 0x21c07487d3104a 0x1e5428b80af0f0a 0x262a057c00f0032) (w 0x1fc45981f7004a 0x85400580f3010a 0x122c15783970f02 0x1a3c290862b0d22)) (q (w 0x1e541f285170b9a 0xc440c283ab0032 0x464413879b01da 0x1a14024836c81d3) (w 0x122c31d878106e2 0x21c3218bf705f2 0xf9407487850cfa 0xc4421c88b5038a)))) (q (q (q (w 0x4643ca80ed030a 0x3a6057800f0032 0x99e1b8889103c1 0xf9434786910916) (w 0x237405c80190f2a 0x1e6400780af01d2 0xb40438708801f 0x1f7a057c96910e6)) (q (w 0x137a074c80d0656 0xd1444f42758656 0xb4c0ab88e10cb6 0x85401c82970536) (w 0x1e0431589871092 0x25a40f485cd1082 0x1e443e78a811002 0x3b407482751006))) (q (q (w 0x9d636682650a2e 0x234416982d10239 0x19f43e1893d11e6 0xec1e7879b104e) (w 0x9d426f896910e6 0x20246608954823b 0xaf403e83ed0d22 0x21043478223000e)) (q (w 0x1e44401896910e6 0x21d422e84570f9e 0x1ef41a88cb110fa 0x474540880d1002) (w 0x1b34007827501da 0x182c54e85ae823b 0x1a2437b84fb0d56 0x2e43eb87dd06f2))))) (q (q (q (q (w 0x195428b834b019e 0x1f3a13ac5f30b9a 0x3a435e827503de 0x3c08e80ed1342) (w 0x20c0cf40e986ae 0x1a044b88671139a 0x21141bc82190436 0x26bc3ee87f71362)) (q (w 0x19543eb87df0f72 0x173430186010c7a 0x3b44d086bd019e 0x1aac27d86ee833f) (w 0x28c1bc86810bc2 0x33c0cf8969007e 0x173430186550c02 0x33e07689a10d7a))) (q (q (w 0x19543e9835d1049 0xb720cfc0e90b9a 0x173432a819f019e 0x145c08e85f301d2) (w 0x1744b340cf801e 0x216c15c802d00de 0x192c2fd863f05ee 0x2e43fd82d703aa)) (q (w 0x128c18b826e80bb 0xe41ea83d70942 0x1e0407184e5007a 0x1e1c3ea801709b2) (w 0x15041d587cd0fae 0x60c49084d881d3 0x19740a382ba823b 0xf5c12788a91176)))) (q (q (q (w 0x17342f58841089e 0xb6a0cfc4010db6 0x67e0cf879b104e 0x3a408e88230f01) (w 0x1f5400b865681d3 0xb4c168817a802f 0x285c10a88390246 0x1e044b381d51146)) (q (w 0x7a432a862b0bd6 0x20ec3fd88470b9a 0x48e05c82650a2e 0x244c3ca807f033d) (w 0xa5c14d82d3005a 0xc3401e803910e6 0x1e044c38849042a 0x5c05c812303d2))) (q (q (w 0x33c132800f01d2 0x156403784b6802f 0xa5c14d8b1d17be 0x7a419480b70512) (w 0x7543ee87d703d6 0x3a63e685cd0caa 0x29fc01681410e1d 0x261c10a800d0066)) (q (w 0x19540ea80e90f02 0x1f5c3c387df0b9a 0x33c00b85f30f9a 0x1e9c06d4033801e) (w 0x15ba06dc8bb1192 0x36c074c5090a16 0x1b14489879500fe 0xa5c14d82d3005a))))))) (q (q (q (q (q (q (w 0x854186840110e6 0x7a43c089871092 0x17cc01980b900ba 0x33c132800f002e) (w 0x25c450e401786ae 0xdc448986810f2a 0x86c387885d0092 0x88c3c0863d0432)) (q (w 0x21142e687f7127a 0x1e1c3ef87b9135e 0x5c067800f0fae 0xcc05787848067) (w 0x1c5a019c017019e 0x88c3c08c9513ca 0x1f0414888450da6 0x5c01987d3104a))) (q (q (w 0xd0c3734017819e 0x1aa43c0842913e6 0x151427a84fb17f2 0xde42ac86730d7a) (w 0x17cc3ee868f1342 0x1f343c387cf030a 0x3b400c87950a2e 0x15c2019c017001e)) (q (w 0x18ac0fc805d82d2 0x1e0410a80410b9a 0x3b42f9811d0662 0xb42b140af8032) (w 0x640c18bea819f 0x324c46040db802e 0x10432c81f900de 0x8540b281239012)))) (q (q (q (w 0x18ac30180db0f02 0x2e405785cd0caa 0xce00b800f0066 0x124c3c082151a35) (w 0x17cc41085cd0c56 0x1fa43ff87d30872 0x5c00780ed0066 0x18f402e8bfa8067)) (q (w 0x3c2f9867d0b9a 0x5c00c87950f0a 0x2be27a835480bb 0x2fec1bc81690d12) (w 0x1e143e789af0fba 0x1af42e6863d0f2a 0x17400c80ed1342 0x36e00b81190066))) (q (q (w 0x2fec0b489f51181 0x50600c879512be 0x230437682090401 0x2e42e6865505ae) (w 0x1443c04165805a 0xa445fd816902ca 0xbec01681410422 0x1e1404380db0172)) (q (w 0x173431e86550f2a 0x464019805d0032 0x6a440a40db802e 0x82410c81ff0f66) (w 0x230452e89270f02 0x2fec0b482d7041a 0x20743e988250522 0x18f406d88210f2e))))) (q (q (q (q (w 0x1e1402e85cd0caa 0x643ca85170066 0x2c42019c0170232 0x641818641044a) (w 0xda403480a680bb 0x1a619c84ff16a6 0x173432a805d1181 0x6140e28781042a)) (q (w 0x3b42f984ff023a 0x17600b8119001e 0x29e229844b07b5 0x14e446188670ab6) (w 0xc0c16982d102f6 0x6cc4648b41060a 0x10043628c3d0f02 0x22d40e28827066a))) (q (q (w 0x1e5428b81850622 0x46400780ed0032 0x9941d58017022e 0x240206dc05d0066) (w 0x1e041128587009a 0x249c5a086410b1a 0x20dc39080b905ae 0x2e8208ec11701da)) (q (w 0x22cc01680150e22 0x8542e6862b0f52 0x47461e87811292 0x43c02e80db11ba) (w 0x5c00780ed0612 0x5a4034405d8066 0xb431e889b17f6 0x19f404382fb0b9a)))) (q (q (q (w 0x17cc4ff8bd5038a 0x3c0768309021e 0x1743c280330232 0x1a600b80190f2a) (w 0xe40b582d303a5 0x2406787810e16 0x195431e8bfb02d2 0x19f417d85cd0ce2)) (q (w 0x3b40c281c5104e 0x1e543c280870232 0x12400a40cf8032 0x36e3e6870f0e62) (w 0x27405c845517f5 0x1e1404380ed106e 0x173431e86550f2a 0x1c441c7411d8032))) (q (q (w 0x21740248949002a 0xc2408780db023a 0x33c089811701da 0x5c019805d00d2) (w 0xbec05985dc823b 0x5ac124802d05c2 0x19c45fd870b002a 0x1e1c4d7870f0e62)) (q (w 0x21c3e987cd0fae 0x5062e6863d0caa 0x50410882911181 0x195408e8781042a) (w 0x3b4184810f0b9a 0x1e543c28113022e 0x17403480cf0032 0x3e00780170066)))))) (q (q (q (q (q (w 0x178c00bc45912e5 0x1872019c3c7052a 0x86c11d405d8bbe 0x2432034c2d305a2) (w 0x86410d803b007e 0x38a067c59b0b3e 0x1cc1fa411d8082 0x50600785d101da)) (q (w 0x1b4a0b2c23111a9 0x112c13c417b8522 0x125c1ee892f085e 0x196405480b50162) (w 0xf2434786850bd2 0x6ce11587ec833f 0x2f6a0e9c8ef0f01 0x1f7c3e58763045e))) (q (q (w 0x1a603489b083df 0x2ac16a82690dfd 0x3ea055c4010c96 0x21c0bd42018106) (w 0x2a41a3879482f7 0x255c4d288cd00de 0x8363e787b9135e 0x2922081c1030d9d)) (q (w 0x333c071422b828a 0x208c07687d70f0e 0x14140b382498f02 0x10b407f424f8282) (w 0x75207fc4b90976 0x100432584bd155e 0x2404037859e84d3 0x125c2b18581005a)))) (q (q (q (w 0x60c0f48bf90152 0x504134824915aa 0x3c1278ad50ba2 0x926667823e83d3) (w 0x3c4020874f0609 0x18ac0768249047e 0x230c2cb42498b9a 0x90c5dd424f8792)) (q (w 0x59c3c0824902d2 0x90e0f481410a0a 0x1692134cad50925 0x230c1e485970606) (w 0x1f7c3ee8559042a 0x1ba436287d70f9e 0x307c423426f8802 0x48c077819e84eb))) (q (q (w 0x1e544598a571066 0x17a4200864b0032 0x5142e6862b0d1e 0x3b418484bd0492) (w 0x7cc2874123842a 0x1af413a81230082 0x9240a2826f1342 0x90c07682690f02)) (q (w 0x5040f485d1001e 0x1e041248169015e 0x7a4121801904d2 0x337c23840af8282) (w 0x48e25e8a2509e6 0x48a0cfc82305fd 0x2abc144819f027e 0x3c2e88849130e))))) (q (q (q (q (w 0x2bc28281670f02 0x18445c6413f8282 0x48c22381b10512 0x6454c810f09e6) (w 0x2e8c0768949097a 0x17440a0813f0a0a 0x2372057c0af001e 0x30ec38541239046)) (q (w 0x9a4325878105ae 0x2bc46e8ad50802 0x1e1c0b287ce815f 0x26cc338859f0d9e) (w 0x12640f7413f81a6 0x4f45354165955e 0x4fc043875f0f2a 0x12f43c282110522))) (q (q (w 0x192c2f580a302ca 0x3c23e84010b9a 0x28e05785d10282 0x27340bc8001046d) (w 0x86c2ed86130c5a 0x26c447e86f705c2 0x1ee44d7820d0fee 0x145c3eb87870fbe)) (q (w 0x1a3446780a3001e 0x605784010c96 0x1bc3af846f098d 0xa440bd86d30f2a) (w 0x28c00087850422 0x2bc2e88141001e 0x28e1fc88968003 0x173209ec0af0f09)))) (q (q (q (w 0x28943ca89af06de 0x2bc09e85050002 0xa44108413f8282 0x21c09f86d302cb) (w 0x14145128795027a 0x28a09fc1410002 0x2552051c6b501fe 0x19c4004801b00c6)) (q (w 0x23342cf86cf0062 0xeac3eb878711fa 0x21c0b286d3010e 0x2b5409e80a30f2a) (w 0x17440a0800f027e 0x111c50440018002 0x26cc387873105d2 0x44c0b28699097a))) (q (q (w 0x1e5404381170222 0x405787850032 0xc600781410ba2 0x14a42c3825f0a7d) (w 0x1a9c593833b07ba 0x5a443c844706ce 0x1a14467822517f6 0xe1c347868d0ce2)) (q (w 0xc2425e8165010e 0x1e543c2803101da 0x1744000810f0032 0x28e0a080af001e) (w 0x43c07688790611 0x3e00780010ba2 0x14fc2c381610831 0xd4c593852907ba)))))))) (q (q (q (q (q (q (w 0x8945fd81690f3a 0x1a343388685119e 0x3c22380870d1e 0x1e1401881650146) (w 0x2bc00080190f2a 0x77440d40018282 0xc610486f2801f 0x1fdc148884500d1)) (q (w 0x20bc3d187c7045e 0x1a3446784010c96 0x28e05c80e080d3 0x235c481831b0e09) (w 0xb5c325864d0c7e 0x3865e88794815f 0x3fe0d7855d0a8d 0x4f612883d71109))) (q (q (w 0xf7449189610ba9 0x23c52284410676 0x15840ab86c30f2a 0x26bc53f829b0abe) (w 0x16b433f86f70512 0x192c36d86b10da2 0x1004346852f088e 0x1f5c3c387db0eb6)) (q (w 0x1b0c070408f8b1e 0x55c0dd85ab044a 0xb5c3d188230ad2 0x38209fc1d70a16) (w 0x214420382250fda 0x208c297886d0376 0x1ac436d8785027e 0x6442e685eb0d1a)))) (q (q (q (w 0x24f414b82910512 0x17143f7839f0a16 0x163c16b84010dd2 0x1cb42ac85110f5e) (w 0x24f4374829d0b8a 0x23c16b858f0802 0x125a047c0010f5e 0x15ec1ee82b100ce)) (q (w 0x1a34368858f0e9a 0x86448640678152 0x3862cd803b0436 0x2a7a09fc2891159) (w 0x24f20a0c02d10aa 0xc9a09fc2d7027e 0x111c072408f811e 0x238a072c4a50cae))) (q (q (w 0x17120b0c7af05e6 0x19320b3c50d0a16 0x214080417b8dc6 0x19a41a0869f122e) (w 0x1a3c34886850bd2 0xf040248a968203 0x24b431b4191916a 0xdc408083310322)) (q (w 0x140c347869111f2 0x3b4188800102fe 0x1e5408c88270f36 0x10e40e2808f0032) (w 0x646047811901da 0x67e42189171049 0x245c3e982d70625 0x67c229844b10de))))) (q (q (q (q (w 0x3b40778a8110c2 0x1ba408c81110f2a 0x204c34786850802 0x67e00c868d0da2) (w 0x2094406834103c1 0x6ee00c87951086 0x20fc16b858f0135 0x1f6c40f891d12ee)) (q (w 0x6434786910f2a 0x23c0c8819f0376 0x112c2d4409b8002 0x2a3c0eec45303af) (w 0x7be2c781e98eb6 0x1b143ca825d0136 0x1ac420086e90db6 0x6434686d11026))) (q (q (w 0x404781910376 0x19fc52e81b28137 0x163c2ea84a90a5e 0x201c3c883e50a42) (w 0x6ec04d87cf0ffe 0x192c0c88795033e 0x1a3436884010db6 0x26e000808f0032)) (q (w 0x7840fc85190c6d 0x36c3e98781042a 0x45c00c8795021e 0x2b605680f10226) (w 0x17143ad855f014d 0x2b4053c2d70b1e 0x45c3ca886f198e 0x100437481910232)))) (q (q (q (w 0x1b4440985cd0c56 0x23c00c80010d1a 0xd62056c09b0756 0x23e424f837108f2) (w 0x3b45c688250a42 0x1a3c3488795021e 0x99c47c419f8032 0x6ce00c8795103e)) (q (w 0x1c3c39889a91411 0x43c4d484f2841b 0x23e424f83710032 0x1a4400c87950a42) (w 0x29c3e942378d1e 0x2b40cf81b3046e 0x1b44409809b0756 0x1a3c34686e90d22))) (q (q (w 0x400c87950802 0x6440478119022e 0x122457085c88137 0x2464229865c814f) (w 0x27c079803f0076 0x2b600c87950916 0x2ae4497845314c5 0x12ac25480ad08fe)) (q (w 0x1a442f486850d3e 0x643ca83410d1e 0x644053800e8323 0x10e416b86ed0352) (w 0x1ba4413879b01da 0x200434786910802 0xe64056400f8232 0x2cb2056c4d706f2)))))) (q (q (q (q (q (w 0xf0419d8a130092 0x24491419f8776 0x114c21080fd0cba 0xc1c5c141b38846) (w 0x8de43688590b7a 0x90e11b845307b5 0x29e45280a70669 0x90e25584a90485)) (q (w 0xb5c37681a9014e 0x1ba4348800f0756 0x100434786c50db6 0x10e408b80190f2a) (w 0xc443ea800102fe 0x4640e2882701da 0x1664035400f811e 0x16f42b7406b852e))) (q (q (w 0x14dc43385ab060e 0x12a403581a708a6 0x1c1411287f30956 0x1b6c37485eb05ae) (w 0x10042e6864b0d8a 0x20bc3d1881f10de 0x643ca87db1086 0x29e047809b0002)) (q (w 0x92624589b9013d 0x21c2ab86330b89 0x11fc423892f0aa6 0xd04124837106f2) (w 0x17a420086e90d3e 0x20ec34786910d0a 0x92625484ab0f5a 0x26a40d8838512cd)))) (q (q (q (w 0x203400a8a090092 0x6a43f9849f0492 0xb5c38286ed044a 0x1f7c5c68725198e) (w 0x45c3ca810f0ff6 0x3c076809b0612 0x642e685eb014e 0x10ca124c001011e)) (q (w 0x9461a0809f0906 0x15d42b0829702d9 0x1e0410a8b8503f2 0x14bc1288a8101b6) (w 0x2e405b80b30fae 0x1e5408780ef01e2 0x3b41848113022e 0x100436280a7001e))) (q (q (w 0x1734315868f0d0a 0x36e124808f0032 0x24641bd808502bd 0x1a3c348825d015a) (w 0x1e541f3868d0d62 0x20c438240ad8032 0x6cc056415f85ae 0x643ca83c906f6)) (q (w 0x1ac429788510bd2 0x1a4424483190d1a 0x57c3e740ad8d1e 0x17ac07689a1015a) (w 0x29c12480db0b9a 0x2b6000808f0136 0x114c16b806b034d 0x12a40c882370f9e))))) (q (w 0x192c3ca80ad0956 0x100437486db0d8a 0x924297885101b6 0x6434686b1014e) (w 0xad811e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,1805962143481282566),(2,1179664),(5,20106906165921267037176037952750567446),(6,1072086298937728802744458010638),(7,1117015867521450015),(8,59485062437019639940397353020015870024),(9,171),(10,557135586747643543626013876366),(11,1010265461218782099026634604569),(12,1761313),(17,86442144147048117584379915),(19,8633859946850014077069),(20,56523960509000859153277068),(21,481935193209544730),(24,11878760480),(25,58488060295680909584238072413102014489),(26,1794219),(27,113259361722383),(33,9961678674256786964486),(37,788217355561451536),(38,14161666199),(39,30239120105494),(40,58827831959599),(41,128646820282415),(42,1008924524702572689),(43,10604380193),(44,752164366870962246),(45,708186330525489717430808944659),(46,1346594981489491974),(51,8080218903068191186971),(52,69519949787682791498407968),(53,14021219025409131642933),(54,98967590625448),(56,287),(57,1013430325769355422),(59,436899197472727065),(60,4243016879569996300310),(70,1396146123604959254),(71,136351924355103),(74,8486511180288146923559),(75,1288114707726852110),(77,1117012566838501407),(78,9150404802563201769505),(79,463918595677175822),(80,1013428126745829526),(81,3579078221300412710943),(83,1117012566838394911),(85,265742616732360733),(86,74961444524366930727624735),(87,97020540212110691964248095),(93,874015892652067958760598134798),(94,15033630753),(96,222846737750257574251306500102),(101,12322888955435275247623),(103,247611886318976961277103169558),(104,15503990978),(107,1053929183887835169),(108,10469744731),(109,9150566947539392913435),(112,2028436572725059266782029164961798),(113,3689560502618242146318),(114,7932536850888888934426),(115,70730646787499311108546702),(116,24696889392),(117,86446092236734625036361754),(123,1288047087694594070),(124,1288047087694594062),(125,1288047087694561294),(126,1288046537603203086),(127,1630361895557357613),(128,2454456319384417372527687511588895),(129,66192267688615845080326166),(130,409845160357314579),(131,517972787932028935),(134,1472695771055865862),(138,3579078225697653907481),(142,3689704624953277808671),(143,93695994163116321102151711),(144,85771571437601),(145,12482633760),(146,842268248410013742),(147,7261870192064704909931283600498710),(149,15033565217),(150,122407281159478638429798416),(151,1042420474522404676952757035030),(152,708172733762614003680923615263),(153,1396207697397170198),(154,1117019716349132998),(155,247617327739620395210714185762),(157,136352462438514),(158,264949395131648956563498221600),(159,824191169549557786),(160,8634112174271495790607),(161,35),(164,247723820377620494),(166,1589415),(167,1589419),(168,32040297801453765893636102),(169,227),(170,13578425000093626638381),(171,14905419600110310195234),(172,614088989689704316686761353303),(173,1589421),(174,1589429),(176,2031840),(177,71334740857013389673750668),(178,1117021362931048503),(179,25502195772),(182,255045873156951779398740230154),(183,13208413748962376736809),(186,1058472918575366190),(188,10847144907794660253702),(189,97020503318621992708956191),(191,1035951070201561121),(194,1008908581716049953),(195,126455515504777),(196,1396207697464320022),(201,1612345298024603689),(202,193140106259071069617402273802),(203,833264898855452814),(204,1053962166686457949),(205,1526775254897754184),(206,6862891420187701469210),(207,886436100158096512196583301223),(208,118210050646062),(209,343),(210,14020579451592231321678),(211,517290348698303255478769461793977274892322),(213,7870322672225898957079418149060642),(214,264949393471234821048244518918),(216,1013429226861772953),(220,17531121683048928624328710),(221,5030607102133806601611902011580447),(222,10994736881380184383498),(223,252553672137058329290067755014),(226,8265123232001669980187),(227,34760528474056617219178528),(228,15772434627),(229,240183943372099845664557580294),(233,1040455772025577518),(234,11806956645352944926752),(235,63145794026134199823227381665778573346),(236,14020939676883748233242),(237,38219726894767858523100628846864089120),(238,7708226809830834939358811238375458),(239,4243228573493239406624),(240,68006320514335243818508319),(241,166029410197518),(242,129207784399023),(243,470998320466051795553780915749505871372314),(244,7708246691522817406152589749968930),(247,7708246691522817401648990122598434),(250,4746638480664071626067235882418208),(251,1360113478899417102),(252,1360113478899384334),(253,8265123216609245618206),(256,10551785325735635435527),(257,63229100089386),(258,8265123216606024171550),(262,38219868965735455426608420630017802256),(264,1117021362931564599),(265,9187518998432672481474),(267,463901001343295505),(272,2434171435412102700795510737240098),(273,3758350353),(277,166029410254883),(278,1017933926738968690),(281,11289668611578937106450),(282,100061396852759),(283,113652604392405578654875681),(284,842273747646120104),(285,421967084667289578646179748031015021772834),(286,102816619585650),(287,166029410222094),(288,100067639189619),(289,4193041013074527544079987330654859069629931536),(292,9150566947541339562015),(295,7464226348278008612264003798163490),(298,16617195862012035563948715911994892294),(299,103915862761628),(300,544750443698991235197847158899),(301,1017933926738862194),(302,1612415116274950179),(304,104576326557677776622018591),(305,136355885252797),(310,1396146674501828646),(312,1396146674501730326),(313,1396146124410372118),(315,86871888756769),(316,2028456387322359838346022978994186),(317,53332421525578),(318,297140067799297395230352220194),(323,1040455773166624921),(329,544983387359035417),(332,25841274978329),(335,1058472920454709362),(337,119860592648282),(340,69822218379255779063758879),(341,136352462463135),(346,1414163272303001611),(347,1414163272303001626),(350,8671010108833265868823),(352,10994750418568285085706),(364,297137951883780514666198204450),(365,247603725516224686323537100806),(372,9150422830153904881722),(374,421969577030705656456758333513648002187274),(375,58827831918639),(376,416),(378,1072104436920664117441204715567),(381,247715023680618510),(382,14508844018487257410486286),(384,1053963823470993606),(388,10604478497),(389,175925887434784),(391,175925618933792),(392,1117015863494377505),(393,63140784256101981538360194239906152476),(394,4243233072146943696927),(396,50583642456090),(402,16644890818),(407,810744151738220686),(408,1008919576832491553),(409,6693457639999320171120349900070922),(410,1053965468711075873),(411,175925014822941),(420,12027664488512367419398),(422,2028377149487147582856308617043978),(426,1040455773099507878),(429,1117014213286699039),(434,127008090218582),(446,13355924648407215857675),(449,119861130313842),(452,129207382008015),(454,1053962723422486682),(458,199018786078797),(462,123159128227894),(467,481935741690437664),(475,1504245711217672206),(479,113813011087375),(488,1013406134097363089),(495,481935193746874447),(501,12470404365078758055954),(503,1010262439420710375717817466898),(505,6714970653592272502815),(506,1925314),(509,117661972979827),(512,413),(517,53332219985949),(521,124259109585010),(522,303),(523,8634058098081557733406),(530,927828394858102817),(531,282280554095039643588122443799),(533,846820507706706249576388157522),(535,1540279456911474710),(536,1540279456911376406),(537,1540278906820018198),(538,175925820325920),(540,1008926173902356513),(541,767579347320991775760293568543),(542,14497276099),(543,61484056442545548688442607980019204146),(557,12765845015779298992207),(559,114861309292490270379434082),(560,1117015867252736089),(561,981870490875019297),(564,968391028141899890),(568,8117553800061971415155),(569,96719895388848961844674590),(571,247724370401951767),(576,1121523315909517519),(578,1558296054712647754),(579,12765664863547799822362),(580,1558296054712582170),(581,1558295504352788506),(582,86871888822305),(588,66528171876412),(589,986403780672307293),(609,1117005965138223182),(610,1053948977983373466),(615,8523413693780991590574),(617,101711335620639),(618,1121499123901980838),(621,34760565381070958293868591),(622,963870386419859479),(626,53332488683552),(630,788217356501598353),(632,123159128260666),(637,194621209362531),(639,129208120270962),(640,15705358563),(641,15436898419),(642,15705333875),(648,3959816224),(649,15906717868),(653,113652235457531251960594505),(654,123155772538913),(656,517964540790104090),(657,13020659899),(658,14429708342),(659,87421509443607),(665,66528238829624),(666,10551929453568162258958),(669,1058448728715903022),(690,129207784661199),(691,1612398075321311330),(696,8671010163818981802098),(699,8302003214303781699735),(702,2213825479221526577166),(705,134155586912370),(706,134155586650226),(709,124258908258418),(715,299614134193882740616442740770),(718,1121520564580032626),(719,17594266599438),(723,1117019716349010086),(728,463901001343385614),(731,12550856818),(733,1121524412870746278),(735,48384350765078),(739,2066251526631850164238),(741,3221487645),(742,432),(745,1751918947952836614),(746,1666398390298755122),(747,1769933346462318598),(748,1787947744971800582),(749,14315123789751604543522),(751,1823976541990764550),(752,1841990940500246534),(753,15089887040847405711394),(754,102815948431406),(755,36573806387904480635379734),(756,3514655),(757,3547451),(758,86441110935733452277014553),(760,3449113),(761,129208120254578),(762,108202698242195238399959087),(765,3383583),(768,10551947481160811274251),(769,3547423),(771,14499591230488700059682),(774,1747451636638908488),(780,3186987),(781,837770147146154099),(783,3350827),(784,986405979695562867),(785,8486511180284925698087),(787,97019654687312215718232095),(789,3547439),(790,3186995),(792,34456525915544701768908806),(794,3383607),(795,544998783407841367),(796,129207314800782),(798,3547447),(800,32989308665882),(804,101),(808,252227420206399502),(809,1445708812874612768),(810,3547457),(811,53332421574688),(812,10551893420373029634070),(814,2028466291749516060052333485178886),(816,1837523629186318408),(817,1294366),(820,4243215057748501389391),(821,1884262),(824,30790016974870),(825,3514703),(826,27506272499040244306853919),(831,66528238993512),(832,409868250168680467),(834,3514711),(836,199018786078794),(838,420),(839,428),(840,3514715),(841,7248511035),(842,247617025508246573941046968348),(843,1121496924475826326),(844,1277980),(845,10551929453568162258970),(847,856757880895007686586643243027),(848,8080516178031825715357),(849,113262718074895),(851,396364600662482975),(854,109416420787301503696896074),(855,424),(856,3449191),(858,127008090284239),(860,7464223872398003729398358012690466),(862,3416427),(863,128652524994609),(864,3481963),(865,14942407690241203429452),(867,481935743771099215),(868,3481969),(869,103915594293390),(871,17594266632214),(872,3449203),(875,13355960682153648021583),(876,7707612789455434058513330266013768),(878,4021768550023289962530),(879,4464603015927092903970),(880,127558852821186),(882,113652604392412726487212093),(883,14942272545964605792262),(885,1711543786435682336),(886,32989308600346),(889,4026925088),(890,123155906789409),(892,15089702383366206349318),(894,1441182120482701337),(898,1414180314733232159),(899,569514684466311547505743290383),(901,175925887434799),(910,71946777681972486200700469567958466566),(913,6369444173129812637842476311650351),(918,1245208),(927,517972787932479526),(930,3959832618),(938,8264961083723387428887),(939,1013430326775996573),(941,66528238952536),(943,83566574952471),(944,113808983547975),(947,1053945129088696474),(952,886440030015614541323556929566),(958,7018293144695921463842028973703194),(960,1425454),(962,1490998),(964,10200817693),(966,1035948325181448397),(967,53330005327897),(969,1687630),(970,1753174),(972,1785946),(975,23879015370781403396653070),(976,1053962173465329862),(978,1842027227269890082),(980,1917034),(981,13892698187),(983,2031736),(984,224308023312483),(985,4464639043075850993704),(986,13825605729),(991,69518842685763405895426071),(1004,747805852612901954708832616486),(1008,7785513052),(1011,29319845736439718850330655),(1019,66524144861216),(1026,3473467),(1029,65894353303266140340469810),(1031,7261716727097430492021553269260367),(1032,8265105228602035347534),(1033,1666451723256750181),(1034,58830449238058),(1041,3959808032),(1046,1117015867520909405),(1051,981871589849776161),(1052,26391433527334),(1054,463901001410535438),(1056,53332421484570),(1058,66524144853024),(1060,4026916896),(1061,517946946456313882),(1062,95667175784480),(1063,9150621001736144674848),(1064,196819561537571),(1067,1117019166458323040),(1068,66527366414392),(1069,10551947470165694996502),(1070,113813010899089),(1071,2066251526631850197006),(1074,1117019163908046904),(1075,66527433523256),(1077,8264961050187745640480),(1079,8486484160886587252763),(1080,9187514500331140137155),(1081,409860003831472150),(1083,10551893420373096783894),(1084,1013430327178428573),(1085,96768432914478),(1087,86871083065374),(1088,1540347076876484630),(1089,411077715827796721407849408258558233034758),(1091,3481959),(1092,411078048925822023393198867443441444667426),(1093,2008173976207255637397375845285898),(1094,15839617219),(1095,202317388120111),(1097,4464562476382815739938),(1098,67705454141011038229159986),(1100,128652524994657),(1101,129206509478030),(1102,129758144512043),(1103,14942074387581001416719),(1104,11142297321521979711530),(1105,175925618925600),(1106,7181402172),(1107,113813010628679),(1109,3689785710088743690274),(1111,886440028281458438018995904582),(1112,12618090910408166268998),(1114,123155906691105),(1115,1589427),(1116,1013397337400287374),(1117,282280554095039643588122443794),(1118,4026990640),(1119,123313975794438577060413468),(1120,175925820325936),(1121,1657391190573965353),(1122,15033679905),(1123,1044962122311065775),(1126,282276625233717865230715060255),(1127,3449143),(1128,14351814606019314769930),(1132,9150296712869919252510),(1133,3416379),(1134,1523770),(1135,86322065391674),(1137,1835104),(1138,3481903),(1139,13651113095330943262770),(1140,113262181089338),(1141,8671005645374336917646),(1142,116561924391106),(1144,14765744323),(1145,3758489632),(1147,13893132430),(1148,12765664862997775466522),(1153,3416445),(1154,9150404802556692004894),(1156,102815008776282),(1157,14430003350),(1158,136122750940485778154724214206602305159174),(1159,708167596824432720079648669710),(1160,1062978720179241074),(1161,127008023109774),(1162,108203104070562660382826534),(1163,103367400792108542871592982),(1164,463919145969901590),(1167,128653330300989),(1168,15503745190),(1170,247723820579020825),(1171,7785504828),(1172,8633787858466026315806),(1173,15052993577442018517068),(1174,8634112177563386011744),(1175,47834259308566),(1177,23878056036510077672480790),(1178,8486340030308973068315),(1179,123159933321309),(1180,9150404802563201564702),(1181,224307083640911),(1182,4026990624),(1183,1058470169796755610),(1187,119856431898714),(1188,1695939),(1191,1585320401255989280),(1192,8486484158686758821927),(1195,355810211233259542),(1197,1116979576859156510),(1198,3416435),(1199,1117021357562339383),(1201,11437373171306787553299),(1202,2312442300355490579888528234397719),(1204,409860003831472142),(1205,13208332681418425950255),(1207,96723216208173269390852128),(1210,932353976664580118),(1213,2029367053930090143766),(1215,96218677321870),(1216,13355960682153647882282),(1219,3758481440),(1220,136899802136609),(1221,262466865186225991416331452422),(1222,113810124955694),(1224,208914390679612),(1226,1035928531555958934),(1227,32342566095827116572925966),(1228,156546838469044241108743050036489664741382),(1230,3959685137),(1231,7785373773),(1232,3408030),(1233,1013431422864801934),(1235,8670811983991746445390),(1237,517963990832963606),(1238,30226724577590380878692386),(1239,1116994974383554617),(1242,842273747041992818),(1243,10551893411576601034759),(1245,83568722632727),(1248,517973337956999210),(1249,7748434218219788238904),(1250,1116978477548183583),(1251,1017928977057505394),(1252,927848736225615887),(1253,1666398390298886194),(1256,9187455948036211196055),(1257,102814739865633),(1258,11476099122),(1259,8523377664983972364403),(1261,136354945843395),(1262,1035907085977788447),(1263,517946396431958042),(1264,788217356233130129),(1267,990912328974418034),(1269,247724369865023502),(1270,968387730009694353),(1271,11806753963569981030430),(1273,12322780866295170981919),(1274,11141234737),(1275,7505070978810781986970028349177906),(1276,16711704672),(1277,486439341250707488),(1278,247613398103517339262421909510),(1279,123155906756641),(1280,60149737269758787654810196241998233606),(1281,1053944578527313966),(1282,13577857567431432994846),(1283,916146359274931756155043266610),(1284,1013430876934185105),(1285,3506223),(1286,517972787999858726),(1287,1008926173902381086),(1293,1117016966630621298),(1294,11437373169657520209951),(1299,1693419988063158328),(1300,12765556771658379026443),(1301,129207783759947),(1303,129207784538314),(1304,16617195862012337906097615151594356742),(1307,12618523262569463603279),(1308,208914994782300),(1312,7158187983745028841627),(1316,166029410254886),(1317,1666430276538884178),(1318,1630361895557636173),(1320,1711434386572664924),(1321,842273197286178931),(1324,1179745),(1325,70730646931632093517963423),(1326,175929981100073),(1327,136351656902713),(1328,819742001720664094),(1330,1013417130757177430),(1331,113648177664750485791768606),(1334,14429773974),(1336,8634062632476034154611),(1338,12618090908207934595091),(1339,8043600154838469697559),(1340,123157517303862),(1341,6936818044912748806259),(1342,247605539200129040543652315146),(1344,8043708259925788049435),(1346,104580717400696670946779162),(1347,932332544577454225),(1348,13893156939),(1350,1116992773749678110),(1351,1693419988130259000),(1352,113648177664750485858877470),(1353,1040451924875927757),(1358,1842027226665984034),(1362,8265069173412978876431),(1364,1053962174002225353),(1367,12483526717),(1368,981897974974750798),(1370,932332544376094766),(1373,128657893728352),(1377,8486322015906839584791),(1378,106665245892762),(1379,1540347076943732758),(1384,824246703410585742),(1385,932333094467453073),(1386,16644595826),(1389,113261912268854),(1391,927827291655610446),(1399,986403780672577695),(1400,102816485294234),(1401,113812741644303),(1402,7505070978808051422927532427984912),(1403,1058449279075868826),(1404,1035927981598785678),(1409,2029358041783033077782),(1410,8670987648019868377263),(1412,8265118744350733107257),(1413,13651113095330338922551),(1414,8486511180283784847399),(1415,119311374639219),(1416,1017933376915914866),(1418,15034073232),(1421,14429905055),(1423,100615985487958),(1424,13020553358),(1425,711647909988532254),(1426,13892968607),(1429,1058452577610580014),(1432,123155772080189),(1433,70730646877534465519370282),(1434,11031603344631304355874),(1436,123159128031262),(1437,11437499272096421175334),(1438,108203325485547936780312655),(1439,107212852961311),(1441,1558295504352813130),(1442,113260301656094),(1443,7505070978810781734718419558088734),(1444,986391134678106271),(1445,106664440488106),(1446,16644587634),(1447,8486484176836486152307),(1449,1058473471284396146),(1450,8338910223695779127410),(1451,127008760971335),(1455,1013397337601654926),(1456,96217938911248),(1458,129205704024239),(1461,128653464543262),(1462,8634112156672665083962),(1463,8634112154473641828406),(1464,8486434619096563007647),(1466,83572548182040),(1468,7896026206651471315096),(1470,7342811701981790002521733363228768),(1472,14905446625006609326090),(1473,1657391190574424112),(1474,1657391190574424111),(1476,8486430102296889712670),(1478,1116979579208007713),(1483,1040455772025569327),(1486,136349643120727),(1487,8634085116382599127127),(1489,10469253151),(1491,7600878300365559554063),(1493,113809185431598),(1494,6174498848),(1496,9529860139),(1497,824246153117442081),(1503,123154966634512),(1505,13020627127),(1506,1013406134097330321),(1509,1117021365884239977),(1510,767579045237236939775961128998),(1514,123158389833761),(1516,1008902534469902369),(1519,247606446115881703097323814922),(1522,990912328102273181),(1523,6899906535768945041562),(1524,136899801645086),(1526,111834161457776018038775858),(1531,11437499272096421175318),(1533,11437373169657520111647),(1534,208914390679581),(1535,8486430115490425069607),(1536,13087408207),(1537,8265123242997524987979),(1540,9150620988537844391975),(1543,100949106358957323512569887),(1552,1035914785915191329),(1555,873801694353547421),(1562,123709554950237),(1563,114856254618865409446469721),(1565,13020618809),(1578,175925820325935),(1585,111829881547431942942285874),(1596,113260167282749),(1600,842269349196734606),(1607,981863890114289680),(1610,8043744286519219970071),(1611,15571148995),(1623,128656685768782),(1624,1117005969499996217),(1625,16643465271),(1627,113262180704314),(1628,111829881506892948957519927),(1634,108203104088588605979025455),(1637,113648177664765879021682744),(1641,14020579451587936239676),(1642,126457662455905),(1657,1835214),(1659,10201538617),(1663,106665312878748),(1664,8634112174271495790734),(1666,10603995169),(1669,102815008776220),(1673,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143428586e502cd 0x1b6c36280ad02bf 0x29c12484010dd2 0x286c0cf8500815b) (w 0x646387820d097e 0xcfc22986a71175 0x1c1444981d900d6 0xdc40c882d714ba)) (q (w 0xc6424483dd07ce 0x100437486db0c96 0x17342f5868f0d22 0x1a34358852f10a2) (w 0x44c08b87950486 0x100436d86c50232 0x2b40af83ab0032 0x26c184824901b6))) (q (q (w 0x1b14053800f01da 0x23c20086e90db6 0x112c34a409b8002 0xf341e489191126) (w 0x5b2056c0190f2a 0x8545c281f90ac2 0x2a0400a80490f02 0x3c405a80b1015a)) (q (w 0x44408780ed01de 0x173431586c50232 0xb5c035881d0f2e 0x192c36d86e90fa6) (w 0x1fa408987390802 0x1a542038236815b 0x1b141e683c91126 0x265206dc4010db6)))) (q (q (q (w 0x12407e890f00de 0x36c3ff8015005a 0xb5c0568641044a 0x1e5c40e88370e72) (w 0x26c3e988250fd2 0x64087868f0bd2 0x46408981110002 0x3c04780ed0612)) (q (w 0x17841f7400f814e 0x26dc219803b00ca 0x12634285e901fa 0x19607688c5011d) (w 0x125a04dc44710f1 0x1e5405480ef1102 0xf8449d40a78032 0x26dc219803b0bc2))) (q (q (w 0x1a1453a85e901fa 0x11c443c40ad8d1e 0x2b4079809f06e2 0x203425e8341014e) (w 0x20ec3d68843138a 0x1a140078795021e 0x404780190d1e 0x158444540ad80ca)) (q (w 0x1ac2e280a700ce 0x2d405884bd14ba 0x1f6c49a880705ae 0x192c007879501da) (w 0x1a1420086e90db6 0x404780190d1e 0x19e056858f00ca 0x1bc04388af0f09))))) (q (q (q (q (w 0x29c32082250092 0x203405682d70682 0x1e543d688430fbe 0x1ac4347868508fa) (w 0x12f400080190d1a 0x19404781110d32 0x26c48c40a7801e 0x2b600c8795021e)) (q (w 0xb5c229844b0625 0x2b440187cf0eb6 0x4643ca80ef00ce 0x6420086e908fa) (w 0x23c03281110d32 0x19e053858f001e 0x1bb42ab889d107d 0x1f6c16b85c50932))) (q (q (w 0x428184010dd2 0x19e03380a70b1e 0x332c1e681d70eb5 0x1ba436d86c50fae) (w 0x1a34358825d0802 0x36a056c0190f2a 0x97405682d702ce 0x1ba423e81190f2a)) (q (w 0x6434686b10802 0x4007808f0222 0x2b603380a70b1e 0xa5c229844b0db9) (w 0x14bc547875b0cfe 0x2b43e7879114ba 0x192c3ca858f00ce 0x23c00c84010db6)))) (q (q (q (w 0x26c2174067814e 0x3bc24b83dd015b 0x643ca810f0152 0xecc02440db897a) (w 0x190434785e901fa 0x864460404985ae 0x1fc14088bb0512 0x1240378ac3010e)) (q (w 0x1ac06d8641044a 0x1e8c40382d714ba 0x11f43ca87db105e 0x100437486db0c96) (w 0x400c868f0d0a 0x29c04781110d32 0x3b4032800f00ce 0x19e04d84308093))) (q (q (w 0x21e424a8447146d 0x19c079809f06e2 0x643ca810f0682 0x1e4c25e868f0d0a) (w 0x19408886990092 0x6c2024c00f011e 0x1fc46108a090f1a 0x1a6425e801913ba)) (q (w 0x2642033c0ed0222 0x1cc43a182d7046e 0x21e41c484470362 0x19c039878d0f5e) (w 0x19434c84bd0092 0x100436286db0dd2 0x400c810f01da 0x3c04781130222)))))) (q (q (q (q (q (w 0x18ac0f1800c801f 0x25a400380e0801b 0x200440d87c3019e 0x1263ea879b104e) (w 0x2ac416b80af03a9 0xa8c1e787e30f9e 0x754313878080cb 0x200440d82d70552)) (q (w 0xc3a039c7d50fd6 0x194039408f8436 0x1f3c117870480cb 0xa8c2e683cf0bd6) (w 0x196032804915b6 0x1f8c16b817b03a9 0x1cc1518cb7079e 0x2ac45d6407380ca))) (q (q (w 0x26e1518cb70146 0x802047c28d011d 0xaf40fa40a3807e 0x209c40d87c310e6) (w 0x1cc04d87d50f36 0x19600785a100ca 0x32dc039c0b901c9 0x335419f88b08137)) (q (w 0x1fc2f086611256 0x2104250801f000e 0x1f9c130887312d2 0x204c6898cb70172) (w 0x1a3434286910da2 0x26c3ca83e50d1e 0xfd2032c2a300ca 0x109a04dc3cf0fc6)))) (q (q (q (w 0x10d442d8705048e 0x86432a86030bd6 0x26444fd86f10436 0x200c55882d7195e) (w 0x32dc13283cf1012 0x19615180650136 0x1940e2813f0fa9 0xf341e4865c80cb)) (q (w 0x21cc043839c8137 0xa8c65b80730f2a 0x126032804900ca 0x10043258c3b0869) (w 0x238c1e787e30f9e 0x1ce41981c680cb 0x29e48589d10879 0x28c07086f901f1))) (q (q (w 0x2b6a057c68f0bd2 0x20543d340e180ca 0x22aa07ec1470296 0x144421a84af0516) (w 0x200c3e78791175a 0x384200864b079e 0x1444047813c81c3 0x1e440ef813d975a)) (q (w 0xe741e788030f9e 0x6fa09fc4010c96 0xa8a0a5c18f028a 0x195c39d415f929e) (w 0x5ee223847514ee 0x2fdc058814b04e5 0xcec4ba414b845e 0x64619189da831f))))) (q (q (q (q (w 0xb6a0cfc3dd0935 0x10fc03082530a62 0x1ac415b857f0af6 0x17342f5868d0da2) (w 0x12c40cd41b380de 0x1014176899107d6 0x281c2bf80ff0566 0x1ba411784f70406)) (q (w 0x1af434686d1119e 0x1e5c05880b505e2 0x10041eb80b9103a 0x2e6072881e8163) (w 0x5ec0b7882d09c9 0x94c0d985db088e 0x6dc2bd88d10a1a 0x8bc4ef84f7039e))) (q (q (w 0x1a3436886b11096 0x1d636780750106 0x10e2ec85ef0085 0x20c03e810d0691) (w 0x8a40d6410d810e 0x167c139803d0462 0x18c20b7c68d119e 0xf41398271048e)) (q (w 0x2e0200dc01b02e6 0x20f401081cd0bbe 0x1f404180f50b62 0x3dc00d80fa82f7) (w 0x32e200dc6030c7a 0x239a0a8c08902a2 0x66e403880d0b1e 0x1de4494895b1615)))) (q (q (q (w 0x30043f141b38ed6 0x5f60be8780836f 0x1e020dfc1c30f01 0x81c3c041c383fe) (w 0x60e0c18780838b 0x1e02022c0450f01 0x87c3c041c783fa 0x7563658780839b)) (q (w 0x1e020ebc85d0f01 0x2be43c041d992fe 0x78e590878083bf 0x1e020fac1eb099d) (w 0x2c143c041fd9696 0x8065b0878083ff 0x1e02103cbc50f01 0x231c3c0420d94b6))) (q (q (w 0x87e64087808437 0x1d9a0c3c1eb030d 0x7ac262423783d6 0x9e0f580268487) (w 0x1e02123c32f0f01 0x29043c0424995ee 0x9764f0878084a3 0x213212fcb250f01)) (q (w 0x269c3c041eb83d6 0x99e5b8878084c3 0x1e020f2c1e50f01 0x2d943c0426987a2) (w 0x9d65ec878084df 0x1e02141c8eb0f01 0x65c3c0429789da 0x39e0738780832f))))))) (q (q (q (q (q (q (w 0x1e52025c04b0f01 0xc8c0e4429b8032 0x640878b788393 0x111c2288364853b) (w 0xabe0228b148553 0x224c0358399034d 0x1b24481864b0db6 0x2684200844b08a6)) (q (w 0x1ddc3b28859100a 0xfd2158c2d70ef2 0x163c66541c98392 0xade21185d48567) (w 0xae628685070af5 0x73c0de805f00b9 0x9c400e8007028e 0x20f44508b3b04da))) (q (q (w 0x1e10a870b02e6 0x174a02ec2750211 0x9cc4b18089056a 0x12459c41ab8356) (w 0x9d62b5827c8093 0x22405f80030bed 0x19c432082b50102 0x8ea001c5cd0bd6)) (q (w 0xb4c168818d028a 0x18f449e88f31676 0x1a3436882b90b9a 0xb4c15a40bf845e) (w 0x5e430a85d70c0e 0x20429c8591179a 0x14cc46d863d0112 0x26842e6867110ce)))) (q (q (q (w 0x257415b4089845e 0xa6c4d086710112 0x1ddc3b2826514c2 0x2263bf876b045e) (w 0x18f42f587231181 0x1f520bcc2d70caa 0xf3c401418d81c2 0x6160c2818c8477)) (q (w 0x1c3a0c6c5570d71 0x1a241ec837103ae 0x1af45b687dd0faa 0x1ea213ec1c905e2) (w 0x192c4718143027a 0x9f411782b90802 0x4f60e4868d0da2 0x52c1b881af1301))) (q (q (w 0x2d400483c1121a 0x14d434d811f005a 0x173431e8603010e 0xae43ca82f10d7a) (w 0x6be34686d1045e 0x165407f83d7026d 0x100c45f4137975a 0x1a4c057857f06ea)) (q (w 0x2aec400892d0d5a 0x99409f80ab0f36 0xae423e82f10d7a 0x72434686d1045e) (w 0x61403981851672 0x1eaa055c1c9027a 0x2c403a40af9756 0x1d60e480fd04ca))))) (q (q (q (q (w 0x1d603a886f0171 0x6ba058c7051035 0x3f404780b100ea 0x17ac200864b00e6) (w 0x8bc05581c90b9a 0x2ac13e820504fa 0x1e2024c0ab0092 0x47c0a282ed016a)) (q (w 0xa6c2e6863d010e 0xc1c0014075845e 0x1d43b282d705b2 0x1af42c780ff0b2a) (w 0xae42bd8cb905e2 0x1b4427b857f07d2 0x34c14d822f0d1a 0xcd40bf88dd0dea))) (q (q (w 0x2702024c1c90092 0x99c0d483c30ace 0x1ac413284f1131a 0x1f745b687db0d1a) (w 0x99a03ac1c90092 0x724132898d01ce 0x1a603488428157 0x18410c82d105b5)) (q (w 0x23cc49e814502ee 0x173431e8b3b17ee 0x1a34368822f0572 0xdf4200864b011e) (w 0x2a4062819c8163 0x280c03781328173 0x3160e4898d156a 0x39e2bf8371033d)))) (q (q (q (w 0x1af427b81370af5 0x1b4411782b905e2 0x1004325808f0d1a 0x31403980fd19aa) (w 0x12405c85cd0c7a 0x31603a81c9045e 0x24b435680e70d25 0x1b4405c80c51576)) (q (w 0x72417886bd0d1a 0x31603a822f0092 0xa5a055c0ab0091 0x323c42589370152) (w 0x1241ec82d7175a 0x1cc5be8075018a 0x1af403a80c50156 0x1e203ac1c905e2))) (q (q (w 0x42c08480a900de 0x97c15780ab821e 0x12403a80c591ba 0x1d616f8bde8093) (w 0x1bcc145821914f9 0x1a240128075127a 0x2db43ee808f0406 0x100432587d70fb6)) (q (w 0x39e0e482f10d7a 0x1a207fc5cf001d 0x256a099c2650b9e 0x13dc2bd85cf001e) (w 0x4cc117868d0da2 0x39c0e480730092 0x4de16b84728267 0x2c209ec99d0e3d)))))) (q (q (q (q (q (w 0xbc435e819b02ca 0x1a3436884f70afe 0x99a058c22f0392 0x8bc132813313aa) (w 0x2c4034413381ce 0x1cc02485cf04ca 0x1a607381c90266 0x2ac02283d315e9)) (q (w 0x1ac4007880f168e 0x1a3436880190536 0xaca055c22f0392 0x9942e787df135e) (w 0x2c602484010db6 0x7242e7800f0365 0x2e429340e784be 0x5940d980b997ee))) (q (q (w 0x1b442e6863d001e 0x72403480b10d1a 0x2aa099c0490b9e 0x39c11789f70b9e) (w 0x2c434686d10092 0x72403481330032 0xb41de87ce8093 0x8fc19d8371076a)) (q (w 0x1f740b9896b0d12 0x173431587db16da 0xbc435e868d0d62 0x122034c0490392) (w 0xbba055c0691046 0x6ac14d40b1845e 0x2ac0bc82d702e6 0xae405887a7107e)))) (q (q (q (w 0x1b440248069045e 0x1a34315863d0bd6 0x52a024c1c90b9a 0x14d434d80b50012) (w 0x2fa004c11f010e 0x2dd2034c5171966 0xa1c4898b091756 0x97438c40ab8d6a)) (q (w 0x149c65986708163 0x150c0a840b5845e 0x1e447c80250102 0x32e4347869113be) (w 0x1b4414d83e51a26 0x2a405a40258d1a 0xd32012c799004a 0xb5c0678219056a))) (q (q (w 0x3843cd880105b2 0x8bc15c85cd0bd6 0xa4459c868d0da2 0x2ec203cc28d0516) (w 0x4dc28887451756 0x1e405587950012 0x1004325850504ca 0x8bc2e6863d0c06)) (q (w 0x2fc14781c900e6 0x173c02488dd0a2e 0x2602488dd00d2 0x21ec0228bbf0095) (w 0x1d14104821d0352 0x2374004822f0a22 0x242e780688013 0x7ea004c04911ba))))) (q (q (q (q (w 0xc1c50e800308fa 0xa6c493859505b2 0x1b4415c85cd0c7a 0xb5c37a80d30d1a) (w 0x16841178745028e 0x23740e487a90ba2 0x404440038012 0x173c00480490a2e)) (q (w 0x30dc17440018006 0x1ba408782650fbe 0x2400080c50802 0x3142e781c90fba) (w 0x92001c0090002 0x12428b81650172 0x2400085cd0c7a 0x3142e780030392))) (q (q (w 0x8aa000c0090002 0xb8435c4003828e 0x8544b740098ab2 0x12428286e0804b) (w 0x8542b7852d0f9a 0x100436287dd0ab2 0x14a024c1c90002 0x12411780010392)) (q (w 0x12603e88828003 0xa2c17086c50d71 0x8544c388490802 0x1b64272404b908a) (w 0xf5414686e9135a 0x261c424840107ae 0x7d2029c559108a 0x624501406982a6)))) (q (q (q (w 0x81c022807380de 0x192c0b2843480f3 0x20646e81c90802 0x14442d080fd04e9) (w 0xb5c20086e902ce 0x724000893d0516 0x22646e82d70ba2 0x1ea416b84e91149)) (q (w 0x1bc05887748157 0x19c444a8a1d043a 0x88414582271182 0x2ac3cd88271576) (w 0x10042e6864b0c7a 0x1ea4028829b0f52 0x7242e885a10112 0x2d7a000c8dd0002))) (q (q (w 0x1464c681c900e6 0x1ce00085cf0101 0x219a040c8450ff5 0x293436186610a6e) (w 0x2a740ab840d0f66 0x264428b8219124e 0x27bc52e82d700d6 0x1dec3b287770562)) (q (w 0x9940078a8d0efe 0x268448186bd11ba 0xa6c20086db0c96 0x42e781c900e6) (w 0x22403c80008113 0x1e60e485cd0c7a 0x14604480510001 0x86410e812d02ad)))))))) (q (q (q (q (q (q (q (w 0x59c4608a5d00d6 0x192c07680d305ae 0x26604c86e90db6 0x1c0c1e684b5034d) (w 0x59c206821d0e2a 0x2294493806b117a 0x1e40288099155e 0x22400084e30f52)) (q (w 0x84446e80fd02ca 0x1ba436d86c50c96 0x1cc2e6863d0802 0x8044fa40518392) (w 0x9c40b488c1043a 0x59404480511376 0x18f4200864b11ba 0x724039829b0b9a))) (q (q (w 0x2372028c0010b9e 0x144200864b18aa 0x42e781c902ca 0x180c01780228003) (w 0x83c4b240238b9a 0x23cc136827105be 0x18f4200864b0616 0x3c331402f8b9a)) (q (w 0x1ae000878480a3 0x78a039c1d70e19 0x1afc288407991ee 0x2eac52c88e28113) (w 0x173c028407980f2 0x1e603c825f0133 0x3e00788230ed5 0x152203cc12300f1)))) (q (q (q (w 0x252415540ab86ee 0x2c42058c06b00a2 0x93400440b5916e 0x173c46280788013) (w 0x208c3dc40b98162 0x2ecc56940bf8002 0x173c087812b11c6 0x2e403c80010f0a)) (q (w 0x41ce40798162 0x1e403240b180f2 0x24453640658162 0x2e6045825c8163) (w 0x24604880b10c35 0x19fa058c07911d1 0x14bc59e84c3195e 0x1c92062c6af110e))) (q (q (w 0x4f404480c5133a 0x1e5403c80b10392 0x22603580510122 0x19ac3c98b9d1231) (w 0x22410380b900de 0x19403c80910f2a 0x192044c05100d6 0x245c3c940918b9e)) (q (w 0x173c04440b18f32 0x264032408980ca 0x264155806a8133 0x173c0448ad500d7) (w 0x26605f808980ca 0xaac048800f0111 0x1f32007c0910132 0x3e044800f1046))))) (q (q (q (q (w 0x3c0c8809100d5 0x142007c0650b9e 0x14600087850556 0x22d2032c4990f5d) (w 0xa9c5e1406b8b9e 0x1e14048c0bd0113 0x3c02885cf0002 0x2f5407f876c80a3)) (q (w 0x1fc204cc051001e 0x186c2b88557170a 0x7e43fa8169111a 0x173436488e505ea) (w 0x2b4410a802d0d5e 0x64087808b0172 0x26402880790f9a 0x2f600780010f0a))) (q (q (w 0xb5c325870b03a5 0x2e7467b840110ca 0x1fec18e8323017a 0x1e1402887cd0536) (w 0x7e205ec00f0002 0xa140168169082a 0x22c05c8ad1042a 0x4a44fc40b9854e)) (q (w 0x325c296888e817f 0x1cca067c88d0aae 0x6dc05e80b9017e 0x43c280790132) (w 0x6028800f021e 0x2007c3c7002d 0x25c3314017855a 0x2028c00114a6)))) (q (q (q (w 0x172c34c40799656 0x7f406380978412 0x26600081bf00f2 0x26418480c71655) (w 0x80c42140998002 0x2f2c4af8a268173 0x100436d87c9108e 0x20a455d89c0817b)) (q (w 0x34e5298000817f 0x20aa070c49f17f9 0xb9400040bf817e 0x3b60e0800081cf) (w 0x207ec1bf0001 0x32400040c7818e 0x3fe15f80008193 0x2061c0c30001))) (q (q (w 0xb24000411f858a 0x4a616580008247 0x2096c2c70001 0x5c0de4133859a) (w 0x4f600b8232826f 0x209fc23d0001 0xb9c000414b8bca 0x59600b88de82a3)) (q (w 0x20b3c9090001 0x24fc0004179938e 0x6262ce8000830b 0x20cdc0170371) (w 0x7fc000419d958a 0x4960928000833f 0x20d3c2390001 0x5c53e41ab97ce)))))) (q (q (q (q (q (w 0x6ce00b87d8835f 0x2060c0170181 0x342c00041b7843e 0x6f629180008373) (w 0x20dfcc270001 0x90c00041c1846e 0x7ee5f2800083eb 0x20ffc9b50001)) (q (w 0x924000420194f6 0x81e29d8000840b 0x2108c6a10001 0x16dc000421995de) (w 0x8861288000843f 0x2113c4d50001 0x794000422b84c2 0x8be2dd800083cb))) (q (q (w 0x2119cb550001 0x2bc4000423788be 0x8f613780008473 0x211fcb490001) (w 0x964000424393a6 0x94600b82c08493 0x212cc7570001 0x10ec00041a18342)) (q (w 0x5d60ba800084bb 0x1c7212fc2830001 0x5c4664261802e 0x4c6098800084cf) (w 0x2137c0171401 0x5c0bd40018052 0x6e00b801a8053 0xba03ac01700e9)))) (q (q (q (w 0x7641234017802e 0x1845b7857e805f 0x14202fc07d00be 0x173430181df005a) (w 0x8e4092802e80a3 0x1a6c29a80a9005a 0x1460a78050824b 0x5fc06384f7046d)) (q (w 0x1b0402887a90dea 0x26420086af0dd2 0x4ee12d813a80a3 0x180c33181250f09) (w 0x140411687950b9a 0x14601a80510132 0x31c04cc8b70265 0xd602880350612))) (q (q (w 0x146152817d044d 0xb3c33184d31785 0x22dc01a814f023e 0x56c175403591c6) (w 0x5ee45b811e824b 0x4cc16780310441 0xb3c08f4031823e 0x22d45d58d0082fb)) (q (w 0x80c3e341d98032 0x8de0ae82008443 0x1b3c3ca806f169d 0x1a442e6860303ce) (w 0x1fdc3b4425b8d1e 0x9f640787fe84eb 0xa0e28183e5033e 0x1b3c34888f91929))))) (q (q (q (q (w 0x14d2142c7950d1e 0x5062e686030282 0x1fc04287830395 0x3dc34d80f9003e) (w 0x17343018795050a 0x77c5d58946803f 0x207c41082030352 0x66a03fc50303ca)) (q (w 0x262c10188a5039e 0x11041ee827b1a26 0x195c25283d5088e 0xeac2cf806f0106) (w 0x2dc059868d0da2 0x9ec48a827281ef 0xf04021837102ee 0x77c0d482030f4e))) (q (q (w 0xb407a83c30676 0x221c2e6863d01ee 0x2cc28181e50d5e 0x1ca021c07f016e) (w 0x2dbc34483d906e2 0x1b0433580430f92 0x39428181e50d5e 0x18b4306404380fe)) (q (w 0x1124125813d06ee 0x318c3448579089a 0x2cc3e48b6f10d6 0x7c0ed83e50282) (w 0x1fc02187951026 0x1b4435786c10756 0x7e28181e50d1a 0x21fc49480af0a89)))) (q (q (q (w 0x1de43bd804396d6 0x140c0f286af0d82 0x79200fc035003e 0x58c476407382a6) (w 0x144c01784431552 0x3740a885b5009a 0x162c588841301be 0x5ec07f80cd0b0a)) (q (w 0x53c03fc1890132 0xd400f80730a02 0x32bc599401f8ba2 0x42057c3cf0133) (w 0x94c2c981af0a62 0x1f8427b80dd839e 0x201c657880919a6 0x79411d83cf07aa))) (q (q (w 0x221c20086e90a06 0x37e05b84a50d5e 0x65207ac41d01ca 0x2dc24284330762) (w 0xf9404385350166 0x51c07a879503ce 0x12941ec8363015e 0x1a14348815f0546)) (q (w 0x1a3c56d86030d3a 0x2d140f285cd0802 0x2a403c40af8a06 0xd400f82a301ca) (w 0x1e54038813080f3 0x1c600f8adb00f2 0xf3c1ea8caf0db1 0xa8c4a784a506c6))))))) (q (q (q (q (q (q (w 0x1ba434e85a10476 0x2bc5a280710802 0x34142e88035003e 0x140c0cf401f91c6) (w 0x1e60c7873e80e3 0xf140e2833b00b1 0x80c5d583710352 0x208427b89470d12)) (q (w 0x1e943794059903e 0x147c33088ab0a62 0x89c13d816907c6 0xf0c15083710676) (w 0xf541eb82470782 0x22643758bab036e 0x1e9c41f88330332 0x1ba42e6865500a2))) (q (q (w 0x1abc3608059110e 0x2be28181e50802 0xa040b4806f00f1 0x91c0d382a1044e) (w 0x1e60288bab036e 0xdfc1bb83d701b9 0x1a2410188a51472 0x221c20086e9094a)) (q (w 0x37627b86af0d82 0x1e406e83d90e35 0x4a207ac3ab083a 0x3de0d482cf0152) (w 0x80c45282250632 0x37463183e5094a 0x1b441d580f51026 0x1abc36080590d1a)))) (q (q (q (w 0x376057850303ca 0x164c45586b911e5 0x229451c86eb05c2 0x1e8c41784a50ab2) (w 0x1b0402c80af01ba 0x1abc32a86c50dd2 0x7942d085cd0802 0x2eac0db40598a06)) (q (w 0x1b04021877881bb 0x79435780af00b2 0x140c0f281d90a06 0x10e01a801f02c2) (w 0x71c03682a1044d 0x1d202cc0510296 0x87411186f30326 0x209c05f86af110e))) (q (q (w 0x20a4415892d0046 0x20a441580790e32 0xd40ec80430eea 0x7c0b0850303ca) (w 0x3941eb80de8047 0xa8c1e7841d0132 0x3dc2434043968a 0x2ac404c822519a6)) (q (w 0x1b441e787fd13ee 0x10c15186e90d22 0xd4200868f0d1a 0x10e28181e50046) (w 0xde427b80cb04dd 0xf941bc867480eb 0x10e419886630682 0x1e614d87a902fe))))) (q (q (q (q (w 0x19cc360860100e9 0x1a3c34086af0bd2 0x206c4158c031002 0x1e402187751052) (w 0xd428181e50046 0x8ca00fc01f043e 0x2634115402382a6 0x83401ac0710756)) (q (w 0x1d6167819c8087 0x17203cc24311c5 0xac3c9405d821e 0xae05481b902ce) (w 0x8fa04cc14f01a5 0x2fe45b80af829e 0x53c09940cb803e 0x2c433540df916e))) (q (q (w 0x3f404b81fc8163 0x25e00f80df0186 0x2a40b38937090d 0x32c3ca80e58186) (w 0x684347869101be 0x25c28080b5003e 0x25e00f80cb0342 0x1a3c34880e500b9)) (q (w 0x25a072c1a10f2a 0x2d202ec01f00ba 0x484022825f0a02 0x25c06580e50342) (w 0x238c00f805d0186 0x7c0488096803f 0x2984533401f82c2 0xb3c525812c808b)))) (q (q (q (w 0x1b4405e80b90932 0x98c2c2405d8d1a 0x25e28181e48123 0x32e3bc82030ef5) (w 0x39640f82031041 0x32c207ac2cf0245 0x18f45fd82610146 0x8843e440a3810e)) (q (w 0xb40ea8cfe81ef 0x17a4054823701f2 0x37c063814f0d1e 0x116022877e81fb) (w 0x3f620086db01fa 0x146c31b84a90021 0x24a42978a51133e 0x1de43bd895b0ee6))) (q (q (w 0x17a444380f90eee 0x1a3c35786db0dd2 0xb43d783ab0802 0x37c054809703be) (w 0x96a008c0fd029e 0x4406f80a900e2 0x100436d804501fa 0x17a407c89388023)) (q (w 0x77c347802d1756 0x1c60a780df0152 0x2a407ec2350d9d 0xfd4280813b0f2a) (w 0x24f2090c0df0022 0x1dfc530874905c6 0x48606f80c70242 0x47a07ec0fd0f29)))))) (q (q (q (q (q (w 0x3fc0de40918122 0x1e143af84690122 0x37c05486cf00de 0x441fa8501029e) (w 0x16345468a9081ff 0x105c24583dd0b06 0x4407f876f0ee6 0x1b6c34786910a02)) (q (w 0x37c05481210802 0x9d2008c07107ea 0xb43b8816913ea 0x1dfc3b78417013e) (w 0x443ca80fd0ef2 0xfd409086af110e 0x4606f80a900e2 0x32c05c825d0931))) (q (q (w 0x6a406940718536 0x2f42e6863d00e2 0x80c4ee40fd8f0a 0x10cc19d83c31756) (w 0x1a3c04383e50d0a 0xa6c05e80cb01ca 0x3f2065c1a90f0a 0x2822072c01107ea)) (q (w 0x9dc0d881d70922 0x7c3c680c7091a 0x2eac02b40fd8032 0x3f406581df00af) (w 0x2d3400883f501ca 0x3f606383088197 0x2f406283b3100d 0x21c0dd892f05f6)))) (q (q (q (w 0x2a407e877d0506 0x1abc348888701ca 0xa6c00c801f0d1e 0xfd406580110f0a) (w 0x111c0d1842a81cb 0x12f412c83dd09e6 0xc2414d810f003e 0x2872065c0110196)) (q (w 0x198c58882251966 0x6406585cd0c7a 0x140400887850536 0x48a008c0e507ea) (w 0x39616780cb8352 0x4600f85cf0021 0x2ad44d1804d092d 0x172026c0c9131a))) (q (q (w 0x34c1c681a907ba 0x7c0648097009a 0x684021404d8022 0x67416780648087) (w 0x1760088035017a 0x2a406180d90a41 0x221c021827d00ba 0x1e5402680350d5e)) (q (w 0x4201ac0110342 0x6841c14043817e 0x173c02180350022 0x1b5c3c94011803e) (w 0xd63cc866b0f52 0x37c07e814f0061 0x2eac07c8b228063 0x1bcc104887b005a))))) (q (q (q (q (w 0x2a40be868f0bd2 0x3402021c14f01be 0xfd4021801900ae 0xfd401a40438062) (w 0x1abc36080310086 0x104c0484031916e 0x14040088031027e 0x7c2e7814f07ea)) (q (w 0xc415580108063 0x1bc0588b1e8023 0x7c2e780108063 0x59200fc3250023) (w 0x24a01ac0a9150a 0x802021c9d7050e 0x167a026c0c7024a 0x198c3ca8087005a))) (q (q (w 0x44021878503c6 0x26402683f50a0a 0x132021c15d029e 0x2d5c3cf404d82ba) (w 0x198c3d486a306f2 0x440b28793029a 0x141406680578152 0x264026804300e6)) (q (w 0x2eac0174043829e 0xbe00f806b01ba 0x1a3c34880351311 0xa6c04c83f5005e) (w 0x57400f814f0086 0x31c0a9807e805f 0x7c45b811f05d6 0x44017817502b6)))) (q (q (q (w 0x15a01ac14f01be 0xbac0bd404382a6 0x7f40e68b14809b 0x7c2e78043009a) (w 0x53c06f801102ea 0x173c462802f006a 0x54c0c44035803e 0xbe017801f006a)) (q (w 0x81c10281ab04ad 0x1414117821a806b 0x7fc02881c3006a 0x89c150819700b2) (w 0xbc008801f0306 0xb442f8662806b 0x10c2e789fe8087 0x70c10482a70512))) (q (q (w 0x65c01a80a900b2 0x60c00f82270542 0x132008c011005e 0x30c0ad814f02ba) (w 0x46008801f81be 0x1c92017c5030309 0xd63bf8843042e 0x1c1a021c1f304e5)) (q (w 0x85452481f71142 0x1abc4728785009b 0x14600885030aca 0x19b444f899f0665) (w 0x178c0ab80390b1e 0x3a40fb8c0912a2 0x85452482e105be 0x100436288490006))))))))) (q (q (q (q (q (q (q (q (w 0x213c1d586af11ca 0x3c40054057920a 0x30244a887791586 0x85452481f71142) (w 0x1e1414d86af11ca 0x26844ae80191026 0x14402b80598022 0x1504076806d0316)) (q (w 0x3da02bc1a90022 0x17605e80b9108a 0x233c05e807101ed 0x15c008805d0d1a) (w 0xa407c40578352 0x3d442440298b3e 0xd202ec0570022 0x2e0c0168b8d002a))) (q (q (w 0xd60878011107a 0x230c40f84ab0b2d 0x210c033829114a2 0x3a44d08903006a) (w 0x15644478857042a 0x46420086c50022 0x136c062880c806b 0x201c148824e80cb)) (q (w 0x156401a80651086 0x4440178699017a 0x85400180e9008a 0x239402e829b0f0a) (w 0x100435786c50db6 0x6ca017c01100ae 0x94201ac1cf166a 0x55a022c1d1166a)))) (q (q (q (w 0x1b3c170881f0dce 0x228402684770aca 0x192c04788491072 0x38c01e89870516) (w 0x1004362821501d2 0x13635788e50006 0x140c42482cf0196 0x186409b40578f0a)) (q (w 0xb7c2ed801d00bb 0x23c52481f905c2 0x1da40b982151092 0x15c3b287770ef2) (w 0x1004357864b11ca 0x2441f40578a82 0x19406588a080cb 0x21244c38003059e))) (q (q (w 0x239420086c5042a 0x1d845d340678d5e 0x1a240f9873f005a 0x2dbc07b87c901c6) (w 0x19c3c187c50f8e 0x1dba033c9a10d7a 0xeb40fc8371077e 0x1cfc10a86890676)) (q (w 0x1da43bd81731252 0x1af447280670ef2 0x168402b89a10d5e 0x8a4145826c80af) (w 0xbc02b801080cf 0x1ae0d4813280af 0x1b600885cf0c45 0x9cc524822500d5))))) (q (q (q (q (w 0xa6c043811900da 0x233c35788e50f0a 0x2fa2035c0110d1a 0x7402285c909d2) (w 0x29240fc8303051a 0x5cc003821500ce 0x1ac3b287770ef2 0x268448187850a82)) (q (w 0x1abc47284010c96 0x1e008868d119e 0x6b400ec5cf0669 0x7e41468231007a) (w 0x2fec0338a4904e6 0x85408c80e900da 0x1e1414d8011010e 0x1abc47284010d8a))) (q (q (w 0x2e22022c68d119e 0x1a240fc833b15e6 0x24a40b9873f042a 0x1c02287790ef6) (w 0x268435786bd11ca 0x15c3c2829b0022 0x14240d6402f805e 0x17c041820f141a)) (q (w 0x17a42cf883d0052 0x233c03386d10d1e 0x32014c1470d1a 0x8e2022c1f303da) (w 0x140c02640578352 0x4401782390352 0x17602e85da809b 0x228c14680351491)))) (q (q (q (w 0x1de40b982151092 0x91402687650eee 0x2394200864b005e 0xd62a080110d5e) (w 0xdc4524868102d9 0x8e451782e10352 0x2e9c31c889b0f82 0x2124071802d0072)) (q (w 0x1e0c3e287c70ed2 0xbc1228503006a 0xd600886af11ca 0x14c408e810d02dd) (w 0xd8428481b5028e 0x1cfc3578887198a 0xe402e404d82e6 0xa407481cf009a))) (q (q (w 0x228c001828d1492 0x1b1432582151092 0x5cc35788e50802 0xa440324029848a) (w 0x1e8c10a88491146 0x1004362864b0052 0x9cc030857e8053 0x20f408381ad0462)) (q (w 0x331429882151492 0x1de43bd892902e6 0x239412280290eee 0x1b4446786af110e) (w 0x229c39f40298d1a 0x3dc344804506e2 0x1f24071802d174e 0x1f143e3876916de)))))) (q (q (q (q (q (w 0x1b0401a80290f06 0xbc00886af0b9a 0xd60b988388053 0x11635788e503ed) (w 0x16201ac0570069 0x8e40d4800700a2 0x34a003c029005e 0x308434c8001004e)) (q (w 0x1c3bc89dd0222 0x440178029021e 0xbc01a87848003 0x4410a80010022) (w 0x1e09384328003 0x23c145826b1105 0xa62b6883c804f 0x85445180271091))) (q (q (w 0x1f43ca89131006 0xf401686cf0d36 0x180c200864b0082 0x9e2e6862b0006) (w 0x1b9c35b815502ad 0xd60f88270805f 0xdc411280430a91 0xb400883c10382)) (q (w 0xbc435e85cd0c7a 0xa940c082268087 0x21243628008809b 0x2024028c401130e) (w 0xcc3d2830a80af 0x1a74007820b041e 0x142c447400f8c96 0x187c49540338a12)))) (q (q (q (w 0x17041288abb09ca 0x1ae444485cf0abe 0x93400482e1102e 0x16844c38849042a) (w 0x1b1401985cd0c56 0x42004c0110802 0x53c08f405983ea 0x22dc0088849059e)) (q (w 0xfa45f68a7480bb 0x5a40b880c10462 0x196402281f90042 0x17a40438331154a) (w 0x1734315868f0d0a 0x173c14d868d0da2 0x11f42e6862b0006 0x17410a81110232))) (q (q (w 0x9442b740218022 0x177c294861d0a5a 0x24bc0b481710676 0x1a7c02281f9016e) (w 0x10e4552865907ca 0x1a142f480870662 0x1734315868f0d22 0x173c14d84010d8a)) (q (w 0x842e6862b0006 0x1743c28119042a 0x9e2010c5410022 0x2c406405f8792) (w 0x97445e400b8ffe 0x4cc2a68b9680c3 0x24bc073833b0482 0x12f41ee81fb0492))))) (q (q (q (q (w 0x1a6406385d104b2 0xa6c3c28087021e 0x17408880210022 0x854148806080cf) (w 0x18f414d8011104a 0x30d424240618b9a 0x24bc1af83431332 0x2a403083e50d3e)) (q (w 0x1a142f4810f0cb2 0x18ac001868f0d22 0x100436280330b9a 0x1a3409784470022) (w 0x165a030c29b010e 0x112c114816b0dbe 0x19c45fd899f0b5a 0x85426187ff101a))) (q (q (w 0xcc2e880611962 0x1b1436d812f0006 0x1004346862b0c7a 0x21c01080670b9a) (w 0x145c02e829b0f0a 0x31c53840218022 0x44401080190d32 0xc5421c406780ba)) (q (w 0xa6c00e85cf0662 0x267c2cb401d80ba 0x18410a87ff195e 0xa442c78bfb02d6) (w 0x19c00e85d102b2 0x18f436280030066 0x842e684010c56 0x17414d87850022)))) (q (q (q (w 0x28c45a1401d8a2e 0x32c2010c34304f2 0x2a945ff8bfb0b9e 0x173417d863d0082) (w 0xa6c3c280870232 0x4054801100ba 0x1342e8401d803a 0x85402281a90422)) (q (w 0x13608c86f5154a 0x9641ee810f0159 0x18614d868f0d0a 0x640878b0f09e5) (w 0x13434c8259097a 0x4400e805d0222 0x19e1538226809b 0x8540fc81690ba2))) (q (q (w 0x173431589ff154a 0x742e7806b8232 0x172036c01100ba 0x13d44e540719746) (w 0x64099822506aa 0x7e40d4816902ca 0x18ac4128215008a 0x11634686d10b9a)) (q (w 0x844cc84070909 0x26ac497835f0686 0x861f2868f0d22 0x122c4cc833d03c1) (w 0x28a401080ef010a 0x145c02283e50d3e 0x1a3c34886850bd2 0x204c2e6862b0006))))))) (q (q (q (q (q (q (w 0x6414d868d0da2 0x134035806d00e2 0x11602e801d0022 0x89427a85a704fd) (w 0xf94405857902d2 0x8543ff84c303f2 0x17343158019008a 0x1b414d868d0da2)) (q (w 0x17400e8011009a 0x3cc078800a808b 0x204c03680450082 0x44026868d0da2) (w 0x145c02e829b0032 0x27c1b886208017 0x1bd419880c70082 0x11614d801902fe))) (q (q (w 0x9641fd840f10f1 0x64087804500e2 0x116008800b00ba 0xa9c03381870149) (w 0x19a4188806f088e 0x27fc21c8101122e 0x1a14087817f0662 0x1a3436888130d1e)) (q (w 0x2e12026c0190536 0x203c4128c0f1456 0x140c14d8019103e 0x2144cc848a80cf) (w 0x40401083cd01de 0xf9434f8a290376 0x19cc2f485cf00ce 0x1b1434786910d0a)))) (q (q (q (w 0x1b4440986b10802 0xc02680190d1a 0x11414d85cd0c56 0x4402e801d0016) (w 0x130c0f4880c8043 0x13401088070b9e 0x1ba436880031026 0x1a3431586c50db6)) (q (w 0x6402285cd0802 0x2c00e805d0536 0x231402e400b8022 0x162010c0d1003b) (w 0x140c2b28071018e 0x122a022c00b0042 0x1a3c34882fb15e6 0x1661818596809b))) (q (q (w 0x17414d833b03c1 0xe64461805880cf 0x8542ac8a510932 0x1ba436288251042) (w 0x173431580030802 0x6434686d11026 0x4d419687a080b3 0xfd4282805900ce)) (q (w 0x742e780450022 0x13202cc05d0016 0x21c054892f0676 0x16400587850002) (w 0xa6c022843907ca 0x1744ff808900ba 0x1360ee875a8003 0x5fc00081ef0621))))) (q (q (q (q (w 0x100437486db0d8a 0x6434686d11026 0x1642e6862b0006 0x44022805d0536) (w 0x16618084f28003 0x26ac0778a8911f1 0x78419d8059088e 0xa6c3478691021e)) (q (w 0x2c000879907ea 0x1dfa000c04500ba 0x173c4ad8a67009a 0x1b6c37480210ef2) (w 0x17414d84010d8a 0x7400087770eca 0x2e17183a68003 0x1c9a010c2150b95))) (q (q (w 0x116451828f066e 0x1365ff808d0e69 0x4aa003c06f000d 0x11e0878109008e) (w 0x7c000405980f2 0x7e3c481b88003 0xa7a015c02b0f51 0x2e9c07d405d8126)) (q (w 0x10c434386030146 0x15c45cb81690676 0x400884ff0cc6 0x2ffc49240678f2a) (w 0x104026406b8bda 0x192c2e38635174e 0x87a026c8a3042a 0x102c060406d8002)))) (q (q (q (w 0x204403b80eb00b6 0x17ec2f887910e6a 0xe401e8041154a 0x228c2e3864b0c9e) (w 0x16e26e8795042a 0x934364818d1221 0x17fc0a281a9039e 0x21dc49982fd0afa)) (q (w 0x85428b80010082 0xa3c3de40718022 0x16c03880738e6a 0x17426e86630022) (w 0x16e2d089ff0002 0x27fc02d846100cd 0x16e000805d09ba 0x16e02d80010be5))) (q (q (w 0x1760208b0d0ca1 0x17439a806b0f79 0x2ce4451864b0bf6 0x1764ff801100b6) (w 0x1cc008821507e5 0x1ca4147876880cf 0x1764ff805d00ce 0x1e1200dc01b0b99)) (q (w 0x16c008804d0ebe 0x23cc1058016809b 0x1ddc3b4877902e6 0x44000804d0eca) (w 0x173c52f401780b6 0x179a00bc05d002e 0x2e34610804d8682 0x109426e85cf14be)))))) (q (q (q (q (q (w 0x5c00c829b0f0a 0x1b4008805b00ba 0x16e4c38010802f 0x1ef202ec3f30021) (w 0x17440087350f1e 0x1764ff8011042a 0x1d94200800f0f1d 0x1dbc3ba87690eee)) (q (w 0x444ff805d0e52 0x1761478986801f 0x19e39680110f0a 0x1aa413c84fb0729) (w 0xde437380b7076e 0x2fec39c817107be 0x18f435e806301b6 0xbec33886730d0a))) (q (q (w 0x1a3c2e689a1132e 0x524089873d0e86 0x13742e7804114be 0xa6c1848785084a) (w 0x5c00080670032 0x16a00bc00f0022 0x1da43948063851e 0x1a1456389c280cf)) (q (w 0x2364149868f044a 0xa6c26e85cf171a 0x1da414780670032 0x400780170e52) (w 0x30c0fa400f80da 0x2ba00bc0110a3a 0x13a033c001027e 0xf3c39d87c30c46)))) (q (q (q (w 0xf3c3aa404f8022 0x3244f3404f809e 0x2cc41d3849f126e 0x20ac1e9871900aa) (w 0x400c8011079e 0x692035c00f07ea 0x240c3da805515be 0x1cd43de86fd0c9a)) (q (w 0xfd4007806b1002 0x20aa00cc0110032 0x15610a879b00a2 0x1541e7879100ad) (w 0x145c0274057842a 0x1684007801700ae 0x643ca801107ea 0x200402988088033))) (q (q (w 0x1e1400c88030f22 0x440078001002e 0x5c4c3401987ea 0x441fa801914be) (w 0x45a64017801e 0x13e2e780168033 0x400885f3109d 0x1d4a02bc04f002e)) (q (w 0x46c03d875d009a 0xb3c60481bf0536 0x192c31e870b04e2 0xa6c03d84010b9a) (w 0x1ac42fa404d8022 0x1d1c3a0868d0a5e 0x3c52f804d0e6a 0x15c2f980110536))))) (q (q (q (q (w 0x1e1402780170002 0x4414e8986802f 0x13c52f800f0192 0x247c22d819c809b) (w 0x16a02bc2cf18f2 0x15a02dc04f14be 0x6fc231869901aa 0x192c348870b059e)) (q (w 0x3c02d84010d1e 0x297c0268011002e 0x2c6c0114017809e 0x5c007800100ce) (w 0x1b14019800c801f 0x253a006c4010b9a 0x1cac39c80178176 0x444f5873b0e7a))) (q (q (w 0xb41098a930902 0x8e35a84471226 0x1f143e080170f85 0x87c00880230f06) (w 0x41098a930902 0x1ad42238913005a 0x1dd432986fc802f 0x5c3948769141e)) (q (w 0x1ad45498447042a 0x87c00884810426 0x159200bc001001e 0x1cac028402389fe) (w 0x2e7c10a80550552 0x99a026c7950a2e 0x13e0088001051e 0x13402781030e75)))) (q (q (q (w 0x4400080230f2a 0x42d0821f0f0a 0x1ca402e8768809b 0x5c26e804d00ab) (w 0x44000800f043e 0x1d0c2ac804a809b 0x15e008804f0e56 0x27f2026c5cf0099)) (q (w 0x11242af803d0072 0x12c2cf810506c6 0x1cf439587390cae 0x13e008804f0e76) (w 0x1cbc3e081150f85 0x4433185f3009e 0x13426e87950a2e 0x136000821f002e))) (q (q (w 0x167c02b80390011 0x1734315800300aa 0x5c3ca84dd009a 0x145c000821f0022) (w 0x5e000822c8013 0x4008801b00ad 0x1e5426e80550f0a 0x441fa8501002e)) (q (w 0x5e0048001043e 0x4402e801b0e81 0x5b4441404d8002 0xf401c829505c2) (w 0x261c42481050c56 0x1f042e6859f0532 0x1e0c3e2872f0f8e 0xe60088215009a)))))))) (q (q (q (q (q (w 0x1efc03e828d1105 0xcc0018785049a 0x34362862b007a 0x10042e689871092) (w 0x854000821f0072 0x87c00880550022 0x6400b80090002 0x27fc2e780188013)) (q (w 0x16cc5a940098012 0x2c0c11281690b0a 0x13fc008821512f6 0x24aa00bc07b0002) (w 0x195c2af828d0f4a 0x1ce402589871092 0x5c39e872b0e76 0x1e5428b80110046))) (q (q (w 0x85402840178002 0x5c031872b0e86 0x1a42e785a10a2e 0x3c10f87850022) (w 0x20e200bc0190002 0x25410a81eb01ca 0x1140618a870b9e 0x10043258001043e)) (q (w 0x5c008800f0012 0x5e000821f0f0a 0x87c00b8a5f130d 0x147200bc0110002) (w 0x5c2e780470186 0x672007c00f0012 0x260048017003e 0x192c00482cf0e15)))) (q (q (q (w 0x87c0078a5f0802 0x42004c0010022 0x5cc02480010036 0xf4019800300ca) (w 0xa3414586c511ca 0x212420086af001a 0x360088215130e 0xa2c01e802f004d)) (q (w 0x261c071808f104a 0x192c4248517108a 0xc20086c50066 0x3e00886af11ca) (w 0x203465880350fed 0x1a3446789570b3e 0x1ec41ca40178022 0x7200dc5970f4a))) (q (q (w 0x2a40fa401f8b9e 0x40a9813a8047 0x2a42ac8042804f 0x21c34d8535002e) (w 0x192c0128a0b0bd2 0x1e141fa80110802 0x3c00f80270f2a 0x32007c785003e)) (q (w 0x3c1fa8011108a 0xc22006c6630f0a 0x3e00e800d00c2 0xa3414581710359) (w 0x1c2c0fb81f912be 0x239432580b3042a 0x100436280330d5e 0x7c1fa801105f6))))) (q (q (q (q (w 0x3414d8785010e 0x2094148870a802f 0xbec054825d002e 0x1a3446784010c96) (w 0xa6c043801f001e 0x5e008800d0f0a 0x230c2cb81f30155 0x854657880917f6)) (q (w 0x1044068cb10ffe 0x233c4d086bd002e 0x1abc47280030d1a 0x3c20086c50066) (w 0x1e1414d8087003e 0x3e00883f5001a 0x54016802305f5 0x21c1fa8011001e))) (q (q (w 0x43c184829b0f0a 0x3e00e8009001a 0x165c27983930361 0x1c945fd855902d6) (w 0xd6c10a809d01ae 0xc08b8033001e 0x1abc36288cf11ca 0x43c00f84010d1a)) (q (w 0xfd4008801d0012 0x36006829b0f0a 0x14bc461801b1179 0x28142e7877f151a) (w 0x268420086bd0d8a 0x1ddc3bd8b6b042a 0x4008800d0eca 0x36036801d07ea)))) (q (q (w 0xac03a400f817e 0x3400ac0111092 0x1a41c1401787ea 0x3c0008011002e) (w 0x4401581f4801f 0x5e02c83f5001a 0x2d2007c00d001e 0x405f801513da)) (w 0xfd4280800d0012 0xf801e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1589363),(1,20267261987),(2,1179664),(3,59489890163027899290777714383443648559),(4,1589400),(5,481935740817899549),(6,1589406),(7,1008912981373886496),(8,1589294),(9,171),(11,123158322733089),(12,2031810),(16,3154378781),(20,472934589414105102),(21,128656686178459),(24,846820508149536207485134889075),(25,24696889391),(27,113259361722383),(41,282282671412527088152913133600),(47,247614305093061500953086279690),(64,1116999913662963744),(77,247615514129579598821074223110),(79,463918595677175822),(80,1013428126745829526),(83,1121514517802959006),(99,14698127515),(103,1657453870992351279),(112,208922041212957),(113,3689560502618242146318),(142,3689704624953277808671),(159,12282388594),(161,35),(169,227),(188,124258908299378),(200,16644890819),(223,106665245663389),(228,235),(233,1040455772025577518),(240,68006320514335243818508319),(245,79168864116768),(252,1360113478899384334),(268,120410617757855),(286,15772180526),(298,16617195862012035563948715911994892294),(300,123709756686493),(308,1013397337668722734),(311,7342497225312352008637223834566662),(316,2028456387322359838346022978994186),(333,704545),(341,136352462463135),(376,416),(381,247715023680618510),(394,4243233072146943696927),(475,1504245711217672206),(495,481935193746874447),(506,1925314),(637,194621209362531),(658,14429708342),(699,8302003214303781699735),(719,17594266599438),(735,48384350765078),(742,432),(752,1841990940500246534),(756,3514655),(762,108202698242195238399959087),(789,3547439),(798,3547447),(804,101),(825,3514703),(834,3514711),(838,420),(839,428),(840,3514715),(843,1121496924475826326),(847,856757880895007686586643243027),(855,424),(856,3449191),(862,3416427),(867,481935743771099215),(868,3481969),(871,17594266632214),(875,13355960682153648021583),(943,83566574952471),(1054,463901001410535438),(1080,9187514500331140137155),(1116,1013397337400287374),(1138,3481903),(1144,14765744323),(1148,12765664862997775466522),(1153,3416445),(1167,128653330300989),(1168,15503745190),(1175,47834259308566),(1252,927848736225615887),(1273,12322780866295170981919),(1330,1013417130757177430),(1340,123157517303862),(1439,107212852961311),(1483,1040455772025569327),(1489,10469253151),(1536,13087408207),(1657,1835214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x448f805314f1 0x1abc364803303d6 0x843ac40158022 0xc0df8011002a) (w 0x1abc0f588e5059e 0x4400783f5001a 0x642e7800d002e 0x22c34b82aa8007)) (q (w 0x40068003027e 0xe19080018012 0x2004c31d0001 0x2e8c005400d863e) (w 0x127c3b681c90fea 0x1274063875111e2 0x2e00680030002 0x40e980a70321))) (q (q (w 0x1b3a007c00902a6 0x3c3f28087167e 0x31c00581d30f76 0x43b6849d0152) (w 0xc00681530012 0x42bb84448017 0x27ca008c0090006 0x1fd41bc83df00be)) (q (w 0x19cc05980b70392 0x1f94043868f05f6 0x1fa43b682650022 0x4600086490286) (w 0x50c324829b01c5 0x33c18a87f4802b 0x5e400a86af0d92 0x272467980110f76)))) (q (q (q (w 0x2c3f4876d0fc6 0x4600181530002 0x95436384070b7d 0xf341e4834304f2) (w 0xde417d83b7016e 0x17a434f8673010e 0x50c34786910d0a 0xc5427d40178c92)) (q (w 0xfc13785e10d56 0x1af434f80170076 0xbc42f486850d22 0x1fd43dd87e50d1e) (w 0x4411e81d3001e 0x1f8c3b6800b0fd2 0x240a180010a2e 0x9945cb400b82a6))) (q (q (w 0x2482007c1530012 0x85431581f902d2 0x33ca008c0010b9a 0x23e405481090272) (w 0x1f940bc868f0d22 0xdc00785250f76 0x1fd41bc8011005a 0x8643f487e30392)) (q (w 0x400181530016 0xac134400f801a 0x466798c010392 0x43f1800b001e) (w 0x3e10a883c8017 0x2cfc12c81e10fd1 0x5e400a811d0682 0x2724679800f0f76))))) (q (q (q (q (w 0x1db400587f10fc6 0x50c32480030002 0x3843a8400f82a6 0x8f43fa825911e2) (w 0x1d7a00ac0030002 0x1f942cf806f0142 0x5e00080170536 0x24ba00cca650001)) (q (w 0x6404383410136 0x99400b803b007e 0x543f4823d0fea 0x19243b682f11206) (w 0x5e200bc0010286 0x1fa400b87bb0dae 0xbc435e8903002a 0x3c11e87f519e6))) (q (q (w 0x400587f10fc6 0x202007c00302a6 0x33cc14d87e510e2 0x42a00ac0010016) (w 0x4e4014802d000e 0x17d41a083d3000a 0x33cc00787e3002a 0x173431e868f0d0a)) (q (w 0x2c3f8868d0d62 0x15543fa40058002 0x8643f4809f06f2 0x40a98013001a) (w 0x22e401b40078006 0x5e40188007005a 0x1429287bb0fca 0x1f8c679868f0d0a)))) (w 0x3c10c800b0fe2 0x34000800302a6 0x43f1800f0022 0x4800d0776)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h40 h55 h56 h59 h61 h62 h67 h69 h73 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4105,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1178 u119 119),(R u34 Z2119 34),Z3465⟩,⟨Z528,(R (R Z1390 u95 95) u123 123),Z2283,Z3719⟩,⟨Z752,(R u32 Z1617 32),Z2537,Z3895⟩,⟨Z952,Z1875,Z2958,Z3982⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4128,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,Z2172,Z3536⟩,⟨Z613,Z1424,Z2330,Z3762⟩,⟨Z792,(R u98 (R u65 Z1694 65) 98),(R (R Z2620 u55 55) u59 59),Z3913⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z3071,Z4004⟩⟩,⟨⟨⟨Z320,Z4155,Z320,Z320⟩,(R Z1285 u73 73),(R (R Z2219 u111 111) u123 123),Z3591⟩,⟨Z643,Z1481,Z2370,Z3806⟩,⟨Z821,Z1763,Z2700,Z3934⟩,⟨Z1058,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u62 Z3197 62),Z4040⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1331 82),Z2242,Z3641⟩,⟨Z715,(R u62 (R u32 Z1515 32) 62),Z2404,Z3861⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R u62 (R u56 Z2768 56) 62),Z3958⟩,⟨(R u82 Z1109 82),Z2067,Z3327,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4109,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,(R u34 Z2131 34),Z3489⟩,⟨Z532,Z1394,(R Z2300 u61 61),Z3733⟩,⟨(R (R Z774 u95 95) u111 111),(R (R u32 Z1628 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3899⟩,⟨(R Z967 u67 67),Z1892,(R Z2963 u125 125),Z3986⟩⟩,⟨⟨⟨Z288,Z4135,Z288,Z288⟩,Z1239,Z2185,Z3542⟩,⟨Z618,Z1436,(R u62 Z2335 62),Z3773⟩,⟨(R u32 Z796 32),(R u98 Z1731 98),(R (R Z2645 u119 119) u123 123),Z3919⟩,⟨Z1023,(R Z1955 u104 104),Z3091,Z4008⟩⟩,⟨⟨⟨Z336,Z4165,Z336,Z336⟩,(R u18 Z1293 18),Z2224,Z3613⟩,⟨Z660,(R (R Z1497 u95 95) u125 125),(R Z2380 u126 126),Z3829⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,(R (R Z2724 u55 55) u61 61),Z3940⟩,⟨(R Z1074 u69 69),(R u56 (R u40 Z2014 40) 56),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4045⟩⟩,⟨⟨Z498,Z1344,Z2253,Z3661⟩,⟨Z721,(R (R Z1548 u96 96) u126 126),(R u40 Z2450 40),Z3873⟩,⟨Z917,(R u98 Z1828 98),(R u56 Z2872 56),Z3964⟩,⟨(R u82 Z1120 82),Z2080,Z3337,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4115,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1189 56),(R u98 Z2148 98),Z3496⟩,⟨Z557,(R u32 Z1401 32),Z2311,Z3739⟩,⟨(R u32 Z780 32),(R (R u32 Z1632 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3904⟩,⟨(R u18 Z981 18),(R Z1904 u69 69),Z2969,Z3993⟩⟩,⟨⟨⟨Z305,Z4142,Z305,Z305⟩,Z1251,(R Z2195 u59 59),Z3560⟩,⟨Z630,Z1453,(R u62 Z2343 62),Z3787⟩,⟨Z805,(R u98 Z1737 98),(R u56 Z2654 56),Z3924⟩,⟨Z1037,(R u40 Z1962 40),(R (R Z3096 u59 59) u64 64),Z4021⟩⟩,⟨⟨(R Z401 u104 104),(R u18 Z1303 18),Z2230,Z3617⟩,⟨(R (R Z670 u69 69) u73 73),(R u32 Z1501 32),(R u63 Z2390 63),Z3837⟩,⟨(R u82 (R u65 Z864 65) 82),Z1780,(R (R Z2748 u119 119) u125 125),Z3948⟩,⟨(R u18 Z1083 18),(R u40 Z2020 40),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4054⟩⟩,⟨⟨Z513,(R Z1366 u59 59),Z2257,Z3684⟩,⟨Z726,(R u63 (R u32 Z1562 32) 63),(R u128 Z2477 128),Z3879⟩,⟨Z934,Z1852,Z2912,Z3970⟩,⟨Z1135,Z2091,Z3434,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4122,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u56 (R u32 Z1197 32) 56),(R u98 Z2157 98),Z3517⟩,⟨Z565,(R u32 Z1411 32),(R (R Z2326 u111 111) u125 125),Z3752⟩,⟨(R u32 Z787 32),(R u34 (R u1 Z1668 1) 34),Z2610,Z3909⟩,⟨(R u82 Z999 82),(R u40 (R u34 Z1916 34) 40),(R u62 Z2978 62),Z3998⟩⟩,⟨⟨⟨Z314,Z4148,Z314,Z314⟩,Z1262,Z2205,Z3577⟩,⟨Z634,(R Z1471 u61 61),Z2356,Z3800⟩,⟨Z812,(R u98 (R Z1745 u66 66) 98),(R u56 Z2665 56),Z3930⟩,⟨Z1044,Z1997,(R u128 Z3114 128),Z4034⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1322 82),Z2236,Z3632⟩,⟨Z694,(R u62 Z1507 62),(R u63 Z2398 63),Z3854⟩,⟨(R u82 Z901 82),(R Z1796 u67 67),(R u62 (R u56 Z2755 56) 62),Z3952⟩,⟨(R u18 Z1094 18),(R u56 (R u40 Z2031 40) 56),Z3321,Z4058⟩⟩,⟨⟨Z521,Z1375,Z2267,Z3699⟩,⟨Z748,(R u63 Z1571 63),Z2511,Z3883⟩,⟨Z940,Z1866,(R (R Z2933 u59 59) u61 61),Z3975⟩,⟨(R Z1154 u55 55),(R Z2112 u73 73),Z3456,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4106,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3467⟩,⟨Z529,(R Z1391 u123 123),Z2294,Z3721⟩,⟨Z755,(R u32 Z1618 32),Z2538,Z3896⟩,⟨Z961,Z1880,(R (R Z2959 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4130,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1230 u96 96) u120 120),Z2174,Z3538⟩,⟨Z614,Z1428,Z2331,Z3763⟩,⟨(R u32 Z793 32),(R u98 (R u65 Z1695 65) 98),Z2636,Z3915⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z3085,Z4005⟩⟩,⟨⟨⟨Z323,Z4156,Z323,Z323⟩,(R Z1286 u73 73),(R (R Z2221 u111 111) u123 123),Z3594⟩,⟨Z647,Z1490,(R Z2376 u126 126),Z3823⟩,⟨Z830,Z1764,Z2719,Z3935⟩,⟨Z1064,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4041⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1332 82),Z2243,Z3642⟩,⟨Z718,(R u62 (R u32 Z1516 32) 62),Z2435,Z3864⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1810 34) 40),(R (R Z2801 u120 120) u126 126),Z3959⟩,⟨(R u82 Z1113 82),Z2070,Z3328,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4111,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1184 32),(R u34 Z2132 34),Z3491⟩,⟨Z544,(R u32 Z1395 32),(R Z2302 u61 61),Z3735⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u32 Z1629 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨Z970,(R Z1900 u69 69),(R (R Z2964 u123 123) u125 125),Z3990⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4136,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1242,(R Z2191 u59 59),Z3543⟩,⟨Z621,(R Z1446 u96 96),(R u62 Z2337 62),Z3774⟩,⟨(R u32 Z797 32),(R u98 Z1732 98),(R (R Z2646 u119 119) u123 123),Z3920⟩,⟨Z1025,Z1958,(R (R Z3092 u59 59) u64 64),Z4012⟩⟩,⟨⟨Z346,(R u18 Z1297 18),Z2226,Z3614⟩,⟨(R (R Z665 u69 69) u73 73),(R Z1498 u125 125),(R Z2381 u126 126),Z3830⟩,⟨(R u18 (R u1 Z840 1) 18),Z1769,(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨(R Z1075 u69 69),(R u40 Z2016 40),(R u63 Z3246 63),Z4048⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1349,Z2254,Z3668⟩,⟨Z723,(R (R Z1552 u96 96) u126 126),(R u40 Z2453 40),Z3874⟩,⟨Z922,(R u98 Z1829 98),(R u56 (R u40 Z2875 40) 56),Z3965⟩,⟨Z1129,Z2086,Z3339,Z4086⟩⟩⟩,⟨⟨⟨⟨Z184,Z4116,Z184,Z184⟩,(R u32 Z1190 32),(R u98 Z2151 98),Z3498⟩,⟨(R (R Z559 u67 67) u73 73),Z1404,Z2320,Z3741⟩,⟨(R u32 Z783 32),Z1659,(R u98 (R u82 Z2586 82) 98),Z3905⟩,⟨(R u18 Z985 18),Z1905,(R u62 Z2971 62),Z3994⟩⟩,⟨⟨⟨Z308,Z4143,Z308,Z308⟩,Z1256,(R Z2196 u59 59),Z3561⟩,⟨Z631,Z1455,(R u62 Z2345 62),Z3789⟩,⟨Z807,(R u98 Z1739 98),Z2655,Z3927⟩,⟨Z1038,(R u40 Z1965 40),(R u128 Z3108 128),Z4022⟩⟩,⟨⟨(R Z403 u104 104),(R u18 Z1306 18),Z2231,Z3618⟩,⟨Z671,(R u32 Z1502 32),(R u63 Z2392 63),Z3840⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨(R u18 Z1087 18),(R u56 (R u40 Z2021 40) 56),Z3317,Z4055⟩⟩,⟨⟨Z516,(R Z1367 u59 59),Z2258,Z3686⟩,⟨Z729,(R u63 (R u32 Z1563 32) 63),(R (R Z2483 u104 104) u111 111),Z3880⟩,⟨Z935,Z1854,Z2921,Z3971⟩,⟨Z1141,Z2093,Z3439,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4124,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 (R u32 Z1200 32) 56),(R u98 Z2160 98),Z3521⟩,⟨Z584,(R u32 Z1412 32),(R Z2327 u125 125),Z3756⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3910⟩,⟨(R u82 Z1000 82),(R u40 (R u34 Z1917 34) 40),Z2989,Z3999⟩⟩,⟨⟨⟨Z315,Z4149,Z315,Z315⟩,Z1268,Z2211,Z3578⟩,⟨Z637,(R Z1473 u61 61),Z2357,Z3801⟩,⟨Z814,Z1746,Z2671,Z3931⟩,⟨Z1046,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u128 Z3115 128),Z4037⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1323 82),Z2239,Z3633⟩,⟨Z695,(R u62 Z1509 62),(R u63 Z2399 63),Z3858⟩,⟨(R u82 Z902 82),Z1799,(R u56 Z2756 56),Z3954⟩,⟨(R u82 Z1103 82),(R u40 Z2033 40),Z3323,Z4059⟩⟩,⟨⟨Z522,Z1381,Z2268,Z3706⟩,⟨Z749,(R u63 Z1572 63),Z2512,Z3884⟩,⟨Z941,Z1867,(R (R Z2934 u59 59) u61 61),Z3976⟩,⟨(R Z1155 u55 55),(R Z2114 u73 73),Z3460,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4107,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3473⟩,⟨Z530,(R (R Z1392 u95 95) u123 123),(R Z2297 u61 61),Z3722⟩,⟨Z761,(R u32 Z1620 32),Z2539,Z3897⟩,⟨(R Z964 u67 67),Z1881,(R (R Z2960 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4131,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1235,Z2175,Z3539⟩,⟨Z616,Z1429,(R u62 Z2332 62),Z3764⟩,⟨(R u32 Z794 32),(R u34 (R Z1729 u2 2) 34),(R (R Z2641 u119 119) u123 123),Z3916⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),Z3086,Z4006⟩⟩,⟨⟨⟨Z334,Z4159,Z334,Z334⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z648,(R (R Z1495 u95 95) u125 125),(R Z2378 u126 126),Z3826⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,(R (R Z2721 u55 55) u61 61),Z3937⟩,⟨(R Z1070 u69 69),(R (R Z2010 u111 111) u119 119),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4042⟩⟩,⟨⟨(R u1 Z426 1),Z1341,Z2250,Z3644⟩,⟨Z719,Z1532,(R u40 Z2446 40),Z3866⟩,⟨(R u82 Z912 82),(R u40 (R u34 Z1811 34) 40),(R (R Z2805 u120 120) u126 126),Z3961⟩,⟨(R u82 Z1115 82),Z2076,Z3333,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4112,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1186 56),(R u34 Z2134 34),Z3493⟩,⟨Z545,(R u32 Z1399 32),Z2307,Z3737⟩,⟨(R (R Z776 u95 95) u111 111),(R (R u32 Z1630 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨(R u18 Z971 18),(R Z1901 u69 69),Z2965,Z3991⟩⟩,⟨⟨⟨Z300,Z4139,Z300,Z300⟩,Z1247,Z2192,Z3553⟩,⟨Z622,Z1447,(R u62 Z2339 62),Z3784⟩,⟨Z799,(R u98 Z1735 98),Z2647,Z3921⟩,⟨Z1027,(R u40 Z1959 40),(R (R Z3093 u59 59) u64 64),Z4013⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u18 Z1299 18),Z2228,Z3615⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1499 u95 95) u125 125),(R u63 Z2385 63),Z3833⟩,⟨(R u82 (R u65 Z859 65) 82),Z1777,Z2745,Z3944⟩,⟨(R u18 Z1077 18),(R u56 (R u40 Z2017 40) 56),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4052⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1363 u59 59),Z2255,Z3670⟩,⟨Z724,(R u63 (R u32 Z1557 32) 63),(R Z2458 u64 64),Z3875⟩,⟨Z924,(R u98 Z1839 98),(R u56 (R u40 Z2878 40) 56),Z3968⟩,⟨Z1130,Z2088,Z3341,Z4089⟩⟩⟩,⟨⟨⟨⟨Z185,Z4118,Z185,Z185⟩,(R u56 (R u32 Z1191 32) 56),(R u98 Z2152 98),Z3500⟩,⟨(R (R Z562 u67 67) u73 73),(R u32 Z1406 32),(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨Z784,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3906⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1906 34) 40),(R u62 Z2972 62),Z3996⟩⟩,⟨⟨⟨Z309,Z4144,Z309,Z309⟩,Z1259,Z2198,Z3572⟩,⟨Z632,(R Z1469 u61 61),(R u62 Z2349 62),Z3792⟩,⟨Z808,(R u98 Z1740 98),Z2656,Z3928⟩,⟨Z1039,Z1971,(R u128 Z3109 128),Z4025⟩⟩,⟨⟨(R Z404 u104 104),(R u82 Z1316 82),Z2233,Z3619⟩,⟨Z687,(R u32 Z1503 32),(R u63 Z2394 63),Z3848⟩,⟨(R u18 Z890 18),(R Z1794 u67 67),(R (R Z2752 u119 119) u125 125),Z3950⟩,⟨(R u18 Z1088 18),(R u56 (R u40 Z2025 40) 56),Z3318,Z4056⟩⟩,⟨⟨Z518,Z1369,Z2259,Z3691⟩,⟨Z735,(R u63 Z1566 63),Z2488,Z3881⟩,⟨Z936,Z1855,Z2922,Z3972⟩,⟨(R Z1151 u55 55),Z2096,Z3445,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4125,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u56 (R u32 Z1202 32) 56),Z2170,Z3524⟩,⟨Z588,(R u32 Z1413 32),(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z790,(R u98 (R u65 Z1689 65) 98),(R (R Z2616 u55 55) u59 59),Z3911⟩,⟨(R u82 Z1007 82),(R u40 (R u34 Z1918 34) 40),Z2995,Z4000⟩⟩,⟨⟨⟨Z317,Z4150,Z317,Z317⟩,Z1274,(R (R Z2217 u111 111) u123 123),Z3579⟩,⟨Z639,Z1478,Z2359,Z3803⟩,⟨Z816,Z1751,Z2682,Z3932⟩,⟨Z1048,(R (R Z2006 u104 104) u111 111),(R u62 Z3194 62),Z4038⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1325 82),Z2240,Z3635⟩,⟨Z705,(R u62 Z1510 62),(R u63 Z2401 63),Z3859⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1800 34) 40),(R u62 Z2762 62),Z3955⟩,⟨(R u82 Z1107 82),Z2064,Z3324,Z4060⟩⟩,⟨⟨Z524,(R Z1388 u95 95),Z2276,Z3716⟩,⟨Z750,(R u63 Z1573 63),Z2513,Z3885⟩,⟨Z948,Z1868,(R (R Z2935 u59 59) u61 61),Z3978⟩,⟨Z1167,(R Z2115 u73 73),Z3462,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4108,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3488⟩,⟨Z531,(R (R Z1393 u95 95) u123 123),(R Z2299 u61 61),Z3724⟩,⟨(R (R Z773 u95 95) u111 111),(R u32 Z1623 32),(R u34 (R u18 Z2551 18) 34),Z3898⟩,⟨(R Z966 u67 67),Z1886,(R (R Z2961 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨Z287,Z4133,Z287,Z287⟩,Z1236,Z2181,Z3540⟩,⟨Z617,Z1430,Z2333,Z3765⟩,⟨Z795,(R u98 Z1730 98),(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),Z3087,Z4007⟩⟩,⟨⟨⟨Z335,Z4160,Z335,Z335⟩,(R u18 Z1290 18),Z2223,Z3596⟩,⟨Z654,(R (R Z1496 u95 95) u125 125),(R Z2379 u126 126),Z3828⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,(R (R Z2722 u55 55) u61 61),Z3938⟩,⟨(R Z1072 u69 69),(R u40 Z2013 40),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4044⟩⟩,⟨⟨Z497,Z1343,Z2252,Z3651⟩,⟨Z720,Z1534,Z2448,Z3868⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R u56 (R u40 Z2871 40) 56),Z3962⟩,⟨(R u82 Z1119 82),Z2077,Z3335,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1187 32),(R u98 Z2145 98),Z3495⟩,⟨Z548,(R u32 Z1400 32),Z2309,Z3738⟩,⟨Z777,(R (R u32 Z1631 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨(R u18 Z972 18),(R Z1903 u69 69),(R u62 Z2966 62),Z3992⟩⟩,⟨⟨⟨Z302,Z4141,Z302,Z302⟩,Z1248,(R Z2193 u59 59),Z3559⟩,⟨Z628,Z1452,(R u62 Z2341 62),Z3786⟩,⟨Z804,(R u98 Z1736 98),(R u56 Z2652 56),Z3923⟩,⟨Z1032,(R u40 Z1960 40),(R (R Z3094 u59 59) u64 64),Z4014⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u18 Z1302 18),Z2229,Z3616⟩,⟨(R (R Z669 u69 69) u73 73),Z1500,(R u63 Z2388 63),Z3835⟩,⟨(R u82 (R u65 Z862 65) 82),Z1778,(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨(R u18 Z1081 18),(R u56 (R u40 Z2019 40) 56),(R u128 (R u127 Z3296 127) 128),Z4053⟩⟩,⟨⟨Z512,(R Z1364 u59 59),Z2256,Z3682⟩,⟨Z725,(R u63 (R u32 Z1560 32) 63),(R u128 Z2473 128),Z3876⟩,⟨Z926,(R u98 Z1841 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3969⟩,⟨Z1132,Z2089,Z3385,Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4119,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u56 Z1192 56),(R u98 Z2154 98),Z3505⟩,⟨(R (R Z564 u67 67) u73 73),(R u32 Z1407 32),(R (R Z2325 u111 111) u125 125),Z3749⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1666 1) 34),Z2594,Z3908⟩,⟨(R u82 Z998 82),(R u34 Z1910 34),(R u62 Z2977 62),Z3997⟩⟩,⟨⟨⟨Z310,Z4147,Z310,Z310⟩,Z1260,Z2200,Z3575⟩,⟨Z633,(R Z1470 u61 61),Z2351,Z3799⟩,⟨Z810,(R u98 Z1742 98),(R u56 Z2664 56),Z3929⟩,⟨Z1043,(R Z1984 u55 55),(R u128 Z3110 128),Z4032⟩⟩,⟨⟨(R Z405 u104 104),(R u82 Z1319 82),Z2235,Z3620⟩,⟨Z690,(R u62 (R u32 Z1504 32) 62),(R u63 Z2396 63),Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1795 u67 67),Z2753,Z3951⟩,⟨(R u18 Z1089 18),(R u56 (R u40 Z2028 40) 56),Z3319,Z4057⟩⟩,⟨⟨Z519,Z1370,Z2262,Z3697⟩,⟨Z747,(R u63 Z1569 63),Z2499,Z3882⟩,⟨Z937,Z1860,Z2932,Z3973⟩,⟨(R Z1153 u55 55),Z2102,Z3446,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4127,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1211,Z2171,Z3525⟩,⟨Z595,Z1423,Z2329,Z3760⟩,⟨(R u32 Z791 32),(R u98 (R u65 Z1692 65) 98),(R (R Z2619 u55 55) u59 59),Z3912⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),(R Z3017 u126 126),Z4003⟩⟩,⟨⟨⟨Z318,Z4153,Z318,Z318⟩,(R Z1282 u73 73),(R Z2218 u111 111),Z3589⟩,⟨Z640,Z1479,Z2368,Z3805⟩,⟨Z818,Z1754,(R Z2699 u120 120),Z3933⟩,⟨Z1051,(R (R Z2007 u104 104) u119 119),(R u62 Z3195 62),Z4039⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1329 82),Z2241,Z3639⟩,⟨Z707,(R u62 (R u32 Z1513 32) 62),(R u63 Z2402 63),Z3860⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R u62 (R u56 Z2767 56) 62),Z3956⟩,⟨(R u82 Z1108 82),Z2065,Z3325,Z4063⟩⟩,⟨⟨Z525,(R (R Z1389 u95 95) u123 123),Z2281,Z3718⟩,⟨Z751,(R u32 Z1608 32),Z2525,Z3886⟩,⟨Z950,Z1872,(R (R Z2938 u59 59) u61 61),Z3979⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2116 u73 73),Z3464,Z4104⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
