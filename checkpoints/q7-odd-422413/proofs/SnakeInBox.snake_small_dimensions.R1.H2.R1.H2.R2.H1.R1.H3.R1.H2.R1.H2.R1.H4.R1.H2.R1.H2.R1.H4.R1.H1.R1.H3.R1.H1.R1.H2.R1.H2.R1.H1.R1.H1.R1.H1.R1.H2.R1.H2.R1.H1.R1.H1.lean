import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2551980 : Store4 := (node (node (node (node (node (lf 90119) (lf 1396146674501828630) (lf 130307900137643) (lf 1425454)) (node (lf 954862087519248530) (lf 1135011022429913244) (lf 2040039) (lf 954862087519248530)) (node (lf 157236471259158) (lf 63228026183699) (lf 3490079) (lf 157236471259158)) (node (lf 129205167055019) (lf 139103322218709) (lf 3342697) (lf 129205167055019))) (node (node (lf 204807) (lf 66524279136281) (lf 132507057873069) (lf 136351925076026)) (node (lf 10330573028832560988180) (lf 56630151012359) (lf 2072701) (lf 10330573028832560988180)) (node (lf 368681) (lf 16443449557) (lf 3309875) (lf 368681)) (node (lf 15906349229) (lf 12987084341976450695256) (lf 3424627) (lf 15906349229))) (node (node (lf 113811198697611) (lf 33539064487963) (lf 64329148555315) (lf 1982578)) (node (lf 50031738740763) (lf 129207314784459) (lf 25636634718) (lf 50031738740763)) (node (lf 127005338443943) (lf 136903761928345) (lf 3408193) (lf 127005338443943)) (node (lf 97318457409704) (lf 1612345298024710182) (lf 3416479) (lf 97318457409704))) (node (node (lf 10403111059) (lf 4094124085) (lf 68727329415221) (lf 133056611369066)) (node (lf 120409073868939) (lf 15906480269) (lf 3326211) (lf 120409073868939)) (node (lf 1400875) (lf 1810525) (lf 3211609) (lf 1400875)) (node (lf 1482805) (lf 128108608430249) (lf 95667980976156) (lf 1482805)))) (node (node (node (lf 1204363) (lf 12416639143) (lf 129207784521898) (lf 102266795671606)) (node (lf 30238650327059) (lf 21475328056) (lf 1892535) (lf 30238650327059)) (node (lf 720663361889681550) (lf 133605361344659) (lf 3309861) (lf 720663361889681550)) (node (lf 1053937981860438154) (lf 139103322218653) (lf 3457387) (lf 1053937981860438154))) (node (node (lf 5033517067) (lf 8120639513) (lf 139104396091565) (lf 123159127523406)) (node (lf 972878685320454294) (lf 127007486173319) (lf 14020102025498824769596) (lf 972878685320454294)) (node (lf 1482921) (lf 1777753) (lf 3424567) (lf 1482921)) (node (lf 20267261990) (lf 15101296800) (lf 3342709) (lf 20267261990))) (node (node (lf 113811198828687) (lf 1414163272303001626) (lf 1666395090623021106) (lf 126458467762266)) (node (lf 102815008792731) (lf 129207314768011) (lf 1056893) (lf 102815008792731)) (node (lf 1035923583082487942) (lf 52233044189267) (lf 3522881) (lf 1035923583082487942)) (node (lf 32439284424723) (lf 15504007367) (lf 3359103) (lf 32439284424723))) (node (node (lf 14161240211) (lf 68723570860061) (lf 13724936103172250435636) (lf 136355548954736)) (node (lf 10478164998020038606868) (lf 13893189830) (lf 3482023) (lf 10478164998020038606868)) (node (lf 58827831877675) (lf 53332555816989) (lf 3539291) (lf 58827831877675)) (node (lf 12416622771) (lf 1117024664621465800) (lf 119857237147676) (lf 12416622771)))) (node (node (node (lf 4764917767) (lf 12282290327) (lf 68726792478765) (lf 128655075131446)) (node (lf 87421443301511) (lf 21475885112) (lf 13872528070710125199448) (lf 87421443301511)) (node (lf 87421510402190) (lf 6241820755) (lf 3244331) (lf 87421510402190)) (node (lf 4094009387) (lf 9298167940976408625308) (lf 3342701) (lf 4094009387))) (node (node (lf 11476787339) (lf 136901614280857) (lf 1974385) (lf 133054732320846)) (node (lf 50029859676187) (lf 15638012103) (lf 139104664395965) (lf 50029859676187)) (node (lf 30239724216359) (lf 1549291054346960920) (lf 3359035) (lf 30239724216359)) (node (lf 97318524477583) (lf 194620672491619) (lf 3424633) (lf 97318524477583))) (node (node (lf 3422724115) (lf 103916399648923) (lf 16309313747) (lf 128657893703776)) (node (lf 102814874558603) (lf 630859) (lf 1056881) (lf 102814874558603)) (node (lf 3825541159) (lf 12765570287955624935450) (lf 3260741) (lf 3825541159)) (node (lf 102816485367955) (lf 1908841) (lf 3473791) (lf 102816485367955))) (node (node (lf 15944596496403) (lf 103916399665309) (lf 139104933028053) (lf 138555109113976)) (node (lf 121508719763613) (lf 6510207053) (lf 3277077) (lf 121508719763613)) (node (lf 58827831861259) (lf 68725987057693) (lf 3514795) (lf 58827831861259)) (node (lf 12685090997) (lf 59930565173323) (lf 133051376877596) (lf 12685090997)))) (node (node (node (lf 11208417415) (lf 3825655849) (lf 13429788191944845393964) (lf 1523770)) (node (lf 100615985488007) (lf 1745097) (lf 16712114409) (lf 100615985488007)) (node (lf 123705863938201) (lf 14564368595) (lf 3408175) (lf 123705863938201)) (node (lf 12684992683) (lf 6376087631) (lf 3457393) (lf 12684992683))) (node (node (lf 13624500363) (lf 1116994424628740248) (lf 132506990739632) (lf 1835104)) (node (lf 32437673615379) (lf 58829979623499) (lf 139104597278908) (lf 32437673615379)) (node (lf 56628540137479) (lf 136903762026649) (lf 3506491) (lf 56628540137479)) (node (lf 96768768655502) (lf 16242262243) (lf 3187075) (lf 96768768655502))) (node (node (lf 10134659219) (lf 103366643826842) (lf 68727597867123) (lf 138553498501216)) (node (lf 102815008776331) (lf 14832738507) (lf 3195139) (lf 102815008776331)) (node (lf 15637749927) (lf 120960977617098) (lf 3457359) (lf 15637749927)) (node (lf 133603213598867) (lf 1621361844068098088) (lf 1245208) (lf 133603213598867))) (node (node (lf 99516071190675) (lf 139100906021021) (lf 1117027414004367540) (lf 99516071190675)) (node (lf 52228882915351) (lf 925773) (lf 3391773) (lf 52228882915351)) (node (lf 96218878664843) (lf 123709890977949) (lf 3359079) (lf 96218878664843)) (node (lf 9002857885867424759956) (lf 1630362445917470762) (lf 1294366) (lf 9002857885867424759956))))) (node (node (node (node (lf 141838208024582) (lf 1396146674501730326) (lf 129758144512202) (lf 123156980039726)) (node (lf 1237015) (lf 1135011022429847708) (lf 2039991) (lf 1237015)) (node (lf 88521357615255) (lf 1522266157712302098) (lf 3522847) (lf 88521357615255)) (node (lf 129204361715851) (lf 123709890928797) (lf 3359083) (lf 129204361715851))) (node (node (lf 335897) (lf 8120639541) (lf 139104127639757) (lf 138550948364346)) (node (lf 101715631349911) (lf 179225630400518) (lf 68727329366077) (lf 101715631349911)) (node (lf 434221) (lf 14564368533) (lf 3326259) (lf 434221)) (node (lf 1433647) (lf 123709890961569) (lf 3473779) (lf 1433647))) (node (node (lf 96217938911367) (lf 33539064422427) (lf 1666395641519816786) (lf 2031736)) (node (lf 50031738707979) (lf 129207314800843) (lf 8658067577) (lf 50031738707979)) (node (lf 100616656707719) (lf 1117015867454554264) (lf 3440961) (lf 100616656707719)) (node (lf 131953275011240) (lf 15638257863) (lf 3441021) (lf 131953275011240))) (node (node (lf 12013723795) (lf 4094124077) (lf 68727597867093) (lf 136355146301546)) (node (lf 6862900449933387776138) (lf 6375989319) (lf 3350935) (lf 6862900449933387776138)) (node (lf 32438747504683) (lf 53332555817045) (lf 3293529) (lf 32438747504683)) (node (lf 3825639475) (lf 136905372803273) (lf 100066027552796) (lf 3825639475)))) (node (node (node (lf 9799024774) (lf 12416639127) (lf 1941613) (lf 113261912113206)) (node (lf 10256524826167014998022) (lf 175930450870328) (lf 136355684073654) (lf 10256524826167014998022)) (node (lf 87971601793174) (lf 119860996235410) (lf 3326245) (lf 87971601793174)) (node (lf 1053944578930204810) (lf 139103053717661) (lf 3506539) (lf 1053944578930204810))) (node (node (lf 11476770955) (lf 66524279021593) (lf 1080994218401956012) (lf 126457662455886)) (node (lf 972878685320454292) (lf 126457260597382) (lf 14020102025498287898684) (lf 972878685320454292)) (node (lf 1482925) (lf 66526963769429) (lf 3473719) (lf 1482925)) (node (lf 166029410254886) (lf 15101264032) (lf 3252619) (lf 166029410254886))) (node (node (lf 783713206178758790) (lf 1414163272302936090) (lf 16443662563) (lf 136354072559706)) (node (lf 120407194837147) (lf 981897982156300426) (lf 8658034801) (lf 120407194837147)) (node (lf 1035927981128999046) (lf 52232909905947) (lf 3547567) (lf 1035927981128999046)) (node (lf 63225878470707) (lf 15504007335) (lf 3383707) (lf 63225878470707))) (node (node (lf 14161436819) (lf 8389107765) (lf 139104933028083) (lf 138554572243056)) (node (lf 1279072875734867994) (lf 13893189774) (lf 3514795) (lf 1279072875734867994)) (node (lf 32438747488267) (lf 68725718605853) (lf 3318163) (lf 32438747488267)) (node (lf 12685058227) (lf 1117024664621465768) (lf 123155772080156) (lf 12685058227)))) (node (node (node (lf 10134610055) (lf 828762948696850582) (lf 68727060930637) (lf 131953610063926)) (node (lf 100615985504407) (lf 175930450870328) (lf 13872528070710125199416) (lf 100615985504407)) (node (lf 88521357631641) (lf 7852433491) (lf 3309867) (lf 88521357631641)) (node (lf 7315234859) (lf 6510338139) (lf 3285391) (lf 7315234859))) (node (node (lf 13624270987) (lf 136901614182553) (lf 1657395039200706664) (lf 136353267253326)) (node (lf 32437539397651) (lf 15638143177) (lf 139104127525053) (lf 32437539397651)) (node (lf 56628540153895) (lf 1549304248486494232) (lf 3391803) (lf 56628540153895)) (node (lf 96218744414351) (lf 133606435250403) (lf 3449251) (lf 96218744414351))) (node (node (lf 1812127763) (lf 103916399583387) (lf 16309182643) (lf 131956428636256)) (node (lf 120409073885339) (lf 6241755211) (lf 1056865) (lf 120409073885339)) (node (lf 7046897705) (lf 12765570287405265141786) (lf 3293509) (lf 7046897705)) (node (lf 133602810945683) (lf 66528037642343) (lf 3506559) (lf 133602810945683))) (node (node (lf 46731190542357) (lf 139100906021045) (lf 139104933028021) (lf 46731190542357)) (node (lf 8117414157133615939732) (lf 7584096335) (lf 3211543) (lf 8117414157133615939732)) (node (lf 10994520702001000833034) (lf 123709890978005) (lf 3162467) (lf 10994520702001000833034)) (node (lf 16443187381) (lf 59930565173291) (lf 136349911810076) (lf 16443187381)))) (node (node (node (lf 13355901063) (lf 3825655833) (lf 13429788193594314162220) (lf 123157785346106)) (node (lf 819738705199775878) (lf 1745101) (lf 16712114393) (lf 819738705199775878)) (node (lf 88521290514584) (lf 14832804051) (lf 3440943) (lf 88521290514584)) (node (lf 15906218155) (lf 6376087583) (lf 3482023) (lf 15906218155))) (node (node (lf 112161729912970) (lf 1116994424628641944) (lf 16175169712) (lf 1884262)) (node (lf 50029859659795) (lf 58829979639883) (lf 139104060407996) (lf 50029859659795)) (node (lf 10847144907794660253702) (lf 136904298930377) (lf 3522875) (lf 10847144907794660253702)) (node (lf 96218677297294) (lf 1892455) (lf 3219847) (lf 96218677297294))) (node (node (lf 10403094675) (lf 103366643761306) (lf 66528306159701) (lf 128658296356966)) (node (lf 120407194820747) (lf 15906480331) (lf 3219847) (lf 120407194820747)) (node (lf 12416589993) (lf 120960977617050) (lf 3162451) (lf 12416589993)) (node (lf 1089973376620331187) (lf 136905372803303) (lf 119856968712216) (lf 1089973376620331187))) (node (node (lf 99516339658901) (lf 139100905971869) (lf 1135041812513849524) (lf 99516339658901)) (node (lf 157232243359766) (lf 925793) (lf 3359007) (lf 157232243359766)) (node (lf 102815948431499) (lf 139103053766869) (lf 3424615) (lf 102815948431499)) (node (lf 1499191) (lf 1630362445917274154) (lf 123155906297886) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 1396146124410372118) (lf 129758144512170) (lf 133052584837166)) (node (lf 30238650343447) (lf 1135011022027194524) (lf 1990887) (lf 30238650343447)) (node (lf 88521357615247) (lf 133605361361107) (lf 3178789) (lf 88521357615247)) (node (lf 129205167022219) (lf 139103322218701) (lf 3391851) (lf 129205167022219))) (node (node (lf 2885902347) (lf 66524279119897) (lf 139104127639725) (lf 1687630)) (node (lf 828750302635278484) (lf 127007486189767) (lf 14020102025498824900700) (lf 828750302635278484)) (node (lf 160532187676712) (lf 16443482325) (lf 3359031) (lf 160532187676712)) (node (lf 166029410254886) (lf 15101296856) (lf 3277173) (lf 166029410254886))) (node (node (lf 113810124955783) (lf 32439015923739) (lf 1666395641519816754) (lf 2064508)) (node (lf 87421711769747) (lf 120410416439435) (lf 8658067569) (lf 87421711769747)) (node (lf 100617059360903) (lf 1117012018828214424) (lf 3473729) (lf 100617059360903)) (node (lf 1466419) (lf 15638257831) (lf 3473789) (lf 1466419))) (node (node (lf 14161207443) (lf 4094124061) (lf 68727597867061) (lf 138554169589866)) (node (lf 8043492070650799079562) (lf 1504253957890457670) (lf 3416479) (lf 8043492070650799079562)) (node (lf 25841543503883) (lf 53332555817037) (lf 3391835) (lf 25841543503883)) (node (lf 3557187605) (lf 136905372803241) (lf 113260167282716) (lf 3557187605)))) (node (node (node (lf 1105927) (lf 12282388647) (lf 68727060930667) (lf 1490998)) (node (lf 87421443301523) (lf 175930450870328) (lf 2039929) (lf 87421443301523)) (node (lf 87971601793166) (lf 133055135768722) (lf 3309863) (lf 87971601793166)) (node (lf 1053944579064422538) (lf 139103053652125) (lf 3539307) (lf 1053944579064422538))) (node (node (lf 13624254603) (lf 101717107974297) (lf 1135037413930401964) (lf 128656685744206)) (node (lf 1269787) (lf 126457663250566) (lf 139104664527069) (lf 1269787)) (node (lf 12081004712) (lf 66526426865689) (lf 3506487) (lf 12081004712)) (node (lf 97318524510375) (lf 1859683) (lf 3375481) (lf 97318524510375))) (node (node (lf 927837190347636870) (lf 1414162721943142426) (lf 16443662547) (lf 138553095848026)) (node (lf 102814874558611) (lf 1053955576194228362) (lf 8658034785) (lf 102814874558611)) (node (lf 1035927981531652230) (lf 12765570287955625001034) (lf 3178821) (lf 1035927981531652230)) (node (lf 11289668611578937106450) (lf 15503777959) (lf 3408255) (lf 11289668611578937106450))) (node (node (lf 7748434236364146507923) (lf 8389107757) (lf 139104664576213) (lf 136355683172466)) (node (lf 103914654638235) (lf 13893157006) (lf 3547567) (lf 103914654638235)) (node (lf 58827831894059) (lf 68725987057749) (lf 3375457) (lf 58827831894059)) (node (lf 12148170901) (lf 1117020816129196200) (lf 126454307012636) (lf 12148170901)))) (node (node (node (lf 11208351879) (lf 1515577) (lf 68727060930605) (lf 136351656640566)) (node (lf 100615582834823) (lf 21743960140) (lf 13872528070710125068344) (lf 100615582834823)) (node (lf 123705863954589) (lf 5704933397) (lf 3391789) (lf 123705863954589)) (node (lf 1351139265865949226) (lf 6510338127) (lf 3375473) (lf 1351139265865949226))) (node (node (lf 11476885643) (lf 833265998702641304) (lf 132507057856689) (lf 138552290541646)) (node (lf 32437539397643) (lf 127557845983430) (lf 139104597410012) (lf 32437539397643)) (node (lf 30239724199943) (lf 136904298930389) (lf 3440955) (lf 30239724199943)) (node (lf 96768768688294) (lf 15705358563) (lf 3473785) (lf 96768768688294))) (node (node (lf 5570224147) (lf 102816351084699) (lf 1099011914909499570) (lf 133055940280416)) (node (lf 102815008776339) (lf 893005) (lf 3162371) (lf 102815008776339)) (node (lf 11879653543) (lf 121510733439179) (lf 3342661) (lf 11879653543)) (node (lf 102816619585683) (lf 66527500754985) (lf 3539327) (lf 102816619585683))) (node (node (lf 10182981059645284720658) (lf 103916399599773) (lf 139104664330421) (lf 10182981059645284720658)) (node (lf 8117414155484147122316) (lf 794703) (lf 3293463) (lf 8117414155484147122316)) (node (lf 10994736874783114616842) (lf 123709890977997) (lf 3309923) (lf 10994736874783114616842)) (node (lf 12685058197) (lf 58830516477995) (lf 138548935098396) (lf 12685058197)))) (node (node (node (lf 13356032135) (lf 8120639543) (lf 139104396091627) (lf 126456320278586)) (node (lf 819742003734659206) (lf 14228750536) (lf 136905641238745) (lf 819742003734659206)) (node (lf 123156108132508) (lf 16443416787) (lf 3457327) (lf 123156108132508)) (node (lf 12685025453) (lf 6375989279) (lf 3359091) (lf 12685025453))) (node (node (lf 96217938911371) (lf 1531963) (lf 16175136944) (lf 1917034)) (node (lf 32437673615371) (lf 120410416455883) (lf 1139544861982818492) (lf 32437673615371)) (node (lf 100617059377319) (lf 123709622395033) (lf 3350935) (lf 100617059377319)) (node (lf 132503030849709) (lf 1612345848116297798) (lf 3375485) (lf 132503030849709))) (node (node (lf 12013707411) (lf 102816283967642) (lf 66528306159669) (lf 133056342933606)) (node (lf 120409073901723) (lf 13758980237) (lf 3227907) (lf 120409073901723)) (node (lf 15637815465) (lf 120960977551514) (lf 3277139) (lf 15637815465)) (node (lf 1089971177462849682) (lf 132506789404873) (lf 133051108442136) (lf 1089971177462849682))) (node (node (lf 954848893111279762) (lf 139100905906333) (lf 1135043461982617780) (lf 954848893111279762)) (node (lf 1288081172555055126) (lf 1728595) (lf 3408159) (lf 1288081172555055126)) (node (lf 129205167038635) (lf 139103053766861) (lf 3457383) (lf 129205167038635)) (node (lf 31339772796967) (lf 1630361895557480490) (lf 131951999451166) (lf 31339772796967))))) (node (node (node (node (lf 1204359) (lf 12416639155) (lf 129758144315562) (lf 138550143057966)) (node (lf 30238247673863) (lf 8657543225) (lf 1990839) (lf 30238247673863)) (node (lf 88521357582479) (lf 120410819158163) (lf 3260709) (lf 88521357582479)) (node (lf 837765199746654346) (lf 123709890863261) (lf 3441003) (lf 837765199746654346))) (node (node (lf 5033385995) (lf 8120639529) (lf 139104396091597) (lf 119860592590926)) (node (lf 972878684850667668) (lf 113812943986823) (lf 14020102025498824900668) (lf 972878684850667668)) (node (lf 1417385) (lf 16443416725) (lf 3408183) (lf 1417385)) (node (lf 20267261994) (lf 123709823844512) (lf 3309941) (lf 20267261994))) (node (node (lf 113811198697607) (lf 1414163272303001642) (lf 1666395641519685682) (lf 123159932829786)) (node (lf 87421711769739) (lf 129206509461643) (lf 8658067553) (lf 87421711769739)) (node (lf 819750800968704134) (lf 1794139) (lf 3506497) (lf 819750800968704134)) (node (lf 32439284441139) (lf 128108608413863) (lf 3539325) (lf 32439284441139))) (node (node (lf 12013756563) (lf 8389107771) (lf 13724936101522781667380) (lf 133057014022256)) (node (lf 1286173) (lf 113813078204559) (lf 3449251) (lf 1286173)) (node (lf 58827026571307) (lf 68725987057755) (lf 3490139) (lf 58827026571307)) (node (lf 4094107701) (lf 132506789159081) (lf 1277980) (lf 4094107701)))) (node (node (node (lf 2617434119) (lf 12282388631) (lf 68726792478797) (lf 123157516910646)) (node (lf 100615582834835) (lf 21475885116) (lf 66528306077785) (lf 100615582834835)) (node (lf 87971601760398) (lf 1744981) (lf 3162411) (lf 87971601760398)) (node (lf 1417261) (lf 9298154428528259072156) (lf 3309933) (lf 1417261))) (node (node (lf 10403045515) (lf 101717107875993) (lf 1135039063399170220) (lf 131955220676686)) (node (lf 32437673631771) (lf 14564270279) (lf 139104664527037) (lf 32437673631771)) (node (lf 1368103) (lf 66526963769369) (lf 3522871) (lf 1368103)) (node (lf 97318524510351) (lf 63229100089443) (lf 3408249) (lf 97318524510351))) (node (node (lf 1204243) (lf 103916399648939) (lf 16443662515) (lf 126458870415456)) (node (lf 120407060603027) (lf 1053962173263995018) (lf 1056889) (lf 120407060603027)) (node (lf 1384489) (lf 12765570287955625000986) (lf 3195205) (lf 1384489)) (node (lf 102816619602099) (lf 1044962122311188646) (lf 3441023) (lf 102816619602099))) (node (node (lf 1220629) (lf 8389107741) (lf 139104664576181) (lf 138554706460786)) (node (lf 121506840682645) (lf 113813011087502) (lf 3383707) (lf 121506840682645)) (node (lf 58827026554891) (lf 68725987057741) (lf 3490145) (lf 58827026554891)) (node (lf 16443154611) (lf 1925227) (lf 131951865233436) (lf 16443154611)))) (node (node (node (lf 13355835527) (lf 3825655861) (lf 68726792233005) (lf 138550679928886)) (node (lf 100615985488019) (lf 1679561) (lf 13872528070709319761976) (lf 100615985488019)) (node (lf 123705863954585) (lf 7852466261) (lf 3359023) (lf 123705863954585)) (node (lf 11879686315) (lf 6510338079) (lf 3441009) (lf 11879686315))) (node (node (lf 13624369291) (lf 1116994424628740264) (lf 16175169768) (lf 1785946)) (node (lf 50031738724379) (lf 1663051) (lf 139104597409980) (lf 50031738724379)) (node (lf 56628540203047) (lf 123709622493337) (lf 3473723) (lf 56628540203047)) (node (lf 96768768688270) (lf 16242229475) (lf 3539321) (lf 96768768688270))) (node (node (lf 5570453523) (lf 103366643826858) (lf 2007157) (lf 136354475212896)) (node (lf 120407194820755) (lf 7315628109) (lf 3187075) (lf 120407194820755)) (node (lf 12416524455) (lf 121510733373595) (lf 3211591) (lf 12416524455)) (node (lf 133603213631667) (lf 66528037642281) (lf 100065759117336) (lf 133603213631667))) (node (node (lf 86321931657363) (lf 139100906021037) (lf 1135043461982863540) (lf 86321931657363)) (node (lf 1302559) (lf 925775) (lf 3424537) (lf 1302559)) (node (lf 102816082665643) (lf 139103322218715) (lf 3342691) (lf 102816082665643)) (node (lf 16443220149) (lf 1630362445917470794) (lf 100066161770526) (lf 16443220149)))) (node (node (node (lf 891803995751956615) (lf 66524279136297) (lf 132507057873101) (lf 133053390143546)) (node (lf 1253401) (lf 1630279) (lf 1121530463204868280) (lf 1253401)) (node (lf 123156108116120) (lf 14832836821) (lf 3522863) (lf 123156108116120)) (node (lf 15906250925) (lf 1843297) (lf 3391859) (lf 15906250925))) (node (node (lf 113810124955787) (lf 33539064487979) (lf 1990771) (lf 1966192)) (node (lf 50029859659787) (lf 129206509478091) (lf 1056863) (lf 50029859659787)) (node (lf 96218610196615) (lf 136904298930329) (lf 3375425) (lf 96218610196615)) (node (lf 132503030849705) (lf 1612345848116297766) (lf 3391869) (lf 132503030849705))) (node (node (lf 14161191059) (lf 1548349) (lf 68727329415253) (lf 138553901154406)) (node (lf 120409073868947) (lf 15906611405) (lf 3293443) (lf 120409073868947)) (node (lf 15637881001) (lf 120410617757850) (lf 3293523) (lf 15637881001)) (node (lf 1089973376620322962) (lf 132506789404841) (lf 136349643374616) (lf 1089973376620322962))) (node (node (lf 954862087250813074) (lf 851282596235411612) (lf 2040051) (lf 954862087250813074)) (node (lf 157236471259162) (lf 63228026200147) (lf 3440927) (lf 157236471259162)) (node (lf 102816082649227) (lf 139103053766813) (lf 3539303) (lf 102816082649227)) (node (lf 1396146674501828646) (lf 130307900334283) (lf 136350046027806) (lf 1396146674501828646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ea339c5cb0af1 0x19d629f84fb8b96 0xbaa28dc5b30a35 0x172c29f46778062) (w 0x19ee06080fc8cf3 0x16c22a4c4ed0a91 0x19fe2a1867d8b66 0x165e2d885b30b2d)) (q (w 0x1242340c5cb0a2d 0x1724260449187a6 0x172c2e4468389de 0x1a1e260856d0d0b) (w 0xa42344c5cb0a61 0x1a2e2d884e70a86 0x15f2346c5b30a85 0x1a3e1e0857d89d2))) (q (q (w 0x145a342c6850b59 0x6ac14886918cf2 0x1a5616183588d27 0xbaa34bc5cb0b29) (w 0xb141ae8699805e 0x1a7627685028d37 0x69234fc1810375 0x58412d46a1826e)) (q (w 0x1a9600a82ec8d47 0x1a9e2778517034d 0x1752354c5d30981 0x140e28184c109da) (w 0x43a355c1370351 0xe4c31b46ad8122 0x30407f46af8c72 0x1ace0b681a68d63)))) (q (q (q (w 0x2a35ac1130bcd 0x8740ff46b783b2 0xac41e383ec8d73 0x1aee133828a878f) (w 0xf4c24b85970865 0x12da2cbc4c3081a 0x14fa35ec1990336 0xa3412386bf8d12)) (q (w 0x1b0e20e84368d83 0xeaa33ac6750201 0x164c2a846c5867a 0xf400544f189e2) (w 0x15be2b8856e8aa3 0x14a2363c4d30bf5 0x17042a046c989ce 0x1b3614786cb8b7e))) (q (q (w 0x14ca367c4eb0a71 0x1b4e27e86d18b82 0x186a367c6cf0acd 0x134c323461b89a6) (w 0x334068800a8dab 0x1b66063800a8daf 0x1d614a84f100e9 0x142c14a84e30aa9)) (q (w 0x173e2e784c089e3 0xcdc14e83850751 0xa7236dc3ab067a 0xd7236ec3850702) (w 0x18da36fc37d057a 0xddc1d446e18732 0x1b96274851c8dc7 0x2a373c5450352))))) (q (q (q (q (w 0x1bae31286e9807e 0x1bac376c3950c71 0x18a402486028dd7 0x189402486008c07) (w 0x18941ce85f88ddf 0x1bce06d800a8de3 0x1bd61cc863701ae 0x125237bc5cb0a49)) (q (w 0x1bdc29f46f98cfe 0x153a37ec2030df7 0xcc414a85610b76 0x158636484fe8663) (w 0x130428e859b0ba1 0x13b428f451d8352 0x1bfe10e86428a3f 0xdf414e47018c1a))) (q (q (w 0x1c162e085be8e07 0x442275c4eb0a01 0x1240db47078092 0x1c2e2a682948e13) (w 0x142a108c2110375 0xd6a271c12509c6 0x234085450b80ca 0x374088470d81aa)) (q (w 0x36406a800a8e1f 0x1c4e0c081b48e23 0xa4a38ac03d0221 0x1b4429342938dfa) (w 0x1c5e1d984048dfb 0x17fa38cc5c10ac9 0x1b741d245ff899e 0x1c7626786428e37)))) (q (q (q (w 0x1c7e26984cf0cad 0x12a28dc51b0a51 0x14a617682e90066 0x1c862fc839b0c6d) (w 0x1c8e13382650be9 0x130414786790b91 0x17b233cc26f0b93 0x181a392c61d04ca)) (q (w 0x17e22f0c5e104de 0x1942393c639072e 0x7b40404729875e 0x14042b885d28103) (w 0x1406159843c83db 0x191a2e9c4e90b31 0x1cae2f5865906d6 0x160a396c3dd0569))) (q (q (w 0x1cc62d6872f8b96 0x434048808d0de5 0xaa41764733821e 0x6ec0de818a8e6b) (w 0x37404d80190372 0x1ccc105806101b6 0x442399c10f021a 0x8ec08f820b0196)) (q (w 0x14c4125473782b6 0x4a411c473989de 0x12fc34542398476 0x1a2e1f984a68477) (w 0x1cee25f86e70521 0x14fc148473d826e 0x16823a0c4ef0e7f 0x1a5c2c147438b66)))))) (q (q (q (q (q (w 0x12fc14845838866 0x1d162e5859c8d2f 0x10f23a3c40b0875 0x4ac11b415f82be) (w 0x28c04d4237824e 0xc4088810d0416 0x8e23a4c0050012 0x444086820b0146)) (q (w 0x82e0ea82588147 0x6240c68199046e 0x28c02280490016 0x8240dc47498e92) (w 0x6340cb82370092 0x1d2401a80dd0316 0xe5435787270c4a 0x27c045418d8c72))) (q (q (w 0x1cdc306820309e6 0x1ccc243812f09b6 0x19040dd81b709b2 0x116430080030c7e) (w 0x5b40b88051081a 0x92c07484ab0952 0x14c427c85bf0492 0x150427784e50a4a)) (q (w 0x341b8828d0a7e 0x186400585e70e46 0x37406b80db0196 0x1abc32186450c7a) (w 0x18e41cb8215097e 0x702028c0ad031a 0x114005420982b6 0x1abc31280d709b3)))) (q (q (q (w 0x18e41ca8051005e 0x42c078828480a3 0x1ac031823706b6 0x97412d81e9040e) (w 0x145c0d3816d0c32 0x2c148853f09de 0x85425f863d0dde 0xfc0c68639072a)) (q (w 0x14602880a3008a 0x12a4051c6cb0519 0x8de1b8826f031b 0x1aba26dc3950c49) (w 0x14631c84db00a2 0x1c9a11bc4bf046d 0x1704293405180a2 0xbec31f44db8b3e))) (q (q (w 0x91c34485ac89e7 0x12a427385c28e67 0x121432047378b62 0xa5c21647498c76) (w 0x1d2e21e83ed0876 0x6c176415f82be 0x7a40f882588e9b 0x1d4638285ae8e9f)) (q (w 0x9223a9c53f0519 0x1d5e14687558d7e 0x37430c82670396 0x1abc25f8111015a) (w 0x18c0ee47598e4e 0x186406e874f04b2 0x4b23adc25f04ce 0x6e40dd817702b6))))) (q (q (q (q (w 0x186430080dd0e9e 0x80c0e5812f026e 0x14fc27785250402 0x1d64041875b051a) (w 0x18ec32086450c1a 0x12042418215097e 0x14439386af08fe 0x71412e86188eb3)) (q (w 0x6ac0ff816102da 0x7fa3adc5170a4a 0x5b40d5851b8a36 0x1cf4306475d8396) (w 0x120424182150c76 0x1d7e39386ed0dde 0x96412e81990311 0x1443af87588ec3))) (q (q (w 0x114388876080a3 0x16e426a4759807e 0x49400185050ebf 0x59e0b3816f0ec7) (w 0x12520b7c3d10925 0x17042cf4765865e 0x180e37686028ecf 0x1c9c30183950ddd)) (q (w 0x1243ac46038e7a 0xe5439386250c32 0x7143b5c1cb0ed3 0xfcc0d3476d8e92) (w 0xbf41ad8361094a 0x16742df8445088e 0x16bc27784e50a2e 0x35c25f84950b5a)))) (q (q (q (w 0x189401f80450016 0x8dc35a43f3872a 0xcbc2ec808d0216 0x2c06b86ef07e6) (w 0xe54312803f008a 0x190c32286af0e4e 0x1d2431e863b0902 0x8de30186390eda)) (q (w 0x11641f9c4810c85 0x16be3a486450c76 0x1cfa11bc603046e 0x5b40d54603897e) (w 0x7141098769025e 0x13bc28b859d088a 0x25c22c83af0c06 0x2c32186410c76))) (q (q (w 0x11424184870912 0x1894377860d007e 0xe54393863d0c8a 0x14631c823700a2) (w 0x81211bc1d50eb1 0x18ea26dc44509b6 0x1d6632186b58902 0x20c031876b09b5)) (q (w 0x189401f80450016 0xa3a26dc727072a 0x9bc147476b8a7e 0x13bc089853f0bce) (w 0x6a404685170216 0x2c06b821b0bb2 0x1bbc022803f026e 0x1abc39386450c4a))))))) (q (q (q (q (q (q (w 0x12fc37f848d0eb2 0x1460288639072a 0x190c3b6c47f0c81 0x1dc624386408edf) (w 0x1a4414747738c1a 0x12fc1338775834e 0x2c11b861902da 0x18340248045007e)) (q (w 0x18f432286250dde 0x18e41ca80510e4e 0x135c26a800280a3 0x4dc0e5874889ab) (w 0x1dde16282ea89af 0x1de604c80970015 0x81411081cb0edd 0x7417642058406))) (q (q (w 0x35c28581108ef7 0x149427786028a17 0xa3a3bec2030c07 0x65c0c5477f8d7e) (w 0x1e0e2e085188f03 0xa3a3c2c7770ef1 0x1e2629f878784ce 0x6ea3c5c6cd0951)) (q (w 0x5840b686010ef6 0x1daa3c6c5310496 0x99c25f878d09de 0x6ec3c081b88ed7) (w 0x2c3b586188f1b 0x2b406d80dd01ae 0x1bb431286450c7a 0x1dae357872700a2)))) (q (q (q (w 0x1ddc09787810375 0x2a3c0c23d040a 0x444048808d0eee 0x80426b86008f1f) (w 0x13bc29282050f02 0x86c25f828f0a7e 0x1d2409b860089af 0x4bc0e581b90f03)) (q (w 0x13bc29282050402 0x99c26b828d0a7e 0x149226bc21b097e 0x3c408f47418e82) (w 0x1e4e3a6800a8f23 0x71412c87910a16 0x14fc27785250402 0x86c26b86190522))) (q (q (w 0x18343c785d90eee 0x44408680830f0a 0x1c9c32286250ed6 0x14425f86ed0d5e) (w 0x86c10e85de80a3 0x177e35f824a89af 0x1afe25f8267051a 0x1a8a3b5c0dd06b5)) (q (w 0x13b429d46a384be 0x100c20584aa89db 0x179c1db837104d2 0x12fc17782a90c8a) (w 0x14ee22c84a88553 0x32c00582a90c49 0x1c9c1ca805101ae 0x12a2154c6af087e))))) (q (q (q (q (w 0x1e3e25f837104d2 0x1e4635782c30c49 0xe5402880350552 0xaa629884ef0b7a) (w 0x189416183b70805 0x116420587590776 0xdc4134878f0956 0x1e3e21f8395097e)) (q (w 0x44c3cac21b0bb1 0x1e3c3224797821a 0x1c9c02887970bce 0x44404182010d5e) (w 0x16f40e587270552 0x1394293853109de 0x87431942a98a66 0x11141d684028a63))) (q (q (w 0xb0c0c385af0336 0x18940d181ab026e 0xe5402886af0dde 0x72c11e81610e4e) (w 0x168429984e50a32 0xaa4018853509ce 0x139e11087648553 0xaa412382670c89)) (q (w 0xeda154c1610396 0x100c29ac2e90792 0x964078839105be 0xc34032806b0216) (w 0x3741af835d0636 0x1abc31286190586 0x3c6393839500a2 0xbaa154c43f0552)))) (q (q (q (w 0xd40c383918092 0x100c0cd80f1047a 0xb0c3068489076e 0xe54393843f0c4a) (w 0x18ce02882a90d5e 0x2404b8707030d 0xd7c1ae831b061a 0xedc201819b0c66)) (q (w 0x1834161823d0912 0xaa4357862501e2 0x1c9c1ca8051087e 0xbac02286ea8553) (w 0x144161835f0612 0x2c02282ea8c67 0xb0c319803501ae 0xe5402886250c82))) (q (q (w 0xaa635782a90e4e 0x18c416183b70811 0x180409b83c08c63 0x7427781bb0af2) (w 0x12ac17785bd053e 0x179c0058269008a 0x32c06d83610c32 0xd7c1ac80dd01ae)) (q (w 0x101c1d684510816 0x191431282c30812 0x1dcc1dd86af0c62 0xe5402884bf0e92) (w 0x12922bcc2a90e4e 0x13bc1ae85bd06c2 0x1114375859d01ae 0x183417781cb008a)))))) (q (q (q (q (q (w 0xeec24483c90b5e 0x101c1d683b70816 0x189407882c30812 0xe5402884bf0c8a) (w 0x1c9c2bc843f0552 0x3c6022810e80a3 0x146a028c0510d5d 0xdc20442a9838a)) (q (w 0x5841254395806a 0x15e616182ea8a37 0x16fc27285410521 0x18c617b86528b3b) (w 0x18ce01880330811 0x1e42028c0510c71 0xbec31747658dda 0x1e461e984968f1f))) (q (q (w 0x11123cbc41d0809 0x13a42a2479988ae 0x1e7622b84b48f37 0x1e7e09781610375) (w 0x1d5e25f82650ead 0xa442ccc79b0b31 0x1e860e587568f37 0x12d237ec6fd03fd)) (q (w 0x120c30647a3883a 0xbaa3d3c6430f4b 0x11fc1db47a9820a 0x12241db47ab8902) (w 0x14d420447ad890e 0x1d9429a47af8eca 0x12cc12c81868a6b 0x1ebc29a8403084a)))) (q (q (q (w 0xd74375830900d6 0xfc022804906be 0x1abc3b28051020a 0x1c0e1bd87028a6b) (w 0x14d417547af86b2 0x1e3c31445358eca 0x1ece37686248f63 0x2a29ac7270a6a)) (q (w 0xbbc3d947b58036 0x43c06d80d70f6a 0x1abc3b28727021a 0x19408547b58a6a) (w 0x11437580d706be 0x14d435787650f66 0x11e229ac7270f6a 0x1bec10046eb8642))) (q (q (w 0x4dc3ae46fb851a 0x1e76205879c8ecb 0x166c2c447b58886 0x12d23dcc5370f6f) (w 0x6da3ddc4bb03ee 0x6da3dec199033a 0x640a547bf82aa 0x1f060db81bb02aa)) (q (w 0x1f0e3c680350375 0x92a3e2c1cb0491 0x16123e3c3fb0f72 0x115c25b47c98b82) (w 0x1ee41fc47cb8816 0xbac3d947b98496 0x14dc132824a8f9b 0xc32274c58909d2))))) (q (q (q (q (w 0x18c3c94589863a 0x12141da84548f9f 0x1f4e15282ec8fa3 0x44416287cf04b1) (w 0x1abc39387cd01ba 0x23400547cf8f66 0x9e408f87d58122 0x37408681110f9e)) (q (w 0x1f34162872700a2 0x1e023e7c6af0f66 0x80409781cb0f1a 0x11342c44781840a) (w 0xdfc285835b0972 0xa3412f82650bce 0x1e0429284ef0a7e 0x14d402884bf0f2a))) (q (q (w 0x183404187cf0c32 0xb143ea85d90f0a 0x1c9c3e686af0f66 0x1ecc16287928b13) (w 0x1dba3c9c7cd0d5e 0x139c3cac759075e 0xff420584b708ae 0x13bc2d684bf07f6)) (q (w 0x149c27285850a4a 0x18043e987c08a4b 0x1c0c292816102da 0xadc02887930a16) (w 0x186429a863d0c72 0x17643c2860d0f9e 0x1abc3d982c50faa 0x1d62292c7270f9a)))) (q (q (q (w 0x8143c081370442 0x97c299824a840b 0x814293852509ca 0x643c6860102da) (w 0x162405680d70016 0x1e143ea860d0bb2 0x1f3416287270106 0x14d431e86af0f66)) (q (w 0x12ea102c7cf0c32 0x92c1fd825f0816 0x1f0a292c5850a66 0x18f40b686010ef6) (w 0x162612f828e8a67 0x14942728541097e 0xb1406b800b0a66 0x2b435783570f66))) (q (q (w 0x186439382050222 0xadc29a863d0f9e 0xfea292c0510f9a 0x149425d840b09d2) (w 0xd5c00585e70a66 0x44405680d70196 0x18f43e78619040a 0x1ecc3e682b7058a)) (q (w 0x1c9c29a80510d5e 0x16842d98586840b 0x102c22183f709d3 0xd6c25d82b705fa) (w 0xdfc08f452586ba 0x139428c86a08a67 0x110c3b4859f02da 0x14cc1ad82fd00d6)))))))) (q (q (q (q (q (q (q (w 0x1e5409b84db0216 0x1443d387590ede 0x1bbc29a863d0c72 0x11400580d70dda) (w 0x1abc10287b3007e 0x13a41fe44db8e4e 0x13b412344e58886 0x139c0e5873289d3)) (q (w 0xebc31d84890c1a 0x19043b4816d09ca 0xadc17e830900d6 0x1bbc25f835d06b6) (w 0x14d431e86390dda 0xfc022800b01ae 0x1c9c35782050f66 0x10da272c09f09b6))) (q (q (w 0xbec31f851987ba 0x161e08f810a8a67 0x2c06b859f8ef2 0x8143d9803f008a) (w 0x1d6a2d0c7270d5e 0x88409b85ad0b96 0x18ec2d0860d09ce 0xdfc38184b30a66)) (q (w 0x14425f825f09ca 0x14d431e86ed0dde 0xfc022800b01ae 0x1c9c35782050f66) (w 0x139631c809f09b6 0xa941ee83b9079d 0x4bc09b863b090a 0xbec277863f0eb6)))) (q (q (q (w 0x12fc27382210b5a 0x14d431e86ed0dde 0xfc022800b01ae 0x1c9c10287b30c72) (w 0x1abc381809f09b6 0x167c306453380a2 0x35c028837f0a66 0x1abc01f80450016)) (q (w 0x27c39382050f66 0xebc396863a8a67 0xd0c09585250856 0xc1c23c8641053a) (w 0x12ec25c82e70612 0x1394299835d06b6 0x14d431e84db091a 0x11400580d70dbe))) (q (q (w 0x1443938205007e 0x136e04f87b30d5e 0x1d741ee812f079d 0x6843b4829d0856) (w 0x12e425a806b060e 0x814377853506b6 0x1c9c06b86df0dda 0x13963d986af00a2)) (q (w 0x1c0c1a1872d09e5 0x18f402884e506f6 0x1abc01f80450016 0x1c9c10287b3013e) (w 0x136c3a4848108ae 0x14d424283b90c72 0x18ec244860d0442 0x1c0c1ae43438eb2))))) (q (q (q (q (w 0x18ec1a182e7054a 0x11400580d700a2 0x1abc10287b3007e 0x1942c343438e4e) (w 0x27c028835d06fe 0x2c35780d706be 0x8143d9803f008a 0x1e0c2c244e58e4e)) (q (w 0x14ce1fe81a70a4b 0x18c12d82790b0d 0x5840b687690c32 0x18e437686ef00a2) (w 0x2c06b85350c7a 0x8143d9803f008a 0x1f422c2c7270d5e 0x88409b86a10552))) (q (q (w 0xebc32087730612 0x1bb437786af0f2a 0x11400585350c7a 0x1c9c10287b3007e) (w 0x16141a184db08ae 0xadc2c28533013e 0x14d431e809f09ca 0x1c9c10286ed0dde)) (q (w 0x8743ca85328553 0x8dc1af860d056e 0x9943b4861900d6 0x13bc29f8291051e) (w 0x18f425f81a70a2e 0x1bbc31c81a30a6a 0x42c08985e70dda 0x11400580d7011a)))) (q (q (q (w 0x1abc10287b3007e 0xaa615485d90e4e 0x4dc31d83e1079d 0x13bc28b81a9025e) (w 0xb9c381828f0a7e 0x183412f812d0772 0x9dc35b835f06b6 0x744035823704b6)) (q (w 0x5840b687690c32 0x11400580d70552 0x18e431e81a3007e 0x1bb435786ef0f66) (w 0x1c9c29a8051097e 0x1a341464051840a 0xaa619284ba840b 0xc0c2a685b90ab5))) (q (q (w 0xadc2994343852a 0x139602286ac89b7 0x12aa277c4bf0f21 0xc641d24517881a) (w 0xc6418d83a48a67 0x156e2d9857a8a6b 0xa722bdc3750539 0xdd41ac4585863e)) (q (w 0x167e1aa83a48b0f 0xfb22d0c12b0385 0x16b621b843b02ba 0xa722e5c1150751) (w 0xb641ad468d8676 0x1abe0f5827e8d5b 0xfda36fc3730af5 0x1bdc2ca46ed8f6a)))))) (q (q (q (q (q (w 0x1c9e3db83fa8ddf 0xa54001875f0a99 0x28403980710042 0x71c0e487628043) (w 0xa6c1a283aa80e3 0x1b843124073852e 0x15360eb825c8143 0x18fa278c4f10249)) (q (w 0xc8425a472d85ee 0x18dc05b85e68e67 0x1d76032809a8eb7 0x1c323aac755051d) (w 0xb0c174470d822e 0x1da61bb84b88ebf 0x38a356c6ad06bd 0x13f23c0c06704a2))) (q (q (w 0x1b4c07f47838b82 0x130434284948da7 0xe823c2c4590d0b 0x1c642e646878d0e) (w 0xb323c8c4c1069a 0x1e4e1ad8359006e 0x158610085610201 0x1e9e264826f0519)) (q (w 0x1be626786f90519 0xfda3d9c2df0859 0xf6c21e47b5881a 0x19ec3c185648f87) (w 0xa722b2c0c106a2 0xa423c1c33d066e 0xcd434647cd8452 0x10dc0cf87b28d1b)))) (q (q (q (w 0x7dc12b47cf887a 0x1efc0dd47d383de 0xbb400a85288f7f 0x1a6601b86988fab) (w 0x7b626081ed01fd 0xa52281c50301f9 0x5540a445558aaa 0x1f662e684c08faf)) (q (w 0x17323edc3670d0d 0x16fe26085bf0b82 0x1b2c25545cd894a 0x1f7e08b83aa8fbb) (w 0x934276c4ed0ba9 0x156417247e18982 0x1e9a172c5d10b36 0x152c29745598a92))) (q (q (w 0x130410085d50a5f 0x166e019810c8a97 0x1f8e175801705d1 0x81624b82050b61) (w 0x13022d8c3290749 0x1f8c15542e585ca 0xf4c1de47e585d2 0x1fa623584b48fcf)) (q (w 0xa743f5c2bf0fc9 0x161e16085868fdb 0x13022a9c5530529 0x15c42b345d18ba2) (w 0x15c6070835e8acf 0xb2a276c4ed0981 0x1fbe20284030072 0xeaa276c4ed0491))))) (q (q (q (q (w 0x10da3f8c3a9063e 0x13f407f43db87b6 0x1fd610d82908fe7 0x1362040c05d0101) (w 0x132c24847f7807e 0x139e26684e68923 0x1dda33dc39b0cf5 0xe4c3ed4777807e)) (q (w 0x19e626486788727 0xa26fc4df0005 0x137400144e189c2 0x137628281248007) (w 0x492282c5070249 0x14540ca41258a12 0xa562a78294832b 0x13e2260c5d50981))) (q (q (w 0x17040ca44f98b82 0x13de2d984f6832b 0x143a283c5b90ae5 0x16ec14a45098b72) (w 0xe2d58002852b 0x13d2282c5930a09 0x15ac2af44f58ad6 0x14562b585628a1f)) (q (w 0x154a26fc56b09bd 0x14f4291454f8ad6 0x138629e84e08a47 0x1aea1e3c159078d) (w 0xe6c2b2453d8992 0xe4e26383928aa7 0xa3a11bc049046d 0x1b4412444c78a92)))) (q (q (q (w 0x49c1f6843c8abf 0x16b42b1c42d033e 0x15ae2e984328acb 0x1e422b9c7190fb1) (w 0xf5427845938576 0x148628785208b57 0x1d822d9c0350311 0x14fa2dcc00900d2)) (q (w 0x45c1a245bb8d06 0x1f922e0c3a9074a 0x157c27e45d5857a 0x1aee21385ac8abf) (w 0xbb41748033059d 0x10f40cf842c8ec3 0x684215442d886e 0x9b427147918972))) (q (q (w 0xc2e032830a8fb7 0x3fa3fcc5bb0521 0xa343fdc53f09f6 0xa4433f84968ffb) (w 0x1ffe21b83d10cff 0x12ec1ef819d0381 0x200621384370876 0x1e9a401c5490519)) (q (w 0x16ec14648058d96 0x110c1f884a4900f 0xbb21f8c705069a 0x202601980050556) (w 0x20363f2880b859e 0x12e2407c4210875 0x9bc3c54811863a 0x10ba3c5c45906d6))))))) (q (q (q (q (q (q (w 0x100c20488138336 0x205e00a800a902b 0xdac13787370929 0x2c40f6473788b2) (w 0x124439887b483db 0x2a398c459075e 0x1a0c3c448198fc6 0x105420984f08f13)) (q (w 0x103c20884f08827 0x10463c884b4881f 0x12ea20ac2c31029 0x7dc23c44f183ee) (w 0x100a3c8c4b50976 0xe3414e481585b2 0xc7c399438d8716 0x129240dc7910e67))) (q (q (w 0xac421b481d881a 0xece1d98402903f 0x111422180570605 0xb5c16983f69043) (w 0xb5e22c881c85a7 0x62240ec1ef08f1 0xdc41d048238072 0x209e0f581dc904b)) (q (w 0x96a414c2b30d85 0xc320c2c18501a2 0x161c415c35d00d2 0xb0614d83750582) (w 0x16e22c3c2b30859 0x20b618685b980d6 0x10b2417c2290ff1 0x111a418c29707ba)))) (q (q (q (w 0x20ac1ac483385fa 0x1e4241ac2db1057 0xb341ae4837884e 0xc3400480691073) (w 0xb7c409483b8f26 0x12d2409c4030812 0xadc376483d884e 0x1bb61ad835d05fa)) (q (w 0xce61a083390539 0xd6a41fc41f086d 0x9dc25d4841819e 0x9cc25c4843884a) (w 0x19c0ee484588e6 0xa32423c25704b6 0x5ca424c25f0cea 0xe92284c4dd0a12))) (q (q (w 0x56c21e484b86ee 0x11ee0fb847a909b 0xe92427c1970381 0x9f4096485186c2) (w 0x68425c427d84f6 0x3f604280fc90a7 0xa3242ac0dd04b5 0x10a425b485784d6)) (q (w 0xa7421387e890b3 0x20aa42dc3050e06 0x204e20a88130536 0x217634a83191055) (w 0x217e17482af0fc9 0x20aa430c3190d29 0x66c0c34863857a 0x204e161881290cb))))) (q (q (q (q (w 0x108e14e84230f21 0x219e16386770811 0x155a430c31f10c1 0xb642c24295852a) (w 0x16161bf84b88aaf 0xd7a434c2c705d5 0x10da435c30901be 0xf8c216486d85b6)) (q (w 0xa5c3f5486f853a 0x20a4399829c8fd7 0xb6c2b14871883a 0x21b6436842c8ac7) (w 0xd6a2b1c5630b59 0xc244204307860e 0x20de14d88369083 0x51a0b8c1710ec5))) (q (q (w 0xa6c215414782aa 0x21d615382ec90e7 0x42a43bc4590df1 0x1b3c1254879812e) (w 0x218e1ba88628d9f 0x108a43dc25f0b91 0xabc3b044238dba 0xabc414876090fb)) (q (w 0x148c2aa4829852e 0x11cc24f4523839a 0xea419d86dc90ff 0xc643c948818756) (w 0x2216035830c9107 0x109c25a849d086d 0x221e049810e893b 0xd3a16ec2dd0075)))) (q (q (q (w 0x1940054889816e 0x5fc12d488b8032 0x223e062800a911b 0x97230ac2290c29) (w 0x99414748918302 0x16ee2dd853c9127 0x69a1ebc3d70825 0x2f427048958d22)) (q (w 0x88c42b48978172 0x99c2ef87868447 0xe1c1c1829c8bbf 0x106e16a841a8707) (w 0x215e12d81eb04b9 0x51e00a81b1028d 0x6ea0d8c18104b5 0x10ea44cc7bf0296))) (q (q (w 0x740dd489b835e 0x227e161885c913b 0xd622bdc31f0af5 0x6d2450c35d00d2) (w 0x20fc34648a38316 0x229608a810c907f 0x229e18f831906b5 0x122a454c04905d9)) (q (w 0x22a2455c3b508aa 0xb6c16548ad803a 0x6ea165c409080a 0x962456c899115a) (w 0x134c35441d983b2 0x19fe1e9867e915f 0x26a1e6c3cd0295 0x5640a548b18036)))))) (q (q (q (q (q (w 0x96c03382569167 0x22de0ce843a916b 0x3fa45cc51f034d 0x11e2058c0b10736) (w 0xd6a18ec44d063a 0x161c2b148bb8e06 0x22fe0e58444917b 0x2a460c40b07f1)) (q (w 0x10ea461c0630026 0x12fc2b548c5837a 0x12fc10d86fa8ad7 0x6740f582848df7) (w 0x86c3018200918f 0x2326031800a8c07 0x1f60fc832300f9 0xa4a191c1910ec5))) (q (q (w 0x922149c4bf09ae 0x219420146fd8dfa 0x14941fd47638812 0x9941bf85e690cb) (w 0xf0614f83c09197 0x145a466c2fd0891 0x110a467c26f0d9a 0xa5415148d1875e)) (q (w 0xa8e1e883be852b 0x12da469c1cb03fd 0x1a440d248d583de 0x235e0e582468d23) (w 0x236629f86f703fd 0x1bea23dc4b108f5 0x68421744b184ce 0x58412f877491b7)))) (q (q (q (w 0x35c032811091bb 0x237646e825c91bf 0xc6c1ae48e184b2 0x26a2b8c571061a) (w 0x129a471c0050012 0xc6c18647518ea2 0x239e11485d891cb 0x1dfe0e5877f048d)) (q (w 0x23a621682b105d9 0xa641bd88111175 0x204619f83aa86f7 0x1dd239ac0450e69) (w 0x1de4390416582ca 0x23b61d4805091d7 0xaaa477c2b10555 0x31c08648f1855e))) (q (q (w 0x23d61d7844491e7 0x102247bc3e3086d 0x147247cc40505b6 0x9bc2f548fb826e) (w 0xbce179863891fb 0x23e420288db04b5 0x13a627484c091b7 0x137c28948ff84ce)) (q (w 0x10c087417382e6 0xbc40b49018122 0x22d4017c1b7036a 0x28c28b481784b6) (w 0x11e2051c26f06d6 0x12ec481c4b7064a 0x1d463a88492920b 0xf4483c0430015))))) (q (q (q (q (w 0x6e40bc89069213 0xd7a0bcc1bd036a 0x68412b490b80d6 0x5f43d68207080a) (w 0x24360f88256840f 0x243e0ad81570369 0x9dc21289031085 0x210e13b8846884b)) (q (w 0x12d2154c2a908f1 0xbd431a485390a6 0x244621488c49207 0x1ef60bb87bd04b5) (w 0x2432170c2e10075 0xaa423b490d83d2 0x11de17a878e8553 0x1e3e1b383690be9))) (q (q (w 0x82489c117021d 0xca424b4087810e 0x1ab41664915874e 0x11dc31846ad86be) (w 0x13408844778f62 0xbd431346319192 0x17a41b8864c8c4f 0xc412d43718f1e)) (q (w 0x962326c0d9021a 0x1936326810d1186 0x95a3c7c2df0855 0x60416547b184e6) (w 0x230e0c084088597 0x122a48bc2f50c49 0xa641c74919879e 0xdc4395491b852e)))) (q (q (q (w 0x1cae17a862c86e3 0x1e3e25b878f0971 0xe9a46cc8d90515 0x640dc491d867e) (w 0x6f4096491f8026 0x10ca491c1bf1243 0x8942094925898a 0xc40c542258456)) (q (w 0x55c093890f0372 0xf4c219415782b6 0x107427887a28457 0x11cc13984b689e3) (w 0x24a61f2843c924f 0x3aa495c21b0ff1 0xd42496c54109f2 0x34c1ad492f8576))) (q (q (w 0x225644a828a9263 0xa0a353c16d0d4d 0x24aa140c2810256 0x1a3c2e8428389a6) (w 0xcbc2ec468f875e 0x6d2197c6430c72 0x23a2495c1b90062 0xb3c17548e9852e)) (q (w 0x6cc12e4933852e 0x25c0ea81110367 0xed40a0812c926b 0x24de1bc83a88283) (w 0x1bc0e2845703f1 0x1c1407482490952 0x1be13484f90da2 0x11ea23ac4750539))))))))) (q (q (q (q (q (q (q (q (w 0xb416e4325864a 0xb7600e83cc805b 0x1e1a1e6c6db00a1 0x130c29d447b8992) (w 0x131626285168a77 0x1ac21cec39d01fd 0x130c111439b8736 0x145e1cb88ae8447)) (q (w 0x8aa212c12b0849 0x130c39b47878996 0x1e1626187848e6f 0x1e2a2eac2970ba9) (w 0x13240c6478b8986 0x28e26880a2831b 0x1f323ffc4cf0ffd 0x132c16b47cd899e))) (q (q (w 0x132e26485de85af 0x164a2efc4d10fe9 0x13243c445938732 0x1fd626488fe8f13) (w 0x172233fc4d10cfd 0x66c21548af84ca 0x2076227881c91ff 0x24e601b8357059d)) (q (w 0x179249dc26f0319 0x66c0c545e585ea 0x52249ec1b51256 0x231249fc1290912) (w 0x31443c49418342 0x2516049810a9287 0x10142018039030d 0xe40cb8186928f)))) (q (q (q (w 0x21d21d9c7170766 0x8443834717808a 0xe4402486990072 0x11c020800a8423) (w 0x252e023874c9293 0x10be20288f9085d 0x84a4a6c27f0971 0x19124a7c1450132)) (q (w 0xff24a8c64108b2 0xb0c3f149538576 0x255e214843a92ab 0x10ea4acc06101c9) (w 0xf1c176495b8f66 0x16cc12c43c78372 0x257620e843a8b67 0x21624afc3e70879))) (q (q (w 0xa5242cc4290552 0xcb41124295865a 0x25860c08404844b 0x199a4b1c1cf0259) (w 0x1422333c66b08b2 0xe92014c0290322 0x6bc17541918d1a 0x37c48582588a13)) (q (w 0x2596069835c9217 0x97412d827512c5 0x1cbc2ca892492cf 0x25a61a283a4924b) (w 0x1e3c482887308f1 0x25ae319869e90e7 0x25b6439819f1209 0x25be217819f0809))))) (q (q (q (q (w 0x130e26185bf0a75 0x1f922dfc0df005d 0xe8c24f49718586 0x72c1004325864a) (w 0x25d6139825892e7 0xd7a4bbc1150755 0xa2a2cdc0db0b36 0x147c35946e78dce)) (q (w 0xe6c05785e892f3 0x219435945e981fe 0x14940d446b382da 0x18741d7813707ee) (w 0x1496359861f0c12 0x192230ec16d0f8d 0xaec323461f875e 0x5840da46498c52))) (q (q (w 0x2142ec47c7825e 0x540c581b6810b 0x2143064865800a 0x25e64bc84c0810b) (w 0x1e1a07ec0af01f9 0x86c146479b8f36 0x924012817492f7 0x16142f3497d848e)) (q (w 0x20422c2c6450c6e 0x13243ee4811822e 0x13242dd47dd8a7a 0x134426786688b77) (w 0x260610e87f892ff 0x260e02881170de1 0xd424c2c1170d89 0x4fc0dc46cf8d9e)))) (q (q (q (w 0x1c8427d86b0827f 0x45431b853f0bf2 0xabc1d5837908f6 0x1324255498785d2) (w 0x171c2a4847a9313 0x261c2f382691312 0xe941b0881f0816 0x9a6174829d055e)) (q (w 0x22240f2831500e9 0x1b4438c80e90492 0x27c27e804f09f2 0x10408d85e90016) (w 0xae431282eb0fc6 0x30439082b70576 0x1d607385f90c6e 0x15a42f4c69d0735))) (q (q (w 0x18dc060807506a2 0x18f40b686010bf2 0x1e9203ac3610e42 0x92423f86410396) (w 0x3041cd84fd0da2 0x18fa1a8c5f90c6e 0x18f4322842d098a 0x79418a85aa8ad3)) (q (w 0xd442f3864301d2 0xd3c1de85690712 0x5a41fa83a506c2 0x1c142ad824b0492) (w 0x13fc27c86d10e32 0xabc31d839b09fa 0x1d8414f82b1054a 0x1c8415d82b90c4a)))))) (q (q (q (q (q (w 0x18f42fc86370182 0xbec31c40e9852e 0xae63bc810a83cb 0xc560498049021d) (w 0x1f6a1a8c36d0a9d 0x1b64086436d84d6 0x15a6326810a87eb 0x16ae39088130de1)) (q (w 0xd42326c2c90811 0x1c04146435186de 0x25f4090813a86df 0x25cc0e588d3001e) (w 0x18fa090c6890dee 0x254445f46d983ca 0xc441a147db8c82 0x1edc1fc43438692))) (q (q (w 0x2226380853c8693 0x135245fc3970f11 0xbac37840bd817a 0x14fc057873892fb) (w 0xeac08c828d0bce 0x1c042dd47398f06 0x26261bc85e6930f 0x1afc05680af06ba)) (q (w 0x261c37887210586 0x5842fc88bf0c72 0x261e23f87010c7a 0x18344c3877f0c81) (w 0x1dfe0b082670992 0x179c4c3c1190751 0xe5c403498b86c2 0x10b4159859e872f)))) (q (q (q (w 0xc142ea829d04d2 0x128440386f10e42 0x99c2fc83970c72 0xb442aa459f8992) (w 0x4e4397889707f6 0x25ec14986bf0a7e 0x175439c85d9010a 0x118c2dd86f10e42)) (q (w 0x18fc20683d30ea2 0x18e41f7860d0b3e 0x132413385f9072e 0xc4095818a85a3) (w 0x159414c88e908fa 0x201c37887210baa 0x186426482670942 0x10341e987508063))) (q (q (w 0x115422b80310c7e 0x1dbc1da870105a2 0x10fc242847f0e92 0xfbc0b082670992) (w 0x38a018c6190efe 0xd744508119006a 0x14439082b711da 0x13143fa83fb06c2)) (q (w 0x16f429b87b7081a 0x58413382470d12 0x23dc3f240e38c32 0xfe437882b70816) (w 0x12043ca87f507fa 0x222424680e30c7e 0x1edc29f897b0bb2 0x72c12385370d12))))) (q (q (q (q (w 0x5843bf80310c82 0x186413384c90c1a 0x16b440f82ec8063 0x1f9414c826881c7) (w 0xb46023800a84d3 0xb0c184894912f9 0x79223ec6f10e42 0x1443c44537867e)) (q (w 0xd8420587dc8b3f 0x11f41618695080e 0x1c042dd86f10e42 0x101e31e826708fe) (w 0x137c28685130241 0x3c0448121804a 0x7fc4b982470492 0x1d4c0e586f70d12))) (q (q (w 0x922044c2670992 0x1a0c07cc97301f2 0x99c26486f70d12 0x13243a986410396) (w 0xb0c390447d84ce 0x2242fc45138de2 0x17e2044c60d0c82 0x12aa2ddc60d08fa)) (q (w 0x13b42de80af1316 0x167c2ec85130d06 0x102420585bb0436 0x99c26483b7080a) (w 0x19040e5863d0bf2 0x1c0404446958c1a 0x101c34a83bb0902 0x115c22a40898346)))) (q (q (q (w 0xe941b08355031a 0x1594134842d0566 0xed413384a10baa 0xbb416282d0880f) (w 0x175414e82af10be 0xe941b087dc8d2b 0x1f4418483050d2a 0x10341e9875108ae)) (q (w 0x132432184070c7e 0x101e31d83ef04ce 0x201c378872108fe 0x99c26483970c72) (w 0x11fc38046bf8bf2 0x129a35fc6bf0e73 0x121435f46cd8d9a 0x157418146bf8112))) (q (q (w 0x1114224850508be 0x1d9c0b480b90182 0x13243ec87f509da 0xdcc437445f84ce) (w 0x224a2aec3a50baa 0xd842f384c50d96 0x18fc1d583a50232 0x1bc4390833f0aba)) (q (w 0x86c2ec845f00a2 0x11f43808219042e 0x1324250863b075e 0x72c1f785f904ce) (w 0x3e222fc60d0c82 0x1d4c0e586f70d12 0x120438040f9900e 0x1afc22f85bb08fb))))))) (q (q (q (q (q (q (w 0xc630c80310112 0x92429c84eb0735 0x22943ad40898182 0x1efc16e445f815a) (w 0x117c12581610376 0x20c05687068a73 0x1bdc34489730492 0x3c090455d8396)) (q (w 0x234c124824700a6 0x14fc37b868912e6 0x14e2090c1cb051a 0x14402488a90af2) (w 0xa3429f86890d06 0x22b229cc2670992 0x1afe22f824b02c2 0x1a243418051080e))) (q (q (w 0x11fc02482670992 0x13243a985390c7a 0x101e30c803104ce 0xeb424782e30779) (w 0x115c20584550ffe 0xd6c1b0818d0956 0xf400586f50612 0x19cc21f876f0086)) (q (w 0x14fc34185410e0a 0x1552171c4c9051a 0x65420b8021065a 0x4cc27084d509ba) (w 0x44404182930272 0x15040568245016a 0x1324146854309ee 0x860e481c704ce)))) (q (q (q (w 0xca437c845700f9 0x35c0378361074a 0x5540de8111025a 0x5840dd81b70f82) (w 0x179c14080210496 0x260c08a85d90472 0x10fc3b7847f0942 0xb8c02885410d12)) (q (w 0xa3429f86830142 0x18ec20386250992 0x183430c82670062 0x1f04056851a8043) (w 0x442037c10f021a 0x8041248083015a 0x1894171806f0042 0x1a0c05086890dee))) (q (q (w 0x1324133828d0a7e 0x183431d86190062 0x101c312872d080e 0xd601a800a8043) (w 0x422010c7390041 0x82037c08d018a 0x21442554021890a 0xb04202868d0816)) (q (w 0x1ab41d788cc80fb 0x1f424540b58c7a 0x584088803d016a 0x1440508083015a) (w 0x1c144b98249048e 0x1a243a286830aba 0xa3429f85410dee 0x19040e582670992))))) (q (q (q (q (w 0x1f61db863b0c1a 0x17643c4881100a1 0x183430c807d0436 0x42619f82f2816b) (w 0x186403e80b50e01 0x91c34587da80fb 0x150434487450e0a 0x1324090828d0a7e)) (q (w 0x16bc32081cb04ce 0x68c3ac821d0942 0x1834010807d0776 0x1afa010c0310c32) (w 0x1a0c02880a10092 0x247c01a40318d12 0x130201ac061036e 0x1f1c10140618bd2))) (q (q (w 0x13fc36886c90496 0xa6c431407d89fa 0x48617b8624816b 0x14423f832f0d0d) (w 0x65610d85608273 0x1d520e3c3dd0879 0x9162f38239815e 0xa0630c81190b3d)) (q (w 0x2144bd84b10ce9 0x99c264860d0bb2 0xa4c14082448527 0x99c2648021038a) (w 0x1862122c6190bf2 0x24dc31c4281917e 0x2bc31b85e70502 0x14fc34482490182)))) (q (q (q (w 0x132401081c5051e 0x17e4122861904ce 0x43401e88c8848b 0x167a140c9010216) (w 0x2b43aa4293873e 0x840e281170502 0x91430c82670992 0x12ac0c981748503)) (q (w 0xd6c356836107de 0x10c01e800b00d6 0xc08887070a22 0x7fc100800f0106) (w 0x68c2f3875b0166 0xe01280ad038a 0x43403180430135 0x2b400181150216))) (q (q (w 0x1a243828249048e 0xa3429f85410dee 0x18e414085d90436 0x840e2860d0526) (w 0x91430c82670992 0x860df84f28007 0x190a059c64504fa 0x7e411881759302)) (q (w 0x6fc096846f00f6 0x183405984f3037a 0x1ee26980030c8a 0x190c380845702dd) (w 0x7e63f484b50872 0x4b2122c4d310f5 0x11bc213829d12be 0x191425c84bb08da)))))) (q (q (q (q (q (w 0x12140a542818006 0xc2c05342938252 0x4b40a0815708aa 0x107449e88650526) (w 0x3bc280843b095a 0xa041bf838b071a 0x914001864512ae 0x464028863900f6)) (q (w 0x3be08c863909e6 0x50617d86db0c71 0x9f40df82458c7e 0x1c8403d86388503) (w 0x11bc25c837f0712 0x19140de81bf025a 0x191414082450006 0x1e0c1d3407b8006))) (q (q (w 0x1c0426783970c72 0x10ec213847f0ede 0xc322843f0bf2 0x12cc21d424584be) (w 0xc32282450503 0xc0a08644848b 0x1ec12281418c7e 0x1dc04e424581de)) (q (w 0x140443280a90156 0xa74096893d02ae 0x11b42378427083a 0x19144ab84b90976) (w 0x22cc21e40778006 0x107449e8865038e 0x255c03b838d0876 0x9140a080030c8a)))) (q (q (q (w 0x1d203bc0ef00f6 0x12e425b8769083a 0x6f408e812d08de 0xe9203ac5e704ca) (w 0x1ee25a84270f06 0x133c4c0409d88de 0xddc390876f0157 0x70c21f811d013a)) (q (w 0x2760ce827f0252 0x18dc39080e90d9d 0x1da41b086dd083a 0x4b423784b9096e) (w 0x6f40df8075023a 0x17e42f380af04ca 0x3a6242863a80eb 0x102c321843307a6))) (q (q (w 0x134425c84bb08d6 0x13e405780ea81df 0xd8407541418a82 0x151427c85d301de) (w 0x18fc268828f0a82 0x1914306809d00ea 0x179c05782650006 0x1d630c85f900ee)) (q (w 0x14431c84d3115d 0x191403a86db013b 0x186403b85e70006 0x1ec257843a80eb) (w 0x47414080030c8a 0x47203dc0030c8a 0xb5419840ef80ee 0x124c1028433062e))))) (q (q (q (q (w 0x11fc3b783d30e02 0x19f42e984850c76 0xe7c14785430a8a 0x1ec31f84d101de) (w 0x99403a809f087e 0x1ee30c80770bce 0x12e42a4846b06dd 0x18e426980510982)) (q (w 0x47600a88b281df 0x10ec1e3841d127a 0x71e242847f087a 0xa3c102c4cf0edd) (w 0x18941ce84fb0a7e 0xc322843f038e 0x124c3e58432838f 0x11fc3b783d30e02))) (q (q (w 0x19f42e984850c76 0x134414785430a8a 0x10fc03d81c70c7e 0x2bc13280030c8a) (w 0x18642fc80770bce 0x1ce43fe407580ea 0x18642f380af04ca 0x1b6c31c84d300a2)) (q (w 0x17e403b80030c8a 0x2cc31c407580ea 0x11ac273864280ef 0x1de03b84b908ae) (w 0x19f433d863706fe 0xa4429f854309f6 0x86c322863909a6 0x124c3ce843280f7)))) (q (q (q (w 0x121431d80b387a6 0x19f42e984d10c86 0x150c2a2863f08fe 0x97c13e8289037e) (w 0x71e1c4860d0436 0x150c33e85b10929 0x11ac32184cf0522 0xe240e384b908ae)) (q (w 0x183410d864500f6 0x14fc27d80fa80f7 0x179c13280af0512 0x183410d85f900f6) (w 0x134c028884880f7 0xcbc34241c78c72 0x14422b846b0c86 0x12e41b08138848b))) (q (q (w 0x18e426981c7048a 0x86c04280030c8a 0x6e209cc60d0bb2 0x1a0c378892b05a2) (w 0x18dc4208203025e 0x14fc27d86f70cf6 0x86c2fc8085051a 0x190a0e3c60d0bb2)) (q (w 0x71c267820388fe 0x17e4042807b04be 0x19141c486190bb2 0x56449e42458006) (w 0x255c20e843d025a 0x152a0acc3890976 0xe92120c5030482 0x1c8424288410d2a)))))))) (q (q (q (q (q (q (q (w 0x133c0e382410de2 0x12e4235846d0c86 0x191409c8389048a 0x21403d860d0436) (w 0xc03a85d90bf2 0x86c03e41398c32 0x179c13280af01f6 0x1764042807b0272)) (q (w 0xc306861900ea 0x257c14e40758bf2 0x1f61c4898680f7 0x3ea09cc119074d) (w 0x109c34640fb815a 0x18e426985c8838f 0x2474321424180a2 0x90603e8240848b))) (q (q (w 0x4b2149c31308d1 0x11cc25d819f0042 0x13ac321839b0b0a 0x18e426985171302) (w 0x39c306864500a2 0x17e4322807d04be 0x39e03e80508043 0x8632280210481)) (q (w 0x9f425783e50871 0x8cc1f2849e8483 0x18e4321863f067e 0x172426984cf09a2) (w 0x8cc13e84b88467 0x11cc12081588467 0x134431c86430c7e 0x8cc2e484d3099e)))) (q (q (q (w 0xc322802101ce 0x5d430642338c32 0x1004067802e82eb 0x18431b835906b6) (w 0x5d424687950c7a 0x1d9c222844705fa 0x12e422b84bb0fb2 0x97c30686410396)) (q (w 0x18fc2398158805f 0x133c26886390c86 0x191425c802f09a6 0xbe12f86190006) (w 0x8ca030c12f03fd 0x18640738021005e 0x1d42fc80030c8a 0x72c11c85f88043))) (q (q (w 0xbe132860d0c82 0x18e4321833f0749 0xbc073c4d3099e 0x186403a80210bce) (w 0xa343ab87fa8043 0x1aba0acc0af0e02 0x11ac3f484b90342 0x8cc2f3802f02b2)) (q (w 0x840e285f90c8a 0x4e20acc6190006 0x39c0ac4139867e 0x3d417084bc81cf) (w 0x19c02e812b03de 0x1760ef81db0012 0x174033c44f0971 0x39c12f82650bce))))) (q (q (q (q (w 0xc32286190042 0x72c03a86408043 0x1763068619038a 0x17e404286fb0329) (w 0x20ca073c5d90c1a 0x1da40acc35b08ae 0x1914033807482eb 0x17401080e704be)) (q (w 0x3ec1ad40678006 0xbf42fc867b0c6e 0x1d9c25c8457088e 0x25cc296852709d6) (w 0x39c12f80670c82 0x842ec80850436 0xc322860d0c32 0x18da010c05d0bf2))) (q (q (w 0x19e2fc837f0112 0x6fc1f1887f0259 0x18fc36e833f037a 0x134410a87010c72) (w 0x1d6147828909a6 0x22602883770e41 0x1b74073c3e30879 0x134431c86430c7e)) (q (w 0x1d414784d3099e 0x17e403385e70282 0x3043fd406786c2 0xe8417f833280eb) (w 0x13ec38c856d069e 0x11fc32086b109fa 0x87410c81250a2a 0x30404f860d0e02)))) (q (q (q (w 0x134c03a829109a6 0xdfc1c486370c72 0x98c13282610bce 0x2241b085f900ce) (w 0x134c03a829080cf 0xdfc1c486370c72 0x157c07e40758436 0x1d42f38265015e)) (q (w 0x8404480670bb2 0x1914306861900ba 0x1302010c5f90006 0x19140108113079a) (w 0x18e202ec4c70006 0x19f42e5864500ee 0x14434140678a86 0x86c146853f0b96))) (q (q (w 0x84306805d0bb2 0x434046855080bb 0x172c31c40758216 0x24041fa407789a6) (w 0x1dc02e406f80de 0xf4447405d8042 0x44c480806f00ea 0xa42046c02100df)) (q (w 0x1dc2ec821b00ce 0x314063890680cf 0x14408a810b021e 0x19044b980830982) (w 0x14fc2a486f700ce 0x176410d80770522 0x43c01a810c80cf 0x1441418638806b)))))) (q (q (q (q (q (w 0x3144834077822a 0x1f8204fc10b021e 0x16407940c38186 0xf4005809f018a) (w 0x19c03b80350086 0xc306808d0bb2 0x186402e825f0042 0x16645785e6806b)) (q (w 0x27202ec619006a 0x179c30c8021022e 0x23b402e4067806a 0x2360df863e80ef) (w 0x18e204ec06700ed 0x27426984cf048a 0x238c166406780ce 0x5c204ec35d0222))) (q (q (w 0x92c00681c902d2 0x27405686f50492 0x242434a83d50c4a 0xc41948309092e) (w 0x18f43e883a50632 0x1074213805d023e 0x190c205822b0c7e 0x121423f84b50c76)) (q (w 0x1a2401080030c8a 0x174c2a1867d0a7e 0x183410d82890a8a 0x179c13280670bb2) (w 0x7ac0fb81e10c32 0xc60ce803504fe 0xf416d841d0599 0x44425a835d0386)))) (q (q (q (w 0x25cc056875b0106 0xc432087c50aba 0x67413f812903ee 0x1bdc01080030c8a) (w 0x86c144853f0d12 0x99403385d90c1a 0xc630c80350bce 0x190c096822b0119)) (q (w 0x11ac237840b033e 0x121425c84bb0c76 0x1d6c0ba805080bb 0x72c3e284c1015a) (w 0x1914018805d0c82 0x1d1434485490006 0xa242a285d30a7e 0x19c2ec860d0436))) (q (q (w 0x186401a85e704ca 0x2b4376875a8063 0x18ec32087c5075e 0x1cbc344848108fe) (w 0x176278863d0e8a 0x4b2046c1c70749 0x18fc0de81bf00ba 0x99426784d10c86)) (q (w 0x4c3ae405d8bce 0x1d6c085810d06b6 0xc403b409d815a 0x14fc001864500ba) (w 0x1764306821b0512 0xd42f3826500ce 0x1442e440318c32 0x179c1328021022e))))) (q (q (q (q (w 0x52a02ec619006a 0x24f4432827f0252 0x19140fc841d0342 0x19e01880350006) (w 0x19c31f80b30405 0xc32284850c76 0x15142e985430cfa 0x1742ec821b051a)) (q (w 0xd42f382650c1a 0x1f1c12340778c32 0x1dc32081cb11a6 0xa3429f86f70d12) (w 0x183402e85d90436 0x186401a85e704ca 0x15241b7405d8062 0x99403385b708fe))) (q (q (w 0x121430c80350bce 0x19f448a81e480cf 0x1c041e9828d0a86 0x19c31f847f0c86) (w 0x179c13284850c76 0x19e02e8619006a 0x1d405683cd09d9 0x1e8427640759202)) (q (w 0x1d42ec809d0436 0x17403386410396 0x8400186450c1a 0x186401a85e704ca) (w 0xca41d280ee80bb 0x11ac32187010df2 0xc32284b908ae 0x186401a85e704ca)))) (q (q (q (w 0x2b40ba406780ba 0x15743e280510142 0x14fc34487450d06 0x12e203bc1cb051a) (w 0x2b43ad874302b2 0x14204ec4ed0b9e 0x176404e8075022e 0x19040e580770436)) (q (w 0x1914306805d00ce 0x179c13280210006 0x10ea01ac619006a 0x18e4321863f011a) (w 0x191426984cf09a2 0xc601a80310006 0x22a440f83c30b59 0x18e417a84370c4a))) (q (q (w 0xe2402887f8806b 0x183403785d90436 0xc32280210062 0x6ec01c878c80bb) (w 0x191401a82dd083a 0xbd431280490006 0x235a01ac0210c72 0xd40dd876d02c2)) (q (w 0x12445482eb05ba 0x18340df82f50c4a 0xa3c29f86890042 0x1742f382650c72) (w 0xd631c84f30c32 0xddc3ad892d1125 0xd840018645006a 0x1742f382650062))))))) (q (q (q (q (q (w 0xf1445940358c32 0x10a449e843d10ca 0xbec31f843b083a 0xd400186450c72) (w 0x1c24050868280cf 0x14fc344824b02c2 0x19c1bb875b051a 0x8400186450e02)) (q (w 0x1742f382650062 0x1db201ac0350c32 0x1d629f86890f8a 0x1d6c2f38265051e) (w 0x17401a806706ee 0xc322860d0c32 0x1d414440358062 0x261413285d90436))) (q (q (w 0x1b741bb85e70eb6 0x133c31c86430712 0x183430c803509a6 0xc401080030c8a) (w 0x863c486448007 0x14fc31d86810d55 0x1c042dd828d090a 0xc613384c90c1a)) (q (w 0x1d6201ac0210c31 0x1a040d4805d826e 0xc4246847b0a7e 0xc300860d0c32) (w 0xf641df40318c8a 0x1864028802080cf 0x99c26486e68043 0x5ac2704075826e)))) (q (q (q (w 0x91c09a80530aee 0x234c4b987c50762 0x3a432087db0396 0x14fc37b86890e8a) (w 0x1c041f780750a7a 0x180432282670c86 0x1de30c860d0006 0x23629e86a70a7d)) (q (w 0x180438080770c7a 0x1de30c80030c8a 0x27610d88110bb1 0x225203ac64500ea) (w 0x111204fc2670992 0x15dc09283b108c2 0x4c402984e109be 0x72c4698973026a))) (q (q (w 0x58c23f86410f8a 0x1a243a2809f02d6 0x183429e853f0dee 0x1d404e83ef04ce) (w 0x23203ac6450c1a 0x1dc03a863d013a 0x180430680310042 0xc630c86450006)) (q (w 0x7fa03ac0850ac1 0x2f203bc21f0262 0x90c07f408d8172 0x4d40988070813b) (w 0x13a2038c16302d6 0x1a341d5409f82da 0x2e61d483750167 0x2ce1d483870165))))) (q (q (q (q (w 0x18e426980510a39 0x180430680bd826e 0x14440340c58006 0x31e380863909a6) (w 0x3be22282930891 0x138c28385a90762 0xa2c10c821709ba 0x1d9c2a4824702c6)) (q (w 0x27c3ec84c10da2 0x186423f86410396 0x128400186010c1a 0x18e426980510062) (w 0x27e06280c7091a 0x14bc35c823f0355 0x134c09b84c10a3e 0x27c32180e9018b))) (q (q (w 0xc30080510c72 0x30a063c6190c1a 0x15418184df02d6 0x1d9c222844908b6) (w 0xfea061c50f0fb2 0x137c01385df0836 0x1f8404680530116 0x164406183b102da)) (q (w 0x137427184f50a0e 0x234c03b8135024a 0x152c3e485490a5e 0x19040e587d90982) (w 0x180430680c5018e 0x14401884a10006 0x984131863909a6 0x1c043218619013e)))) (w 0x4f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,12483739823),(16,16913268922),(19,136354475753654),(20,22669609881788658368208936),(22,13624508557),(23,8929043873677613424669),(24,16912957622),(26,16912957534),(40,1835103),(44,85770497671227),(46,65974389039143),(48,1396207697464320050),(51,891425031574052344718489354278),(55,96217939026073),(56,2176963526717933445159),(57,1117016416404635800),(58,55011733026033190142623775),(61,1085484072120484009),(62,139103321694361),(64,116560246309013),(66,100065758928919),(67,5679292589441038801361746496929799),(68,139103053267039),(70,1751932692720738310),(78,10551960982065900773407),(80,14631419999),(81,4612194984015260221469),(85,8120942647),(88,157236269932573),(89,136904298463389),(90,1089994819580321997),(92,136904298946720),(94,123152214974511),(113,9150670557827942703246),(115,136905372541104),(119,921139219441970303187357696050),(120,932333094467453063),(124,38689869249053503781265439),(132,1121515614495449167),(142,1049465169229701263),(144,1687665),(146,222104838832168),(156,1121520017038614681),(159,792729753027199111),(163,100067437764751),(171,1053944579802652841),(175,623996742093032377855052742828),(178,576493740806742027),(179,32340684347767820887670790),(183,13873000952519625441336),(185,17531121683048928624328710),(188,8892118868581690892434),(194,1058449279075721355),(198,563013731270230072),(200,136904298954956),(216,1058449279075868826),(217,6899884020519520125071),(236,1094478076094660755),(242,1835121),(246,576512435457089565),(258,1056882),(259,1058448729185902765),(260,101716705263788),(261,846779546565034131),(264,932345739924988043),(273,175930250043445),(274,37783396483989686670794777),(277,13577380165530571079783),(283,70729798241776068778418319),(285,25300820024),(308,596756620472148324134830448699),(320,1139543211708489904),(321,53332622630937),(330,36573289915110209976737798),(337,1612416766616289318),(340,9150688575525389566132),(348,824246703410593930),(352,1090000317541212365),(357,71032730812578761746538634),(361,1630361895557636173),(363,114852565094406983399596124),(366,109413622153383),(370,576512434652135494),(387,990912328840200339),(394,7637776301465569321113),(398,136355885244596),(401,18438037404183536125165574),(402,616567288136508743590943850657),(407,136354475475033),(412,136903761952921),(417,427893097461547026),(420,1914089222441812010),(424,222659494027357),(438,224858516987944),(440,1135030266030686301),(445,1139531116543705242),(449,123709890822301),(454,139103053611165),(456,113813010899103),(457,68725987041368),(458,129207784136843),(473,73450951463264431780536494),(480,1612398074918617126),(486,139098959585375),(491,37783396483989687744757812),(493,136905372827879),(504,4650209049288385189583074884517069763633700946),(505,1892472),(519,4612176969616280944680),(520,9335151511563212128460),(521,4612194985114302054440),(522,76171182131347190535807180),(525,1639378441600868396),(529,76473708765686172778922184),(530,9335169527061300076717),(534,1135039612953886924),(535,9298240006267967209642),(559,8302016705308769345563),(570,1139545409590984885),(571,16107962574),(573,21475860539),(574,15503638585),(584,13872496542763753201752),(590,9335174030110165246157),(608,28992077918),(609,4612231017210527318076),(610,14020088508102268911676),(613,68723436503066),(618,213856219643910),(619,136349642858551),(620,932332543839166602),(621,914289554805350442),(622,213308745809960),(623,222652312666118),(624,224851335921670),(625,224853617901608),(626,932333094467477639),(629,3514655),(631,113643491664804369251631160),(632,1139543212648267957),(635,3449113),(636,3416349),(640,132505715417264),(641,576512431430516758),(642,220455571390504),(644,932356185419800747),(645,990912325216264334),(649,129206240657503),(652,132506990731465),(655,3547439),(656,2777395),(657,25390246378244885212192786),(658,599232499111760404161665515567),(660,932353986195079302),(663,3547447),(664,1117005962520502327),(665,123709823819987),(666,15101239507),(667,136903761535089),(669,14020088512500852293692),(676,3547457),(677,4722789852024635015190),(678,1094477526070542490),(679,27179778124),(681,3394610777814538117142),(682,27381104716),(683,121510599155912),(684,238052656480285),(685,3449191),(689,76171477306278366437531848),(690,76171477306278366437540040),(691,3514715),(692,846779545021571226),(693,1914091971288039519),(695,3514721),(696,73148092670419289255329931),(697,23287824478),(700,129207314800782),(701,1013431426891849928),(702,3481959),(705,1634877041063854184),(707,9298244509317235048649),(708,21476384896),(713,4722848418613416312911),(715,37783396483988588098945080),(716,3023169),(717,986403777853776011),(718,25569525816),(720,131953543487656),(725,76171255940846431782551647),(726,1117025214578606280),(729,70729097265498520043225259),(732,1053958323832209555),(735,8080516174183870578843),(736,9150598491436603736223),(740,8590704700),(741,123709823377565),(742,4722929496601989464156),(743,28186771550),(744,28455207006),(745,3481969),(746,126458535731405),(751,175929444196377),(752,1135002774078464046),(754,113260167438364),(767,136350046101534),(769,427872204525608982),(778,1116992766971658265),(781,123157785616442),(782,32644945066126123295170586),(783,8486484121854260568154),(787,119860592648282),(792,62266284428245547189616774),(793,129207784038539),(804,8265123242997524987979),(806,1058470171944239243),(819,9298249016208954138736),(825,3383655),(827,113813010866315),(828,8389378077),(830,3449209),(831,544997684231733304),(832,3383599),(833,27717009502),(835,576514084926357592),(836,3383611),(838,136904298930380),(839,38689869460746878073749542),(840,176474770718758),(841,576491541783461926),(843,21475614776),(844,13892804747),(845,120960977592459),(846,3547423),(847,1058448728514674830),(848,1360143716006092842),(849,102814672461867),(850,113812742398087),(852,28723642462),(854,8634062630277010899082),(857,486447588594638895),(858,2039910),(859,1094477525801844870),(860,1396182408629731366),(861,9335169526511208865992),(862,139104596893867),(864,4722636731286638968874),(865,139104396075240),(866,123708548317337),(867,123155906568222),(870,576529479565672508),(871,232760536037143348928926007322),(872,3416379),(873,173179389861914),(874,123159933100122),(875,102814874558598),(876,1966304),(877,139103321718937),(878,139103322218696),(879,123709890977992),(880,14630510671),(881,139103322202272),(882,3481903),(883,576493741410738214),(884,932332543839166598),(885,1117027414004408500),(887,3023159),(888,13825720415),(889,986375739971616902),(891,3383607),(892,544999332492312632),(894,18136064262251954405949466),(895,16643465271),(896,16644489273),(897,139103053766856),(898,3416445),(899,932341340804694166),(901,26038927436),(902,1013412731167121555),(903,986391133402873998),(904,102815008776326),(905,1058448728581857446),(906,788217356300238987),(907,113812943659143),(908,3416411),(909,139103322177736),(910,2031745),(911,16644833409),(912,14631026783),(913,138548934582331),(914,1035930179346415677),(915,1914089222441615402),(916,8634085096041432768608),(917,128656685744225),(919,3383659),(920,309521584070648513799190675530),(921,139104060383445),(922,127007485845639),(923,37783396492986990253768733),(924,16308944953),(925,52230560800806),(926,463922992180027439),(927,27649900600),(928,20871905336),(929,3449203),(930,3383667),(931,16174678125),(932,933990),(933,623996742093032377854448730280),(934,113809588076679),(935,102816753819802),(939,3505147117172510924826),(940,983142),(941,119857236893723),(943,129207314800838),(944,1053962173465329862),(945,8670987639222433071242),(946,34760565381055563587575855),(947,3416435),(948,1139544861244612796),(949,990912328639144095),(950,2039922),(952,1499250),(953,933942),(954,70372771094570),(955,120410416078987),(956,100615985488010),(957,113810661818503),(958,427872754617073686),(960,6973675491067398676618),(961,123709622419609),(962,4612231017210527285304),(963,1657391190910009447),(965,563016481593057309),(966,8633913992245169733770),(967,9335151511563211866284),(968,9335169527061367455956),(969,8634067138824709456076),(970,8053940323),(971,1139543212648317098),(972,1666466560019808306),(973,4722911480554212614200),(974,139102985822317),(975,96216797241383),(977,1139544862318485724),(978,2039862),(979,175930249510941),(980,932356184345927835),(981,2040035),(982,1859767),(983,1139531116342493384),(984,1139513522210095274),(985,1135037413930541228),(986,13356005721448725102666),(987,3481963),(988,32644945174212514352021530),(989,139104060407989),(990,842269349196808334),(992,8486322025257252348046),(993,136905372786864),(994,11585073225236054728730),(996,3416427),(998,21475827737),(999,1135039612953886941),(1001,134702725243050),(1002,932353986195153054),(1003,1035925232752582790),(1004,27918336094),(1006,4612172457768705810488),(1007,123709554942105),(1009,13893189767),(1010,126457730384072),(1011,13208413754460270772294),(1013,129208052998349),(1014,1058472370498035912),(1015,8707921672962785788108),(1016,15101239456),(1017,228704727064602),(1019,113810124980367),(1020,8590704696),(1023,1085497260689260600),(1024,9335137995815588044974),(1025,238052857839672),(1026,209465354158109),(1028,1035941727373426827),(1029,70730646931628245026169032),(1030,8634112174271026004168),(1031,132506923172013),(1032,136904298455193),(1033,76171255940846431783051471),(1034,1062978719844114637),(1035,846779546095444138),(1036,113813010661514),(1037,9335169527061367455961),(1038,136355885252787),(1039,132506990485703),(1040,111838108835827811588194388),(1041,1053953924913266859),(1042,106390195055573523063570461),(1043,1089975025887764626),(1044,9335137988668561154249),(1045,1089992070801293514),(1046,8929278090550621724846),(1047,70376865120281),(1048,1135039612953878729),(1050,8929291605748087423181),(1051,9335169527061703000269),(1052,70730278001249820706291850),(1053,73148646153823889913397452),(1054,1139544862318362829),(1055,9187564045425740357849),(1056,1094495670428213395),(1057,76473487157030168680571050),(1058,1139547609687875765),(1059,8929070911221921120426),(1061,139103322202328),(1062,132506721919145),(1063,97318457401512),(1064,15101263965),(1065,139104597278893),(1066,986391685037899935),(1067,102816485294234),(1068,76473708765689468830515373),(1069,76473745663681217957617864),(1070,73148683047312037668053194),(1071,126458401513674),(1072,1058466323519676623),(1075,129207784562827),(1076,129206508961931),(1077,1094495119531794579),(1078,1135039612953886923),(1079,9298280541963685626060),(1080,1139543212648243404),(1081,626472622208523650349258932396),(1082,113812943519879),(1083,4612231017210124402744),(1084,824246703410593939),(1085,12684623966),(1086,8634058130525741744329),(1088,139104932864160),(1089,70730278001255868624650444),(1090,133055135768755),(1091,824246703410585742),(1093,116009685147786),(1094,846779546028163211),(1096,1058448728716075162),(1098,576493741410738218),(1100,8486322025257252274310),(1101,1085497264313819279),(1102,896312544523829383),(1103,8929282598548832723151),(1104,120960977551507),(1105,70729023428980979902234762),(1107,120411087610010),(1108,113812742463647),(1109,74962403881183749829214386),(1112,896316391606640786),(1114,103366643761299),(1115,132506990387373),(1116,29058523178),(1117,1139531116342476954),(1118,623996742093032377857200455883),(1120,1630433364417462314),(1121,1058470170803527855),(1122,132506990272685),(1123,1135011021960126620),(1124,98416425255046),(1125,1139532216456945723),(1127,4722929494952654897181),(1128,13651113095330943262802),(1129,11437499272096421175334),(1130,1139540460714762419),(1132,4722636729637304418342),(1133,76171182131347188388020378),(1134,6973711530859399479343),(1135,986404327542382734),(1136,842270997188968495),(1137,100065759912075),(1138,133055739748498),(1139,10201538617),(1140,9298244509316563935374),(1141,981885334215278687),(1142,14765260895),(1143,128108541304966),(1144,126458401448070),(1145,720663362090942603),(1146,13651113095330943262770),(1147,136905372827849),(1148,129207784546474),(1149,576517383460937775),(1150,1008892086827352125),(1151,1080994218401956011),(1153,138552290541665),(1154,9335169527061367193780),(1156,96217938935951),(1157,986399381686542483),(1158,102816753819818),(1159,101716571013289),(1160,139104395583661),(1161,1013397337601654926),(1163,1687649),(1164,74962330085198055907704998),(1165,1135028616763613340),(1168,1085466478122492072),(1169,132503232192687),(1170,1634875391796412520),(1171,1139547610761617589),(1172,136905372336297),(1173,96768768655499),(1175,104576031423286146071388186),(1176,990912328639144093),(1177,8634058125027780444298),(1178,56524034363536646295732371),(1180,1053963822531436699),(1181,563013731270197277),(1182,8744810635517526139046),(1183,824258249289425030),(1184,132503836156077),(1185,824246703410618515),(1186,824246703410593945),(1187,8707921672960638042284),(1189,113811198763143),(1190,76473561092627450245251228),(1191,6789226075725204021383),(1192,138554706436213),(1193,13355924648408021327914),(1194,129207314800775),(1195,139104395591853),(1196,8043492070650799120522),(1197,9298244509317503254700),(1198,139104396075184),(1200,1062978719843836079),(1201,842273747646120104),(1202,990912328102273181),(1203,6899906535768945041562),(1204,9150598491436603736216),(1205,8670987630975357599883),(1206,626472622208523650349258932401),(1207,9298240006267967250602),(1208,1058472370967797960),(1210,1139513522210095258),(1211,123709554942109),(1212,576519582484226095),(1215,16644964481),(1218,123708548309145),(1220,123709890977820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2551980,get4 s2551980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2551980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc3c386ef0d71 0x9c05e86b480ef 0x9e00186010c1a 0x4941d8845d0889) (w 0x133c373408b8aea 0x1a4a05ec137013f 0x2f409b84cf047e 0x107403b863e8187)) (q (w 0x1a8203bc4bb0816 0x1b9403b863d02da 0xe2406186b90a56 0x2f412f82650bce) (w 0x1c0404f4077826e 0x27e00186010c86 0x133c04f80711129 0xc30086430e02))) (q (q (w 0x1d22038c6190c1a 0x5ac0b184df0116 0x804124824700a6 0x14fc37b86890e8a) (w 0x4c409a80770516 0x1b02045c4cf11b2 0x133c038808b02da 0xc401386430e02)) (q (w 0x186430680030c02 0x1c0403b874880e3 0x9c00186010c86 0xc430c860d0396) (w 0x22e2e5872080ef 0x46404fc0850bf1 0x1d0410083a9022a 0x18343218389099e)))) (q (q (q (w 0x1c413285e700ee 0x9c01886190e02 0x12dc1d6879880e3 0x5b431e841d0f2e) (w 0x1b443b3824d02c2 0x2f61c4813880ef 0x176404286030a95 0x3e413285e7017a)) (q (w 0x21630681cb0bf2 0x2be057807d0bcd 0x1234057805d0df9 0x72c03a405d8396) (w 0x1dc3f940758c1a 0x1d4057805d04be 0x21425f84d10c7e 0x17630681cb0bf2))) (q (q (w 0x1b6c08c802f0bcd 0xa1c36987c4805f 0x1764057802f097e 0x11fc320805d0436) (w 0x180430686190bf2 0x1c401380310006 0x17623f8070805f 0x9942f381150165)) (q (w 0x1b1436e83a680eb 0x1ad203bc33f022e 0x14fc37b88d3026e 0x1d430686010512) (w 0x86c03b85d880eb 0xbc02e864100ea 0xc4001860d0c32 0x121c001c071004e))))) (q (q (q (q (w 0xbe1f2812c804f 0x8bc096894110b1 0x23541094031845a 0x154c367808304be) (w 0x6b409684f106c2 0x58420e8003037e 0x12da02ec6190182 0x1762038c1f303e2)) (q (w 0x1a0c29f86430f9a 0x1d6028863909a6 0x23203bc09d07f1 0x137408080ff0022) (w 0x5a434783bf07aa 0x102c49e83f9025e 0x130434e81e10876 0x173c2ad87d90f92))) (q (q (w 0x232c31b4011875e 0x248c02e85c909e2 0x100c15b895d0c32 0x176488841d0f2e) (w 0x111411f841b07f1 0x97c25084b708ae 0x2142058076810b 0x98c11384e30b22)) (q (w 0x248c2e4829103c2 0x1f24260869d0c7e 0x186426987d90ece 0x4f449588a280ef) (w 0xebc03b8011025a 0x14fc018805d0c7a 0x18ec488868300ea 0x122424387ad0ee6)))) (q (q (q (w 0x1440fd86190bf2 0x18fc001863909a6 0x1bc02c40118c86 0x14430c801100ea) (w 0x46010863909a6 0x44018c4830005 0x2162008c60103ca 0x10ea02cc12d033a)) (q (w 0x68c094812b0382 0x1760088021083a 0xe40c3819910b1 0x9c1db87970806) (w 0x107400881a300ba 0xecc4ae406f8042 0xf7c3614075883a 0x25740d1807500b2))) (q (q (w 0x84008806f00ba 0x134c4bc40218db2 0x18f431c80510c32 0x4601880110042) (w 0xebc3ec87c907f9 0x2b444d81108043 0x60c28984cb0ef2 0x1864202840302c2)) (q (w 0x102c0018487076e 0x13242a08705094e 0xc5202cc61904ce 0x17639080a1022e) (w 0x1f7c28982690de1 0x176402e82c10f06 0x4402c828d0452 0x190c30c82670992)))))) (q (q (q (q (q (w 0x176202cc003090e 0xca411283a7022e 0x129c248849306c2 0x150c382867d0a76) (w 0x16ac23d83d30a82 0xedc02c806f8c7e 0x44243864112a2 0x186432282670992)) (q (w 0x18ec01a80030c86 0x15c169834280b3 0x1c1446888f50a76 0x14fc2a0872f0e8a) (w 0x19044a8847b075e 0x18643228267090e 0x18ec01a80030c86 0x8aa02cc0590c7a))) (q (q (w 0x180203ac5450ba6 0x166001848900b2 0x186413384c90ee9 0x203a03bc63d02da) (w 0x2164a38405032e 0x1324042840b0d99 0xedc0d1861904ce 0x4431d83b700de)) (q (w 0x186432282670992 0x2544320803500b2 0xc2448643004e 0x1864322805900ee) (w 0xae2013c0030906 0x1d6c22f8115007a 0xd60018619015a 0x8a42f3807d0bb1)))) (q (q (q (w 0x133c147829104ca 0x44341853f007b 0x9c30c8643099e 0x12407140318062) (w 0xe9202cc7210142 0x1de1bb806f9036 0x121c008848900b2 0x1e7c1df40598006)) (q (w 0x14fc34486730496 0xe242e5407d851a 0x1f2042c2650bce 0x19f412484930882) (w 0xa3429f85430d12 0x1242ec80850452 0x1c84050805d006a 0x190425f80110c32))) (q (q (w 0x122431d83d3090e 0xc402c863f0006 0x121c03b8643004e 0xd601380110006) (w 0x1660b684bf0ee9 0x1af202ec1170799 0x101409581990552 0x16431e87ad128e)) (q (w 0x18643908487010a 0xc401380110006 0x1ba01ac0350c02 0xc01a8377090e) (w 0xb3a01ac0270022 0x107421383910422 0x12fc03a869680df 0x122431d806f0c7e))))) (q (q (q (q (w 0x28401a840b0006 0x1c8402e85d90452 0x190c00880270062 0x1be422087b880df) (w 0x1d6c19482650eae 0x1d604583a50bce 0xe242f3826500b1 0x107431e816d00ea)) (q (w 0x1742ec82290816 0x122431d40598e42 0x180402c863f0f36 0x1764320822900de) (w 0x1864390805d090e 0x12fc01380110006 0xd420586430062 0x16342a487cc80b3))) (q (q (w 0xadc2ec806f87ee 0x1d61d2885f0f06 0x1d43c985331075 0x1074213863d075e) (w 0xddc01a840b0c86 0x18ec24386410022 0xc01380590912 0x8ac2cc803c80b3)) (q (w 0x1d637583a4807b 0xf432140778ed2 0x18ec02c863f0816 0x4400186190912) (w 0x9c01a8031097e 0x17d2008c0030906 0x178a013c5f108b2 0x1a8c0d34031843a)))) (q (q (q (w 0xf610c8290806b 0x175a02cc0470375 0x18da03ec4d70c2a 0x13ac058408583da) (w 0x2762d98256811b 0x19aa057c3e5086d 0x18e2058c5ef04de 0x258c4ba40bd89a6)) (q (w 0x13442e440c1825a 0x9d4138812c8187 0x18b4206862e818b 0xc601885f2818f) (w 0x255a071c5310c15 0x65c09640e9833a 0x2142fc40f382ba 0xd9c48140858bce))) (q (q (w 0x31c31a40f98742 0x190c4a884a8818f 0xb0c3b140fb8c8a 0x9641bd888481fb) (w 0x43e069837f1262 0x84a098c01d0291 0xacc3ea80a70102 0x10b42b282990562)) (q (w 0x50620685cc8273 0x24e20acc0d710f1 0x174028416385b2 0x22e045805080bb) (w 0x24d20b4c12b10b1 0x9e4087416b81aa 0x5c61cc82e4821f 0x1f720bac399125d))))))) (q (q (q (q (q (q (w 0xcc2b8418784ce 0xc6c14d8838832b 0x2a0ccc6ad061a 0x42c43c8013032a) (w 0x11d20d5c0dd021a 0x71e38184b9106e 0x72638c876707e1 0xd1203bc37700ed)) (q (w 0x84a0e5c3ab0fe2 0x130a0edc1eb127e 0x195c32a865906e2 0xeac43e81ca83bf) (w 0x7ce206878683db 0x7b20fbc2f90a9d 0x684217407380e6 0x7e60ea800a83db))) (q (q (w 0x972100c181102d 0x84a101c111041e 0x5ae0ea809702d6 0x84612d82770181) (w 0x306108817b0181 0xa3a0bdc1f904b1 0x60c32642118d22 0x6040ea825c843f)) (q (w 0x89e1bf835a844b 0x5ea115c0d50021 0x25c383422d90f6 0x444049811e8467) (w 0x245c1cf803f021a 0x15244738290821b 0xfc47981130982 0xac19380f48473)))) (q (q (q (w 0x96c12c81ef08f2 0x3e41b082790972 0xae341856d0d0e 0x43207cc1131289) (w 0x3e4197802b0472 0xae1cf8487021a 0x3e4015882f0bb5 0x212015c5f9021a)) (q (w 0x58446040f781ee 0x9e412d84bb01f3 0x190431e8645075e 0xe841c983610c76) (w 0x1f643e486a90ade 0xc0416a8522821b 0x9ac0e485cd088a 0x1f6407d864512a2))) (q (q (w 0x1a0c2de85cf0e86 0x3e448240fb8c82 0x30413c825b0252 0x19141b380fa8183) (w 0x190431e83af0182 0x1f24086832b0c76 0x121c11e81fb0fb2 0x30443d81848183)) (q (w 0xae31b802b01ee 0x76a060c0390ced 0xac11640f78e9e 0x3e6112800a8057) (w 0xa72015c02b0021 0xb6c2d640fb8d76 0x1d841748297021b 0x6fc09e81b48227))))) (q (q (q (q (w 0x72621088c4830b 0x76e01c80090ae1 0x5ea0f7c85502f6 0xb242b8422d911a) (w 0x5ec0ed825a8473 0x76e004823882f7 0xae015887b02f5 0x420bdc2990ac5)) (q (w 0x9ec07a402b8056 0xae243802a8473 0x34606c80d10109 0x8fe06f80e10015) (w 0x37c00542418022 0xac068800a8487 0x354066808481a3 0xac11f802b01a2))) (q (q (w 0x216321802b8022 0x20e2066c2bd0d19 0x1ab4186829b06e6 0x346003800500a2) (w 0x1e1c142841d0c7d 0x2154202840b0342 0x1a042e981a702c2 0x8a4148853f0a8a)) (q (w 0x73c32185d90c76 0x45c08a860111c2 0x1c3c0d580d10086 0x121c244801101ba) (w 0x120c02884bf0f5a 0x7c410940d18132 0x7c606e80108357 0x34404c80450222)))) (q (q (q (w 0xebc26d87e281a3 0x1dcc31d861902da 0x180424481fb0c7a 0x1407e80d10de2) (w 0x3f63d680d10de2 0x51402385790f19 0x344378800501fa 0x1e0c473867e81fb)) (q (w 0x175404483a50652 0x122431d80510de2 0x18fc24180d10c86 0x208429081cc847f) (w 0xb5c0f1831100ae 0x1714249844311ea 0x10342b585b50b46 0xf4c11f864512a2))) (q (q (w 0x1dcc31d863f075e 0x190c1a381fb097e 0x18f407e823d0906 0x1ba02bc489090e) (w 0x1e0c40d85d90816 0x120c3218089074a 0x14437887e3056e 0x4e410a818c80df)) (q (w 0xde42f3811b04de 0x4c1d583a506c2 0x21b44a888750566 0xebc03786450aca) (w 0x15c3f187730c76 0x18f4241864303f6 0x1bc424485d5090e 0x22ea037c05101a2)))))) (q (q (q (q (q (w 0x94c139831d0532 0x22425d84b50f22 0x4b413981c68273 0x15c43a81bf0aca) (w 0x11c02c81b902ee 0x12242ea806f028a 0x3443788483090e 0x344378895501fa)) (q (w 0x1be137887680af 0x21da068c0d301e9 0x3f630286070bc2 0x19f41de8295092d) (w 0xbe429f85430ce6 0x8a425f83d30d2e 0x1f8c08682ce838f 0x24cc1d781c70c7e))) (q (q (w 0x1b8400680050c7a 0x1c8405080450c86 0x1b743ce410d8c76 0x174c15384930866) (w 0x151432282ed0cfa 0xf4c34b878b0a86 0x19120e3c051097e 0x1c5c2d6841d0f16)) (q (w 0x18ec08681c70c7e 0x179c11484890ee6 0x3c448981150bb2 0x23ac31b8643008a) (w 0x7ec02887210142 0x15e02b8483000a 0x13ba078c71b00a1 0x1cc4320410d8476)))) (q (q (q (w 0x97447f8138838f 0x1bc405a80df03aa 0x44241872100a2 0x4e602b800b090e) (w 0x7361e989250f69 0x16f414f86730fcd 0x22841b082d705d2 0xadc0e641e3875e)) (q (w 0x103432083af03c6 0x120c32181390c8a 0x1c8424386f10c7a 0x15c005863f0c76) (w 0x204c04488a08273 0x15c00581390586 0x1bc43908487076e 0xd741b9830c8113))) (q (q (w 0x1a6409cc05106be 0x121c3908009058a 0x1da2044c6f10112 0x206c09581a10dd6) (w 0x227c21541cd86ee 0x2d41bb881b039a 0x35c18341e380a2 0x121c0f183a483f7)) (q (w 0x2d40c8805106ee 0x6460288377090e 0x4e211dc29b1069 0x4211fc8a10de6) (w 0x35c285804d01f2 0x10ac122c2c90016 0x8fc40d81cd0476 0x22402883770322))))) (q (q (q (q (w 0xddc1d28057090e 0x420c8c48300a2 0x35c0888237846e 0x6444098089012e) (w 0x4e20c8c487076e 0x64400580db058a 0x646243808900ae 0x91e028829712d1)) (q (w 0x644124c1210c7d 0x83c12e80108323 0x1a6417581110072 0x2382107c089007e) (w 0x8cc300801103aa 0x15c005822b097e 0x6440508089041e 0x1a6424381388113))) (q (q (w 0x1c8402b800b058a 0x17c11c812c8273 0x33c0c58227030a 0x14a401d811b021e) (w 0x21c424381cd11e2 0xe941d4868d0f06 0x1442ea805706ee 0x4e400487210112)) (q (w 0x217c28988bc8077 0x1c8402885d50d1a 0x64602588e8821f 0x217c2bd85130b0d) (w 0x1442ea83ab0752 0x64414e420f8e42 0x175408783a506e6 0x15e20c8c72100a2)))) (q (q (q (w 0x2402b81910096 0x1c84044803b0272 0x5dc03c812c8323 0x440ea825d00da) (w 0xd541ab811b011e 0x10b447783e705d2 0xa741bc813900ae 0x83c08783a506e6)) (q (w 0x1c840c885d50076 0x10f201dc08900a2 0x1d7c20488ef035e 0x1eb401d85130af2) (w 0x1c8404480570322 0x1f5c10482128077 0xc3403583450a02 0x414083835b114e))) (q (q (w 0x23c40e682ed1152 0x120c1d283a90f06 0x121c2ea805706ee 0x23e04480510076) (w 0xb0c2b182b310d9 0x8dc005410f90be 0x175402b856511d2 0xec04784830eee)) (q (w 0x3dc14241398112 0x41c3b1817d03de 0x15e41c88409020a 0x1ddc09c83b70586) (w 0x120c08783ab022a 0x14401d848700ae 0x44a047c08f0112 0x20a447886bb10e2)))))))) (q (q (q (q (q (q (q (w 0xadc3d4825a81ef 0x1cbc1fc83f702c2 0x102c25982910a7e 0x44c31e881f075e) (w 0xeac078863b097e 0x3dc1148011074a 0x190c02e85d900a2 0x5f60c081c08273)) (q (w 0x1b0c3cb842502ba 0x120c008813912ba 0x190401d808900ae 0x4e60478487076e) (w 0x23bc15582970859 0x8a439b41918226 0x22e31b808b0bce 0xe8c18f8943071d))) (q (q (w 0xca43c185d90116 0x24ea045c64500a2 0x17641b085e70452 0xeac3ef83a5022a) (w 0x1fac433800b0116 0x120c32189510322 0xec044805100ae 0x191424383b70c82)) (q (w 0x20ea01dc08f0272 0x20dc43887930632 0x2241bb8483090e 0x22e01d80a100a2) (w 0x22c122817b1075 0x284243823f0906 0xec378808900ae 0x22c14d82468117)))) (q (q (q (w 0x14424183a9022e 0x166a045c03b0de2 0xe8c0ac800b061a 0x121c02b808b06e6) (w 0xec37880510142 0x6bc112895a8117 0x44412e804d02ee 0x374005809703aa)) (q (w 0xddc37880570022 0x144044808b074a 0x80a02bc03b0142 0x242b881950072) (w 0x121c00880dd00ae 0xee01d86f10142 0xea02bc03f10d1 0x4dc3be403b8912))) (q (q (w 0xec3064089843a 0x44498811a8117 0x1441d480b50f06 0xec001408f8de2) (w 0xbb40d985b8812f 0xacc034806b079e 0x71c31f4069855e 0xadc034863b021e)) (q (w 0xc64186882b068a 0x1e0c1948097011e 0x1bc405a868d0c86 0x18f41dc864500a2) (w 0x1bc4289885c80d3 0xbb40a389188273 0xd1415982af0a02 0x1a40f1808f0632))))) (q (q (q (q (w 0x1e0c34681390772 0x14437880b50076 0x1a63908051074a 0x1a2047c21d0115) (w 0x165c31f40b5890a 0x23c05a863b021e 0x1914321863d0de2 0x228440c40b58652)) (q (w 0x51e37881398d36 0x2d602880b50749 0x22c0acc73d0c01 0x46c420800a82f7) (w 0xabc176817b008e 0x190c1d4808f01f6 0x17543c1863b0d36 0xe9403486f1090a))) (q (q (w 0x1e0207dc051016a 0x229c25c88ab01da 0x5ee242830508da 0x3ec31f808f0219) (w 0x121434d863b02f6 0xec1d283a90652 0x1bc402880b500d2 0x3340a340698c86)) (q (w 0x14403486f1074a 0x1a4289814680d3 0x262402840698e42 0x71403040b580d2) (w 0x25c1e8825d079e 0xfec0b0808f0926 0x170c297872f0cfa 0x103425285c70b7a)))) (q (q (q (w 0x20c415b83570c7e 0x1d7c17483b90c7a 0x190c2458951054a 0x22c1b0803b097e) (w 0xa7437883770c8a 0x144034837306ea 0x10240d7804a80c3 0x15e43f180fb90ce)) (q (w 0xddc43780e70586 0x1843d58373053a 0x144378806906ea 0x7f41e082e8821b) (w 0x1d143da8445056e 0x12942de86730e5e 0x51e20683af097e 0xba415b85830f69))) (q (q (w 0x115c24f83d10562 0xebc25f8215028e 0x204c31e8805081a 0x18ec086863f0f56) (w 0x191405a876d0902 0xd84378808b06ee 0xdd43468373053a 0x51e030805100d2)) (q (w 0x51c0bdc26f0989 0x18fc3d588130c7a 0x191405a8061021a 0xd84378805106ee) (w 0x20c4087406180d2 0x12aa086c2af0ebe 0x19141b084bf04de 0x1440348377016a)))))) (q (q (q (q (q (w 0xddc4028644821f 0x23c05a806900a2 0x9bc32241478c86 0x2d4034805106ee) (w 0x2c0e9812c8323 0x1cf43008047037a 0x644254845708aa 0x51c087840b0876)) (q (w 0xf9c1748355058a 0x12fc3e788e90562 0xddc322808b06c2 0xdcc1ba829d0de2) (w 0x190c047805100d2 0x18424283b50c76 0x18fc0a3817a821f 0x19141b0863d021e))) (q (q (w 0x2d4028806906ee 0x21ac0c38618821f 0x11441af86990016 0x207c21e840b01f6) (w 0x23c1bb864506c2 0xac43f185790c86 0xdcc1ba829d0ebe 0x1a4030810f0586)) (q (w 0x15fa07dc0510de2 0xf4c1d683bd0ab2 0xa7c07d863f082a 0x121431d810f0ebe) (w 0x19141ba8643011e 0x144378806906ee 0x18423f8061016a 0x1bc32f40618e42)))) (q (q (q (w 0x21a034c65d0bda 0x3742b440018002 0x97c391826f0c46 0x212c028406f80c2) (w 0x8e0118412810f 0x28436f85c100c1 0x7c41ad408f80a2 0x1b7c030808f060a)) (q (w 0x220a05ac0a100a2 0x1b7c1d2808f0536 0xa047c0510142 0x43e1ad80fb81ba) (w 0xec02883a50632 0xb0414e80a100c2 0x28436f80b5011e 0x1f43d3408f80a2))) (q (q (w 0x18401d8051022e 0x16b4011863e816b 0x118c25584850816 0x634382895108ca) (w 0x191405a826f0a82 0x12fc2f3864301e2 0xec03e811506c2 0x1841d581170bb2)) (q (w 0x18fa011c051074a 0x12ac277840b0b5a 0x15042a187050cfa 0x179c1b580b504de) (w 0x14425f81150dfe 0x1834011832900c2 0x18ec32186370076 0xea42ab885e816b))))) (q (q (q (q (w 0x12140118645016a 0xb3a05ac08f00a2 0x21c407b87e5000a 0x150c33e84ef0c7e) (w 0x11b425c825f051a 0x1741a286ff0536 0x121431d80b50dba 0xca40478051097e)) (q (w 0xec321860d0046 0x1cdc2f340b580c2 0x18402881150dfe 0x1f8c37440f18c86) (w 0x155c07bc06105d6 0x3c40e583a90e1a 0xca4047806100a2 0xc31b860d0046))) (q (q (w 0x51e05a86410076 0x4d420481670c79 0xf243ba873b02c2 0x3dc1748601009e) (w 0x183403084bf0722 0x238c08841358076 0x1d8416782e70d32 0x13520c3c0610076)) (q (w 0x49435c813b02ca 0x714000870b0a1a 0x35412e82f903ee 0x1004005863f009e) (w 0x4d40c3805710e2 0x23c24583bb0e6a 0x206c187829b0bb2 0x1be422e81150bce)))) (q (q (q (w 0x4b40a780b50c82 0x14fc37b827704e6 0x97c146854309ee 0x1741a283210972) (w 0x1b741d486ff0006 0x183402881470c8a 0x190c25f80610076 0x43a000c0230652)) (q (w 0xd1418c80010076 0x14403083a9022e 0x14400086df0046 0x11241a580ea8003) (w 0xf3c45a83ad04be 0x4b40d383e102c2 0x1d1427c81c503a2 0x1504470812f0d02))) (q (q (w 0xa4439d800b0a7e 0x180402b8425020a 0x1d24454876105da 0xeec1528735090a) (w 0x18dc0508297097e 0x18344c285d90442 0x14408a891b0bce 0xc32183610002)) (q (w 0x562011c0610076 0x18401d860d0722 0x35413b8258809f 0x2c35b88a90382) (w 0x1c5c4ae82b107ce 0x18401d80030d86 0x1064091846680bb 0xc5c0fb858f0b4e))))))) (q (q (q (q (q (q (w 0x174c24984ef0f0e 0x150c2a282f90cfa 0x17431f869707a6 0x13c0c383ef00ae) (w 0x8c31d848b087e 0xa5c25f891b0942 0x26142ec82210142 0x190c01d860d0002)) (q (w 0x8e0288061022a 0x3c41ff84b50c89 0x18ec3a4881d079e 0x1cec39e88e1025e) (w 0xba41768601020a 0xacc15788a90ec2 0x12fc01183a50652 0x18dc0508299052e))) (q (q (w 0x26142ec82210006 0x1834000805100c2 0x2372011c6430076 0x354085856900c6) (w 0x15c454800b0c02 0xeac38b8073055e 0x12fc4c280030046 0x4030803b00a2)) (q (w 0x199c25440238142 0x18202ec66b0162 0x9bc01340739212 0x9e25f84ab094a) (w 0x4cc382840f0955 0xcb42a0877d0c8a 0x1ffc148860d0c76 0x9643d981e104be)))) (q (q (q (w 0x12fc3c68179025a 0xf9c2ec836100fa 0x238c04180010f9e 0x40c01d8051022e) (w 0x1d22047c061020e 0x23c300860d0112 0x1ab418484531116 0xec04188e30206)) (q (w 0x45c242843f0c7a 0x144011864300c2 0x18401d80fa811f 0x2d647080028163) (w 0x114c00580430c02 0xec25f86ad0612 0x114c05a40d580c2 0x1c54019860106be))) (q (q (w 0x23c058811101aa 0x8c030803b097e 0x412488310916 0x224300408f8076) (w 0x183400187490d3e 0x26c00c80898076 0xa04dc0830076 0x2d601d87c10302)) (q (w 0x1c05a814d0111 0x190c04181070136 0xec0288061022e 0xd7a044c485087e) (w 0x2d6164863308a2 0xec306873d0e91 0x2d400580430c02 0x45c03e80b10222))))) (q (q (q (q (w 0x14421f803b00c2 0x7d40ec80028163 0x72409681d300da 0x44415a804d07ce) (w 0x2406b8309055a 0x121404480b1000e 0xe8c011803b0002 0x924047805100c2)) (q (w 0x102c2ce802680db 0xad2044c4bf0a32 0x22c404d845902de 0x180204dc03b097e) (w 0x5840c0825f0eea 0x2c625f825d04b2 0x45c08380630135 0x2152031c05100c2))) (q (q (w 0x18040f581a702c2 0x4401d807303ba 0x231c389407380c2 0x60446d825b0796) (w 0x1c3c03980070c62 0x1a0433e80b100c6 0x22434b853f0a86 0x4406e81db0916)) (q (w 0xd841d1808f00da 0x1f408a86430002 0xec0288061022e 0x1d22031c6450046) (w 0xacc216863f0b2e 0xa5c31e83a50652 0x972036c64500a2 0xd741ad840108a6)))) (q (q (q (w 0x10dc001806101ba 0xe9409082b30c7e 0x190c000843f00da 0x8c01d811700fa) (w 0x1b6028806100c6 0x237c03588910099 0x3741ad830d000e 0x20ac008883b0592)) (q (w 0x414c829700da 0x18e031802300c2 0x9741ae89231045 0xec00180dd12ea) (w 0x1404028837700c2 0x1da420884b50342 0xa5c3c9844d08a6 0x18fa036c05106ee))) (q (q (w 0xa5c036812110e2 0x20ec20e824880db 0xa6414b806d1036 0x18c043805106ee) (w 0x18fa031c0230002 0x125c20587ff07ae 0x150c382867d0956 0x1e9c23184650a82)) (q (w 0xeac03e83290df2 0x18401d84bf130a 0xd8403186430002 0x8c02883790bce) (w 0x1441bc85e700de 0xea4011864500c6 0x18c371806300a2 0xa031c02300a2)))))) (q (q (q (q (q (w 0xc24005406d8d6e 0x15e402b810506be 0x18c38b80230586 0x44202bc00100c2) (w 0xd5c15388ab1192 0xec17582ed06aa 0x18c011800100c2 0x1b601d806c80df)) (q (w 0x1154184835501ed 0x115c037804500da 0xd8401d807d031a 0x18c24283b50eee) (w 0x18402881170046 0x45413785e680db 0x15c036805100c2 0x8c02883770c8a))) (q (q (w 0xd6c18487f680af 0xe9415782ed020a 0x18c011800100ae 0x18f202bc05100c2) (w 0x198a013c027081a 0x191401385f302f6 0xa442a087050c7e 0x12fc152875f1062)) (q (w 0x1f408a80630002 0x8c1bb83610076 0x122c0288061022e 0xa013c03b00ae) (w 0xec005835b0b72 0xbb4082803f008a 0x1d7c4548061055e 0x401383a5055e)))) (q (q (q (w 0x14403080630046 0xfe2778068804f 0x43202bc1e3010d 0x1441d483ab06ee) (w 0x9c03180230002 0x125422b88aa80d3 0x150c085867d1192 0xd541ab80450522)) (q (w 0x217c176875f058a 0xec25f8329055e 0x9c031800100c2 0x1441d58023090a) (w 0x1b601d807d004e 0x2614036802711d9 0x190c000806100a2 0xf3c01f805c80db))) (q (q (w 0x150c09787050cfa 0x3f4148873b0a82 0xabc3af88a90772 0x18425f83290566) (w 0x1a403180230002 0xd8401383ab00da 0x190c011805106f2 0x1441d4803b00fa)) (q (w 0x15c0114027804e 0x8e036806900c6 0x40118985004d 0x11fc000c06100a2) (w 0x18fc1f187ce8047 0xd84000863d098a 0x60430040278c8a 0x5843ba8003007f))))) (q (q (q (q (w 0x12ac2058027080a 0x86c14685410e0a 0x191404586df04de 0x2841bb87ab0bce) (w 0xec25f83610bb2 0x18408b81150002 0x10341fd402780a2 0x14fc25a872f0c8a)) (q (w 0x10ec146849b0c7e 0x9740d7825f02c2 0x1ac46f85b904b2 0xd6c11d82b7061a) (w 0x18f404b80dd06ba 0xcd4346821b0582 0xe94050808b0bb2 0x45c00084bf004e))) (q (q (w 0x9e011805100c2 0x18408b82d9030d 0x9a02bc02700a2 0x65c0be404f809e) (w 0x10ec202843702ba 0x180409b821080bb 0x102c20281610302 0xc25f826f0956)) (q (w 0x18408a85e70076 0xa9c44c406380a2 0xec02488a90302 0x12cc12b406980c2) (w 0x7fc0b081c5080a 0x1a43008137034a 0x1c1403186450dba 0x14fc2a086810dee)))) (q (q (q (w 0x86c02780570d2e 0x12043d287590006 0x4246803b0f56 0x45c2ec8361004e) (w 0x1912027c05100c2 0x179c31e863f02f6 0x12fc14885410e0a 0xdcc4378361022a)) (q (w 0x4027837706ea 0x184a02bc05100c2 0x185c30885e3119e 0xec25f80570436) (w 0x45c2ec8361022a 0xdd41b9886f00c2 0x4028804f06ee 0x824192890a80af))) (q (q (w 0xac4073819b0016 0x1f8c20484030ec6 0x1d7c20a89710722 0x1eac24080570586) (w 0x13c1bb83750eee 0x8c02880610002 0x22a4300404f804e 0xefc1de8137053e)) (q (w 0x10dc31d83d1075e 0x1c14255840b07b6 0x14fc2a0863f0ce6 0xdac13787a70146) (w 0x190431b8027097e 0x86c08a85e70046 0x45c2ec803b0c1a 0xee02880610002))))))))) (q (q (q (q (q (q (q (q (w 0x120425a82db10bd 0x1a3401d86450936 0x13c1d280270c7a 0x20aa01dc0510002) (w 0x9c011803b019a 0x14402783a5066a 0x12043f640238002 0xe9419a833b0046)) (q (w 0x1440008027009e 0x9e24087e48047 0xea419d80a10aae 0x402880230756) (w 0x401180b88077 0x2262000c03b00a2 0x209c12e402382fe 0x13e20e87ee8077))) (q (q (w 0x16b2028c0010ae5 0x4341405785be 0x18e267864a80c3 0xe82034c4ad086d) (w 0x42e4406b8002 0x1be08c80b280db 0x2aa039c17f0015 0x43fc40878002)) (q (w 0x22e00081008113 0xd32047c00101fd 0x41a940978002 0x28600086788137) (w 0x1302051c0010f09 0x42e740ab8002 0x2d600087d88163 0x174205cc0010d51)))) (q (q (q (w 0x428140cd8002 0x3ae000828281ab 0x82078c0010d9d 0x447d40218002) (w 0x30e00080c281ef 0x77a07dc0010281 0x441240fd8002 0xae000802a81ff)) (q (w 0x2e2000c0010109 0xb6c4054085811a 0x1f92046c43b0fca 0x1324322410187b6) (w 0x2de05b80f08207 0x127a078c0150295 0x4740db4107907e 0x17c07a410b836a))) (q (q (w 0x34e069896680bf 0x9400781510645 0x23c0d481a700a6 0x79c34e851f0116) (w 0x96206866e801f 0x1524148800f051d 0x12ec45b827e801f 0x3d6157875e80a7)) (q (w 0x1ab2086c1450d3d 0x25a087c0df00ca 0x69c300409790a2 0x4860df8600823b) (w 0xad2091c82d0ed5 0x12408d413385ba 0x4d609582310412 0x4ee26984d10ca5))))) (q (q (q (q (w 0x183a0a0c0e90259 0x193c32886550eca 0x52e300814789a6 0x12da0a6c2770259) (w 0x1e5c07483b70896 0x3a6081884f0382 0x154c31080870c11 0x12dc05382730106)) (q (w 0x2c225807100f2 0x1e5c1db812d0f5a 0x11c0d785ff0236 0xd8407489111152) (w 0x10ec03183ab0712 0xcc15b843707ce 0x207c08982e905da 0xe9436e851906ee))) (q (q (w 0x1c6081897f0e3e 0x19b203cc4cf0c41 0x8f40084083899e 0x1c4434c80e481d3) (w 0x3a403c825b116a 0x1d8415384b30712 0xe141bb8071083a 0x1c7c08183a50dba)) (q (w 0x6bc499415992fe 0x10f40ac80c10312 0x10a420e87610562 0xddc1c286dd00e2) (w 0x40c38f897f074a 0xb3c284818880e3 0xe140acc1970182 0xb6408041658206)))) (q (q (q (w 0x4ec0ac8297084e 0x20f2080c10302ca 0x4ec21384370932 0x40408183a502b2) (w 0x134c327410180e2 0xf8c16787e482cb 0x10ec21e80c1084e 0x134431f40c18f86)) (q (w 0x1c408080c102df 0xf6c3f540c18206 0x186a080c8f7053a 0x100c15b80b700ba) (w 0x97c2f586d50f56 0x12dc1b0838d0dba 0x58408084710f46 0x107403884d311ee))) (q (q (w 0x2de060810302de 0x211a060c4d30ca1 0x11fc0a3861b121a 0x2132080c2150906) (w 0xf8c406417987ca 0x10ec3e1843d084e 0x4d4491417b92ba 0x120415384831132)) (q (w 0x10a420e81c10ec2 0xe241c286dd11ee 0x5e405e83a50756 0x40c038817b016e) (w 0x5f62698654826b 0x5b40b283f9075e 0x183a0c3c61b0182 0x147c0d2813709a6)))))) (q (q (q (q (q (w 0x18040b681870b1a 0x4b40608165037e 0x12bc42383a50c36 0x120c2408473095a) (w 0x10a420e8435093e 0x4de081847f0816 0x40c25d87bb0281 0x20243cb82cf05b2)) (q (w 0x10dc3f283b707ca 0x11fc09b88f707b6 0x1c4081817b026a 0x52a038c16f016e) (w 0x2de10a861b02ae 0x4d6363809f0115 0x40c038884b0179 0x25fc19d813a80e3))) (q (q (w 0xc742dc894c826f 0xd6c0e081290016 0x46c38b81050092 0x10dc21482ed0a02) (w 0xabc3af81370566 0x40c1bb83a90676 0x198a0a0c071067a 0x9e4068414b899e)) (q (w 0x1c03f86b300f2 0x18040e0804b0252 0x17c1ad404b8206 0x4b413d800b019e) (w 0x52c02581bf008e 0xddc19e81410b96 0xa6417685010676 0xadc157875f0816)))) (q (q (q (w 0x10dc214802d058a 0x1c409b81030566 0x4b43598120805b 0x40c13d82790c36) (w 0x17e24d84b88097 0x102c280837f0096 0xacc21b8429056e 0x12e38f81370206)) (q (w 0xb438f805f0205 0x1494300405f80e2 0x1a7409a80490ad2 0x5941d783f70b1a) (w 0xadc205817d0902 0x1d7c060804b023e 0xd5c1a082af05da 0xb438f805f0906))) (q (q (w 0x1c41598137086e 0x12e016871f08fe 0x12430081230a49 0xfdc2c6869d026a) (w 0x12040be8165075e 0x12c259848308fe 0xb438f80c10682 0xacc21b840b056e)) (q (w 0x40c14c813705da 0x20a403882af0ebe 0x40c157813705d2 0x7ec26c402d80e2) (w 0x1c0c16282ed026a 0xb414e83350206 0x120c03882bd0672 0xebc23f817c8093))))) (q (q (q (q (w 0x12427e87c907ee 0xcd424080c102ca 0x1ccc20582c3056e 0x1c401682bd053a) (w 0x41408d40498206 0xea43c182ed01da 0xc8425c80490e3e 0xa7418c88bb0e06)) (q (w 0x40c0168071057a 0x180400e878c8093 0x1dac03c861d0016 0x1e0c076811b03f6) (w 0xc6438f814b0752 0x12e412f87330816 0x12e05681030642 0x2f202fc1bb0c01))) (q (q (w 0x124173804b066a 0x1c0c14e83191176 0xadc081802d00e2 0x12616182c5057a) (w 0xddc19a847f1055 0x40c038897f0276 0x216c186404b8092 0x1c0c3d788a10632)) (q (w 0x124081802d00e2 0xddc09c404b8096 0x40c024804b0e3e 0x12e13c80108093) (w 0x9e01680270e39 0x4ea03cc6bb1015 0x21c414e897f066a 0xb40388103057e)))) (q (q (q (w 0x1274167407f804e 0x1fc03c40c19012 0x124016810312fe 0x155c24e4079804e) (w 0x1c43468103005a 0x134431f802700f2 0x155c03f80c0819f 0x40c03c80cf0276)) (q (w 0x9c024802d00e2 0x1e4240871e80f3 0x12e4244803a8183 0xee21f80110206) (w 0xdc01d84850105 0x1fc16780090072 0xa6c190831f066a 0x1e4013804900e2))) (q (q (w 0x200408140378182 0x1eec096403b92fe 0x10dc1ef803b037a 0x1e0c2ab82db0876) (w 0x1c4081897f068a 0x30403c8027005a 0x9e03c8481006e 0x1c72016c385106d)) (q (w 0x127201bc0bd0d1a 0x1c740818037070a 0x5d201bc16f017a 0x4541d3403b90a2) (w 0x159c01d40498712 0x40c20e805c8077 0x210c057812c80bb 0xfdc0b0840b124e))))))) (q (q (q (q (q (q (w 0x1e5401d858b07fa 0x1eac02e863d0576 0x1c740088483091a 0x5bc01b8103017a) (w 0x1a41d2403b887e 0x7a4096405d8932 0x39c12c849f02b6 0x10a436e84b307c6)) (q (w 0x23dc36e4071874a 0x17403884b500f3 0xdc08180bd0022 0xec056871d02de) (w 0x212c031403b840a 0x17601b81030e3e 0xdc1d283770c6d 0x14a031c03b0206))) (q (q (w 0x1e4a029c1030f76 0x32c0298427083a 0x40c013835b0ed6 0x14c47b870280a7) (w 0x17403181030daa 0x1c60b782fd0076 0x40408887c10c01 0xd5c16680390066)) (q (w 0x120c081837d004e 0x242409981ba8067 0x2dc0c581470c02 0x35c06e80db0c36) (w 0x120c10a803306be 0x12cc2568481093e 0x11fc0388429083a 0x1b54029870307c6)))) (q (q (q (w 0xbf401d805d00c6 0xce0b780370206 0x1c6a01cc43702dd 0x159c04b403b87c6) (w 0xebc1fb858b00a7 0xaec029405d8576 0x8d4486872480a7 0x10f408b815b0512)) (q (w 0x127c24182150756 0xfec0b083a5095a 0x17402985470b16 0xec20580490576) (w 0xcc05e876d0902 0x18dc081803702de 0x40c0b7841d0c7a 0x2f408180371096))) (q (q (w 0x12d201cc0390067 0xe424c83e30dba 0x40c0b780bd0066 0xe9405e40338e3a) (w 0x5e438e4039806e 0x1a424f403b82de 0x1c7401c83e50076 0xe6081803702de)) (q (w 0xf8c24f82310235 0x11cc1d283890dba 0x2f41d580330e3a 0xce081803702de) (w 0xcc096842900f1 0x5bc38e80bd0072 0xdc05e83a50206 0xcc01386248067))))) (q (q (q (q (w 0xce10a8088804f 0x97c01bc02700d9 0xee0ae83ea8073 0x2aa024c00f0155) (w 0x121c39c40539006 0x18e244847c80bb 0x332034c08f0bf1 0xe0c1d440718e4e)) (q (w 0xd9c03540798d8a 0x6dc07881b480ff 0x25e08b86da8107 0x3da057c06f0c71) (w 0x2de300860d004e 0x190432187010145 0x12141d583290902 0x1762051c0b70c76))) (q (q (w 0x152405181170bbe 0x28e013860d0156 0x45c2ec821b0111 0x21c4408642816f) (w 0x9c0518645016e 0x17e2051c1e50c1a 0x180405180b78092 0x22e405540a3804e)) (q (w 0x9c01940bd82c2 0x190402e80888067 0x9c030405d804e 0x32e3d5842e8183) (w 0x211c0ce80630105 0x604065812b024e 0x1c0400180a30862 0x1d643ca82a280c7)))) (q (q (q (w 0xd4405740cb893e 0x9bc13685e7024a 0x32c22b80fb094e 0x18f420680b10ab6) (w 0x1c0410a802700c6 0x176410b8219043a 0x3042de860d0436 0x17602e843f0c8a)) (q (w 0x179c1b082bd12c9 0x1fc07f806b0c6e 0xce408486390c4a 0x191402e8329067e) (w 0x176438080270006 0x3042b6860d0436 0x25c04285f880bb 0x7941d283770c6e))) (q (q (w 0x176402e85370bce 0x9c380860d0436 0x4641c483a680c7 0x17429b806303ca) (w 0x1834380821b0bb2 0x9c03080270e7e 0x9c29f858880bb 0x1e3c0c7850480c7)) (q (w 0x111407784570b4a 0x1bc2f3406b8942 0x1c0410d826f0bb2 0x18343228291051e) (w 0xbec31c853f004e 0x1db43ca806a80df 0x21c380821703fa 0x10c4306803d0522)))))) (q (q (q (q (q (w 0x1d0c29f83ef00ba 0x1bc03180270162 0x211a01ec02700c2 0x604422847f0072) (w 0x28c01e863d0006 0x10c43d5896e80c7 0x18f40978181036a 0xc051805d007a)) (q (w 0x2c02382ca80d7 0x12cc0d888b506ae 0x604202840912d6 0x1ac03187ab0d3e) (w 0x17409780030146 0x168201ec03d0c7a 0x21c306405d8252 0xf601e864300c7))) (q (q (w 0x122a035c1810f2d 0xbc21c406f891a 0x5dc1fc840b124e 0xce424f402f82c2) (w 0x109c257807f8bb2 0xa4448784390436 0xbc40b80830216 0x18429f80030c1a)) (q (w 0x18fc01380cd0f6e 0x10d403f402f807a 0x249c10a821b084e 0xbc491829108e6) (w 0x18ec1d780610a7e 0x9c31e860d0006 0x190c240803d0c7e 0xc320806b00c6)))) (q (q (q (w 0x1e2017c03d0c7e 0x18c1f9406b8232 0x1762037c06f00c7 0x127c31c833901d6) (w 0x24343e98435020e 0x1e649188f9080a 0x11142c081fd00cd 0x15f43a1821906da)) (q (w 0x334058808900da 0x19e31d863d075e 0x18fc033818100f1 0x24a4041407f8c86) (w 0x19a041c03d0c7e 0x9c03f80830302 0xf400186410c1a 0x190c031802f0c8a))) (q (q (w 0x1d1c1fc406780de 0x18f41d780cd0f6e 0xc04181610302 0x9c31d803d0c7e) (w 0x1be32284590c86 0x1b43db84a307f1 0x60431e83af019a 0xfe203fc63b02c2)) (q (w 0x86425183f70052 0x334044806d0f6e 0x1fc03c863d075e 0x1184321802700de) (w 0x18c31d806708b2 0x8f4306802f0c8a 0x190401e863f0006 0x18c1db40038346))))) (q (q (q (q (w 0x3dc3ac40038006 0xc300860d010e 0xaec0384003804e 0xe23f80028053) (w 0x9c00187010111 0xbe01380b88007 0x1f401ec0270111 0x19e139814c80c7)) (q (w 0x14a037c20d04b9 0x1022029c25f004e 0x1a7a038c2c70306 0x1e60c081b702aa) (w 0x1f619b833d0845 0x73c0c289210369 0x20e394864e80ff 0x25e0a481310d49))) (q (q (w 0x442051c37d106d 0x26408840af808a 0x84a058c0dd0086 0x30604a8143045e) (w 0xaa04bc143012d 0x24087402b899a 0x15e14b80568197 0xa3a03ec33f00f9)) (q (w 0x123401540cf804e 0x346023813e8057 0x107c21d80f3086d 0x87433440db91f2) (w 0x36c02740e78c26 0x3ae043867081b7 0x3b61ae88e506bd 0x1f9a028c05102e9)))) (q (q (q (w 0x9c00740ef875e 0x120c03a40f18bfa 0xeaa03ac8530256 0x1a64072885f0f52) (w 0x9dc45a825b02c6 0xe241bb84890336 0x120c482407580ea 0x1d613b812b00ea)) (q (w 0x92403a84830849 0x1d4241816880eb 0x189a03ac48704ee 0xefa079c5e506d2) (w 0xa7207bc15302a2 0x172a07ac86101ea 0x205402740fb8706 0x264057404f883a))) (q (q (w 0x3fe023810c815f 0x5140e7894b0425 0x95400d82128203 0x11c24380ed05de) (w 0x197a081c14500b2 0x861fd8021081a 0x19943c382230825 0xc3c01086630cb6)) (q (w 0x93c153896d053a 0x5840138213003e 0x1edc4a584890906 0x18406685490b2a) (w 0x53c0df863f0156 0x5dc0138101025a 0x3fc02381b900b2 0x18fa00fc145090e)))))))) (q (q (q (q (q (w 0x73c491896d004a 0x17741fd80950426 0x334114825f0f6e 0x1984336808900da) (w 0x40c15b82bd003e 0x58401380330906 0x11c0a281b900b2 0x1a200fc48701fe)) (q (w 0x1b2010c0ad01ba 0x2ac28f8601006a 0xbc2758021004e 0x3c200fc007003e) (w 0x584202840b0866 0x11428f8595034e 0xbb43b080ab00c2 0x34414b82a70c02))) (q (q (w 0x120c1f583e90076 0xf4424383b7004e 0xfb40ae808c8043 0x122401084831266) (w 0x44a012c01f000a 0x842418025002e 0x2da00bc01f0912 0x180401382ed008a)) (q (w 0x1912012c01701fe 0x1e5c01ac5e70142 0xedc05780c904aa 0x2dc01dc4870912) (w 0x9400e801b0426 0x8400b80ff0c02 0xcc244801f004e 0x19bc0f98660802f)))) (q (q (q (w 0x18f200ec65d0cda 0x7431d864301de 0x15f4109824f12da 0xa7c00d81290b2a) (w 0xbb40e18061019a 0x18fc0dc848302ee 0x11c0a2805901fe 0xcc2448487004e)) (q (w 0x59c46084b68037 0x32422b8301006a 0x17e42228449015e 0xebc07b825f03ce) (w 0x18f404480c3001e 0x1804006863b0c6e 0x3343db857d0156 0x6c05a87670c7e))) (q (q (w 0x190400f8489004e 0x4c3a6400f890e 0x84c00a877a803b 0xcc00781c5003a) (w 0x8604b8212801f 0x96c012c0ad00d1 0x13ac30080bd006b 0x6c01c80270172)) (q (w 0x18fc3c38642808b 0x954202840b0c76 0x16541db8045015e 0x121c013848900c2) (w 0x82007c00f0906 0xcc00d800f003a 0x97c01a400f8912 0x9c05c806d09d6))))) (q (q (q (w 0x55420082130076 0xb6c10481c1059e 0x1f8c21e8437033e 0x5c00f8005003a) (w 0x158c3f14017801e 0x3fc02388750912 0x56200dc00f002e 0x21d4244801b0d76)) (q (w 0x7c0a281b900b2 0x3c00b80ff008e 0x104011400f8906 0x6f40da4017800a) (w 0x101200dc14502ee 0x144314401d83da 0x25bc100401f8ca2 0x26a00ec181003a))) (w 0x159c05d80d500aa 0x218172 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150620989088540393569),(1,182),(7,113812004331655),(8,186),(11,8486434621845811880075),(13,8892172917275381571719),(14,9298240006267967332527),(15,579423645832091459789945266202),(16,576510785048797203),(18,19194429595),(19,129),(20,4722852930459380867114),(21,1035928528602734689),(22,9335169527061703041229),(23,428),(24,1116992773615460380),(25,185),(27,60),(28,189),(30,56),(31,129205167022126),(36,8590319647),(37,16980091037),(39,76473450479738995382894798),(41,1548344),(43,1117025214175879373),(46,16107610289),(47,93469629595694),(49,16644489368),(51,139100906021032),(53,15100780697),(55,842273747042099354),(56,1058470171138973835),(57,842269349062525062),(58,1139534413333717165),(59,76473708765680674817933492),(60,1058448728514699406),(61,1085484072120484009),(62,9335142501614574313625),(63,72844680538322124993282214),(64,116560246309013),(65,8634112177563386011744),(66,70374851338269),(67,991287),(69,19193389078),(71,19193389082),(78,8633923006042299809964),(79,100066162573335),(80,1024029),(81,9335169527061702992077),(85,3539072),(88,8080516178032161185927),(89,136904298463389),(96,824256599686324359),(98,103916399558813),(99,9298240005716868702286),(101,8634062628076712550547),(102,3473536),(103,2621500),(105,8080516178031825715357),(109,76473450479738995181469876),(113,1117005969499996217),(115,1117024661197946937),(116,59),(117,138555109113911),(118,1089991519904153746),(121,981897978934206557),(122,1058466323519627468),(124,71031291808897980798419078),(125,123708481200285),(126,623996742129880823407181561916),(142,20268302378),(144,132503030800430),(175,623996742093032377855052742828),(181,6899911046515867771027),(184,576510785384693830),(185,17531121683048928624328710),(186,12765628834750780792858),(194,1085468127255675049),(204,73148646149313139567640714),(213,6973693518111768363158),(248,14698143899),(252,842273747645841542),(259,1058448729185902765),(261,846779546565034131),(271,1058470171944280203),(277,10671579283),(278,6936818045462168944774),(288,14698111110),(289,986391133134340230),(320,1139543211708489904),(357,71032730812578761746538634),(420,1914089222441812010),(458,129207784136843),(571,16107962574),(618,213856219643910),(624,224851335921670),(626,932333094467477639),(629,3514655),(632,1139543212648267957),(666,15101239507),(676,3547457),(678,1094477526070542490),(682,27381104716),(691,3514715),(713,4722848418613416312911),(735,8080516174183870578843),(754,113260167438364),(783,8486484121854260568154),(787,119860592648282),(793,129207784038539),(804,8265123242997524987979),(844,13892804747),(846,3547423),(847,1058448728514674830),(854,8634062630277010899082),(875,102814874558598),(876,1966304),(882,3481903),(885,1117027414004408500),(899,932341340804694166),(901,26038927436),(904,102815008776326),(917,128656685744225),(933,623996742093032377854448730280),(935,102816753819802),(950,2039922),(952,1499250),(953,933942),(956,100615985488010),(961,123709622419609),(982,1859767),(984,1139513522210095274),(987,3481963),(990,842269349196808334),(1016,15101239456),(1032,136904298455193),(1067,102816485294234),(1077,1094495119531794579),(1081,626472622208523650349258932396),(1088,139104932864160),(1091,824246703410585742),(1096,1058448728716075162),(1100,8486322025257252274310),(1102,896312544523829383),(1121,1058470170803527855),(1148,129207784546474),(1150,1008892086827352125),(1157,986399381686542483),(1158,102816753819818),(1159,101716571013289),(1160,139104395583661),(1161,1013397337601654926),(1169,132503232192687),(1191,6789226075725204021383),(1193,13355924648408021327914),(1196,8043492070650799120522),(1200,1062978719843836079),(1201,842273747646120104),(1211,123709554942109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2551980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x6600c80130d3d 0x1dca011c03904b5 0xd63b6866d010e 0x1c2a01dc0270b25) (w 0x212020c36306ca 0x10fc1864045804e 0x1560eb803480a3 0x1baa02cc43f076d)) (q (w 0x9c0554061887e 0x1b601380cc80d3 0x21ca042c86b0069 0x9c0b84087887e) (w 0x23621f80fc8113 0x28a03bc43f00ed 0x9c0004095887e 0xb621f802c8003))) (q (q (w 0x66201ac54d0069 0x9c0144097887e 0x1f621f807c8053 0x12204dc43f01d9) (w 0x9c00f4049804e 0x860138020803f 0x18b403683af0691 0x187c1fc40278c56)) (q (w 0xa603687b70052 0x23a051c33d01f5 0x28c031408f817e 0x28e08a80b312ee) (w 0x17dc045806b013d 0x22e051802f09d6 0xa04fc2290079 0x90c07c40a38912)))) (q (q (q (w 0x142055c145043e 0x12b41d240518a6a 0x2ce0d58256815f 0x1e43de88570259) (w 0x38c01e40798302 0x36c02784f0816b 0x4b44b187b0809f 0x1b4372811c816f)) (q (w 0x2ee06280108173 0xb1400486990135 0x5ca004c0030ee2 0xaec4a983f70326) (w 0x143d682ca8137 0x4b205ec011008e 0x6c0c2807f0166 0x81c096401b828a))) (q (q (w 0x4c00d805d121e 0x5140088181036a 0x1dc128835a8167 0x16400e805106ee) (w 0x2cc24482130906 0x1dc40da801b00ba 0x4c05e80110302 0x42003c145000e)) (q (w 0x1e0a280070d3e 0x1a2009c1610171 0x6f4300401b8a92 0x1760bb860080a3) (w 0x180203bc0790c01 0x9bc06740799186 0x7e00f86468167 0x2262014c029004d))))) (q (q (q (q (w 0x180205cc2ef113a 0x51430040bd827a 0x11e0238600817f 0x132021c0430c01) (w 0x6d4300404d8346 0x3160bf86008187 0x1802066c1ad0c01 0x243c30040d19222)) (q (w 0x36e165860081ab 0x180206ec69f0c01 0x253c30040e38e0e 0x3be2df860081db) (w 0x1802078c1850c01 0x3e430040f7845a 0x3ee0b5860081f3 0x27207ec8910c01))) (q (q (w 0x2584300409d8346 0x1c6038860081ff 0x1802058c0b10c01 0x248c300407f80fe) (w 0x5e00b86008203 0x180200ec01d0c01 0x1cc30040198032 0x2ae055860080e7)) (q (w 0x1802009c1a30025 0x2e43004007800e 0x15c07a838e8173 0x15e1d583a90fe2) (w 0x1de400580d701c5 0x120c00140098012 0x18603080ae81af 0x2e404280470015)))) (q (q (q (w 0x4401f80170586 0xb0c03c80590ee2 0x73c00840178022 0x1e61398010808f) (w 0x4201fc03f0021 0x37c008408581c2 0x2e606c8010815f 0x4206cc2550021)) (q (w 0x32400840df84a2 0x38612b80108193 0x42071c25b0021 0x15400840f584b2) (w 0x17602e801080ab 0x42062c0c50021 0x93c008410383aa 0x41e1298010820b))) (q (q (w 0x42084c7110021 0x82c008410b8e9e 0x36e06d8010821b 0x4206ec0dd0021) (w 0x258c008410f921a 0x45648580108227 0x42077c0ef0021 0x3dc00841198dae)) (q (w 0x3e607c801081ef 0x4207dc0fb0021 0x3f40084035806a 0x32e065801081fb) (w 0x42069c0d30021 0x3fc008409d813a 0x1be037801081ff 0x42033c0670021)))))) (q (q (q (q (q (w 0x1fc00840b18162 0x1d603a801080ff 0x4200ec01d0021 0x64008400f801e) (w 0x8e01180108033 0x42039c0730021 0x7e400840ab8156 0x1de03b8010823b)) (q (w 0x26a008c0b70021 0xa041ae409b81d2 0x25409682cd0242 0x2de062803f00f2) (w 0x2aa074c03901e9 0x3f401a807f00b2 0x2fc109407f807e 0xa14087800b0032))) (q (q (w 0x14408980e100ce 0x1fc04280af01de 0x6601f80f101a6 0xc007803901ed) (w 0xb3408a80968073 0x19e04a80c5016e 0x344033806f0185 0x84a033c0190906)) (q (w 0x1be3a5815f017a 0x31404b81030196 0x19c241801900ba 0x44c07440198046) (w 0x1dc400c80510242 0xc36c80390033 0x1a434e802480a3 0x36a028c051004b)))) (q (q (q (w 0x31c0134067872a 0x1fe0078000804f 0x1fc06d80050001 0x46402285ea800b) (w 0xc007807101f2 0x14432385fb00b2 0x19c3198076808b 0x164002804501b6)) (q (w 0xc3b8800300a2 0x11603f8638800b 0xbfc01d407f8006 0x138426a85550082) (w 0xaec178808f0042 0x1a7439586270c4a 0xac00685f900d2 0x1400180510c86))) (q (q (w 0xa84044400d80fe 0x18a4010808f0136 0x191c32880830c92 0x1edc00685fb0c9e) (w 0x1fc034806d0d3a 0xc3b88051000a 0x5d2002c0030906 0x6423b400d86d2)) (q (w 0x1405881f10012 0x10c08840098006 0x600080198132 0x18dc312800d0bcd) (w 0xbc2b3800d8c7a 0x2c02180bf01ba 0x2b406480b90456 0x2431c80450002))))) (q (q (q (q (w 0x1792000c003000a 0x35c00040058142 0x2608280868003 0x22c2f180b30c2d) (w 0x354109401b8036 0x1e44ac812d017a 0x8601f80e10096 0x4b402d810f014d)) (q (w 0x1ac3c1895901ca 0x2ec08d80568057 0x8400e80f10056 0x47407c80e10342) (w 0x120c07f88f900e2 0x1c00b877100b2 0x5e01f80030002 0xd408e80590c65))) (q (q (w 0x4003807701fa 0x90200ec03f0006 0x740018001000e 0x19c02c8770800f) (w 0x7400b8003000e 0x11c0048054800f 0x174003800301d2 0x2e05f800a8013)) (q (w 0x243b882f7004d 0x18fc003803902c2 0xc24180230006 0xe0403084b88013) (w 0x414089843b00f6 0xb407480470202 0xc00080090ee2 0x42c109400180ba)))) (q (q (q (w 0x1bc0668121025a 0x1ab404b80650206 0x31402e80030ee2 0x102c014863c802f) (w 0x3a402381010876 0x1dc40b08001002e 0x1c01c80030012 0x9400184830046)) (q (w 0x854029810c8003 0xc00c807301f6 0x3b2003c0230002 0x8ac06c80730066) (w 0x260018001000e 0x24084804300bd 0x1c05c822b0016 0x605180010006))) (q (q (w 0x1e32c88fd0119 0x2004c01301c5 0x11c043400b8092 0x2c2fc4013813a) (w 0x4e03a80128017 0x2601b825f0011 0x200bc7ad009d 0x1432240098012)) (q (w 0x1b6400b8483000e 0x2c00481f10192 0x3400f40058006 0x18e2003c02f0ace) (w 0x2b4002800701e6 0x2c00481f10192 0xc0078108800b 0x160058009000a))))))) (q (q (q (q (w 0x1e321809f0bb1 0x22006c2f701cd 0x1200bc00b0212 0x35c00340199102) (w 0x1c08b8018800f 0x1a00cc0050016 0x76002800b1022 0x1c08b807d0755)) (q (w 0x6a00fc0050016 0x33c018826f01d6 0x6e0348549007a 0x29410983370101) (w 0x6c010c0330152 0x5c0488913002a 0x24064801d003e 0x140058007022e))) (q (q (w 0x2d4006803c803f 0xeac0168782801b 0x8e002800b022e 0x360038019001a) (w 0x41c02680c10021 0x4c03a888701be 0x400c8023001a 0x1c08b80090172)) (q (w 0x3600f80050016 0x82008c0c90035 0x24c443804d002a 0x45c006801d0022) (w 0x2e40028001000e 0x600580090192 0x4031800f002d 0x139400b400781ae)))) (w 0x40028007022e 0x187710016 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h32 h43 h55 h59 h61 h95 h96 h107 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2551980 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1364 u31 31) u59 59),Z2736,(R (R Z4023 u43 43) u107 107)⟩,⟨(R Z510 u66 66),(R Z1549 u96 96),(R u127 (R u123 Z3049 123) 127),(R Z510 u66 66)⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z2083,Z3465,(R (R (R Z749 u7 7) u16 16) u31 31)⟩,⟨Z1064,Z2367,Z3800,Z1064⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1404,Z2783,Z4063⟩,⟨(R Z588 u16 16),Z1765,Z3177,(R Z588 u16 16)⟩,⟨(R u18 Z890 18),(R u98 Z2157 98),Z3560,(R u18 Z890 18)⟩,⟨(R u82 Z1120 82),(R Z2458 u16 16),Z3837,(R u82 Z1120 82)⟩⟩,⟨⟨Z342,Z1453,Z2921,(R (R Z4121 u43 43) u107 107)⟩,⟨Z634,Z1886,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z634⟩,⟨Z950,Z2269,Z3615,Z950⟩,⟨(R (R Z1229 u72 72) u96 96),(R (R Z2620 u55 55) u59 59),Z3875,(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u32 Z1501 32),Z2972,Z4159⟩,⟨Z664,(R u98 Z1950 98),Z3327,Z664⟩,⟨Z1023,Z2329,Z3726,Z1023⟩,⟨Z1288,Z2683,Z3943,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u123 Z1376 123),(R (R Z2752 u119 119) u125 125),Z4034⟩,⟨Z524,(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R u127 (R u123 Z3062 123) 127),Z524⟩,⟨(R Z771 u95 95),Z2109,Z3495,(R Z771 u95 95)⟩,⟨(R Z1072 u81 81),Z2371,Z3806,(R Z1072 u81 81)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1413 32),Z2794,Z4105⟩,⟨(R Z616 u68 68),Z1791,(R Z3200 u61 61),(R Z616 u68 68)⟩,⟨(R u82 Z907 82),Z2223,Z3575,(R u82 Z907 82)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3849,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z346,(R (R Z1470 u31 31) u61 61),(R (R Z2938 u59 59) u61 61),Z4127⟩,⟨Z647,Z1898,(R u63 (R u32 Z3268 32) 63),Z647⟩,⟨(R Z966 u81 81),Z2277,Z3619,(R Z966 u81 81)⟩,⟨Z1247,(R u123 Z2634 123),Z3880,Z1247⟩⟩,⟨⟨(R u65 Z450 65),Z1510,(R Z2991 u50 50),Z4163⟩,⟨(R Z694 u16 16),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3335,(R Z694 u16 16)⟩,⟨Z1032,Z2333,Z3741,Z1032⟩,⟨(R u82 Z1316 82),(R Z2694 u114 114),Z3951,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u123 Z1387 123),Z2762,Z4045⟩,⟨Z543,(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),(R Z3092 u59 59),Z543⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z2122 34),Z3521,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2381,Z3817,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1436,Z2859,Z4111⟩,⟨Z622,(R u98 Z1828 98),Z3222,Z622⟩,⟨Z922,(R (R Z2245 u36 36) u43 43),Z3589,Z922⟩,⟨Z1161,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3860,Z1161⟩⟩,⟨⟨(R u1 Z414 1),Z1479,(R u123 Z2952 123),Z4136⟩,⟨Z652,(R u40 (R u34 Z1906 34) 40),(R u63 (R u32 Z3273 32) 63),Z652⟩,⟨(R u18 Z972 18),(R Z2300 u61 61),Z3637,(R u18 Z972 18)⟩,⟨Z1267,Z2647,Z3884,Z1267⟩⟩,⟨⟨Z460,Z1532,Z3003,Z4167⟩,⟨Z713,(R u40 Z2013 40),Z3417,Z713⟩,⟨Z1043,Z2345,Z3763,Z1043⟩,⟨(R u82 Z1325 82),Z2706,Z3958,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u32 Z1399 32),(R Z2778 u50 50),(R (R Z4054 u43 43) u107 107)⟩,⟨Z555,(R u98 Z1736 98),(R u123 Z3099 123),Z555⟩,⟨Z816,(R u98 Z2145 98),Z3538,Z816⟩,⟨(R u82 Z1107 82),(R u63 Z2396 63),Z3829,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1443 u96 96),(R (R Z2907 u119 119) u128 128),(R (R Z4115 u43 43) u107 107)⟩,⟨Z630,Z1860,(R (R Z3226 u125 125) u128 128),Z630⟩,⟨Z937,Z2265,Z3595,Z937⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3866,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1496 u95 95) u125 125),Z2966,Z4140⟩,⟨Z658,(R u98 Z1936 98),Z3319,Z658⟩,⟨(R u82 Z1000 82),(R (R Z2323 u111 111) u125 125),Z3684,(R u82 Z1000 82)⟩,⟨Z1280,(R (R Z2673 u36 36) u50 50),(R (R Z3929 u43 43) u107 107),Z1280⟩⟩,⟨⟨Z488,Z1536,(R Z3015 u114 114),Z488⟩,⟨Z737,(R u40 (R u8 Z2027 8) 40),Z3452,Z737⟩,⟨Z1052,Z2359,Z3784,Z1052⟩,⟨Z1337,(R (R Z2722 u55 55) u61 61),(R (R Z3970 u43 43) u107 107),Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1366 u31 31) u59 59),(R (R Z2747 u119 119) u125 125),Z4025⟩,⟨Z512,(R Z1550 u96 96),(R u127 (R u123 Z3051 123) 127),Z512⟩,⟨Z751,(R (R Z2086 u33 33) u43 43),Z3467,Z751⟩,⟨Z1065,Z2368,Z3801,Z1065⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R u32 Z1407 32),Z2787,Z4064⟩,⟨Z597,(R (R (R Z1768 u33 33) u36 36) u43 43),Z3195,Z597⟩,⟨(R u18 Z894 18),(R u98 Z2158 98),Z3561,(R u18 Z894 18)⟩,⟨Z1129,Z2474,Z3839,Z1129⟩⟩,⟨⟨Z343,Z1455,(R (R Z2933 u59 59) u61 61),(R (R Z4122 u43 43) u107 107)⟩,⟨Z638,Z1892,(R u63 Z3265 63),Z638⟩,⟨Z951,(R Z2272 u107 107),Z3616,Z951⟩,⟨(R (R Z1234 u72 72) u96 96),(R u123 Z2628 123),Z3876,(R (R Z1234 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z446 65),(R u32 Z1502 32),Z2977,Z4160⟩,⟨Z665,(R u40 Z1963 40),Z3328,Z665⟩,⟨Z1025,Z2330,Z3730,Z1025⟩,⟨(R u18 Z1290 18),Z2690,Z3944,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u123 Z1377 123),Z2753,Z4038⟩,⟨(R Z534 u43 43),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u123 (R Z3068 u107 107) 123),(R Z534 u43 43)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2112 u97 97) u107 107),Z3496,(R (R Z773 u95 95) u111 111)⟩,⟨(R Z1074 u81 81),Z2374,Z3808,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),Z1414,(R Z2802 u114 114),Z4108⟩,⟨(R Z617 u68 68),(R (R Z1796 u97 97) u107 107),(R Z3201 u61 61),(R Z617 u68 68)⟩,⟨(R u82 Z910 82),Z2235,Z3577,(R u82 Z910 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3854,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z1471 u31 31) u61 61),(R u123 Z2940 123),Z4131⟩,⟨Z648,(R Z1900 u97 97),(R u63 Z3269 63),Z648⟩,⟨(R Z967 u81 81),Z2289,Z3620,(R Z967 u81 81)⟩,⟨Z1248,(R u123 Z2635 123),Z3881,Z1248⟩⟩,⟨⟨(R u65 Z452 65),(R u32 Z1513 32),Z2992,Z4164⟩,⟨(R (R Z695 u6 6) u16 16),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3337,(R (R Z695 u6 6) u16 16)⟩,⟨Z1037,Z2339,Z3756,Z1037⟩,⟨(R u82 Z1319 82),(R Z2695 u114 114),Z3952,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1388 u95 95),Z2767,Z4046⟩,⟨Z544,(R u32 (R (R Z1632 u16 16) u24 24) 32),(R Z3093 u59 59),Z544⟩,⟨Z804,(R u34 Z2125 34),Z3524,Z804⟩,⟨(R u18 Z1083 18),(R u63 Z2385 63),Z3823,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1440,(R (R Z2881 u24 24) u55 55),Z4112⟩,⟨Z624,(R u98 Z1839 98),Z3223,Z624⟩,⟨Z926,(R (R Z2247 u36 36) u43 43),Z3591,Z926⟩,⟨Z1167,Z2525,Z3861,Z1167⟩⟩,⟨⟨(R u1 Z417 1),Z1481,(R u123 Z2954 123),Z4137⟩,⟨Z654,(R u34 Z1910 34),(R u63 (R u32 Z3274 32) 63),Z654⟩,⟨(R u18 Z985 18),(R Z2302 u61 61),Z3639,(R u18 Z985 18)⟩,⟨Z1271,Z2652,Z3885,Z1271⟩⟩,⟨⟨Z472,Z1533,Z3004,Z472⟩,⟨Z720,(R u40 Z2019 40),Z3424,Z720⟩,⟨(R Z1044 u17 17),Z2356,Z3765,(R Z1044 u17 17)⟩,⟨(R u82 Z1329 82),Z2707,Z3959,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u32 Z1400 32),(R Z2779 u50 50),Z4056⟩,⟨(R Z562 u107 107),(R u98 Z1739 98),(R u123 Z3100 123),(R Z562 u107 107)⟩,⟨(R (R Z824 u72 72) u96 96),(R u98 Z2148 98),Z3539,(R (R Z824 u72 72) u96 96)⟩,⟨(R u82 Z1109 82),(R u63 Z2398 63),Z3830,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z1445 u96 96),(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R Z4118 u43 43) u107 107)⟩,⟨Z631,Z1866,(R (R Z3227 u125 125) u128 128),Z631⟩,⟨(R Z940 u17 17),Z2266,Z3596,(R Z940 u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2594,Z3868,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),Z2968,Z4153⟩,⟨Z659,(R u98 Z1937 98),Z3320,Z659⟩,⟨(R u82 Z1007 82),(R (R Z2325 u111 111) u125 125),Z3697,(R u82 Z1007 82)⟩,⟨(R Z1283 u81 81),Z2678,Z3930,(R Z1283 u81 81)⟩⟩,⟨⟨Z497,Z1545,(R Z3016 u114 114),Z497⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u40 (R u8 Z2031 8) 40),Z3460,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨Z1057,Z2361,Z3787,Z1057⟩,⟨Z1341,(R (R Z2724 u55 55) u61 61),Z3972,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1367 u31 31) u59 59),(R (R Z2748 u119 119) u125 125),Z4031⟩,⟨Z518,(R Z1552 u96 96),(R u127 (R u123 Z3055 123) 127),Z518⟩,⟨Z752,Z2096,Z3488,Z752⟩,⟨Z1069,Z2369,Z3803,Z1069⟩⟩,⟨⟨(R u1 Z211 1),Z1410,Z2788,(R (R Z4103 u43 43) u107 107)⟩,⟨(R Z612 u68 68),Z1778,(R Z3198 u61 61),(R Z612 u68 68)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2160 98),Z3572,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3847,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z344,Z1464,(R (R Z2934 u59 59) u61 61),(R (R Z4123 u43 43) u107 107)⟩,⟨Z645,Z1893,(R u63 Z3266 63),Z645⟩,⟨Z960,(R Z2273 u107 107),Z3617,Z960⟩,⟨Z1235,(R u123 Z2629 123),Z3877,Z1235⟩⟩,⟨⟨(R u65 Z447 65),(R u32 Z1503 32),Z2978,Z4161⟩,⟨Z666,(R (R Z1984 u7 7) u55 55),Z3331,Z666⟩,⟨Z1026,Z2331,Z3735,Z1026⟩,⟨(R u18 Z1296 18),Z2691,Z3949,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨Z88,(R u123 Z1382 123),Z2755,(R (R Z4039 u43 43) u107 107)⟩,⟨Z539,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z3071,Z539⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2114 u97 97) u107 107),Z3505,(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1075 u81 81),Z2375,Z3809,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),Z1423,(R Z2804 u114 114),Z4109⟩,⟨Z618,(R (R Z1798 u97 97) u107 107),Z3220,Z618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2239,Z3578,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1156,Z2488,Z3858,Z1156⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z1473 u31 31) u61 61),(R u123 Z2941 123),Z4132⟩,⟨Z650,(R Z1901 u97 97),(R u63 Z3270 63),Z650⟩,⟨(R Z969 u81 81),(R Z2297 u61 61),Z3632,(R Z969 u81 81)⟩,⟨(R Z1256 u17 17),(R u123 Z2640 123),Z3882,(R Z1256 u17 17)⟩⟩,⟨⟨Z455,(R u32 Z1515 32),Z2997,Z4165⟩,⟨Z700,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3339,Z700⟩,⟨Z1038,Z2341,Z3758,Z1038⟩,⟨(R u82 Z1322 82),(R Z2697 u114 114),Z3955,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1394,Z2768,Z4048⟩,⟨Z546,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),(R Z3094 u59 59),Z546⟩,⟨Z807,(R u34 Z2126 34),Z3528,Z807⟩,⟨(R (R Z1100 u6 6) u24 24),(R u63 Z2390 63),Z3826,(R (R Z1100 u6 6) u24 24)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1441 u96 96),Z2898,Z4113⟩,⟨Z626,(R (R Z1850 u68 68) u104 104),(R (R Z3224 u125 125) u128 128),Z626⟩,⟨Z934,Z2261,Z3593,Z934⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3862,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),Z1490,(R Z2963 u125 125),Z4138⟩,⟨Z656,(R u40 (R u34 Z1917 34) 40),Z3317,Z656⟩,⟨(R u82 Z997 82),Z2307,Z3641,(R u82 Z997 82)⟩,⟨Z1273,Z2656,Z3886,Z1273⟩⟩,⟨⟨(R Z483 u2 2),Z1534,Z3010,(R Z483 u2 2)⟩,⟨Z722,(R u40 (R u8 Z2020 8) 40),Z3428,Z722⟩,⟨(R Z1046 u17 17),Z2357,Z3773,(R Z1046 u17 17)⟩,⟨(R u82 Z1331 82),Z2719,Z3960,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u32 Z1401 32),Z2781,Z4059⟩,⟨(R Z564 u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3111,(R Z564 u107 107)⟩,⟨(R (R Z827 u72 72) u96 96),(R u98 Z2151 98),Z3540,(R (R Z827 u72 72) u96 96)⟩,⟨(R u82 Z1113 82),(R u63 Z2402 63),Z3833,(R u82 Z1113 82)⟩⟩,⟨⟨Z340,Z1447,(R (R (R Z2910 u104 104) u119 119) u128 128),(R (R Z4119 u43 43) u107 107)⟩,⟨Z632,Z1880,(R Z3229 u128 128),Z632⟩,⟨Z948,Z2267,Z3613,Z948⟩,⟨Z1212,(R (R Z2615 u55 55) u59 59),Z3873,Z1212⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1499 u95 95) u125 125),Z2969,Z4155⟩,⟨Z660,(R u98 Z1938 98),Z3321,Z660⟩,⟨(R u82 Z1009 82),(R (R Z2326 u111 111) u125 125),Z3703,(R u82 Z1009 82)⟩,⟨(R Z1285 u81 81),Z2679,Z3937,(R Z1285 u81 81)⟩⟩,⟨⟨(R Z507 u66 66),Z1546,(R Z3017 u114 114),(R Z507 u66 66)⟩,⟨(R (R Z747 u16 16) u31 31),Z2064,Z3462,(R (R Z747 u16 16) u31 31)⟩,⟨Z1058,Z2363,Z3789,Z1058⟩,⟨Z1343,(R (R Z2726 u55 55) u61 61),Z3977,Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 Z1371 123),(R (R Z2750 u119 119) u125 125),Z4033⟩,⟨Z520,(R u32 Z1619 32),(R u127 (R u123 Z3057 123) 127),Z520⟩,⟨Z755,Z2097,Z3493,Z755⟩,⟨(R Z1070 u81 81),Z2370,Z3805,(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1412 32),Z2793,Z4104⟩,⟨(R Z615 u68 68),Z1779,(R Z3199 u61 61),(R Z615 u68 68)⟩,⟨(R u82 Z906 82),(R u98 Z2163 98),Z3574,(R u82 Z906 82)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R Z2484 u111 111) u128 128),Z3848,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z345,(R (R Z1469 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),Z4124⟩,⟨Z646,Z1894,(R u63 Z3267 63),Z646⟩,⟨(R Z964 u81 81),Z2276,Z3618,(R Z964 u81 81)⟩,⟨Z1236,Z2630,Z3879,Z1236⟩⟩,⟨⟨(R u65 Z449 65),(R u32 Z1504 32),(R Z2990 u50 50),Z4162⟩,⟨Z671,Z1997,Z3333,Z671⟩,⟨Z1027,Z2332,Z3739,Z1027⟩,⟨(R u18 Z1299 18),Z2692,(R (R Z3950 u43 43) u107 107),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u123 Z1383 123),Z2761,Z4041⟩,⟨Z541,(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),Z3085,Z541⟩,⟨(R (R Z775 u95 95) u111 111),Z2117,Z3517,(R (R Z775 u95 95) u111 111)⟩,⟨Z1076,Z2380,Z3816,Z1076⟩⟩,⟨⟨(R u65 Z231 65),Z1428,(R Z2805 u114 114),Z4110⟩,⟨Z621,(R u98 Z1827 98),Z3221,Z621⟩,⟨Z917,Z2242,Z3579,Z917⟩,⟨Z1158,Z2499,Z3859,Z1158⟩⟩,⟨⟨Z406,Z1478,(R u123 Z2942 123),Z4135⟩,⟨Z651,(R Z1903 u97 97),(R u63 (R u32 Z3271 32) 63),Z651⟩,⟨Z970,(R Z2299 u61 61),Z3633,Z970⟩,⟨Z1262,(R Z2643 u119 119),Z3883,Z1262⟩⟩,⟨⟨Z459,(R u32 Z1516 32),Z2998,Z4166⟩,⟨Z710,(R (R Z2010 u111 111) u119 119),Z3341,Z710⟩,⟨Z1039,Z2343,Z3762,Z1039⟩,⟨(R u82 Z1323 82),Z2700,Z3957,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 Z1395 32),Z2773,Z4049⟩,⟨Z550,(R u98 Z1735 98),(R Z3096 u59 59),Z550⟩,⟨Z810,(R u34 Z2131 34),Z3536,Z810⟩,⟨(R u82 Z1103 82),(R u63 Z2392 63),Z3828,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1442 u96 96),(R (R (R Z2906 u104 104) u119 119) u128 128),(R (R Z4114 u43 43) u107 107)⟩,⟨Z628,Z1852,(R (R Z3225 u125 125) u128 128),Z628⟩,⟨Z935,Z2262,Z3594,Z935⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3864,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),Z2965,Z4139⟩,⟨Z657,(R u34 Z1922 34),Z3318,Z657⟩,⟨(R u82 Z998 82),Z2311,Z3644,(R u82 Z998 82)⟩,⟨Z1274,Z2665,Z3923,Z1274⟩⟩,⟨⟨Z486,Z1535,(R Z3013 u114 114),Z486⟩,⟨Z724,(R u40 (R u8 Z2021 8) 40),Z3434,Z724⟩,⟨Z1051,Z2358,Z3774,Z1051⟩,⟨(R u82 Z1332 82),(R (R Z2721 u55 55) u61 61),Z3964,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z1403,Z2782,Z4062⟩,⟨Z565,Z1746,(R Z3123 u128 128),Z565⟩,⟨(R (R Z829 u72 72) u96 96),(R u98 Z2154 98),Z3543,(R (R Z829 u72 72) u96 96)⟩,⟨(R u82 Z1115 82),Z2435,Z3835,(R u82 Z1115 82)⟩⟩,⟨⟨Z341,Z1452,Z2912,(R (R Z4120 u43 43) u107 107)⟩,⟨Z633,Z1881,(R u63 Z3235 63),Z633⟩,⟨Z949,Z2268,Z3614,Z949⟩,⟨Z1215,(R (R Z2616 u55 55) u59 59),Z3874,Z1215⟩⟩,⟨⟨(R u65 Z441 65),Z1500,Z2971,Z4157⟩,⟨Z663,(R u98 Z1948 98),Z3325,Z663⟩,⟨(R u82 Z1011 82),(R (R Z2328 u111 111) u125 125),Z3704,(R u82 Z1011 82)⟩,⟨(R Z1287 u81 81),Z2680,Z3938,(R Z1287 u81 81)⟩⟩,⟨⟨(R Z509 u66 66),(R Z1547 u96 96),(R u127 (R u123 Z3045 123) 127),(R Z509 u66 66)⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),Z2070,Z3463,(R (R (R Z748 u7 7) u16 16) u31 31)⟩,⟨Z1063,Z2365,Z3792,Z1063⟩,⟨(R (R Z1363 u31 31) u59 59),Z2732,Z3979,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
