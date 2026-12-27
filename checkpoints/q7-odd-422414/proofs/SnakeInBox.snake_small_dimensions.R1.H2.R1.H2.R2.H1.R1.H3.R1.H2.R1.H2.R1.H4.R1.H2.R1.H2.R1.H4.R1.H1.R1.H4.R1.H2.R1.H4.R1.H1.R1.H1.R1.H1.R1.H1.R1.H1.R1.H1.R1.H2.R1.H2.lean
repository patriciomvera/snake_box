import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s423002 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16443482325) (lf 141838208024582) (lf 141838208024582)) (node (lf 53328528777241) (lf 194621209395299) (lf 53328528777241) (lf 53328528777241)) (node (lf 1080959579624636560) (lf 139104933028083) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1581121) (lf 3318163) (lf 1581121) (lf 1581121))) (node (node (lf 13624270987) (lf 66526963769369) (lf 13624270987) (lf 13624270987)) (node (lf 1417385) (lf 66528037642343) (lf 1417385) (lf 1417385)) (node (lf 12685058197) (lf 16712106216) (lf 12685058197) (lf 12685058197)) (node (lf 127007486173319) (lf 3408241) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 14161240211) (lf 6510321693) (lf 14161240211) (lf 14161240211)) (node (lf 15637749927) (lf 129207784521898) (lf 15637749927) (lf 15637749927)) (node (lf 1531963) (lf 3162371) (lf 1531963) (lf 1531963)) (node (lf 12175328513094859710474) (lf 3375485) (lf 12175328513094859710474) (lf 12175328513094859710474))) (node (node (lf 119307817394327) (lf 1843297) (lf 119307817394327) (lf 119307817394327)) (node (lf 11745452199) (lf 202317723664464) (lf 11745452199) (lf 11745452199)) (node (lf 106115557187741) (lf 3547567) (lf 106115557187741) (lf 106115557187741)) (node (lf 62128917192777) (lf 1835104) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 4764917767) (lf 1540279456911474710) (lf 4764917767) (lf 4764917767)) (node (lf 35736342700049) (lf 1892455) (lf 35736342700049) (lf 35736342700049)) (node (lf 100617462112403) (lf 139104933028021) (lf 100617462112403) (lf 100617462112403)) (node (lf 12953551008) (lf 3473761) (lf 12953551008) (lf 12953551008))) (node (node (lf 42333143965709) (lf 136904298930389) (lf 42333143965709) (lf 42333143965709)) (node (lf 1368103) (lf 136904835915977) (lf 1368103) (lf 1368103)) (node (lf 3825655859) (lf 2072701) (lf 3825655859) (lf 3825655859)) (node (lf 5973352521) (lf 3506545) (lf 5973352521) (lf 5973352521))) (node (node (lf 1237015) (lf 68725987057693) (lf 1237015) (lf 1237015)) (node (lf 102815948431499) (lf 68727060930637) (lf 102815948431499) (lf 102815948431499)) (node (lf 846779546229620890) (lf 3482023) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 128656686538890) (lf 3473789) (lf 128656686538890) (lf 128656686538890))) (node (node (lf 972865490711117960) (lf 1585320401323032608) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11745468561) (lf 1666395641519816786) (lf 11745468561) (lf 11745468561)) (node (lf 103916399599773) (lf 3359055) (lf 103916399599773) (lf 103916399599773)) (node (lf 1728595) (lf 1982578) (lf 1728595) (lf 1728595)))) (node (node (node (lf 11208351879) (lf 119311441649815) (lf 11208351879) (lf 11208351879)) (node (lf 106113677893785) (lf 128108608643239) (lf 106113677893785) (lf 106113677893785)) (node (lf 133603213631667) (lf 1135043461982617780) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745101) (lf 3342691) (lf 1745101) (lf 1745101))) (node (node (lf 113811198697611) (lf 8265118743802991411352) (lf 113811198697611) (lf 113811198697611)) (node (lf 127005875314855) (lf 1080992019110232232) (lf 127005875314855) (lf 127005875314855)) (node (lf 12282380438) (lf 1711436585662906428) (lf 12282380438) (lf 12282380438)) (node (lf 13490512009) (lf 3473779) (lf 13490512009) (lf 13490512009))) (node (node (lf 118209782161559) (lf 139103053717661) (lf 118209782161559) (lf 118209782161559)) (node (lf 129204361715851) (lf 139104127393965) (lf 129204361715851) (lf 129204361715851)) (node (lf 102816283967642) (lf 3522845) (lf 102816283967642) (lf 102816283967642)) (node (lf 15906611405) (lf 1245208) (lf 15906611405) (lf 15906611405))) (node (node (lf 102814874558603) (lf 15101304993) (lf 102814874558603) (lf 102814874558603)) (node (lf 16174669993) (lf 134156727894194) (lf 16174669993) (lf 16174669993)) (node (lf 139101174472885) (lf 3359063) (lf 139101174472885) (lf 139101174472885)) (lf 5839151123))) (node (node (node (lf 1138699) (lf 1777753) (lf 1138699) (lf 1138699)) (node (lf 123708011454617) (lf 1044962122311188646) (lf 123708011454617) (lf 123708011454617)) (node (lf 7852204085) (lf 1693419988130267192) (lf 7852204085) (lf 7852204085)) (node (lf 56630687948871) (lf 3506535) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 10403111059) (lf 190221015138330) (lf 10403111059) (lf 10403111059)) (node (lf 127005875298439) (lf 129758144512202) (lf 127005875298439) (lf 127005875298439)) (node (lf 66524816023605) (lf 139104597410012) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638143177) (lf 3449251) (lf 15638143177) (lf 15638143177))) (node (node (lf 1253401) (lf 1843415) (lf 1253401) (lf 1253401)) (node (lf 12684992683) (lf 1974385) (lf 12684992683) (lf 12684992683)) (node (lf 68723570810909) (lf 3326245) (lf 68723570810909) (lf 68723570810909)) (node (lf 936862535504150670) (lf 1523770) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 85837127663781805736280076) (lf 1013430876934635680) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953428113) (lf 2007157) (lf 12953428113) (lf 12953428113)) (node (lf 532527) (lf 3359067) (lf 532527) (lf 532527)) (lf 14295916693)))) (node (node (node (node (lf 1138823) (lf 16443416725) (lf 1138823) (lf 1138823)) (node (lf 35736342732817) (lf 15705358563) (lf 35736342732817) (lf 35736342732817)) (node (lf 1466419) (lf 136905641320629) (lf 1466419) (lf 1466419)) (node (lf 4362575905) (lf 3375457) (lf 4362575905) (lf 4362575905))) (node (node (lf 11476885643) (lf 136903762043093) (lf 11476885643) (lf 11476885643)) (node (lf 1482921) (lf 66528037642313) (lf 1482921) (lf 1482921)) (node (lf 16443220149) (lf 16712106200) (lf 16443220149) (lf 16443220149)) (node (lf 963883583378350214) (lf 3441009) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 14161436819) (lf 8389369885) (lf 14161436819) (lf 14161436819)) (node (lf 1908905) (lf 1941613) (lf 1908905) (lf 1908905)) (node (lf 103916399648939) (lf 3195139) (lf 103916399648939) (lf 103916399648939)) (node (lf 113813212455051) (lf 3391869) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 972865490711134356) (lf 53332287299617) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11745419407) (lf 16175177961) (lf 11745419407) (lf 11745419407)) (node (lf 139101174472891) (lf 3178821) (lf 139101174472891) (lf 139101174472891)) (node (lf 62128917192721) (lf 1884262) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 4765048839) (lf 1540279456911376406) (lf 4765048839) (lf 4765048839)) (node (lf 53328528744465) (lf 1612345848116297798) (lf 53328528744465) (lf 53328528744465)) (node (lf 133602945179827) (lf 136905641074869) (lf 133602945179827) (lf 133602945179827)) (node (lf 178126521466952) (lf 3490145) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 1171471) (lf 136904298930377) (lf 1171471) (lf 1171471)) (node (lf 10846928735012546469894) (lf 136904835915945) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 3691405351) (lf 68727329366109) (lf 3691405351) (lf 3691405351)) (node (lf 14027399367) (lf 3539313) (lf 14027399367) (lf 14027399367))) (node (node (lf 10256632912558071889926) (lf 139103322218709) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 129205167038635) (lf 68727060930605) (lf 129205167038635) (lf 129205167038635)) (node (lf 103366643826858) (lf 3547567) (lf 103366643826858) (lf 103366643826858)) (node (lf 15906480331) (lf 3539325) (lf 15906480331) (lf 15906480331))) (node (node (lf 1269787) (lf 1585320401054597152) (lf 1269787) (lf 1269787)) (node (lf 16174669997) (lf 1666395641519816754) (lf 16174669997) (lf 16174669997)) (node (lf 139100906021037) (lf 3408207) (lf 139100906021037) (lf 139100906021037)) (node (lf 5839167571) (lf 2031736) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 11208417415) (lf 118211661586583) (lf 11208417415) (lf 11208417415)) (node (lf 106113677893777) (lf 127008828350631) (lf 106113677893777) (lf 106113677893777)) (node (lf 133603213598867) (lf 2039929) (lf 133603213598867) (lf 133603213598867)) (node (lf 14228750536) (lf 3359079) (lf 14228750536) (lf 14228750536))) (node (node (lf 113811198697607) (lf 190221686292554) (lf 113811198697607) (lf 113811198697607)) (node (lf 100617059360903) (lf 1117024664621220008) (lf 100617059360903) (lf 100617059360903)) (node (lf 12282282134) (lf 1711436585126035516) (lf 12282282134) (lf 12282282134)) (node (lf 14564335817) (lf 3506547) (lf 14564335817) (lf 14564335817))) (node (node (lf 118209782145171) (lf 139103053652125) (lf 118209782145171) (lf 118209782145171)) (node (lf 129205167022219) (lf 1135039063399415980) (lf 129205167022219) (lf 129205167022219)) (node (lf 1548349) (lf 3178789) (lf 1548349) (lf 1548349)) (node (lf 44535523139655) (lf 1277980) (lf 44535523139655) (lf 44535523139655))) (node (node (lf 85772310036618) (lf 15101272225) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953444497) (lf 134156727763122) (lf 12953444497) (lf 12953444497)) (node (lf 106115557073053) (lf 3424599) (lf 106115557073053) (lf 106115557073053)) (lf 133055135768722))) (node (node (node (lf 5033385995) (lf 66526963769431) (lf 5033385995) (lf 5033385995)) (node (lf 123708011454609) (lf 127558852591782) (lf 123708011454609) (lf 123708011454609)) (node (lf 12685058227) (lf 1693419988130136120) (lf 12685058227) (lf 12685058227)) (node (lf 56630687883271) (lf 3359083) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 12013723795) (lf 1810525) (lf 12013723795) (lf 12013723795)) (node (lf 1035923583082487942) (lf 129758144512170) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 66524816023593) (lf 139104597409980) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638012041) (lf 3506553) (lf 15638012041) (lf 15638012041))) (node (node (lf 88520954929301) (lf 1843407) (lf 88520954929301) (lf 88520954929301)) (node (lf 1548461) (lf 1657386792527921232) (lf 1548461) (lf 1548461)) (node (lf 68723570745373) (lf 3211559) (lf 68723570745373) (lf 68723570745373)) (node (lf 62128917192783) (lf 1572928) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 121506840682651) (lf 1859683) (lf 121506840682651) (lf 121506840682651)) (node (lf 16174817453) (lf 68727597867123) (lf 16174817453) (lf 16174817453)) (node (lf 483383) (lf 3391835) (lf 483383) (lf 483383)) (lf 14832836821)))) (node (node (node (node (lf 1204363) (lf 9003002018649834406036) (lf 1204363) (lf 1204363)) (node (lf 53328528777233) (lf 16242229475) (lf 53328528777233) (lf 53328528777233)) (node (lf 11289668611578937106450) (lf 139104664576181) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1441187618913452064) (lf 3408225) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 13624369291) (lf 136904298930391) (lf 13624369291) (lf 13624369291)) (node (lf 1482925) (lf 66528037642281) (lf 1482925) (lf 1482925)) (node (lf 1098981675319574676) (lf 136905574121688) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1035941177416278150) (lf 3457393) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 954848893111279762) (lf 68725987057749) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1400875) (lf 68727060930667) (lf 1400875) (lf 1400875)) (node (lf 103916399648923) (lf 3350935) (lf 103916399648923) (lf 103916399648923)) (node (lf 129206375243915) (lf 3416479) (lf 129206375243915) (lf 129206375243915))) (node (node (lf 972861642219094152) (lf 1585320401323098192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 96218677297294) (lf 16175145169) (lf 96218677297294) (lf 96218677297294)) (node (lf 103916399665309) (lf 3293509) (lf 103916399665309) (lf 103916399665309)) (node (lf 8855446076609906966672) (lf 1917034) (lf 8855446076609906966672) (lf 8855446076609906966672)))) (node (node (node (lf 11208302727) (lf 1540278906820018198) (lf 11208302727) (lf 11208302727)) (node (lf 53330676293657) (lf 1612345848116297766) (lf 53330676293657) (lf 53330676293657)) (node (lf 133603213615283) (lf 1117027414004367540) (lf 133603213615283) (lf 133603213615283)) (node (lf 1679561) (lf 3514795) (lf 1679561) (lf 1679561))) (node (node (lf 43433863553039) (lf 136904298930329) (lf 43433863553039) (lf 43433863553039)) (node (lf 100617059377319) (lf 136905372803241) (lf 100617059377319) (lf 100617059377319)) (node (lf 100617327796375) (lf 1711436585663037532) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270279) (lf 3359091) (lf 14564270279) (lf 14564270279))) (node (node (lf 100615582834835) (lf 139103322218701) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816082649227) (lf 139104127639757) (lf 102816082649227) (lf 102816082649227)) (node (lf 103366643826842) (lf 3383707) (lf 103366643826842) (lf 103366643826842)) (node (lf 14832771277) (lf 3383707) (lf 14832771277) (lf 14832771277))) (node (node (lf 1946378259) (lf 12986944727638820388896) (lf 1946378259) (lf 1946378259)) (node (lf 12953444521) (lf 1666395641519685682) (lf 12953444521) (lf 12953444521)) (node (lf 139100906021021) (lf 3440975) (lf 139100906021021) (lf 139100906021021)) (node (lf 63227623530515) (lf 2064508) (lf 63227623530515) (lf 63227623530515)))) (node (node (node (lf 13355901063) (lf 14430036119) (lf 13355901063) (lf 13355901063)) (node (lf 123708011454621) (lf 127558852821190) (lf 123708011454621) (lf 123708011454621)) (node (lf 1089973376486105234) (lf 66528306077785) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1630279) (lf 3408231) (lf 1630279) (lf 1630279))) (node (node (lf 927820697673220230) (lf 190221686292506) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 127005875364007) (lf 1630362445917470794) (lf 127005875364007) (lf 127005875364007)) (node (lf 100617260679318) (lf 139104664527069) (lf 100617260679318) (lf 100617260679318)) (node (lf 15638077641) (lf 3375481) (lf 15638077641) (lf 15638077641))) (node (node (lf 118209782145159) (lf 1008927826794610844) (lf 118209782145159) (lf 118209782145159)) (node (lf 1053937981860438154) (lf 1080994218401956012) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 68723570860061) (lf 3195173) (lf 68723570860061) (lf 68723570860061)) (node (lf 1504246261309063182) (lf 1425454) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 1286173) (lf 123709890896033) (lf 1286173) (lf 1286173)) (node (lf 16174817455) (lf 1099011914909499570) (lf 16174817455) (lf 16174817455)) (node (lf 532539) (lf 3473751) (lf 532539) (lf 532539)) (lf 5704933397))) (node (node (node (lf 10403045515) (lf 53332287348761) (lf 10403045515) (lf 10403045515)) (node (lf 1008894837687255184) (lf 127008761233574) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12148170901) (lf 1693419987324829752) (lf 12148170901) (lf 12148170901)) (node (lf 113812943986823) (lf 3457387) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 14161207443) (lf 6510321741) (lf 14161207443) (lf 14161207443)) (node (lf 1384489) (lf 1062978719843958954) (lf 1384489) (lf 1384489)) (node (lf 66524816023577) (lf 139104597278908) (lf 66524816023577) (lf 66524816023577)) (node (lf 1663051) (lf 3187075) (lf 1663051) (lf 1663051))) (node (node (lf 119307280507029) (lf 1761487) (lf 119307280507029) (lf 119307280507029)) (node (lf 1941677) (lf 202317723697256) (lf 1941677) (lf 1941677)) (node (lf 106115557187765) (lf 3162419) (lf 106115557187765) (lf 106115557187765)) (node (lf 53331750412305) (lf 1687630) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 1318945) (lf 63229100089443) (lf 1318945) (lf 1318945)) (node (lf 12953395345) (lf 68727597867093) (lf 12953395345) (lf 12953395345)) (node (lf 483375) (lf 3440987) (lf 483375) (lf 483375)) (lf 16443449557)))) (node (node (node (node (lf 9799024774) (lf 1540279456911474758) (lf 9799024774) (lf 9799024774)) (node (lf 53330676293661) (lf 16242262243) (lf 53330676293661) (lf 53330676293661)) (node (lf 102816619602099) (lf 139104933028053) (lf 102816619602099) (lf 102816619602099)) (node (lf 12953559201) (lf 3440993) (lf 12953559201) (lf 12953559201))) (node (node (lf 15944059559947) (lf 136903762043081) (lf 15944059559947) (lf 15944059559947)) (node (lf 12081004712) (lf 136905372803303) (lf 12081004712) (lf 12081004712)) (node (lf 1499191) (lf 16712007896) (lf 1499191) (lf 1499191)) (node (lf 1035945575462789254) (lf 3482023) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 954862087519248530) (lf 68725987057741) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 102816082665643) (lf 62129722712109) (lf 102816082665643) (lf 102816082665643)) (node (lf 102816351084699) (lf 3449251) (lf 102816351084699) (lf 102816351084699)) (node (lf 129206509461643) (lf 3441021) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 972865490711134344) (lf 1585320401323098144) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12953444525) (lf 64329148555347) (lf 12953444525) (lf 12953444525)) (node (lf 139100906021045) (lf 3162443) (lf 139100906021045) (lf 139100906021045)) (node (lf 8855446076609906933904) (lf 1966192) (lf 8855446076609906933904) (lf 8855446076609906933904)))) (node (node (node (lf 10134610055) (lf 14564384919) (lf 10134610055) (lf 10134610055)) (node (lf 53330676293649) (lf 1612345848116068390) (lf 53330676293649) (lf 53330676293649)) (node (lf 102816619585683) (lf 1135041812513849524) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745097) (lf 3162467) (lf 1745097) (lf 1745097))) (node (node (lf 96216999387275) (lf 136903761928345) (lf 96216999387275) (lf 96216999387275)) (node (lf 100616656707719) (lf 136904835670185) (lf 100616656707719) (lf 100616656707719)) (node (lf 12282380454) (lf 1711436585663037500) (lf 12282380454) (lf 12282380454)) (node (lf 15638012103) (lf 3424627) (lf 15638012103) (lf 15638012103))) (node (node (lf 100615582834823) (lf 139103322218653) (lf 100615582834823) (lf 100615582834823)) (node (lf 129205167055019) (lf 139104127639725) (lf 129205167055019) (lf 129205167055019)) (node (lf 103366643761306) (lf 3211543) (lf 103366643761306) (lf 103366643761306)) (node (lf 15906513101) (lf 1179664) (lf 15906513101) (lf 15906513101))) (node (node (lf 3959660571) (lf 15101305049) (lf 3959660571) (lf 3959660571)) (node (lf 11745435793) (lf 1666395090623021106) (lf 11745435793) (lf 11745435793)) (node (lf 106115557138589) (lf 3457359) (lf 106115557138589) (lf 106115557138589)) (lf 7718232147))) (node (node (node (lf 900812294115631238) (lf 972895731106496662) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 106113677861009) (lf 127558852821158) (lf 106113677861009) (lf 106113677861009)) (node (lf 3825639475) (lf 1693419988130267224) (lf 3825639475) (lf 3825639475)) (node (lf 56630687899719) (lf 3457383) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 12013707411) (lf 190221686226970) (lf 12013707411) (lf 12013707411)) (node (lf 127005338427527) (lf 1630362445917470762) (lf 127005338427527) (lf 127005338427527)) (node (lf 66524279136281) (lf 139104664527037) (lf 66524279136281) (lf 66524279136281)) (node (lf 14027399305) (lf 3424633) (lf 14027399305) (lf 14027399305))) (node (node (lf 963853893275631750) (lf 1135028616360984732) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1417387) (lf 1135039063399170220) (lf 1417387) (lf 1417387)) (node (lf 68723839311901) (lf 3309861) (lf 68723839311901) (lf 68723839311901)) (node (lf 1504246261309030414) (lf 1490998) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 85837127663781805736280084) (lf 123709622460577) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16174669969) (lf 133605831098546) (lf 16174669969) (lf 16174669969)) (node (lf 532535) (lf 3490135) (lf 532535) (lf 532535)) (lf 16443416787))) (node (node (node (lf 11476787339) (lf 66526426882073) (lf 11476787339) (lf 11476787339)) (node (lf 160532187676712) (lf 1908841) (lf 160532187676712) (lf 160532187676712)) (node (lf 16443154611) (lf 136905641238745) (lf 16443154611) (lf 16443154611)) (node (lf 127008023109831) (lf 3375473) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 12013756563) (lf 8389402717) (lf 12013756563) (lf 12013756563)) (node (lf 1384615) (lf 129758144315562) (lf 1384615) (lf 1384615)) (node (lf 66524279021593) (lf 139104060407996) (lf 66524279021593) (lf 66524279021593)) (node (lf 7181295691) (lf 3219847) (lf 7181295691) (lf 7181295691))) (node (node (lf 88520954929289) (lf 15034138830) (lf 88520954929289) (lf 88520954929289)) (node (lf 15906349229) (lf 202317723697232) (lf 15906349229) (lf 15906349229)) (node (lf 106115557187757) (lf 3522881) (lf 106115557187757) (lf 106115557187757)) (node (lf 62127843434513) (lf 1753174) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 35736342732825) (lf 194620672491619) (lf 35736342732825) (lf 35736342732825)) (node (lf 16174817449) (lf 68727597867061) (lf 16174817449) (lf 16174817449)) (node (lf 450607) (lf 3490139) (lf 450607) (lf 450607)) (lf 14564368533)))))
set_option maxRecDepth 65536 in
private def p423002 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7a1f7c3cd0725 0x8841e8434b8696 0xfc61dc83b686bf 0xb841db83b90745) (w 0xfd61dc838687e7 0x1a1fbc2a1062d 0x78c1e743f9801e 0xd941c0835687f7)) (q (w 0xe5a1abc18b013e 0x6d415943658692 0x3c01080068703 0xff61e6839e872f) (w 0xfda1ffc0cf01c9 0x2cc09943f387e6 0x22c1354401809e 0xef41ae440383c6))) (q (q (w 0xe4e1fe839286bb 0xe12202c0b5052d 0xe2a203c3c3078a 0xe9c1b74409871a) (w 0x5ee0bd83d886df 0xe0c205c3cd06f1 0x103e20583c0881b 0x92e126824b0325)) (q (w 0xdc2126c3b906e5 0x5d41ed4371879a 0x82c126836c8823 0xdc41c1441383ae) (w 0xf0e1e283c2882b 0x29a20bc0c1014d 0x39c053441981da 0x10761b1818a8837)))) (q (q (q (w 0x5fe1ea817f07ad 0xd1604f834506b1 0xd66066803101c9 0xf5a20fc01d01c9) (w 0x3b420d417782ee 0x57c06b814a8843 0xc9c18184168847 0x33c15f44178646)) (q (w 0x109e1e68368884b 0xdea214c1d70706 0xd941ba437b878a 0x29a1e2c20b051e) (w 0xc9c091842b8186 0x62411680db0646 0x46c097442d8132 0xf540be83d8885f))) (q (q (w 0x2d4217842082fb 0x10c605a829a885f 0x1a219c0b501c9 0xf521acc3d906b2) (w 0xa3a21ac3db02f2 0xa3e1f183e70542 0xa84147839305c1 0x53a147c3e307ce)) (q (w 0xf921c9c0cd083e 0x11a20fc3e904fa 0xa3c1f54047823a 0x10de083814a851f) (w 0x43c098443982ba 0xd241d2443b809a 0x9415f82868693 0x36406f82be874b))))) (q (q (q (q (w 0x10fe0e782d6887b 0xeba220c3cd0735 0xff41cd43af8772 0xee61e683ac8737) (w 0xb6e16d839b056d 0xf1a1cdc3b9073d 0xd1e1db8331068e 0xfaa1a0c3bd0681)) (q (w 0xee41da43b785f6 0xeb417543c785d6 0xedc1f643ad869a 0xf3606b80d4876f) (w 0x1a221c3c30741 0x8416044458072 0xff41b4401f803e 0xff607a83e686d3))) (q (q (w 0xc321cec3a70739 0xce619f83390246 0xcca1b3c3bd06cd 0xb1416f43a7858a) (w 0x11261158192888f 0xcca225c0c3064d 0xd8a1a6c34d0782 0x62e0c580010682)) (q (w 0x5421a0c27b05e1 0x57c0a743638222 0x113e0d681a2889b 0xea2228c1e304d5) (w 0x1540034453871a 0x44417b445580a6 0x1166149828488af 0x6ae0da81ab0535)))) (q (q (q (w 0x8121a6c34d06f1 0x622102c2130422 0x7ac0c542138122 0x8a4224418b83e2) (w 0x47c091814a83d7 0x8a611f823683e3 0x99a1bcc0bf01c9 0xe2a224c235081a)) (q (w 0x444178438b88a6 0x116e0a9814e88a7 0xdce1b983f504cd 0x4ca1b1c0d306c5) (w 0x58410943f5815e 0xdde1c683768427 0x9740d3c1a703b1 0x10d40b1817c88bb))) (q (q (w 0x1186150828a88bf 0x9361c3824d0411 0xa5a231c2ab064d 0x9aa232c2ab0162) (w 0x6f415f446780fa 0x11ae06082b088d3 0xbca236c2f90661 0x992237c3030216)) (q (w 0x62220ac20b082a 0x10a4135447184e6 0xdfe1c6837e8853 0x1a1c6c0990869) (w 0xdc02344738076 0x11e02783f4806f 0x27a000c3430001 0xd5404f434386a6)))))) (q (q (q (q (q (w 0xd461b08350813f 0x21a9c3bd071d 0xefc04f4001877e 0xd5601183a4813f) (w 0x3521b0c37b06d5 0x3fc05340d58046 0x7dc17b40fb81f6 0x103c11b41f785e2)) (q (w 0xdee221832e86d7 0xbe4229438f85be 0xdb61d7836c874b 0xe521dec2eb03aa) (w 0x103c11a43958786 0x55c1a3831a877f 0xdd21a3c2fb0486 0x9f410382b5073a))) (q (q (w 0xad60f781bf0332 0x29a1bac025000d 0xb241ab43f582de 0x66414542c98596) (w 0x103e1d7837c86af 0x94612882530325 0xbaa129c2c50659 0x2fc053445384fe)) (q (w 0x11de203826688eb 0xbec12944798662 0xa740d7829684a7 0x11f60b1814e88f7) (w 0x53a126c24d04cd 0x1206069847f80e2 0xcc2241c199040d 0x32c0a7448582a6)))) (q (q (q (w 0x444097448782be 0x122e0b580a68913 0xc82246c24904d1 0xda416f448f85f2) (w 0xcce20383328923 0x64a203c21904d5 0xc82111c2270446 0x5ac19f44938612)) (q (w 0x59c19e4495859e 0x43c09a44978612 0x126608380a6826b 0x126e09981310162) (w 0x115606980cb08aa 0x1036133840d046d 0x9a2241c1ef0905 0x5cc1fa449d8716))) (q (q (w 0xa041a9834287eb 0xa560cf82948503 0x127e06d8123014d 0x70620e83670381) (w 0xab615682a70175 0xd9e0f1808504d1 0x9a4250c38b05bd 0x64c16683388947)) (q (w 0x129617d83308673 0x53417982f90909 0x129e1bb83b2890b 0xb52254c1cf0325) (w 0xe2c17044ab8322 0x12be0f78208895b 0xcce124833304cd 0xc84258c1fd061d))))) (q (q (q (q (w 0x78c25084508967 0x11e61248478896b 0x4121f9c2a107e5 0xba417581ed0252) (w 0xd0c1c8835d04fe 0xb22082c2c9068a 0x4120f6c2ff05fa 0x5640aa82a50546)) (q (w 0xc6c18b83f702b6 0xbec1988253065a 0xe141e183830772 0x114a082c38707e2) (w 0x10741648353022e 0x91412382a3058a 0xc6c18b83f7065e 0xe0c1dc82fb0662))) (q (q (w 0xe1c1f883850786 0xa9409f831c822f 0x78415182e0827f 0x56e037823482b3) (w 0x786009803d000d 0xb02122c2410891 0x44c0a64247850a 0x53c01f814a84ff)) (q (w 0xa8e00e8006807f 0xa960188033000d 0x4ca164c12d02a1 0xe2c13642e9816a) (w 0xdec16e426d888e 0xc9c191829f05f2 0x37e06f82d685fb 0xbfe19d80dd05a9)))) (q (q (q (w 0xc6e15d81cb0581 0xd0e1ee802d079d 0x53a1a2c1df05c1 0x37e18d82bb01be) (w 0xc960d981b50649 0xf5a068c0d101c9 0xd840ea417b82f6 0x86c2244353846e)) (q (w 0x5de0bb83da86bb 0x6fc223836903a9 0x804186436183be 0xdee19f82018676) (w 0xdac1d3439187da 0xf1c18c436b837e 0xfa420f83b7078f 0x10761f581030222))) (q (q (w 0x8da1b5c23f06d5 0xef2207c2eb081e 0xaec15f827b037a 0xb3c1008494877b) (w 0xfbc146420182d6 0xd760f7835c859f 0x114e06380db029d 0x10a224ac49d05c1)) (q (w 0x3a405341dd83ba 0xdf41d782ec8853 0x77c016841286fb 0xdcc257402d8332) (w 0xebe0ae818886e7 0x1082209c1d105a9 0x12760bf8177075e 0x10921d7c3af014d))))))) (q (q (q (q (q (q (w 0x10417944b78586 0x12dc1f2404184fe 0x87c12c83de84ff 0xcec209833c896f) (w 0x12e612d83dc8827 0x12ee0f181df07c2 0x9641f044bd85be 0x22c25a44bf87be)) (q (w 0x9fc16f44c18442 0xafc1f2427f888e 0x131607580a68987 0x36c0a544c781e2) (w 0x11aa265c1110993 0x133619083230372 0x7f40c7846b064d 0x79a267c4cd061e))) (q (q (w 0x4ba0f2c1e5031a 0x131c08f81f101c2 0x5d40bb843507b2 0x8c0a641e78302) (w 0x134608f812303e2 0x9a21c9c0b50725 0x59c19d44d383b6 0x7ec19144d58612)) (q (w 0x1354171849283f7 0x604078843485c7 0x135c07f83da89af 0x1ca07fc2e3014e) (w 0x52c0a680230082 0x3d40bf42e3821a 0x30c14b44d7820e 0x136e12d83e089b3)))) (q (q (q (w 0x137610d832707d5 0x3e421544df8432 0x138e0a0817a89c3 0x127e191849f0311) (w 0xf441ef821f07d6 0xf82272c21904b2 0x139424f83eb06be 0xd7e20880ed0432)) (q (w 0xb960da82e50561 0x12fa24fc0f3079d 0xa3225fc21f0442 0xa0c17b4395872a) (w 0xf3c0f1849485ef 0x125607a83e701e6 0x139614f807d047e 0x13941f683090841))) (q (q (w 0xfac191832707c2 0xf4410c83e10442 0x70416282fc89cb 0x8641a282e10352) (w 0xff419883c90692 0x8dc014802703ea 0x102c03c807702b6 0xcc41e583c106a2)) (q (w 0xf4c037824302aa 0x452013c29f05f2 0xa6099812f0076 0xc2401480ad0835) (w 0xc9c01383ed0602 0x25403e82190646 0x138c272809b079e 0x9e1af84110282))))) (q (q (q (q (w 0xf4401384b707d5 0x5f4208835f09ca 0x95c13c40278282 0x5c0c6818f036e) (w 0x4840318069009e 0x3cc053816f02e2 0x2640c480ed01ce 0xf7c0dd84dc8053)) (q (w 0x1a40278051002e 0x3cc053812100c6 0xf840c480ed01ce 0x1082031c2190052) (w 0x4c402181f30216 0xfac10d83df042e 0x63c0dd81b1064e 0x17c10c802907c2))) (q (q (w 0x5d41ed817d00c6 0x10e013814102f6 0x4cc05680b3002d 0x18c04b805f0086) (w 0x9c0ba83db02fa 0x69200bc14102f6 0x86c1ef821704ba 0x7e4101832307d6)) (q (w 0x2d40598037031e 0x864099813100ca 0x29c18483ec806f 0x3b424a80e70492) (w 0x137c1f5829f0646 0xdc02883df0436 0x1f404883d3002e 0x86401483e100c6)))) (q (q (q (w 0x5d41ed817b004e 0x123200bc14102fa 0x2441e783d303c6 0xf7a013c07d012e) (w 0x2fc26f813300a2 0x5cc0b780a70186 0x129c17740298312 0x62201bc1ef095e)) (q (w 0x23c1f0404382c2 0x80202fc3db079e 0x44c0204063814a 0x5fc22984188083) (w 0xc44178406582ee 0x7bc122406983ee 0x5c0aa833280df 0x1e6007813280ef))) (q (q (w 0xa32047c27307c1 0x44e09780a90682 0xc9409780b508d5 0x456091811b0642) (w 0x1332090c3c3074d 0x9ec17a415b816a 0x5040be416f83d2 0xa5c23d82b28283)) (q (w 0xf8404d83ce82e7 0xa020bac1db03be 0xfc41fb81170232 0x9041e94117870e) (w 0x114413383cf0126 0x5c18e83bb0812 0x99a08cc2a100fa 0xeec0d2c4090482)))))) (q (q (q (q (q (w 0x45c16741a9802e 0x99c16282cb0706 0x5c0aa824900ee 0xfec17040778542) (w 0xe241e88349012e 0x92403b8267027e 0xa8403e80170352 0x12b420140778232)) (q (w 0x2441e783d103c6 0x5c03b83d30126 0x9741ef40778542 0x2ae1ad80aa822f) (w 0x103208cc0b3000d 0x127c208413f8482 0x12e20aac14103c6 0xf8407983cf03be))) (q (q (w 0x5560a081550822 0x38c1528109025d 0x50407680e7014e 0x4c20d4c41109c6) (w 0xa3a0d8c321023e 0x4c4054811f099a 0xba40aa82d90266 0x104407680e7014e)) (q (w 0xfb20dbc4e30282 0x71c0e182ff00ee 0x133400381d907d6 0x47c08481950312) (w 0x2a407180b30236 0x4cc09881b707c6 0x39c05382d905d2 0x1044271814101da)))) (q (q (q (w 0x62a03bc25b07c2 0x10241048265047a 0x38e1cf83a906e2 0xa841f6849307d5) (w 0x38c1708447053e 0x65c0ec81c707ca 0x55400b81950336 0x104407680e7014e)) (q (w 0x12412e83df0282 0x96c1f080770352 0x124c1f640198032 0xf14147823f053e) (w 0x55416c8017082a 0x104407680e7014e 0x138c05a83e30152 0x11bc1f540e38282))) (q (q (w 0x12bc17083e90542 0xe0c1c483710692 0x78402683d10806 0xf8c0718019000e) (w 0x138c00b80b3016a 0x29c07983cf02aa 0x50420880ed01ce 0x9741ef825b07c2)) (q (w 0x114200cc0770092 0x12bc03e83710706 0x42c08d83e90312 0x1dc0248019025e) (w 0x96c12e83e107be 0x29c07983cf002e 0x138c0a080ed01ce 0xfd40c440198822))))) (q (q (q (q (w 0x9ac120807d07a6 0x504076801704ca 0x10c41f1404d8822 0x6da03bc1950332) (w 0x1dc071c20b0092 0xdc41a482e1053e 0x5c02683830712 0x62e0aa814109c6)) (q (w 0xaf20cbc4670311 0x4bc1f280e1038a 0x47c11182c5050a 0xc8419383ed0606) (w 0xf8c15083eb0926 0xb0c170829f0862 0x22c1c484b50692 0x14400383d10806))) (q (q (w 0x55400b805500a6 0x39c05380f3079e 0x138c208814101da 0xa8419083ea8337) (w 0x102402641b7853e 0x6dc026c2e10752 0xba409883e3023e 0x3b407380a702aa)) (q (w 0x6ee27184110282 0x4bc068810b050d 0xa841f180b5052e 0xb8414f832707d6) (w 0xe240ee83490056 0x65410884030116 0x1440cd800707a2 0xf7c0dd805500a6)))) (q (q (q (w 0xf3c0aa80170316 0x3b407380a701e6 0x62e20884e30282 0x42404c825900ad) (w 0x10c40978189002a 0x29c05a842f05d2 0x138c0a080ed01ce 0x11c419341bb8822)) (q (w 0xa840db83eb0246 0x39c05381bb07c6 0x62c1f0814101da 0xa7c208801907ba) (w 0xf7c0cc80e2836f 0x62c1f0801704b2 0xe7c1b8801907ba 0x38e0aa81b705c2))) (q (q (w 0x8940ddc4af07bd 0xcf20e0c0490646 0xfac18b83b704e2 0x42c08f83e90382) (w 0x10bc174812f0312 0xfc407183e3016a 0xb841cf83a306e2 0xf740c583e1036e)) (q (w 0x29c0aa80170032 0x138c0a080ed01ce 0xdb40eb40198822 0xedc1ee802b05d6) (w 0x81419c819f01a2 0x15c23983e9050e 0x42408e809904ea 0x54081810b023e)))))))) (q (q (q (q (q (q (q (w 0x4bc0c4827b032a 0xba40b984310356 0x29c0aa80b5085e 0xb641c084e301ce) (w 0x10440a080ed0032 0x62413a833c81c7 0x42c089411d82e2 0xbe408e83b707d2)) (q (w 0xe8c1f783f1062e 0xf8c15082e1073e 0x29c0aa801701c6 0x138c0a080ed01ce) (w 0x38e1f580190822 0xfbc104816f0519 0xb841ef839f06e2 0xf8c0ca82a10336))) (q (q (w 0x12405480b5051e 0x5c0858131025e 0x39c053815505b2 0x1044271814101da) (w 0x44e07183e107d6 0x82414682e7062d 0xe8c1b883ef07e2 0x66c17083df073e)) (q (w 0xa3c1f181950542 0x138c00b80a9016a 0xfac0aa82d90282 0x5c0cb411d8092) (w 0x5be20883e102aa 0xa1c00a80d1000d 0xa841f181730862 0x5bc1c4834905c2)))) (q (q (q (w 0x474097811b0212 0x39c05381550352 0x3b41c083eb09c6 0x3cc07181e507c2) (w 0x50400c82d90822 0xa8402640d187d2 0x55406882e907c6 0x38c1f083eb09c6)) (q (w 0xfcc1f1404d8282 0x44c09782f9016a 0x5c1f5804d0216 0x3b407380a702aa) (w 0x5e20884e30282 0xf8411882110335 0xc9c13b81b300c2 0x2d40ad82e50616))) (q (q (w 0x4540c48131025e 0x29c16c80170032 0x138c0a080ed01ce 0xe2c0b7404d8822) (w 0xc8c14f827705c2 0x624026811f0642 0x55416c8017022a 0x50407680e7014e)) (q (w 0x5e00c841109c6 0x6615d831b05ad 0x50400b83fd0821 0x13601c814c802f) (w 0x10e2068c20f00ad 0x38e0bf817d08aa 0x29421c80d50299 0x15c07180d582ba))))) (q (q (q (q (w 0x4bc00980a30176 0x5740bf8131009a 0x2ee07a817d09ae 0x2ec02d84d10249) (w 0x4bc0268013000e 0x5740c484d70262 0x16e07a817f02fa 0x3ea05dc0510261)) (q (w 0x2c4141405b80b6 0x1a6088848900d2 0x86c1e8838d07c1 0xe5419740e3843e) (w 0xb7207dc2c504fa 0x9f415082eb0736 0x102411f82688213 0xf3c0f182df0752))) (q (q (w 0x24c02d83e700fa 0x12740bb809507c2 0x6f411b410b82f6 0x33c0a7806b04fe) (w 0x102c1a4844707ca 0x5fc13483830712 0xf3c0f1815300fa 0xf4c04a83e10126)) (q (w 0x16c1f3817b093a 0x2541f0823f02ee 0x5ec24e817707a6 0xf740ef83bc8227) (w 0x44a08ac3cf07d2 0x4541f3411b8486 0xfa208ac17700b6 0x5d41ee411d876e)))) (q (q (q (w 0x16c1f3817b093a 0xca408e411f82ee 0x53c0128072823b 0x96c0e44141807e) (w 0x5fc0a080cd019e 0x5ec089807502a6 0x5ec0ba849c82ab 0x5be0bb805b07ce)) (q (w 0xb0c162842507c9 0x5f60f8832282e3 0x62e067842104e6 0x5ec24e82730645) (w 0xf8c20f8356832f 0xbe40cb419b87be 0xb7c1d083c3065a 0x16c1f381710236))) (q (q (w 0x5ec0b7817f02aa 0x65e12d83dd02ee 0x33403982e300c9 0x1082032c17f02f6) (w 0x5dc032814b021a 0x4740bf817b0082 0x44c03a815305f2 0xd2416f4041832e)) (q (w 0x10419680658792 0x5c412d83dd02de 0xf9c0bd817f02aa 0x10608d817700b6) (w 0xf3c01381e30941 0x12740bf80f3013a 0x5dc02d83e702f6 0x1041f0811300ea)))))) (q (q (q (q (q (w 0x46e0f184a28083 0xf9406781410849 0x1d402082c3058a 0x5fc0bd81530226) (w 0x1060bb805b07ce 0x43407280b70509 0xfc00384210066 0x5fc0bb817b0296)) (q (w 0x12740e381870067 0xb0c06782bb084a 0xf9c16283e502f6 0x44e0bf817700b6) (w 0x5ec0bb81870939 0x454195835282ab 0xa1405b80e50056 0x47c2108007021a))) (q (q (w 0x40c035802501e6 0x5540a5803f029e 0xaec0de811307ba 0xb141f280cf084a) (w 0xf9c0bd817f0586 0xbf205bc17700b6 0x1f40c583e1080e 0x5fc0bd8041093a)) (q (w 0x2dc16f83a90812 0x4740bb805b07ce 0x47c053838f021a 0x16c1f380e701da) (w 0x5fc05b804102ee 0x5dc0c3817b0296 0x762089c17b093a 0xa14072843f0526)))) (q (q (q (w 0x4340e3803106aa 0x29c0a5814f0066 0x39c07681870032 0x5dc02d817f093a) (w 0xc6194811302f6 0x42a019c24909b5 0xcc1e9410b816e 0x78c26d40338216)) (q (w 0xf24089c34905be 0x3cc1e78033074e 0x5dc02d83e702fe 0xc41f280b70082) (w 0x90c03283a68067 0x1040bb805b07ce 0xcc1ee816f016e 0xdaa032c03107ca))) (q (q (w 0x2540a783e100d6 0xf9c0bd849d02c2 0xf94020817700b6 0xc601983dd0062) (w 0xc6018806507a5 0x127404c802707c1 0x5dc02d83e702f6 0x111c0ba84b88067)) (q (w 0x16404e83c90692 0x16c1f383a700ea 0xc406783e502ee 0x5ec24e804102fe) (w 0x2de08b83dc80cb 0xf8413384d3043a 0x5ec24e807d0136 0x26e0bb805b07ce))))) (q (q (q (q (w 0x2541f081e304d1 0x26c1e7806507a6 0x16c1f3849d00fa 0xf4c121817b02ee) (w 0x90c1e940658216 0xf0c1d3849d012a 0x33c1f28065070a 0x1040bf817b0062)) (q (w 0x2560bb805b07ce 0xe9c04a823f07c1 0xf9c03283850786 0xf94020817700b6) (w 0x5fc0bd8031019e 0xe14124812080cb 0x24401983e107a6 0xf9403283d10132))) (q (q (w 0xf9c0208031019e 0x5dc0bf849d00b6 0x78c16f403182f6 0x29c24c80d48067) (w 0x10607980fd01f2 0xcc1e780970311 0xe9c0a9815707b6 0xe241c283490786)) (q (w 0x3e41d74033858a 0x21c1ed806581fa 0x9c032409580fa 0x10a204bc01707b2) (w 0x4c40998107015a 0xa7c26f83de8137 0xd2404d82dd00a2 0x10d40ab83a70792)))) (q (q (q (w 0x254133809707b6 0xb140198367079e 0xce00b83d90062 0x10fc0ec841708b1) (w 0x52c0a8843d003a 0x71c16082bf025e 0x37424c409581a6 0x4441428463012f)) (q (w 0xafc16083eb012a 0xf7c06981c70436 0xca40278051000e 0xf64018843b0432) (w 0x71c1604095802e 0x2e414880cb000e 0xfac06084cf0932 0x9741ef821b09be))) (q (q (w 0xc408381110652 0x4c4099801707b2 0xf64018843b012a 0xa1415d4095802e) (w 0x26e21a80dd016a 0x126400c80b10509 0xd5415c410b8222 0x26c24380dd004a)) (q (w 0xc408883290216 0x26e00b83d901a6 0x45616c810b87ca 0xfac01382a10959) (w 0x10d41f184cf00ce 0x1c05980b9001a 0xb64194812d022a 0x4441e8843b0432))))))) (q (q (q (q (q (q (w 0x5c1ec8031020e 0x4cc028825e801b 0xf740ed8031001a 0xb6401983e5012a) (w 0x97a006c3e107a2 0xc404a800d0176 0xf4401983e505b2 0x1941e7400d87c2)) (q (w 0x19e03e8085004f 0x7a40f782f307d1 0x21c03383da810b 0x41a7804a80cf) (w 0x8cc00d806d0012 0xdc4122824d040e 0x613383830816 0x54c03980d30295))) (q (q (w 0xbe423c843b090a 0x7a40f7808507d2 0xf6403a81270002 0xf4405d83df002e) (w 0x99c1c283c30062 0xf6401983e500ce 0x133a000c3d1002e 0x2602781330172)) (q (w 0x4cc02480510375 0xfac00480070136 0x99c1c1810506e2 0x41c08783e900ce) (w 0xf9400680010222 0xc419482d90066 0xf441f0801707b2 0x2608384c68003)))) (q (q (q (w 0x5c1ec805b086a 0x214126400d8062 0x2ec09883df0092 0xc423c82f9001a) (w 0x16c1ed8157010e 0xfac0f38322801b 0xf6c05d83df0436 0x24018821900b6)) (q (w 0xf64018800d0037 0x16c21a83e1002e 0x10ec2008006801b 0x400683e68067) (w 0x11b4191400187a2 0x86c1c283eb0786 0x1441ee83df09a6 0xc00b813306b2))) (q (q (w 0x12e0188219000a 0x120415080fb07c9 0x133c0b483eb076e 0x444083849907d2) (w 0x2d41f182c90262 0xf9c02580a9015a 0xf6406680710652 0x53a025c031002e)) (q (w 0x12a036c49902d2 0xc400b83d90036 0xf64066807108b6 0x110c223401b802e) (w 0xa1406f404b874e 0xf9c02583e506c6 0x60c017843301ee 0x98c01483db00be))))) (q (q (q (q (w 0xca4066801b00fa 0x1c41e883e10062 0x41e9801707b2 0x10d404880288037) (w 0xf441f080310036 0xf6200dc00107a6 0xa12014c0170426 0xd8c06f80210866)) (q (w 0x9b416183e5084a 0xf3c02f81e3096a 0x3341f080310652 0xf9c00b83d9086a) (w 0x3bc03681508097 0x52202fc0cd00e2 0x12a036c165020e 0x10d4066806d098e))) (q (q (w 0xc400b83d900e2 0x6c014843500be 0xf4400b83d90062 0xc200dc00107a6) (w 0xf4400b83d90066 0x84c21a401b8036 0xf4400083d30036 0x8a2000c01707b2)) (q (w 0xb0c0a7806b08d2 0xd2422382df07ca 0x9a41c183890816 0x16c1f381e30116) (w 0x5c1ec843502c2 0x3e407e84988037 0x10d400d83cf0053 0x6e00b83d90062)))) (q (q (q (w 0x5c1ec80290061 0xcc424783ea8097 0x62402fc153094a 0xd241e182e1053e) (w 0xd9c0f18389070a 0xf4c02583cf013a 0x402c83e10036 0xfa421a805b07ce)) (q (w 0x5c1ec80310222 0x29c057812e8037 0xc40a5815d02be 0x6c003801707b2) (w 0x58423f401b886a 0x10d400b83d90097 0x53c01282be80b3 0x111c16f83e50586))) (q (q (w 0xd9c0f183890692 0xf640188029079e 0x52c02d83e7002e 0xf4c21a801707b2) (w 0x2161f0801b00b2 0xfa41c283c300bd 0x30c1e7848906ce 0x61c0538065017e)) (q (w 0xf4c042815d02be 0x5c1ec803100b2 0x10d402d83e707c2 0xd240ac401b8036) (w 0x99c23c838903da 0x2f404081530442 0xf9c0af815d014e 0x5c1ec843500b6)))))) (q (q (q (q (q (w 0x17e088814a80b3 0x43c098803902a1 0xf64018801b010b 0xbcc267401b802e) (w 0x11e402c82f907d6 0x2c41ef821d0666 0x4c40978053007a 0x57c1e980a70102)) (q (w 0xca40a9816102ba 0xc4087843500b6 0xc201ec01707b2 0x43c0a680390262) (w 0xf400b83d90062 0x94a01ec00107c2 0xf4a02cc22108ee 0xf6403e80810086))) (q (q (w 0x11d2021c435002e 0xc409780d50846 0x20621a801707b2 0x30c25a8219064d) (w 0x1041f58499079e 0x4441f4805901ae 0xb1400b83d90062 0x20402d83e707ca)) (q (w 0x400d8043086a 0x54099405987c2 0xf8c14f80b90536 0x4c2040c3f7062e) (w 0x21e08884890026 0x4c05784990261 0xf7c10e83728117 0x22c099804900aa)))) (q (q (q (w 0x32c003808707d2 0xf64018805901a6 0x6c01e8043002e 0x10ca000c3e10002) (w 0x132c14282e9072e 0x33c06e84250576 0x4ba00dc01707b2 0x1094143403d8932)) (q (w 0x7540ca81bd053a 0x39406e802b03ae 0x5d40134043818e 0xf6402d83e703be) (w 0xaac2144027802e 0x2d40978321020e 0xc8202cc1df079e 0x10d402c83e7054e))) (q (q (w 0x9e00b83d9004e 0x9c1a283690085 0x36c02f80e9079e 0x5c1ec80c7016a) (w 0x4d401c8148804f 0x39406d82a5021e 0x1e401a4043818e 0x10c072814f003a)) (q (w 0x108c0534035818e 0x16600b83d901aa 0x17402280930201 0x4940c4804d03fe) (w 0x5c1ec80a702ba 0x89402b404580b6 0x52425a803907c2 0x35c1e7807d00c2))))) (q (q (q (q (w 0x2940af84e10312 0x5c1ec8131008a 0x304191821907ce 0x16c26680b90642) (w 0x11625a808e8073 0x62407c807d079e 0x30401c849902be 0x16c1f3801707b2)) (q (w 0xe619083230432 0x83c13d803707bd 0xde10c80490576 0xdc1f282c50089) (w 0x35c03e80dd0432 0x16c2638434806f 0xde01b83e8808b 0xf64013804307b9))) (q (q (w 0xdc1e74027802e 0x9c21a80290312 0xfb402283e70562 0xf406d80dd0676) (w 0x41c08184890186 0xa7c099801707b2 0x9e09783230372 0xbaa01ac0b30069)) (q (w 0x4bc1f18103083e 0xcf417c830d08ca 0xa1c16a819103a2 0x12241f480a10146) (w 0x91a01bc01707b2 0x7540ca81bd0862 0x33c1ff802b03ae 0xe7c21383b9006e)))) (q (q (q (w 0x122406181df05be 0x5c1ec8177015a 0xb0c21a80f107ce 0xffc01f82a48087) (w 0x13600b83d9019e 0x13401b81130761 0x5dc056804307ba 0xb0c21a80f107ce)) (q (w 0x741fc8132806f 0x33c1ff814f007e 0x5c1ec803705a6 0x3c40bb80ad0142) (w 0x12fc1e84037886a 0x13613383e08087 0xc3202ec21f095d 0x23e209837b0956))) (q (q (w 0xf1c1da812b059d 0xf5c150841f0632 0xc141f482f907ce 0x29c07a81630826) (w 0xc41f680ed01ce 0x5dc0bf801707b2 0x2440b983e28123 0xfac1eb81370123)) (q (w 0x104c182828701c2 0x39c05380f502c6 0x5dc01883ed01da 0x5fc00b83d9019e) (w 0x38404883ea8127 0x58c2098305050e 0x33c07680e7014e 0x5c1ec803107da))))))))) (q (q (q (q (q (q (q (q (w 0x2460bb817f01ea 0xc1414380e102e5 0x39c05381630826 0xc41f680cf01da) (w 0x5fc07a801707b2 0xe6c175409582ee 0xf8c150841f05c2 0x78c0488129012a)) (q (w 0x24c1e8809907c2 0x104c17c830507d2 0xf9c1eb849d019e 0x39c053816301ea) (w 0xfb407983cf01da 0x5dc00b83d90062 0x47a048c3eb02fe 0x102416f836709b6))) (q (q (w 0xf9c1d883b30692 0x24e0bb817f01ea 0x7c419e82710939 0x3b407380a702c6) (w 0x5c1ec803107da 0x125204ac17702fe 0x2541f084b5062a 0xb0413d809305d6)) (q (w 0x1ec1f483d30282 0x40c08682c30476 0x52c19d833d0826 0xfac04881f1029e) (w 0x127403e80f507ce 0x3b407380a702c6 0xc41f680f3079e 0x5fc0bb801707b2)))) (q (q (q (w 0x25408d83e08123 0x104c161823b019e 0x24418484d5092e 0x3cc07680a7079e) (w 0x1f41f6816301ce 0x127401880f507ce 0x5c1ec817702fe 0x24618381fa8063)) (q (w 0xf3c0f184ad06cd 0x10d424c83e701f2 0xf642198463054e 0xc4193829f002e) (w 0x11740e983dc8127 0xdfc1458269046e 0xec41d983650812 0x24c1f1841f05d6))) (q (q (w 0x17c1f48327053e 0xf6403381030062 0x6fc05b4093802e 0x864122813f03de) (w 0xbe415f83e50126 0x19c001801d0676 0x50403981d1039a 0xfa4128819307a6)) (q (w 0x8ec01f806b0296 0x5c1ec814f00be 0xeb2049c0310122 0x99c15f8383083e) (w 0xfa403a80670282 0x52c081803100be 0x1d611d801707b2 0x7bc1ed808d0891))))) (q (q (q (q (w 0x1d41e9807b0312 0xf7c1e882f9066a 0x6e4113822f0642 0xc402f83e90432) (w 0x5c1ec814f00d6 0xd203ac0930476 0x1c0c4843501d2 0x5c1ec807100f6)) (q (w 0xabc24c82550062 0xfc1f18075064e 0x5c1ec814f0296 0x63413080310122) (w 0xa404e40358126 0x10c421a818900f6 0xaa419381ad045e 0xc41308093006a))) (q (q (w 0x5c1ec814f0296 0x107c0df840e806b 0x76415f83dd07ca 0x6bc17c833507c6) (w 0xc9c19181b50552 0x504039822b003a 0xd41f0824b049e 0xc402f83e90476)) (q (w 0x53c035814b0206 0xd600b83d9007e 0x52c03ac2af012d 0x30c24c408d867e) (w 0x5c1ec82d10123 0x1d40c940938062 0x52c01883270126 0xd419f833d060e)))) (q (q (q (w 0xf7a03ac01707b2 0x17c1f4822700de 0x8640a7806b0062 0x5c1ec83d300ce) (w 0xbac0d283b280df 0x1bc0c982cd083e 0x52c08183e900ce 0xcfc19e830705f2)) (q (w 0xc402f83e3006a 0x8641e9801707b2 0x69c1ee406780ea 0x1cc15a8003003a) (w 0xb340e783df07ca 0x7ac112822b0396 0x1d410c806707c2 0xc402f83e9029e))) (q (q (w 0xd419f82c3007e 0x761f1801707b2 0x7bc1ee81990419 0xecc1ef81d906ee) (w 0x1240078055002a 0x22c20f813305d6 0x72c16882cd039e 0xfa4018801707b2)) (q (w 0x46008807880cf 0x1be0da81b3064d 0xc9a039c19d03b1 0x1c0338193011a) (w 0xf8c00e814f00e2 0x52c081833f05f2 0xcf4183803f00be 0xc400b83d9006a)))))) (q (q (q (q (q (w 0x120c25382ec80eb 0x86411183df03de 0x1c03383e900ea 0x7401f814f00e2) (w 0xcfc19e82f907c6 0x17c0a58103006a 0x1d6018801707b2 0x6f40f7837d0471)) (q (w 0xf7412e807307be 0x64c008806f00ea 0x74038800700ce 0xc402f83e907c6) (w 0x53c035814b0206 0xc1c17c833f007e 0x5c1ec8035067a 0x7640d584a8803b))) (q (q (w 0x1c05c80110342 0x6f412083d300e2 0xecc1bf8239046a 0xf841ef81ef05da) (w 0x5c1ec825b04ba 0xf3a033c06b0062 0xf9c03e8029096a 0x10c421a805b0312)) (q (w 0x8640f581ad07c2 0xf640c982a9064e 0x68a037c031002e 0x4cc14c80150422) (w 0xa1c15584630162 0x63416882cd0932 0xb0c00e806700de 0xcf419f82f9060e)))) (q (q (q (w 0xfc1f48103006a 0xc402f814b029e 0x113a00ec01707b2 0xa94007829b041e) (w 0xec21982ab08c6 0x117c056812f0266 0x740b3816b014e 0xd6018801707b2)) (q (w 0x59c0b5844b014d 0xfe00b83d9003a 0x740b3816b0855 0xf7a033c01707b2) (w 0x114403b83e1044a 0xecc1b7840903ae 0x77c04182eb0762 0xbc21283cf083e))) (q (q (w 0x5c1ec802b0042 0x1be10c83e90062 0x1ce112822d00ad 0xecc204845107c2) (w 0x107c1e782eb0106 0x1c03783ff01de 0x5b41e9816307b6 0x12241f480ff07ce)) (q (w 0x4bc08181330076 0x5ac053845f015a 0xf8c00b83d902ce 0xbe401f8219006a) (w 0xc40338321066e 0x440724035803a 0xd41ee403f8062 0x4bc01d803f06b2))))) (q (q (q (q (w 0x117c05380ad0266 0xf6400e816702d6 0x12ca00ec031002e 0xf64244812f020e) (w 0xd600e8031002e 0x4124804b07a5 0x10d400b83d907c2 0x6c408884b08003)) (q (w 0x89411680570262 0x5c1ec83210002 0x1c00e83ed0062 0x444083830e8077) (w 0x12c426580a6807f 0x5c1ec8031003a 0xec056832103e2 0x5c1ec8031006a))) (q (q (w 0xee05980e4806b 0xfc052808b025d 0x21c19081fd0962 0xc400b83d9006a) (w 0x16c21a4035803a 0x9c05980b9099a 0x12e01a8031063e 0xc401a831f004d)) (q (w 0x4c4162810a804f 0x89411680570072 0x10d4156800107ce 0xc7c00e83ed0062) (w 0xd4013804b000e 0xf6400481308073 0x1b2004c031002e 0x34068406780e2)))) (q (q (q (w 0x131403383d30492 0xfb400b83d907c2 0xc7c0ad8009003a 0x12c00380c10072) (w 0x1cc0138031006a 0x9c01c815b0012 0xc401a831f0096 0x5c0f883d88013)) (q (w 0x3626380090646 0x9e01880110075 0x63c15880db0725 0x5c1ec84c9007e) (w 0x340138007003a 0xc8c00483270062 0x5f4053400d8012 0x2400b83d9001a))) (q (q (w 0x9e004844a801b 0x10b4000400d801a 0x5410a800700ae 0x3421a801d07da) (w 0xf7c0f78238806b 0xecc0de805506fe 0xd5417582bf000e 0xd414e827b050e)) (q (w 0x4cc17c844d00d6 0x374081848907d2 0xfc0c782b1007a 0xf6400e8323025e) (w 0x240188327002e 0x9c006843500b6 0xf741a18360806b 0xaec00083e504b6))))))) (q (q (q (q (q (q (w 0x133c05c8291000e 0x3e406e805f079e 0xd421c80a702be 0x741f6801707b2) (w 0x24018832707aa 0x3421a805b07ce 0x5c1ec8085004e 0xefc25240018062)) (q (w 0x59c24540098486 0x214018400d87da 0x2200ec01707b2 0x46421a400983de) (w 0x5c1ec816100e2 0x3c15140278062 0xe60ae8474806b 0xc4097843502be))) (q (q (w 0xd3201dc01707b2 0x7a421282350586 0xf617882f30506 0xf4409e807f0309) (w 0xf7c1e580bb0696 0xf41f48009094a 0x29c0ae81f107b6 0x41f582430992)) (q (w 0x9c1e9806b02a6 0x4c40098007004a 0x5c1ec8151003a 0x4bc01d80b5015a) (w 0xec056800d0062 0xc400b83d9025e 0x3600f83fe8013 0x66c09e805107a1)))) (q (q (q (w 0xe7c1a583ef030a 0xf3c04183450756 0xf7400680e5005e 0xf4c00e800306b2) (w 0x5c1ec847d07b6 0xa841428031015a 0x3600083eb07c6 0x34003801106f1)) (q (w 0xc40568133003a 0x75c1618490801b 0xa1c0ca81df084a 0x101421883cf0042) (w 0x30c07783dd000e 0x10cc01582a5001e 0x5c1ec8133001a 0xf9c01880ad003a))) (q (q (w 0x5b40b58499098e 0xc4083811102a6 0x5c1ec8009028a 0xb0c16284c2801b) (w 0xbc1e781df071e 0x7415283dd0042 0x3c0088006801f 0x341db83ed02a6)) (q (w 0xf9c000811107d2 0xc40048107098e 0x3e00e801707b2 0xf8c1f282c50211) (w 0xf9c007843307fe 0x41c08183eb098e 0xfa400683b707da 0xf6401880090222))))) (q (q (q (q (w 0xf9a007c001002e 0xd9414682a101d6 0x6c20f82eb0762 0x2b405a849907c6) (w 0x341db800f0152 0x40c00e800107d6 0xc4004811107d2 0xf92006c01707b2)) (q (w 0xa1415080fb0032 0xc405480b107c6 0xfa41db83ed07d6 0x10d402d83e70002) (w 0xf0412184a4801f 0x37c13d82eb0772 0x16c1f5801707b2 0xfa41db83ed086a))) (q (q (w 0xf8a008c3d30002 0xee4175841f09b2 0xa1c162832f0782 0x1264007801107ca) (w 0x57c1f683b707ce 0x10d422f805b02c2 0x4440a283e9001a 0x5c1ec80090206)) (q (w 0x260a980010062 0x2c41f182a101f5 0x57c0ae83e7014e 0xc400b83d900b6) (w 0x3617d80a902a6 0xc400b843707b1 0x46022800f8012 0x41f582a107ce)))) (q (q (q (w 0xf64004814a803f 0xb1416e4021802e 0x23c06e837a804b 0xd2401283ed004f) (w 0xf9420f82eb0762 0x2402f83e90002 0x3c00b83d90062 0x441f380210206)) (q (w 0x1440214025803e 0xfdc07183df0266 0x2fc16e83a307e2 0xdec0c484990586) (w 0x41f580630842 0xf64018800900be 0xf9c010800f002e 0xf6c012801f0022))) (q (q (w 0x6406e82ba801f 0x2402f8289050a 0x4400b83d90062 0xf3a007c00f004a) (w 0x126415d80ef006e 0xf6400e80310036 0x6621a8009002e 0xb1c005809f0155)) (q (w 0xd94084828d08c2 0xf1c1d881390276 0x641f2841f05d6 0x40c007818102f2) (w 0x7c00883e70042 0xfac0938289050a 0x2402f83e90002 0x2e00b83d90062)))))) (q (q (q (q (q (w 0xc4219803505d1 0x5414e400f803a 0x2c1f180b90266 0xb141c840118062) (w 0xa541ee401b8586 0x7bc0df829f07be 0xd2411a823705ba 0x94c1e083c90816)) (q (w 0x6c01383ed0486 0x44003807107a6 0x52c0a7810700d6 0xfa400e800107d6) (w 0xa1c1f2800b07c6 0xf64018800900be 0x4ba00fc2d9002e 0x10d405a84c7020e))) (q (q (w 0xc400b83d900b6 0xb0400883748043 0xf9c00f814f003a 0x2400b83d90042) (w 0x202008c00b07c6 0x7e018804f0086 0xf6401484bd079d 0xd541618031002e)) (q (w 0xd240a7800f086a 0x4413d82eb0762 0x40c018805f07d2 0xf8c01083e70296) (w 0x5c1ec80090016 0x2e400f8132804b 0xee41da8025000e 0x40c008827b05d6)))) (q (q (q (w 0xf8c01083e70296 0x7400083eb0016 0xc4004805f07d2 0xf7a005c01707b2) (w 0x9c410a83e106ba 0xb0414281330536 0x8ec03e806b07d6 0xbe419e807b0282)) (q (w 0xfa400583b7029e 0x4018800900be 0x2fc061801707b2 0x9c0c480630932) (w 0x2c1db814b020e 0x24000805f07d2 0xb6400b83d90062 0xa1400c80268023))) (q (q (w 0xb640088435001e 0xedc0a58107029e 0x402f83e90016 0x5c1ec80310012) (w 0x402283e68003 0xf64004814b020e 0x1112000c031002e 0x51c09781310026)) (q (w 0xc400b83d90046 0x24409740098002 0x43c0a6400b8166 0xc40058007001f) (w 0xf6421a80cd018e 0x2e0048001002e 0x5c1ec800f0061 0x864026400f8012))))) (q (q (q (q (w 0xcfc193823b04de 0xadc16182c507da 0xec41d9839d0812 0xbaa008c001018a) (w 0x33c1f28011091e 0xf9c000801707b2 0x4f4013841c8023 0x22400883eb0542)) (q (w 0x11407783e7079e 0x4bc08181070932 0x107c00780070166 0xf44005840507c6) (w 0x31c1ed80310066 0x33c14383e9019a 0x400b83d9086a 0xc4059812e8017))) (q (q (w 0x40058143086a 0x12ba007c01707b2 0x864146839906ee 0x461908323053e) (w 0xfac09e821f068d 0x5941f683d30022 0x12405381670246 0x4c41e880a9015a)) (q (w 0xf6c0188033025e 0x50c1f480cd018e 0x10d4067841f0016 0x46000801707b2) (w 0x4ba009c0530261 0xf7c00883e3016a 0x50c00780070026 0x10d406680310016)))) (q (q (q (w 0x2e00b83d90002 0x4c405a81e105ed 0x33c00581110912 0x5c1ec8435019a) (w 0xe2005c0010062 0xf64004814d01b2 0x4bc0058001002e 0x121c1e640098062)) (q (w 0x51c0058499018e 0xf6401880090002 0x1084005400f802e 0xf640188009020e) (w 0xdc402e4011802e 0xfa41db801f076a 0x11c189811107a2 0x16c1f3805507be))) (q (q (w 0x2bc09980490016 0x240878007001e 0x4e00b83d90062 0xdec1f082c30981) (w 0xb41ee801304b6 0x16c1f383130086 0xf540a181070222 0xa41e780010022)) (q (w 0x12402383d10016 0xa6c1f1805507be 0x1c0578133002a 0xf640188009021e) (w 0x4600780c3002e 0x11441c18371095d 0x86403e827307c2 0x441f583270312)))))))) (q (q (q (q (w 0x4cc024805507be 0xfa40a1805b07ce 0x43c00380af0222 0xf3c00780c30002) (w 0xf64004800b0052 0xf9a003c031002e 0x26005805b0976 0x34c00580410061)) (q (w 0x4003801707b2 0x192007c009079e 0xf9c00b83d902ea 0x241e7800b00b6) (w 0xfa40f484568013 0x5c1ec84af0412 0xe9420f40118062 0x12424d83e307ee))) (q (q (w 0xfc415b827b0022 0xe7c1d183710882 0x31401882c5088e 0x3c06983e50192) (w 0x16c1f3801707b2 0x3e00080070016 0x5340888107011d 0xc400783ed08be)) (q (w 0xc4c01180c901a6 0xf640008007019a 0x3e005805b002e 0x1a41f4800d025d) (w 0x3540b180a707da 0x3340058031029a 0x34c1f280230192 0x400b83d9000e)))) (q (q (q (w 0x38c0c4400d8626 0x2c0068143001e 0xf640008007019a 0x4608b800f802e) (w 0x5c1ec81110019 0x107c16d40138062 0x16c1f380c50542 0x1c06983e50016)) (q (w 0x24000801707b2 0x26009801107ba 0x241f182150539 0x126400d80bf0266) (w 0x16c1f381070286 0xc4c1f280c90016 0xa1c018800f07be 0xf6400380d30026))) (q (q (w 0x260068001002e 0xc9c099806101a1 0x62424c80c3017e 0x2fc02c400d829a) (w 0xfac0068143025e 0x33406480230012 0x1c001800501a6 0xf6401880010016)) (w 0x2e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok423002 : (runProg 5 (evenMask 217) (s423002,get4 s423002 0) p423002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  intro h15 h31 h55 h59 h61 h64 h79 h88 h92 h95 h109 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s423002 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z2160 98),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z790,(R (R (R Z2513 u17 17) u33 33) u50 50),Z790,Z790⟩,⟨(R u88 Z1231 88),Z2992,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1606,Z3756,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z233 65),Z2242,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z906 82),Z2652,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1331 82),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1791,Z3827,Z1791,Z1791⟩⟩,⟨⟨(R u65 Z450 65),(R u45 Z2333 45),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1000 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1447,Z3317,Z1447,Z1447⟩,⟨(R Z1875 u33 33),Z3873,(R Z1875 u33 33),(R Z1875 u33 33)⟩⟩,⟨⟨Z598,Z2435,Z598,Z598⟩,⟨(R u88 Z1156 88),(R (R (R Z2884 u24 24) u55 55) u64 64),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1529,Z3620,Z1529,Z1529⟩,⟨Z2028,(R (R Z3972 u15 15) u79 79),Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2193 u47 47) u59 59),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z794,Z2594,Z794,Z794⟩,⟨Z1264,Z3004,Z1264,Z1264⟩,⟨(R (R (R Z1655 u92 92) u95 95) u128 128),Z3761,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z1655 u92 92) u95 95) u128 128)⟩⟩,⟨⟨Z262,Z2261,Z262,Z262⟩,⟨Z917,Z2681,Z917,Z917⟩,⟨(R u31 Z1342 31),Z3177,(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨(R u34 Z1810 34),Z3831,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨Z512,Z2345,Z512,Z512⟩,⟨Z1057,Z2767,Z1057,Z1057⟩,⟨(R Z1494 u95 95),Z3335,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z1904 u97 97) u109 109),Z3877,(R (R Z1904 u97 97) u109 109),(R (R Z1904 u97 97) u109 109)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z2459 u47 47) u64 64),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u88 Z1211 88),(R (R Z2933 u59 59) u61 61),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z1534,Z3680,Z1534,Z1534⟩,⟨Z2064,(R (R Z3978 u15 15) u79 79),Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2205,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z815,Z2624,Z815,Z815⟩,⟨Z1274,(R Z3017 u114 114),Z1274,Z1274⟩,⟨(R u98 Z1739 98),Z3774,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z342,Z2271,Z342,Z342⟩,⟨Z952,(R Z2696 u114 114),Z952,Z952⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z3200 u61 61) u64 64),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R u98 Z1829 98),Z3839,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨Z548,Z2374,Z548,Z548⟩,⟨Z1065,Z2799,Z1065,Z1065⟩,⟨(R (R Z1499 u95 95) u125 125),Z3458,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u98 Z1948 98),(R (R Z3919 u15 15) u79 79),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z652,(R u111 Z2465 111),Z652,Z652⟩,⟨(R u88 Z1215 88),(R (R Z2960 u123 123) u125 125),(R u88 Z1215 88),(R u88 Z1215 88)⟩,⟨Z1539,Z3716,Z1539,Z1539⟩,(R u45 Z2077 45)⟩⟩,⟨⟨⟨Z194,Z2223,Z194,Z194⟩,⟨Z822,(R Z2644 u123 123),Z822,Z822⟩,⟨(R u18 Z1303 18),(R (R Z3093 u59 59) u64 64),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1763,Z3791,Z1763,Z1763⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R u45 Z2302 45) u47 47) u61 61),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z963,(R (R Z2747 u119 119) u125 125),Z963,Z963⟩,⟨Z1407,(R (R Z3224 u125 125) u128 128),Z1407,Z1407⟩,⟨(R u98 Z1839 98),Z3861,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z565,(R u127 (R u111 Z2414 111) 127),Z565,Z565⟩,⟨(R u82 Z1107 82),Z2859,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1519,Z3496,Z1519,Z1519⟩,⟨(R Z2007 u119 119),(R (R Z3965 u15 15) u79 79),(R Z2007 u119 119),(R Z2007 u119 119)⟩⟩,⟨⟨Z695,(R Z2487 u128 128),Z695,Z695⟩,⟨(R u88 Z1222 88),Z2965,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z3733,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,(R u98 Z2152 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z2163 98),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z791,(R (R (R Z2537 u81 81) u97 97) u114 114),Z791,Z791⟩,⟨Z1235,Z2995,Z1235,Z1235⟩,⟨(R u31 Z1609 31),Z3758,(R u31 Z1609 31),(R u31 Z1609 31)⟩⟩,⟨⟨(R u65 Z237 65),Z2252,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z907 82),Z2664,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R Z1794 u97 97),Z3828,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u65 Z452 65),(R u45 Z2339 45),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2753,(R u88 (R u82 Z1009 82) 88),(R u88 (R u82 Z1009 82) 88)⟩,⟨Z1478,Z3319,Z1478,Z1478⟩,⟨Z1882,Z3874,Z1882,Z1882⟩⟩,⟨⟨(R Z614 u92 92),Z2453,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u88 Z1161 88),(R u88 Z2898 88),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1530,Z3632,Z1530,Z1530⟩,⟨Z2031,(R (R Z3975 u15 15) u79 79),Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2195 u47 47) u59 59),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z795,(R (R Z2615 u55 55) u59 59),Z795,Z795⟩,⟨Z1265,Z3007,Z1265,Z1265⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3762,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z300,Z2266,Z300,Z300⟩,⟨(R Z938 u17 17),Z2682,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u31 Z1352 31),Z3194,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u98 Z1826 98),Z3832,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R Z533 u15 15),Z2367,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1058,Z2768,Z1058,Z1058⟩,⟨(R (R Z1495 u95 95) u125 125),Z3339,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1937 98),Z3879,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z618,(R (R Z2460 u47 47) u64 64),Z618,Z618⟩,⟨(R u88 Z1212 88),(R (R Z2934 u59 59) u61 61),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z1535,Z3682,Z1535,Z1535⟩,⟨(R u45 Z2065 45),(R (R Z3979 u15 15) u79 79),(R u45 Z2065 45),(R u45 Z2065 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2211,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z817,Z2636,Z817,Z817⟩,⟨Z1280,Z3071,Z1280,Z1280⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3784,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z345,(R (R (R u45 Z2297 45) u47 47) u61 61),Z345,Z345⟩,⟨Z960,(R Z2699 u114 114),Z960,Z960⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z3201 u61 61) u64 64),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R u98 Z1836 98),Z3840,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z554,Z2375,Z554,Z554⟩,⟨Z1069,(R Z2801 u114 114),Z1069,Z1069⟩,⟨Z1500,Z3488,Z1500,Z1500⟩,⟨Z1959,(R (R Z3940 u15 15) u79 79),Z1959,Z1959⟩⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R u111 Z2468 111),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u88 Z1216 88),(R (R Z2961 u123 123) u125 125),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1540,Z3719,Z1540,Z1540⟩,(R (R Z2115 u97 97) u109 109)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z2229,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z823,(R (R Z2645 u119 119) u123 123),Z823,Z823⟩,⟨(R u82 Z1319 82),(R (R Z3094 u59 59) u64 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1766,Z3801,Z1766,Z1766⟩⟩,⟨⟨(R u65 Z446 65),Z2329,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z966 u81 81),(R (R Z2748 u119 119) u125 125),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1412,(R (R Z3225 u125 125) u128 128),Z1412,Z1412⟩,⟨(R u98 Z1841 98),Z3863,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z592,(R u127 (R u111 Z2416 111) 127),Z592,Z592⟩,⟨(R u88 (R u82 Z1113 82) 88),(R (R Z2880 u55 55) u64 64),(R u88 (R u82 Z1113 82) 88),(R u88 (R u82 Z1113 82) 88)⟩,⟨Z1520,Z3500,Z1520,Z1520⟩,⟨Z2019,(R (R Z3966 u15 15) u79 79),Z2019,Z2019⟩⟩,⟨⟨Z701,Z2488,Z701,Z701⟩,⟨(R u88 Z1223 88),Z2966,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3735,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,(R u98 Z2154 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2166,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z792,(R (R (R Z2538 u81 81) u97 97) u114 114),Z792,Z792⟩,⟨(R Z1256 u17 17),Z2998,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R (R Z1632 u24 24) u64 64),Z3759,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z238 65),Z2255,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z910 82),Z2665,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1337 u92 92),(R (R Z3121 u92 92) u123 123),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z1795 u97 97),Z3829,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R Z507 u66 66),Z2341,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1023,Z2755,Z1023,Z1023⟩,⟨Z1479,Z3328,Z1479,Z1479⟩,⟨Z1888,Z3875,Z1888,Z1888⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z2456 u47 47) u64 64),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u88 Z2904 88),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1532,Z3639,Z1532,Z1532⟩,⟨Z2061,(R (R Z3976 u15 15) u79 79),Z2061,Z2061⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2196 u47 47) u59 59),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z796,(R (R Z2616 u55 55) u59 59),Z796,Z796⟩,⟨Z1268,(R Z3015 u114 114),Z1268,Z1268⟩,⟨(R u98 Z1735 98),Z3763,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z310,Z2268,Z310,Z310⟩,⟨Z948,Z2691,Z948,Z948⟩,⟨Z1381,(R (R Z3198 u61 61) u64 64),Z1381,Z1381⟩,⟨(R u98 Z1827 98),Z3833,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z541,Z2369,Z541,Z541⟩,⟨Z1063,Z2787,Z1063,Z1063⟩,⟨(R (R Z1496 u95 95) u125 125),Z3341,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z1942 98),Z3881,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u45 Z625 45),(R Z2461 u64 64),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u88 Z1213 88),(R (R Z2935 u59 59) u61 61),(R u88 Z1213 88),(R u88 Z1213 88)⟩,⟨Z1536,Z3683,Z1536,Z1536⟩,⟨Z2074,(R (R Z3980 u15 15) u79 79),Z2074,Z2074⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u111 Z2214 111),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z819,(R (R Z2641 u119 119) u123 123),Z819,Z819⟩,⟨(R Z1286 u81 81),Z3085,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z1746,Z3786,Z1746,Z1746⟩⟩,⟨⟨(R Z348 u79 79),(R (R (R u45 Z2299 45) u47 47) u61 61),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z961,(R (R Z2721 u55 55) u61 61),Z961,Z961⟩,⟨(R (R Z1393 u95 95) u123 123),Z3220,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1837 98),Z3858,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z558,(R Z2377 u109 109),Z558,Z558⟩,⟨(R Z1072 u81 81),(R Z2802 u114 114),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1510,Z3489,Z1510,Z1510⟩,⟨(R (R Z1982 u47 47) u55 55),(R (R Z3963 u15 15) u79 79),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨Z671,Z2476,Z671,Z671⟩,⟨(R u88 Z1217 88),(R Z2962 u123 123),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3721,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,(R u34 Z2126 34)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z2230,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z825 u79 79),(R (R Z2646 u119 119) u123 123),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R u82 Z1322 82),(R (R Z3096 u59 59) u64 64),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1779,Z3806,Z1779,Z1779⟩⟩,⟨⟨(R u65 Z447 65),(R u45 Z2331 45),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z970,(R Z2749 u119 119),Z970,Z970⟩,⟨Z1413,(R (R Z3226 u125 125) u128 128),Z1413,Z1413⟩,⟨Z1852,Z3866,Z1852,Z1852⟩⟩,⟨⟨Z595,(R u127 (R u111 Z2425 111) 127),Z595,Z595⟩,⟨(R u88 (R u82 Z1115 82) 88),(R (R (R Z2881 u24 24) u55 55) u64 64),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨Z1527,Z3553,Z1527,Z1527⟩,⟨Z2020,(R (R Z3969 u15 15) u79 79),Z2020,Z2020⟩⟩,⟨⟨Z777,Z2499,Z777,Z777⟩,⟨(R u88 Z1225 88),Z2977,(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3737,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,(R u98 Z2157 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z2191 u47 47) u59 59),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z793,(R (R (R Z2539 u81 81) u97 97) u114 114),Z793,Z793⟩,⟨Z1262,Z3003,Z1262,Z1262⟩,⟨(R u88 Z1646 88),Z3760,(R u88 Z1646 88),(R u88 Z1646 88)⟩⟩,⟨⟨Z249,Z2257,Z249,Z249⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2678,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1341,(R (R (R Z3122 u92 92) u123 123) u128 128),Z1341,Z1341⟩,⟨(R Z1796 u97 97),Z3830,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨(R Z510 u66 66),Z2343,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1051,Z2757,Z1051,Z1051⟩,⟨Z1490,Z3333,Z1490,Z1490⟩,⟨Z1894,Z3876,Z1894,Z1894⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z2458 u47 47) u64 64),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u88 Z1210 88),Z2920,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z1533,Z3661,Z1533,Z1533⟩,⟨Z2062,(R (R Z3977 u15 15) u79 79),Z2062,Z2062⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u111 Z2203 111),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z797,(R (R Z2619 u55 55) u59 59),Z797,Z797⟩,⟨Z1273,(R Z3016 u114 114),Z1273,Z1273⟩,⟨(R u98 Z1736 98),Z3765,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z329,Z2269,Z329,Z329⟩,⟨Z951,Z2693,Z951,Z951⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z3199 u61 61) u64 64),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R u98 Z1828 98),Z3837,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z546,Z2371,Z546,Z546⟩,⟨Z1064,Z2788,Z1064,Z1064⟩,⟨(R (R Z1497 u95 95) u125 125),Z3424,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z1943 98),(R (R Z3897 u15 15) u79 79),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u45 Z628 45),(R u111 Z2462 111),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u88 Z1214 88),(R (R Z2938 u59 59) u61 61),(R u88 Z1214 88),(R u88 Z1214 88)⟩,⟨Z1538,Z3684,Z1538,Z1538⟩,(R u45 Z2076 45)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z2220 u123 123),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z820,(R (R Z2642 u119 119) u123 123),Z820,Z820⟩,⟨(R u18 Z1290 18),(R (R Z3092 u59 59) u64 64),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1754,Z3789,Z1754,Z1754⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R u45 Z2300 45) u47 47) u61 61),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z962,(R (R Z2722 u55 55) u61 61),Z962,Z962⟩,⟨Z1404,Z3221,Z1404,Z1404⟩,⟨(R u98 Z1838 98),Z3860,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R Z560 u79 79),(R Z2380 u109 109),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z2805 u114 114),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨Z1516,Z3495,Z1516,Z1516⟩,⟨(R (R Z1983 u47 47) u55 55),(R (R Z3964 u15 15) u79 79),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨Z694,Z2479,Z694,Z694⟩,⟨(R u88 Z1218 88),(R (R Z2964 u123 123) u125 125),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3722,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,(R u98 Z2151 98)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z2233,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2647,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1323 82),Z3111,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1789,Z3826,Z1789,Z1789⟩⟩,⟨⟨(R u65 Z449 65),(R u45 Z2332 45),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u88 (R u82 Z997 82) 88),(R (R Z2750 u119 119) u125 125),(R u88 (R u82 Z997 82) 88),(R u88 (R u82 Z997 82) 88)⟩,⟨Z1414,(R (R Z3227 u125 125) u128 128),Z1414,Z1414⟩,⟨(R u45 Z1866 45),Z3868,(R u45 Z1866 45),(R u45 Z1866 45)⟩⟩,⟨⟨Z596,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z596,Z596⟩,⟨(R u82 Z1120 82),(R (R (R Z2883 u24 24) u55 55) u64 64),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1528,Z3619,Z1528,Z1528⟩,⟨Z2021,(R (R Z3970 u15 15) u79 79),Z2021,Z2021⟩⟩,⟨⟨Z789,(R (R (R Z2511 u17 17) u33 33) u50 50),Z789,Z789⟩,⟨(R u88 Z1226 88),Z2978,(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3739,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,(R u98 Z2158 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p423002 ok423002)
