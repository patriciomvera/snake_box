import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s2565329 : Store4 := (node (node (node (node (node (lf 155655) (lf 58827026554891) (lf 62128917192777) (lf 1117027414004367540)) (node (lf 96217938911371) (lf 132503030849681) (lf 1777753) (lf 3227941)) (node (lf 118208171532423) (lf 8120639513) (lf 123709890961569) (lf 128653061865496)) (node (lf 88521357598865) (lf 14430052551) (lf 129758144315562) (lf 12214640694))) (node (node (lf 13355786375) (lf 8633913990596238000266) (lf 132505178546321) (lf 576527280542384184)) (node (lf 114910844559501) (lf 102816619585683) (lf 136903762043081) (lf 3162439)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 893029) (lf 10940039198)) (node (lf 1368227) (lf 15638012103) (lf 7584210991) (lf 15033172035))) (node (node (lf 756688309946753158) (lf 15906218125) (lf 6241853525) (lf 16376496348)) (node (lf 14161207443) (lf 12685058227) (lf 14765670602) (lf 3309941)) (node (lf 990895282651824268) (lf 12685107373) (lf 15503777959) (lf 12215148598)) (node (lf 56628003266567) (lf 15772246155) (lf 132506789224625) (lf 128657893703776))) (node (node (lf 918828891648401546) (lf 96218677297294) (lf 52232641470487) (lf 576527829895462974)) (node (lf 47832446984211) (lf 279253416822489110) (lf 15101305045) (lf 126453501706256)) (node (lf 53328528793625) (lf 576494841190875168) (lf 1117024664621465768) (lf 16644333688)) (node (lf 7046766631) (lf 14027432077) (lf 134706483716307) (lf 133057014022256)))) (node (node (node (lf 1204359) (lf 96218878664843) (lf 14027432081) (lf 2039991)) (node (lf 10671480967) (lf 1080961229026328744) (lf 53332287348761) (lf 3162407)) (node (lf 7896026202252887867526) (lf 136901614182553) (lf 123709823778976) (lf 86871887822876)) (node (lf 123705863938201) (lf 15503909063) (lf 13429720636300764741676) (lf 133053121708086))) (node (node (lf 11208417415) (lf 7315234859) (lf 63227757764691) (lf 16712114393)) (node (lf 7674566190327676371080) (lf 6863008549520194945170) (lf 123709622493337) (lf 3162451)) (node (lf 7969822190145161560200) (lf 103366643826858) (lf 57731273252903) (lf 10603749406)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 13503521126143666995246) (lf 16107044931))) (node (node (lf 2885787659) (lf 4058562945784431853606) (lf 14564368595) (lf 134156258083004)) (node (lf 99516071190675) (lf 12416622741) (lf 1810525) (lf 3219847)) (node (lf 87971601760398) (lf 851282596235411612) (lf 66527500754985) (lf 14362001443)) (node (lf 127005338443943) (lf 6241755211) (lf 132506722107568) (lf 15435874405))) (node (node (lf 25840603766799) (lf 3288719377) (lf 423386749323493398) (lf 8657969249)) (node (lf 87421443301523) (lf 12282388647) (lf 15101304989) (lf 136349106503696)) (node (lf 2214830105) (lf 581699) (lf 1925227) (lf 117659421818926)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 12416524455)))) (node (node (node (lf 1335443) (lf 129204227498123) (lf 16175079633) (lf 1892567)) (node (lf 1771031555610981269512) (lf 63225610018867) (lf 66526963769417) (lf 3277117)) (node (lf 3246879176145877778440) (lf 33539064487979) (lf 63229100089443) (lf 102265050841116)) (node (lf 1008894837821505688) (lf 1646665) (lf 15906726093) (lf 123157785346106))) (node (node (lf 1122313) (lf 11879686315) (lf 14295916691) (lf 8255332459)) (node (lf 7674638256168252833928) (lf 1482805) (lf 136904298930329) (lf 3178857)) (node (lf 3394471143134332141580) (lf 4094124077) (lf 495453140528185382) (lf 126454441230366)) (node (lf 1417385) (lf 8560262142083443769480) (lf 62129856716849) (lf 14362124374))) (node (node (lf 13624254603) (lf 97318524510351) (lf 14832836821) (lf 1056863)) (node (lf 117108525703317) (lf 16443154581) (lf 15101305045) (lf 86871082516496)) (node (lf 10671538318) (lf 516127) (lf 136905372803303) (lf 15436374118)) (node (lf 127005338427527) (lf 5436448781) (lf 64329148424243) (lf 16643981413))) (node (node (lf 96216999387275) (lf 7583703085) (lf 119311441748119) (lf 3187075)) (node (lf 100615985504407) (lf 1515577) (lf 6510338079) (lf 95667712540696)) (node (lf 6509830173) (lf 11953940565911115726914) (lf 4501501009324950700074) (lf 128654538260526)) (node (lf 11879653513) (lf 13624729743) (lf 13724904574675183108148) (lf 11879653513)))) (node (node (node (lf 4764917767) (lf 129205167022219) (lf 123709085556881) (lf 2039929)) (node (lf 114908697059469) (lf 92487031319405306755432466) (lf 119311441764505) (lf 3227973)) (node (lf 119307817394327) (lf 4501284810151336230938) (lf 133056343859362) (lf 128653330300956)) (node (lf 319523) (lf 7047094345) (lf 132507057627309) (lf 131953878499386))) (node (node (lf 110511187370119) (lf 12685025453) (lf 1089988771796639890) (lf 16443613405)) (node (lf 10134659219) (lf 3825639445) (lf 9150593986187843240088) (lf 3211631)) (node (lf 846764701413179532) (lf 11658617006051033448476) (lf 128108608643239) (lf 136350046027806)) (node (lf 1368103) (lf 15772262603) (lf 4722875450107657584688) (lf 133055269191766))) (node (node (lf 909820592747806859) (lf 96768768688294) (lf 16443416725) (lf 1007679)) (node (lf 30238650343447) (lf 30239992635415) (lf 1810645) (lf 102264245534736)) (node (lf 2214846493) (lf 4228243487) (lf 136905372803273) (lf 16107462768)) (node (lf 8486285992611741450374) (lf 15906480331) (lf 549502383035138098) (lf 136354877866086))) (node (node (lf 9731956871) (lf 97318524526737) (lf 118211661586583) (lf 3293449)) (node (lf 118209782161559) (lf 8120639543) (lf 4722803383716721393696) (lf 117657945423896)) (node (lf 6509830161) (lf 14228750536) (lf 129207851638955) (lf 102266795671606)) (node (lf 8560118009301034123400) (lf 13960265870) (lf 16443662517) (lf 8560118009301034123400))))) (node (node (node (node (lf 548875) (lf 90067113590792198824411146) (lf 62128917192721) (lf 2040051)) (node (lf 10671480971) (lf 132503030833297) (lf 53332287348821) (lf 3260709)) (node (lf 118209782210711) (lf 101717107974297) (lf 123709890896033) (lf 131951596797976)) (node (lf 123705863954585) (lf 15503794375) (lf 129207784521898) (lf 126456051843126))) (node (node (lf 10134610055) (lf 1417261) (lf 132506252353681) (lf 576527280542253112)) (node (lf 97317584773257) (lf 133603213631667) (lf 119311441666201) (lf 3211591)) (node (lf 7969822190145161576596) (lf 103366643826858) (lf 958565) (lf 95668115193886)) (node (lf 1400995) (lf 13490512009) (lf 7449960551) (lf 827459))) (node (node (lf 900812294115631238) (lf 8707709976289488486540) (lf 7852466261) (lf 16376496316)) (node (lf 14161436819) (lf 12148170901) (lf 1802450) (lf 3342709)) (node (lf 8117414157133615890572) (lf 12685107357) (lf 1044962122311188646) (lf 12482723875)) (node (lf 88859811084653856798556166) (lf 15772246155) (lf 132506990739664) (lf 131956428636256))) (node (node (lf 918828892453707914) (lf 1450033) (lf 423386749323591750) (lf 8658034801)) (node (lf 30238650327047) (lf 12416639155) (lf 123709890928797) (lf 128652524994576)) (node (lf 2214846481) (lf 576494841190809632) (lf 1080992019110232232) (lf 100067235512366)) (node (lf 3825606697) (lf 15906611405) (lf 134706483585203) (lf 136355548954736)))) (node (node (node (lf 1335431) (lf 129204361732267) (lf 15101206729) (lf 1990887)) (node (lf 11745222791) (lf 1080961228892078224) (lf 66526426882121) (lf 3162411)) (node (lf 7896026205551489900678) (lf 1116994424628740264) (lf 123709555343520) (lf 10940022812)) (node (lf 123705863938193) (lf 14430036103) (lf 16175177963) (lf 136351656640566))) (node (node (lf 13355901063) (lf 4094042157) (lf 12470386349580669698066) (lf 16712114361)) (node (lf 7674638247921714299016) (lf 8929061901273753084066) (lf 136903762026649) (lf 3244381)) (node (lf 32437673631771) (lf 12550815914) (lf 61029808365639) (lf 117658348077086)) (node (lf 1384611) (lf 15638143177) (lf 1974385) (lf 16241279043))) (node (node (lf 2885804043) (lf 4058562945784431853582) (lf 14832804051) (lf 134156258083004)) (node (lf 117108257235091) (lf 16443187381) (lf 53332555767837) (lf 3342715)) (node (lf 10738720918) (lf 516155) (lf 66528037642281) (lf 14362632278)) (node (lf 100616656707719) (lf 5167996941) (lf 1085497268139327664) (lf 15704342629))) (node (node (lf 25840603750411) (lf 7583703087) (lf 423386199232135190) (lf 1056881)) (node (lf 100615582834835) (lf 12282388631) (lf 14832803997) (lf 85772107743256)) (node (lf 53328528777241) (lf 614467) (lf 67627280850987) (lf 123156980039726)) (node (lf 11342766217) (lf 14027415751) (lf 2007157) (lf 11342766217)))) (node (node (node (lf 89070240874630) (lf 102816082649227) (lf 15101206673) (lf 1892535)) (node (lf 2951695233922430500872) (lf 32439284424723) (lf 66526963769369) (lf 3350935)) (node (lf 101715094462613) (lf 67624059232307) (lf 106993846205060452603936802) (lf 117658213859356)) (node (lf 1008894837821505680) (lf 5436416071) (lf 15906726061) (lf 12483076154))) (node (node (lf 9740205152083657170950) (lf 12684992683) (lf 16309215443) (lf 8255332411)) (node (lf 1204243) (lf 4094074931) (lf 136903761928345) (lf 3211625)) (node (lf 121508719763613) (lf 4094124061) (lf 495452590436827174) (lf 128653464518686)) (node (lf 1482921) (lf 1663051) (lf 4722875450107926216784) (lf 126458199326806))) (node (node (lf 11476787339) (lf 97318524477583) (lf 16443449557) (lf 1056831)) (node (lf 954862087250813074) (lf 9002857885867424759956) (lf 15101305037) (lf 10939924496)) (node (lf 1318945) (lf 4228341815) (lf 132506789404873) (lf 15704342563)) (node (lf 127005875298439) (lf 7315628109) (lf 549502933931933778) (lf 128658296356966))) (node (node (lf 9731956875) (lf 3288670225) (lf 14564384967) (lf 3285391)) (node (lf 118208171548823) (lf 3825655861) (lf 6376054815) (lf 100065759117336)) (node (lf 2214797329) (lf 1679561) (lf 4501501009324950503466) (lf 131953073193006)) (node (lf 15637815465) (lf 13960298694) (lf 13724918087123332661300) (lf 15637815465)))) (node (node (node (lf 4765048839) (lf 6862972516324592599178) (lf 132505178579089) (lf 66528306077785)) (node (lf 97317584773263) (lf 102816619602099) (lf 123709622509769) (lf 3260741)) (node (lf 101715631349897) (lf 4501284810151336165402) (lf 133056612294818) (lf 131951865233436)) (node (lf 352291) (lf 7047159881) (lf 1080994218401956012) (lf 133053390143546))) (node (node (lf 92919001391241) (lf 11879686285) (lf 1744981) (lf 16443613373)) (node (lf 12013707411) (lf 7852204085) (lf 9150562459341049888920) (lf 3285391)) (node (lf 990879889489035404) (lf 103916399665309) (lf 15638257831) (lf 11677319203)) (node (lf 30239724216359) (lf 13758980235) (lf 132507057856721) (lf 136353804124246))) (node (node (lf 86321394720907) (lf 792729753094504590) (lf 9003002018649834406036) (lf 909407)) (node (lf 47830836387863) (lf 279253966913945638) (lf 14832803997) (lf 9664225296)) (node (lf 53328528793629) (lf 4094107697) (lf 136905372803241) (lf 16241279011)) (node (lf 8486322021408760414342) (lf 13758980237) (lf 16443662563) (lf 131957099724906))) (node (node (lf 96217938927759) (lf 132503030849709) (lf 14430134423) (lf 3326217)) (node (lf 100615985488019) (lf 66524279136281) (lf 4722803383716721328160) (lf 123155503644696)) (node (lf 88521357631641) (lf 1630279) (lf 129758144512202) (lf 12214362166)) (node (lf 1400875) (lf 13557612686) (lf 16712114389) (lf 1400875))))) (node (node (node (node (lf 9518817198302440800262) (lf 90068884532266470469812234) (lf 15101206733) (lf 2040039)) (node (lf 11745222795) (lf 132503030800529) (lf 53332287348809) (lf 3309861)) (node (lf 7895918115861830975622) (lf 101717107875993) (lf 123709823844560) (lf 133051108442136)) (node (lf 123705863954577) (lf 13490512007) (lf 1941613) (lf 128655075131446))) (node (node (lf 11208351879) (lf 3288703019) (lf 8855446076609772716176) (lf 576527279736946744)) (node (lf 114910844690577) (lf 133602945163411) (lf 136903762043033) (lf 3293511)) (node (lf 7969822186296669536392) (lf 12617998514) (lf 1892455) (lf 100066161770526)) (node (lf 1466531) (lf 14564335817) (lf 7449960495) (lf 15435874371))) (node (node (lf 900812294652502150) (lf 1433647) (lf 5973385237) (lf 16376365244)) (node (lf 945853788350218387) (lf 16443154611) (lf 1802442) (lf 3252619)) (node (lf 1302559) (lf 12685058205) (lf 1908841) (lf 12483584058)) (node (lf 100617059377319) (lf 1679437) (lf 132506990739632) (lf 133055940280416))) (node (node (lf 918828892453732493) (lf 3288719405) (lf 3468384250458863616022) (lf 8658034785)) (node (lf 47832447049751) (lf 12416639143) (lf 15101305037) (lf 131951059927056)) (node (lf 53328528793617) (lf 576494840922374176) (lf 1117020816129196200) (lf 102266258800686)) (node (lf 7046897705) (lf 14832738445) (lf 16309313747) (lf 136355683172466)))) (node (node (node (lf 1204363) (lf 102815948431499) (lf 16174948553) (lf 1990871)) (node (lf 11745353871) (lf 1466419) (lf 66526426882073) (lf 3162419)) (node (lf 7896026205551422750854) (lf 1116994424494424216) (lf 1013430876934635680) (lf 95667980976156)) (node (lf 123705863905425) (lf 15503777927) (lf 132507057873101) (lf 12482797626))) (node (node (lf 13356032135) (lf 3288702989) (lf 14430150867) (lf 16712016089)) (node (lf 7674638256168252850316) (lf 8929043885775664726162) (lf 136904298930377) (lf 3318163)) (node (lf 1286173) (lf 1548349) (lf 495453140528414790) (lf 123155906297886)) (node (lf 1417379) (lf 14564270217) (lf 62129856913489) (lf 16643981379))) (node (node (lf 9597722763) (lf 4058562945784431820814) (lf 16443416787) (lf 1056891)) (node (lf 117110136283283) (lf 12685058197) (lf 53332555702301) (lf 83572547584016)) (node (lf 10738720910) (lf 516151) (lf 108807456308923179341512744) (lf 15033172003)) (node (lf 100617059360903) (lf 6241787981) (lf 1990771) (lf 16107044965))) (node (node (lf 25840603750407) (lf 62125695688721) (lf 119311441748167) (lf 1056865)) (node (lf 118207768879251) (lf 12282290327) (lf 14832738461) (lf 86871619387416)) (node (lf 2214830097) (lf 680003) (lf 61030076801067) (lf 11677769774)) (node (lf 15637749927) (lf 14027415695) (lf 66528306159701) (lf 15637749927)))) (node (node (node (lf 1105927) (lf 129205167055019) (lf 16174948497) (lf 1761463)) (node (lf 79724190736521) (lf 63225878470707) (lf 123709622509781) (lf 3178821)) (node (lf 119307280507029) (lf 67624059232283) (lf 133606435250403) (lf 123155772080156)) (node (lf 1008894837821472912) (lf 7047028807) (lf 16175177933) (lf 126456320278586))) (node (node (lf 84122371432583) (lf 11611234445) (lf 14430134419) (lf 8255266875)) (node (lf 3422740499) (lf 7852171315) (lf 9150593986187843240136) (lf 3309929)) (node (lf 121506572181645) (lf 4094074909) (lf 15638257891) (lf 131951999451166)) (node (lf 1482925) (lf 1679563) (lf 4722875450107926216752) (lf 128657222615126))) (node (node (lf 13624270987) (lf 96218744414351) (lf 16443482325) (lf 1007727)) (node (lf 954862087519248530) (lf 1499191) (lf 1843421) (lf 95667175669776)) (node (lf 18144022470681) (lf 4228309039) (lf 132506789404841) (lf 15704809578)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 549502933931933746) (lf 131956831289446))) (node (node (lf 87420906365063) (lf 7583703081) (lf 14564384919) (lf 3293443)) (node (lf 100615582834823) (lf 3825655849) (lf 1843297) (lf 102264782405656)) (node (lf 53328528744465) (lf 1745097) (lf 4501501008774590709802) (lf 133052584837166)) (node (lf 15637881001) (lf 114362766901390) (lf 16712114419) (lf 15637881001)))) (node (node (node (lf 9597689991) (lf 8633913991695816810658) (lf 132506252353737) (lf 66527500640313)) (node (lf 114909770817679) (lf 102816485367955) (lf 136904298930391) (lf 3293509)) (node (lf 119309428072601) (lf 4501284809600976371738) (lf 827491) (lf 133051376877596)) (node (lf 417827) (lf 14027399367) (lf 7584211051) (lf 136351925076026))) (node (node (lf 110511187435657) (lf 15906250925) (lf 6241820755) (lf 16443482301)) (node (lf 14161191059) (lf 7852236853) (lf 9150593986187843141784) (lf 3178869)) (node (lf 990895282853224596) (lf 12685107381) (lf 128108608413863) (lf 11678277678)) (node (lf 56628540153895) (lf 1925323) (lf 132507057856689) (lf 15033213024))) (node (node (lf 95118293082253) (lf 96768768688270) (lf 1761367) (lf 909375)) (node (lf 47832447000599) (lf 279253966913945622) (lf 1810637) (lf 117657408552976)) (node (lf 18144022437905) (lf 279256166004293664) (lf 132506789159081) (lf 16241680498)) (node (lf 1384489) (lf 14832771277) (lf 16443662547) (lf 133056611369066))) (node (node (lf 10671497359) (lf 97318524493969) (lf 14430036119) (lf 3178789)) (node (lf 118208171532435) (lf 8120639541) (lf 4722803383716452892704) (lf 10201374744)) (node (lf 88521357631633) (lf 12027664485213765386246) (lf 129758144512170) (lf 117659958689846)) (node (lf 58827026571307) (lf 1712209) (lf 16712114357) (lf 58827026571307))))) (node (node (node (node (lf 1138823) (lf 102816082665643) (lf 16174948557) (lf 2040023)) (node (lf 96217938911367) (lf 797232803100295312) (lf 66526963769431) (lf 3326245)) (node (lf 7896026205551489900690) (lf 136901614280857) (lf 123709823844512) (lf 136349643374616)) (node (lf 88521223381137) (lf 118210990497927) (lf 59930564993069) (lf 131953610063926))) (node (node (lf 13355835527) (lf 4094009387) (lf 1728595) (lf 16712114409)) (node (lf 6493974569610265067656) (lf 133603213598867) (lf 136904298930389) (lf 3342663)) (node (lf 7969822190145161576584) (lf 12617998506) (lf 61029942616135) (lf 102265185058846)) (node (lf 1859747) (lf 15638077641) (lf 7449927727) (lf 15704342595))) (node (node (lf 1138699) (lf 61026184060967) (lf 7852499029) (lf 15839494332)) (node (lf 86321931657363) (lf 12685090997) (lf 1720522) (lf 3187075)) (node (lf 88521357582479) (lf 12684992669) (lf 66528037642343) (lf 1335363)) (node (lf 96218610196615) (lf 5436448843) (lf 132506990543024) (lf 136354475212896))) (node (node (lf 1171471) (lf 3288719401) (lf 423386749323591702) (lf 1056889)) (node (lf 47832446984199) (lf 100617327796375) (lf 123709890863261) (lf 133050571571216)) (node (lf 6509830175) (lf 576493741410746400) (lf 1117024664621220008) (lf 11677491246)) (node (lf 11879653543) (lf 15906480269) (lf 16309182643) (lf 11879653543)))) (node (node (node (lf 1335435) (lf 129205167038635) (lf 14027399313) (lf 1990839)) (node (lf 6420178585566483398790) (lf 32439284441139) (lf 66526963769429) (lf 3277107)) (node (lf 1253401) (lf 1531963) (lf 1859683) (lf 100066027552796)) (node (lf 725166411895472272) (lf 1035945575462789254) (lf 132507057873069) (lf 117660227125306))) (node (node (lf 7305658333200028598407) (lf 7315365933) (lf 16309199059) (lf 1121530463204868280)) (node (lf 7674638256168252850312) (lf 8929061901273685835922) (lf 123709622395033) (lf 3162467)) (node (lf 3394471143134332141588) (lf 4094124085) (lf 495453140528414758) (lf 10604027934)) (node (lf 1482915) (lf 15638012041) (lf 62129856913457) (lf 123159664394326))) (node (node (lf 11476770955) (lf 4058562945234340462606) (lf 14295916693) (lf 1056879)) (node (lf 99516339658901) (lf 16443220149) (lf 1567303803253391388) (lf 85771570872336)) (node (lf 87971601760398) (lf 516143) (lf 108807751488355205353373736) (lf 15033720928)) (node (lf 127005875364007) (lf 7315529805) (lf 67627817787443) (lf 16241279077))) (node (node (lf 87420906365067) (lf 3288702993) (lf 14564384979) (lf 3162371)) (node (lf 87421443301511) (lf 828762948696850582) (lf 6510338135) (lf 10939990040)) (node (lf 53328528777233) (lf 811075) (lf 4501501009324950700106) (lf 126455514972206)) (node (lf 12416589993) (lf 14027382927) (lf 66528306159669) (lf 12416589993)))) (node (node (node (lf 4764803079) (lf 129204361715851) (lf 132506252353741) (lf 1117025763931635894)) (node (lf 97316511015053) (lf 63225610002451) (lf 136903762043093) (lf 3195205)) (node (lf 101715631349911) (lf 4501284810151336230954) (lf 128658297348258) (lf 126454307012636)) (node (lf 1008894837687255184) (lf 5973352521) (lf 16175177901) (lf 128655343566906))) (node (node (lf 92919001325703) (lf 15906218155) (lf 16309182611) (lf 1702428286762434618)) (node (lf 5570453523) (lf 4094107701) (lf 8265118743802991411352) (lf 3244397)) (node (lf 121508719730837) (lf 4094009373) (lf 128108608643271) (lf 133051511095326)) (node (lf 98967590600866) (lf 15772262603) (lf 4722875450107926020144) (lf 131955757547606))) (node (node (lf 13624500363) (lf 792729753094504590) (lf 14832803989) (lf 1007711)) (node (lf 1237015) (lf 31339772796967) (lf 15101304989) (lf 100065222246416)) (node (lf 18144022470673) (lf 4228309023) (lf 136904835915977) (lf 16107044899)) (node (lf 8486322024707362447522) (lf 14832738507) (lf 549502933931802674) (lf 133056342933606))) (node (node (lf 96216999387271) (lf 7583703057) (lf 14430134471) (lf 3350935)) (node (lf 118207768879239) (lf 3825655833) (lf 4722803383716721393744) (lf 10201096216)) (node (lf 6509830169) (lf 1745101) (lf 130307900137643) (lf 136351119769646)) (node (lf 15637749897) (lf 13960298638) (lf 16443662549) (lf 15637749897)))) (node (node (node (lf 11208302727) (lf 8633859947400709554314) (lf 123709085524113) (lf 576527280542384216)) (node (lf 114910844559503) (lf 133603213615283) (lf 123709622509721) (lf 3342661)) (node (lf 6789122479188201341064) (lf 103916399648939) (lf 860261) (lf 136349911810076)) (node (lf 811043) (lf 14564270279) (lf 7584211047) (lf 14362001475))) (node (node (lf 110512261243017) (lf 15906349229) (lf 7852433491) (lf 15906611389)) (node (lf 12013723795) (lf 12416622771) (lf 14832787659) (lf 3277173)) (node (lf 990895282853224588) (lf 103916399599773) (lf 15504007367) (lf 12214255651)) (node (lf 56628540203047) (lf 1663115) (lf 132507057660081) (lf 126458870415456))) (node (node (lf 112710479126669) (lf 96768768655502) (lf 48934106587207) (lf 778303)) (node (lf 30238650327059) (lf 279253966913847318) (lf 1810589) (lf 123154966773776)) (node (lf 2214846489) (lf 576494841190875184) (lf 136904835670185) (lf 16643981347)) (node (lf 3288670247) (lf 15906513101) (lf 16443662515) (lf 136355146301546))) (node (node (lf 11745239183) (lf 132503030849705) (lf 972895731106496662) (lf 3195173)) (node (lf 100615985488007) (lf 8120639529) (lf 4722803382616941264928) (lf 126454038577176)) (node (lf 123705863954589) (lf 12027736542807803314182) (lf 1062978719843958954) (lf 123157516910646)) (node (lf 58827831894059) (lf 62128917192781) (lf 16443416757) (lf 58827831894059))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9e36f826d0ed5 0x1fa613b826b0da9 0xfda3f5c3a506f1 0xe741fb47ed87fa) (w 0x1fa42dc47ef87f6 0x1f542d0876e8fe3 0x167c2d387728fe7 0x1a412547f38fe6)) (q (w 0x1fde13483648feb 0x1f1a3fcc1bf0a65 0x1bfa3fdc7bf0a8e 0x14c04747fd8926) (w 0x200620483f68fff 0x1ff43df480380fe 0x9dc1b247fd8fb2 0x201e2518378900b))) (q (q (w 0x20261a7834d0ec5 0x13f2405c30106c9 0x1982406c16709e2 0xbe416d480f8b3e) (w 0xef42604811869a 0x20561ea87ea9027 0x103c1bc481787f2 0xea401748198812)) (q (w 0x1b1435b481b87da 0x1a062c486810d6f 0xdc42c486b70d31 0x1ade10a82608b13) (w 0x15ea40ec1bf0491 0xd922f0c4c10bc2 0xccc38d481f84d6 0x208e077814e9043)))) (q (q (q (w 0x20961a5834d0ef1 0x209e2ce85a30fa9 0x1fc240bc81707f5 0x7fc12547f18a8e) (w 0x59c0b186de9053 0xd3c1a587649057 0x13f430e85b8905b 0xa9c009482f86ca)) (q (w 0x6140a74831834a 0x1a36363868c9067 0x92241ac10302a1 0x151c298483784d6) (w 0x20e62a386248a63 0x20ee11982370c85 0x205241ec58b0b85 0x130c28385090892))) (q (q (w 0x162c2bd483f898a 0x210e1a883629083 0x142a422c4af0a15 0xd0c19248478822) (w 0x212e079814a9093 0x532426c7230ed2 0x1d2c009484f811a 0x1d8a429c08110a3)) (q (w 0x2040094855811a 0x47a42bc7630e82 0xd2c1b14859860a 0x217620e850a90b7) (w 0x1c9a42fc66d0e59 0xd0c3c8435386a6 0x218e336879090c3 0x4a432c74f0025))))) (q (q (q (q (w 0x102c1bc48678e8a 0x142c434c4e509c2 0xe241f9486b8a0e 0x21be21a801290db) (w 0xde427284050a11 0x21c643584af0952 0x1394439c4e106f1 0x21de1da84c490eb)) (q (w 0x1264403487989ba 0x21ee26a883e900f 0x4a43ec08310c9 0x13bc3a5887f8106) (w 0x2343b5488190fa 0x21be43784c69107 0x220c277808d0ed1 0x21941df8058910b))) (q (q (w 0x22262028378910f 0x4a445c6230f8d 0xbe43dd488d8e82 0x13741bc488f8efa) (w 0x1df4243878a9123 0xbe43e348938efe 0x54244bc77f112b 0x20c0a64899811a)) (q (w 0x2276046825c9137 0x1a0c14c86730d1d 0x1a3e3a581b68ce7 0x19de0d486770d0d) (w 0xae61b882b90d3e 0x1c92343c3bf0989 0x304261489f869a 0x228e040814c9143)))) (q (q (q (w 0x1cb2452c0e90295 0x1e3a453c4f309de 0x962454c79109de 0x2040a848ab842a) (w 0xd3c1a68854915b 0x1a0634081a8915f 0x21d2458c5150af9 0x1f1a459c735083a)) (q (w 0x35245ac66d0cce 0x4de1668457026e 0x22de39184f30ed1 0xfe41f98055011d) (w 0xfcc1eb83789173 0xefc26048bb8a12 0x1cd42ce8732917b 0x23060e78260917f))) (q (q (w 0x230e3ca83330e2d 0x231638e83330f35 0x231e1a8834f0e45 0x232639c84f30f75) (w 0x4a465c35106c9 0x13c439548cd8e7a 0x1cc2467c8a70f5e 0x1cca468c7bf09e2)) (q (w 0x1f02469c7370a22 0x234c27887c50a22 0x235e16180d491ab 0x23663a784f10e41) (w 0x236e042821304b9 0x76246ec3590499 0xe9c2b241d98342 0x1f6a46fc5c70b8a)))))) (q (q (q (q (q (w 0x1c5a470c5a30b3e 0x238e3ca87310256 0x23961d283ab0b91 0x239e3ed85a50ee5) (w 0x239c2d0859d0ee1 0x1da4243877691cf 0x23ae2d287c091d3 0x23b620685530761)) (q (w 0xfe2477c0dd05bd 0x19443fb48f1871a 0x123431148f38cbe 0x23de14a831891eb) (w 0x13e0278053014d 0xc2a47cc17b0295 0xc9247dc1b1036a 0x5c41b048fd8542))) (q (q (w 0x24060f7828691ff 0x4a481c1e903ad 0x5e447949058112 0xfc4403847e920f) (w 0x10d407684c7076a 0x242e24986229213 0x243632b82950ba9 0xec2487c38b07f5)) (q (w 0x9b42db491183ea 0x40407e80129227 0x131c0a883bf122b 0x24661fe83f8922f) (w 0x246e308860d0fad 0x246c3d9860b0f71 0xafc16383249237 0x54423d8916923b)))) (q (q (q (w 0x196c0ff824e922f 0x8cc10f491f8cbe 0x248e192832b1243 0x1d3c45389258106) (w 0xcac0298920924f 0x1d3c4924921864a 0x19f4363866e9253 0x7f410081a9000a)) (q (w 0x1c9c03e86d883fb 0xa9c044887c8403 0x118416e49299252 0x24ae32f86570bae) (w 0xa3414a89270f21 0x24961508924925b 0x2214122892d0f5d 0x1f14304877f119e))) (q (q (w 0x11842ec492d8c06 0x10a230c2e10cae 0x18443dd492f875a 0x181c3d949318fb2) (w 0x1f7a498c9310c0a 0x181c3dc493385f2 0x18343dd49358c06 0x1ee249bc9350fca)) (q (w 0x1e2249cc77d0c1e 0x24e649c86150c1a 0x19be338866f0009 0x184c338c39d071d) (w 0xefc08483fb07ee 0x4a49dc007001a 0xb8249ec0ff01f6 0xa5449b493f851a))))) (q (q (q (q (w 0x250616f82e105f6 0x542485c2fb1215 0xac1fc493b9276 0x228645081509287) (w 0xb7a4a2c2fb05bd 0x19c41fb494785ee 0x21941df867187f6 0x23ba4a4c0e901de)) (q (w 0x8c4110494b85ee 0x3c449d893c929b 0x9844a6825e927b 0x25461318362929f) (w 0x254e48d81bf0ed1 0xc944aac32d06c1 0x197c0dc82de92af 0x98c1b2495981ae))) (q (q (w 0x6840d1826092b7 0x1c1a4a7c94f12bb 0x15d24afc2f705f2 0x6840eb49618a22) (w 0x258e17c876283af 0x188a486c5111219 0x10341bc496585f6 0x25a60df824e92cf)) (q (w 0x21ba4b5c2f70df1 0x14624b6c3bd0112 0x2240a7496f834e 0x222e246888a92e3) (w 0x160a4b9c3bd07f5 0xd924bac05300aa 0x100c2d9497785f2 0x241e17c890692f3)))) (q (q (q (w 0x17524bdc58b0af9 0x17ac320497d8bd6 0x2606016825e92ff 0xb6a4c1c33306c1) (w 0xcb43224985852a 0x100c2dc49878bd6 0x162c32049898a8e 0x245c041896c9317)) (q (w 0x1bb427886fa92db 0x13c417c8738931b 0xb544678607112e 0x1dfc2788724931f) (w 0x264e31f857a9323 0x20c04488a510a1 0xa542ec4995829a 0x26662c285b6932f))) (q (q (w 0x14624cdc0f10295 0x14624cec6050c06 0x160a4cfc60f0c26 0x18344b6896f0346) (w 0x244c3db496d8c22 0x244e32d86510dba 0x13bc3e187e70b6d 0x14fc1f983fd1226)) (q (w 0x16044b785850b16 0xef432d86510b06 0x26863f3824a9227 0x268e32f865b0f86) (w 0x1edc4d2c26d0495 0x10344d184ef0dba 0x25bc1bc853f07e6 0x136443c865f0cb6))))))) (q (q (q (q (q (q (w 0x86a4d1c3bd098a 0x15ec2c9863f064a 0x30c48981fb1346 0x22144408011086e) (w 0x1f426384c512da 0x19c0418089011a 0x13642624881877a 0xe742bd859106f2)) (q (w 0x2242489c3fb07ee 0x25b6260889189b2 0x267c29f86170bca 0xe7448981a7133a) (w 0x25b229fc3fb07ee 0xfdc1ce853f08ee 0x14fe1de888107f6 0x197c32d89a10ed5))) (q (q (w 0x2204045886e9103 0x14c03381fb11b2 0x15ec2c587c30b06 0x18441de860d12de) (w 0x21ba440c53f119e 0x2364440886f80f2 0x18344b7858300a6 0xef429f88cf0c22)) (q (w 0x21be029886e9103 0x244e32f865b12d1 0x151c43789790da1 0x220427887390e6a) (w 0x181c46c865b0ca2 0x162c2c2858311a2 0x1844306896f0af6 0x21be29f83bd119e)))) (q (q (q (w 0xe0426084d906f1 0x164443783fb08ee 0x1844306896f0af6 0x14fe1de853f119e) (w 0xac42884ef10c9 0x2364009486f88fa 0x25e61d2847e9103 0x26860da86011075)) (q (w 0x190a4d1c4530c01 0x15d439949a78b36 0x235432d865709e2 0x183429f861111a2) (w 0x15d43e049a9919e 0x235432d86571352 0x183429f861111a2 0x131c1d989a9919e))) (q (q (w 0x26ae467843503f6 0x1cb438a815506cd 0x9324d6c651112e 0x1c9439189af837e) (w 0x2c413189ad09e2 0x185432f865b011e 0x19c30888d10c0e 0x11fc1d6832d07da)) (q (w 0xde41f8832b017e 0xed41a0806309b2 0x24244c684df0322 0x10d426189ab064e) (w 0x20e24d6c8cf1102 0x1c9439c8735131e 0x181c30a865109e2 0x263e467861111a2))))) (q (q (q (q (w 0x225c396882b06c1 0x170c4d6807f131e 0xde423f84810756 0x136405f832d0c7e) (w 0x1944261832b064e 0x10d430386150cbe 0xed444089ab119e 0x130a4c7c3f107da)) (q (w 0x36416e49ad89be 0x11fa4d9c2fb1363 0xb72076c80701da 0x19441b249b5852a) (w 0x6e412c82630cbe 0x1c240b7865f05b6 0x18543928295135a 0xbec30684f10e6e))) (q (q (w 0x1c9439c86d10e4e 0x233c303861509e2 0xa544d949b780fe 0x1f1c3e2872d0f22) (w 0x26344db89b38efe 0x233c30a86070c1a 0x6fc48f49b78cbe 0x247c4db8722923f)) (q (w 0x13c439987250e4e 0x263c076898d1366 0x14fc32f83b507e2 0x234430686070c2a) (w 0x10d44d580670c22 0x10d42638881119e 0x1faa4c7c8cf1102 0xfcc3f5c4d909ba)))) (q (q (q (w 0x247c39149ab8982 0x13c439987250e4e 0x26ce32f89b3136f 0x6d4160821f064d) (w 0x14fc4d98923055a 0x1834303861511b2 0x2634467861111a2 0xe2c4d583b5100e)) (q (w 0x19c4c780090116 0x1daa237c8cf08de 0x1f043bf8791123e 0x265c39349ab936e) (w 0x26ce32b87250e6e 0x1dfc3e289970f21 0x235432b89b309e2 0x26de32b85d89367))) (q (q (w 0x77419e8341036d 0x7f60fd81fd0646 0x25fe2e9858512fd 0xa4414b81fd1225) (w 0x1f143b589b7051a 0x1e843de87c10efe 0x235446c84f10e9a 0x11fc21389b3002a)) (q (w 0x22c011838b08de 0x18444688067131e 0x14fc46786150c1a 0x7f64d0821e802b) (w 0x1ce436889070e45 0x22c00a872d0e4a 0x181c30a898f00f2 0xcf41564015919e)))))) (q (q (q (q (q (w 0x26cc4908291864e 0x21402a84c7084e 0x14fc00a800d00a6 0x2344306861511b2) (w 0xa4200ac8cf0c22 0xfec1df892303fa 0x185423b8435085a 0xfe2148c60d0c0e)) (q (w 0x2fc1bc838112f2 0xcac26182ad09b2 0xa5e306861510f2 0xde4320840d0b35) (w 0x13c4391446f8c02 0x1a436f48d58ed6 0xd0410f8296920f 0x236400a8291067a))) (q (q (w 0x191214bc53f119e 0x13fc48584c90bd6 0x136426149218926 0x11fc07b888092f3) (w 0xed41f5880701da 0x13640fe498f919e 0xa5c4d9c4c3064e 0x54148860d0c0e)) (q (w 0xa5e29f88cf11b2 0xa4414b83bf098d 0x5446c88cf0a7e 0xe0444888bc8523) (w 0xa5e1df83fb08ee 0xfec26083811121 0x197c4a08726936f 0x26e427889069373)))) (q (q (q (w 0x263423f89ab01ae 0xfe44c78815081e 0x229c26c83790702 0x26440df853f052e) (w 0x184446888d50c2a 0x544db83b50522 0x11ba148c4c3119e 0x206c0eb81b10366)) (q (w 0x22041da84bf06f2 0x10d421683fb07f2 0x14fc148847b08ee 0x183430886070c2a) (w 0xa464678015052e 0xa5e32382cf0c81 0xde4206846f0b36 0x97411e864088df))) (q (q (w 0x11bc0da89a10c02 0x11dc21684bf07f2 0x11be1da860d0c0e 0x206e11b823d04b9) (w 0x2206119823904b9 0x130a453c81b0c8e 0xa4429f88cf08de 0x79c12e48d1802a)) (q (w 0x79c01481da91ab 0x26a2483c25d04c2 0x205423f890703f6 0x13641bc838107f2) (w 0xecc1da846f11a2 0x184430a88d90a7e 0xa4614888cf002a 0x11be1fd8477136d))))) (q (q (q (q (w 0x5646780150522 0x191c32082cf0c01 0x11de2c2856e8523 0x245a467c1ff0ae5) (w 0x234630a80150e82 0x250246cc9170029 0xcac4668745037e 0x6943a8895d0dde)) (q (w 0x234446c800f0346 0x35c07e80f30202 0x117400a865f02a2 0x11ec26348d18c22) (w 0x109c2ec48d982a2 0x136421784c0922f 0x263e44884c4931b 0x26461fd83f7073a))) (q (q (w 0x268632d865712c1 0x54450886f02a1 0x1bea4d4c991077e 0x54406b8949128a) (w 0x197c4a7876b037e 0x183c3bf83bf002a 0x264429f86030f8e 0x2344277860b0f7e)) (q (w 0x26ae0148150928b 0x544508013128a 0x13bc4c8874f077e 0x1034453859a928b) (w 0x17741bc89230c82 0x2514261842f0bce 0x26441df83b50a7e 0x13bc4d483f90e9e)))) (q (q (q (w 0x166c20a8196928b 0x191432088610682 0x130c0778439089a 0x2284187814d02a2) (w 0x974467876a90c3 0x8fc110859b0b7e 0x195c32286410b0a 0xefc1da83b30cb6)) (q (w 0x14fc3e0874f1322 0x234445489a907f2 0x26de2268438919f 0x130a495c2951255) (w 0x218446789b9936e 0x4c4d483f9128a 0xefc1da80151142 0x13bc3a788d11322))) (q (q (w 0x253c3b548618a7e 0x252444586fa919f 0x22543e385eb0ca2 0x1d3c0a8893d0efe) (w 0x222e277801511a2 0x222c305892b0f89 0x54449e877f112a 0x22a427780150e9e)) (q (w 0x233a445c5eb11a2 0x1f12467c1b9037e 0x181430187bf121a 0x14fc3e085eb1116) (w 0x1d3c0a8893d0efe 0x234445484ef002a 0xa5446782e09117 0x181430187bf0f8a)))))))) (q (q (q (q (q (q (q (w 0x35c29f83bf0cbe 0x1d3c0a8893d0efe 0x22a427780151322 0x10344d348cf91a2) (w 0xaa41fc81b50582 0xed429f80bf10de 0x54449e8891077e 0x2644277874f10c2)) (q (w 0x243644588d1002a 0x24ae30585170bd1 0x243449589b50f89 0x22a444588cf112a) (w 0x35c25f853f0cbe 0x21840a8893d0efe 0x234400a89910e9e 0x10341fc488b89de))) (q (q (w 0x8dc437859b119f 0x18fc1928327017e 0x22441df83b50a7e 0x544c8886102a2) (w 0x103c0cb490d9116 0x21bc07783f9128b 0x224418f80bf110e 0x540a8814d09de)) (q (w 0xed4445834100c6 0x218426f8991077e 0x25240e48542910f 0xfac1d3840f032e) (w 0x65c13e80aa9293 0xfe443783a301d2 0x248c495851b1292 0xcf403181b7110e)))) (q (q (q (w 0xed429f86430682 0x137c25f874f077e 0x5440a684ef1122 0x54468899110c2) (w 0xab2443c90d1116 0xc942ef80bf058a 0x24f444588870c7a 0x13bc3a7886102a2)) (q (w 0x166a430c8d1002a 0x190c12f88878b7e 0x222e0da82c5043e 0xab42e68921126d) (w 0xfe437c83fd1116 0x4c43780ef0052 0x19441928327017e 0x1ebc1df83b50a7e))) (q (q (w 0x24f43be814d02a6 0x544c8874b02a2 0x2242445c8d110c2 0xfe42618197081e) (w 0x4c43785e701de 0x5341df80bf055a 0x21843a58151127a 0xcf446880151322)) (q (w 0x4a437c88b0686 0x97a486c0ef01d2 0x25ac0cb895904fa 0x1a3c4378923121a) (w 0x222c1a0833d0686 0x5340a8893d0efa 0x26441df80150a7e 0x21be46888610e96))))) (q (q (q (q (w 0x6e414a894f12a5 0x24da445c94105ba 0x222a490c9310a22 0x21bc454853f0cbe) (w 0x1be449e877d01ae 0x26441df874b121a 0x222e43088d1002a 0x6e40df894f0ed1)) (q (w 0x222c17d89311282 0x21bc454853f0cbe 0x1be449e877d01ae 0x26441df874b121a) (w 0x1d2e4688861002a 0x218619685850c8d 0x1d2e00a874b02a1 0x13fa437c5530b85))) (q (q (w 0x196c12544ff8806 0x222e13480670cbe 0x1f436e88d1910a 0xd8a486c0150e96) (w 0x24f6193892b865a 0x24340fd81ff0f1e 0x1f436e817904d2 0x194444287af0f6a)) (q (w 0x1d2c00a853f0cbe 0x52c03e8196921b 0xc9c1a189091283 0x18443a587951293) (w 0x65a4a9c01501fa 0x52c3a5807d1212 0xd0c00a890d01fa 0x239423f4959864e)))) (q (q (q (w 0x9b41f888910f32 0x80421a84c70986 0x3f43a5814512b2 0x934131890d002a) (w 0x19c32f865b037e 0x80648689530e96 0x3f410089490ef1 0x243430a874b002a)) (q (w 0x1d0404189048403 0x1d2c43f80148e83 0x694195874490ff 0x54044887e8e8b) (w 0x7fc10087450e96 0xbec4c2420183f6 0x24244ac87010f2e 0x6fc04180890026))) (q (q (w 0x1e143ef87d30fba 0x197c0fd82010eaa 0x18543a580150a7e 0x243430686110c0e) (w 0x1e1448987d28403 0x184430a874b00ce 0x19c48947458a7e 0x1f5243fc74b0402)) (q (w 0x92c131826d0b92 0x196c37088910756 0x25263a580670cbe 0x24e24a9c2630b91) (w 0x18444a4887f1342 0xfb403e83b30402 0x1d2c26183f108fe 0x10d400a80fd098e)))))) (q (q (q (q (q (w 0x8044868745121a 0x21fe22a86468e8b 0x241600a89050e95 0x25263a580830029) (w 0x252448289130ea1 0x5410087450e82 0x184430a874b00ce 0x1b1c3544201921a)) (q (w 0x11dc2e146958d2a 0x11fc1d584ff0ee6 0xfc426488910926 0x54c37883b307da) (w 0x52c48484c70986 0x1b5448a84350a22 0x1ddc3b788cd0ee2 0x23403e873d0eea))) (q (q (w 0x80444180830112 0x243430386110c1a 0x14fc32d86570ca2 0x188a100c74b002a) (w 0x247c45444ff8bd6 0x1f0403386171252 0x149427782450a7e 0x1d2c22e888505aa)) (q (w 0x1182354c0150402 0x180c49687c50a22 0x221432f81bf0d52 0x1f0400a874b08ba) (w 0x118629f820109de 0x7fc03e888b0dbd 0x11843bf89251152 0x20c0448013048a)))) (q (q (q (w 0x14fc27787c10e9e 0x8043a5845d110a 0x54c4aa4461802a 0x2fc061814b1366) (w 0x14fc32f8651124e 0x22543058885048a 0x2243a780130c0a 0x1dfc22e874b0106)) (q (w 0x5423087bf0c26 0x1b7a230c20109de 0x11743a5807d11a2 0x1aa610084ef002a) (w 0x1f040ff84611151 0x11743a588850a7e 0x1aa410084ef002a 0x8062088504802b))) (q (q (w 0x1186044808d1199 0x208a29fc3bd098d 0x151431246a98112 0xcac0d189228e7b) (w 0x197c32888048e83 0x1dcc13486e48e8b 0x1d3e24686248e97 0x208e122826b0e95)) (q (w 0x20e23a5c7e90e95 0x17ac31048838ca2 0x222e3f485b6910b 0x26aa44ac4d50985) (w 0x10cc26348a98112 0x2416269837891a3 0x1882486c4d30981 0x11441bc49158a8e))))) (q (q (q (q (w 0x248e04683f6923f 0x2252492c38107e5 0x6d41454927886a 0x24b643a85049253) (w 0x170c2e381f30ac9 0x125424d83788acb 0x25660bf85089293 0xde24b5c4110b8d)) (q (w 0xe7c1bc49a1895a 0x26a606184c2934f 0xd224d5c3d70985 0x15140fc49b38582) (w 0x25fe4bf856e9377 0x22224dec5470b69 0x2341fd48898816 0x1bbe3778012937f))) (q (q (w 0xde20d5c1ab0025 0xe9c1bc49c1883a 0x2716037814c9387 0xcaa4e3c26d0499) (w 0xe9428349c98546 0x273626a89cb8a12 0x19024e7c4530c81 0x6140a649d18bea)) (q (w 0x30408449d380de 0x275e20184fc93ab 0x276626e83b90989 0xd824edc33310b5) (w 0x22924eec6590c9a 0xef41f949df8306 0x193424484f893c3 0x135432249e38cae)))) (q (q (q (w 0x279e03486d693cb 0x173c339c6730351 0x195c23349e9856a 0x27b626484f893d7) (w 0x14624d5c9ab098d 0xd8228cc60d0c22 0x19ac33049ef8cce 0x15142f5861e93e3)) (q (w 0x15e62bc832a93e7 0xde24fac5510b91 0x17224fbc4af0952 0x18944fcc2630a8a) (w 0x26824fdc30106ca 0x105c4e049a1894e 0xb1416783229383 0x27fe249862493fb))) (q (q (w 0x740224a018a8e 0x982501c0b1015a 0xc0431248d591aa 0x281e3f98660940b) (w 0x28261db85910af5 0x53a505c07d07f1 0x3742344a0d8302 0x28460728468941f)) (q (w 0xdc20ecc1e703b1 0x151c296469f8d3e 0x1dbc3b987f31427 0x26c61ab89b0942b) (w 0x52a50bc08302a1 0x258c3124a1982a6 0x13e250dc7730a8e 0x9c1f94a1d82ee))))))) (q (q (q (q (q (q (w 0xff427b4a1f87ee 0x259624689649443 0x1dba511c411143d 0xef44c64a1b9436) (w 0x1b5403e8722931b 0xfcc50f838e944b 0x28a624084f8944f 0xde2515c0db08d1)) (q (w 0x28724c6c98d0b22 0x23a427c4a1d8912 0x1a6634c8370945b 0x2742517c17709f9) (w 0x28c6334876b10ea 0x2224519c3b7144d 0xee44864a3586f2 0x1a7634e8370921b))) (q (q (w 0x28861db8a21144d 0x187a51bc16906c1 0xd8251cc5470cc6 0x7842a74a3b92c6) (w 0x28920f0c52d0a66 0x21322a7c16702f2 0x213622e815302ce 0xdc2512c66509ed)) (q (w 0x136432046958d2a 0x204c268876a947b 0x190251fc76909de 0x290e2fb8a4189c2) (w 0x1902522c6650ed6 0x28965128a478992 0x142a524c98d1481 0x286a525c50908a2)))) (q (q (q (w 0x1dac47487770c1e 0x286e30686031492 0x1dac47483fd1449 0x159430687771492) (w 0x286e50d898d0c06 0x1592512c8750c81 0x26345124a499382 0x23a45238a20949b)) (q (w 0x286c1bc8a4d0ed6 0x286e301860d131a 0x288600a8a3f1469 0x151c2f589630c41) (w 0x1ddc307876f0ee6 0x18345108a1b0c06 0x28fc2088564947f 0x188a51fc98d0c06))) (q (q (w 0x1dac4748a4792c6 0x183c50d85eb147e 0x183451086030eee 0x1dcc524876a9437) (w 0x286c3318665148a 0x286e4c686030eee 0x286a510c5510b85 0xc044f74a1b8c16)) (q (w 0x291617b8364947f 0x28c651886630eed 0x145a46bc0bb11ad 0x6840ea4517834e) (w 0x146e0d3851a83ab 0x86a156c1a50559 0x68c10e421b8346 0x8860d18220843b))))) (q (q (q (q (w 0x76a10fc1a3043d 0x69415741db8342 0xaae0d282aa855f 0x1182154c1a50551) (w 0x68448144618106 0x26760d3899c9207 0x267a4a6c1a31299 0x69c28c499f834e)) (q (w 0x153628f854c8a33 0x20322f8c5230be1 0x66c102480d8cda 0x17ce29185f2840b) (w 0x10aa14cc19d0531 0x66c101442b86da 0x6660cc81c28407 0xdf20e1c36906fd))) (q (q (w 0x67c289437d86d2 0xdfe1c188ec833f 0x241a289c6651215 0x20c49d48ed92ba) (w 0x242e33489d6920f 0x1fc249dc52313d1 0xd5c16e47f18b3e 0x275e277846892bb)) (q (w 0x16ca4f4c66d09f1 0x68c0fe4a498cd2 0x28063328a0083fb 0x20ba507c489141d) (w 0x19d4002482f8cce 0x19d633e81a8800b 0x6a233ec67f0351 0x1a140d4467f8d06)))) (q (q (q (w 0x1a0e34b83708353 0x16a21b8c69b06e1 0x1b2c31b45a98d72 0x1a1636386ae8c6f) (w 0x1a2234bc6c70d41 0x1b1c34546898d8e 0x19f6364867c8d17 0x1a62341c6c90d05)) (q (w 0x1aec33f46998d8a 0xdc635d83708cff 0x1a9233cc6ad0cf1 0x1ab4002469b8d5a) (w 0x1a76356869c800b 0x4a33dc6930cf5 0x6bc00941a18342 0x69e0d38012835f))) (q (q (w 0x4a0d1c1a30025 0x6b400941a5834a 0x1a4e3a38012835b 0x4a350c7210025) (w 0x1d7400946a58ea2 0x1abe3ac80128d5b 0x4a35cc70b0025 0x1d5400946bb8ec2)) (q (w 0x4e36980128d8b 0x6da005c00b036d 0x440db400f801e 0x14741b7819e8023) (w 0x6de1ef8886833f 0x1fc20cec19d1275 0x13cc508451d8cc6 0x26342ee8a248d8f)))))) (q (q (q (q (q (w 0x161451246c99436 0x1dc42d185470b66 0x692364c7730d92 0x1b22365c00f0016) (w 0x1982364c3fd082e 0x343a046d38b46 0x1c8606e84668e17 0xf7c20b8a310ee5)) (q (w 0x1d461da8a268e8f 0x13443aac42f0985 0x16542b2475986f2 0x1d1c33187730ebb) (w 0x1d1e3ac86030eee 0xf5426085dd0d91 0x1d4426986030eee 0x1dbc30687590e8e))) (q (q (w 0x1d1e072895c8d93 0xd823acc8e70cc1 0x8fc2cd47618602 0x2904443c6450fe3) (w 0x534026813a9277 0x2e416680d2931b 0x28460a5813b027e 0x139c20c818b0a11)) (q (w 0x28c6029821e9437 0x2332526c95b0b8d 0x293e00780110016 0x1d94528c6350cc1) (w 0x1b2630586c894a7 0x154003838f07f1 0x3fc07d88cc94ab 0x2966226864494af)))) (q (q (q (w 0x188a52dc3430c89 0x131252ec361130e 0x29862cd8a5f877a 0x11344f28641047e) (w 0x298e43983790986 0x130a532c075029d 0x14442b74a678892 0x29ae533820094d3)) (q (w 0x21ce439837914c6 0x25ca531c6310eb1 0xbc41b24a6d86f6 0x29c6319866094df) (w 0x29ce07680f71199 0x17ec443c8870c81 0x29de2fd864094eb 0x191a53cc58f0b89))) (q (q (w 0x7942a64a7b859e 0x13ac276837883cb 0x153628785d889db 0x273a53ec2390c8d) (w 0x29fe14889cf88a2 0x2a060bb884d0de1 0x2a0e1d0839d0b85 0x2a162e383a70b89)) (q (w 0x216a543c2d10249 0xaec2f84a8984c6 0x188a15dc61f0c4a 0x1acc0f2c61f03ca) (w 0x30446646b38d06 0x13140a5805500ea 0x133a545c14d0986 0x10aa267c6990d56))))) (q (q (q (q (w 0x10ae2ea85d3016e 0x1a662c683b90af5 0x10aa355c16706c1 0x8cc10d442b8d2a) (w 0x2a0c539847e8d2b 0xa42539c4c31122 0xf0c539842d097e 0x18444b7857b0772)) (q (w 0x11c3374a738b16 0x2a3e1e184c4951b 0xc92548c2c50c01 0xd82549c6450bc6) (w 0xb041564a9585e2 0xcac54cc327152f 0x20f254ec5771537 0xc9a54fc3a50756))) (q (q (w 0x27042844aa18432 0x1c2e061870a9547 0x12043124aa58872 0x109c2eb4aa78602) (w 0x2aa62ca82908baf 0x352555c2f10c49 0x2e609381290172 0xd924c3c98706c1)) (q (w 0x5f45454aad8e96 0x2abe2ca86409517 0x131421383b312fd 0x15641bc497f8986) (w 0x128424b83789563 0x12cc2558378892f 0x12ce2c685c28943 0x17f4559c33d0c89)))) (q (q (q (w 0x19d43458202956b 0x164c1a386468407 0x2ae60bc84fa956f 0xa1a55dc03b024d) (w 0xddc4394abd8462 0x270441e4abf86ea 0x12ce4e084b29583 0x1912561c17713d1)) (q (w 0xf741bc4ac5847e 0x2b1e2448a2e87bb 0x190a564c05d014d 0x5f40a64acb8b2e) (w 0x15443b74acd80fa 0x2b3e3b885a311ce 0x289a568c07d0299 0x204a569c3f3073e))) (q (q (w 0xedc1bc4ad58892 0x2b6611b821a95af 0x2b6e03c80731199 0x174c2ec82b50be5) (w 0x11542268812856b 0x1c8624487208be7 0xde253aca7506f1 0x49253bc89114ee)) (q (w 0x2b761c7802b0042 0x2ae620a8ab90da9 0x131c061863f0649 0x14c46684c50436) (w 0x15ec11b83f7143e 0xe3a56fc3bd0b06 0x103c1fd87230d52 0x1bc43f4854f02ce))))))))) (q (q (q (q (q (q (q (q (w 0x13dc27d848902a6 0xff430387690b6e 0x161430287f30ee6 0x1fa64ce83bd0af6) (w 0x1fa2570c4ed0989 0x267456f83fd1572 0x1b4c3b747e98ed6 0x1fa43ba87710c62)) (q (w 0x640e147e98c0a 0xa4200cc46708c6 0x12d255cc3790b22 0x2b7e2c58a9f139e) (w 0xfca56ac45115a9 0xffc3414ae38706 0x1a0c3514ae58d46 0x13ec572837c95cf))) (q (q (w 0x2a0654084f895cb 0x9d433b4ae98ed6 0x1a7c1b28aeb84e2 0x1d9c3b684fb07fe) (w 0x258c31085ef0e76 0x123c2488615109a 0x1dcc2a384930de2 0x29ca576c6110ede)) (q (w 0x2bb424986f10902 0x1dd43f4877715d2 0x21345724a738ed6 0x28542a3852f0036) (w 0x11743b3876d0ee6 0x1bc424784910a22 0x1dbc2d18a810926 0x6f42974a158c22)))) (q (q (q (w 0xb5c31045498a92 0x256c2e442d78a5e 0x187442684fb07fa 0x1bc42ea82d70a8a) (w 0x168c5408a150926 0x18443b785110c62 0x1b5216bc6150ec6 0xfec20a80670126)) (q (w 0xf1c1e5822507e6 0xcc2b785710766 0x1a0c33e867b0b0e 0x6c1be86a30d4e) (w 0x186c296852f06f6 0x28542a482d70bde 0x2a04248848f0926 0x1dc431885a30a22))) (q (q (w 0x18443b1876f14e6 0x1d9c3b6845d0c2a 0x1fa43bb876b0e76 0x53439140938eea) (w 0x8960a981670a9e 0x1fa404988e909f2 0xf5c48f40938ed6 0xf1e0b3872285af)) (q (w 0xfda1e5c3a107e5 0x10dc263448f8782 0x15261db88008923 0x24922a7c40712cd) (w 0xdcc5194587881a 0x186e4e783788bdf 0x12d230ec58b153e 0xcaa33dc37306ee))))) (q (q (q (q (w 0x180c516467d854e 0xcb451d46a78c1a 0x24c11286a68e77 0xdec48c40938ed6) (w 0x1a9e2648a5e844b 0xe6435947e98126 0x130a359c4fd0c3e 0x10dc26148018862)) (q (w 0x246630188e8909b 0x23a2492c3771551 0x1cec3224a158c0a 0x16741e686b30bd6) (w 0x1d9c3b6866109fa 0x1dc431885250ed6 0x18443b484290fd2 0x184c04984c90eea))) (q (q (w 0x752214c6050eee 0x1ac40f241d583ce 0x70c32286970bd6 0x118c39d80e70726) (w 0x1d642d584fd08ce 0x181430987770ec6 0x149404984c90ed6 0x1dc431886110ed2)) (q (w 0x285421487750fd2 0x25fa214c76b0c22 0x1dc431885a30a22 0x1dbc04984c90fd2) (w 0xde2214c7750852 0xf7c3f8469787be 0xaea358c6450c82 0x166a15dc69d0d82)))) (q (q (q (w 0xaf431046b386ee 0x1834214475986c2 0x1fc630584288edb 0x294a50ac90b0da9) (w 0x13141df821f0656 0x8fc3b884c30bce 0x24c26486410c8a 0x10a43f487710b46)) (q (w 0x291a3f4c7f10ede 0x17d43bb85eb0c1e 0xfe23f4c4290fd2 0x24643f447f1870a) (w 0x10a63b584290eda 0xf1a3b6c1790da9 0x10a40b8870d1516 0x1db43b580930992))) (q (q (w 0x52a049c4290ed6 0x134c43b43c781f6 0x134e43a8ab88853 0x154451a8acf0cc1) (w 0x268424e85950b86 0x24c55f8889095a 0x1c3643a89248aa3 0x297c3b88a630ee9)) (q (w 0x1dba3b6c09309aa 0x19840f385a30a86 0x23941fc809b050e 0x21cc2cb83ab073e) (w 0x1db42a888790522 0x14143ba851b0c62 0x135452f87710a12 0x15460498abf1112)))))) (q (q (q (q (q (w 0x188c39d85eb13c9 0x54c240860f12c6 0x1b2425687770a12 0x222426a85050aa2) (w 0x18ba049c093157e 0x12b443a45518bfa 0x26c2364c50b0a12 0x19ac3b9473b852a)) (q (w 0x1dc633387768edb 0x170a3f4c5bb0c81 0x1db2439c37907c6 0x30c21c476d8822) (w 0x1dac21489a09233 0x24c3b880930cda 0x258e26a85048ee3 0x1dac3b6866d0ed6))) (q (q (w 0x1354100476d8cda 0x24c3b8876c945b 0x1db6287852e8127 0x130a1edc3db00c1) (w 0x27b4262477193da 0x28d610983269467 0x8b41e884450571 0x4be098812f03c6)) (q (w 0x1242098c1fb0495 0xc043c541e3877a 0xae610a832a845b 0xf4624484ef09f9) (w 0x1df2222c2190655 0x3a407e86f30912 0x291e13b83629477 0xd8a529c95104b9)))) (q (q (q (w 0x138c1bc4a6384d6 0x99c0d44a7389ce 0xedc4014a8184ca 0xd440a887249007) (w 0x2aa6160832a9517 0x3c4464ab9864e 0x13843234abf8022 0x146c1298542959f)) (q (w 0x1d8c3c1860b102e 0x1e1447285a50b46 0xe7c1d58375107a 0x94c0ea4ae5874a) (w 0xc0446541d5804a 0x1674572878695d3 0xe7c1d289e10f0a 0x2bb62288a6695cb))) (q (q (w 0x170a55fc00b157d 0x14ec12c4aef8c5a 0x2bce4fb818e95e3 0x97a57ac3430c8d) (w 0xa0412e4af780ee 0x2bee10a832695f3 0x54257ec5c104bd 0x14ec57e4aff81d2)) (q (w 0x23540ed826095fb 0x2c0e16086449603 0x982582c54104c1 0x2bb41bc4b07805a) (w 0x241622889049613 0x2b941da8a6706f1 0x299e5728891098a 0x97a572c3450c89))))) (q (q (q (q (w 0x5fc0a64b0b8502 0x2c3e04683f8961b 0xe7c588c02b071d 0x20244578b0f1516) (w 0x2c42589c3510e4a 0x2c4c5458817074a 0x1c94576845d115e 0x2262545c52506a2)) (q (w 0x228421c447588ea 0x46425c85010986 0x181444c808d029a 0x1df454587830c16) (w 0x1c944048aed08ea 0x17a430b411986a2 0x272c25d44758a2e 0x12e41ba84bc8a03))) (q (q (w 0xd0c54984c28973 0x104c28444bd89be 0x2a4e15383249517 0xfdc1fc83d7134d) (w 0x2c461a1813c934f 0x224e30286111125 0x2c4e1a8866d0cc1 0x76a58ac07f04bd)) (q (w 0xebc5014b178a82 0x191a501c0b103ee 0x42258cc239047a 0x76a58dc02b08fa) (w 0x72412c4b1d83da 0x2c8611c85c6963f 0x21e4591c38306f1 0x17742268600964b)))) (q (q (q (w 0x11de23b8a7e964f 0x25fa594c8910985 0xfca595c6570cb6 0x16142b84b2d881a) (w 0x2cc616282ac965f 0x2cce05f80230349 0x237a59ac1ff0ae9 0x54259bc1b104f6)) (q (w 0xbdc1b04b3981fa 0x2cf617b82dc9677 0x2cfe13082e70655 0xf725a0c0bf0349) (w 0x2d0e26384c50896 0x2cea5a2c5110a65 0x3f40a54b478666 0x2d2e1098a9a9693))) (q (q (w 0xb8259ec65f1679 0x6841304b4d8372 0x15c5804b4f8346 0x2d461fc83f70712) (w 0x15ea5a9c16d13b5 0x1bba56cc58315b2 0x4a5aac6f901fa 0xd925abc46111e6)) (q (w 0x137c3894b59911e 0x2d761bd853296b7 0x160a5afc4df027d 0x1a2c33a4b61877a) (w 0xda4573837c96c7 0x2b9e1358a4486fb 0x2d9615682c50c85 0x49218bc1ff062d))))))) (q (q (q (q (q (q (w 0x9ac1254b6783e2 0x2dae060815096d3 0x21425b6c4df0989 0x13125b7c0ff01f6) (w 0x2dc626384390896 0x340844b73877e 0x276c3894b75800e 0x2dde1d9857293b7)) (q (w 0x1be25bcc1bf0f7d 0xe144674b7b8602 0xde42178b28919f 0x136452c8b2896fb) (w 0x138c4444a5986ea 0x23c25bfc5070a16 0x9a41b14b818112 0x142c52589a69707))) (q (q (w 0x1d3e328874e970b 0x202a1c7c39f071d 0x170a5c3c65f0ca2 0x2de43bf4b898ab2) (w 0x2e2e072846696f3 0x1e6439a812b0e35 0x163e2c7857c971b 0x2e3e007800b0d59)) (q (w 0x2e46007800b10cd 0x2e4e0778087029d 0x9621a9c3530e49 0x3c00581a30342) (w 0x2e5e1038326972b 0x2e525c8c0111721 0xd4444f4b958022 0x2c00786a0913f)))) (q (q (q (w 0x11543004b998022 0xc8a5cdc6470c86 0x8c411c8b9d85c6 0x9625cfcb990e4e) (w 0x2e641038b9f05ca 0xc0c463834b0e4e 0x2e7e1a8889f060a 0x97c10480870345)) (q (w 0x131a5d0c27b04b2 0xb1c1914ba38186 0x7bc0f48258974b 0x2ea60c08a64974f) (w 0x18025d5c341064d 0xe4090487f90fe 0x2b165628640975b 0x293c47e82330655))) (q (q (w 0x2e7c1718899105a 0x23f61828303069e 0x15f2527c597166d 0x54259bc20b0b26) (w 0x22041934baf810e 0x11840a84bb1840e 0x23f647e834f173e 0x23f45cf88af02a1)) (q (w 0x45c42b814c91fb 0x23f407880ef01d2 0x45e1a6834f173e 0x53a15fc2bf1749) (w 0x262436c48578306 0x194c3ce87990f2a 0x172247ec34b0cba 0x28043cc49899382))))) (q (q (q (q (w 0x2e962c585c4973f 0x21c03d80810025 0x2ed612a832a9767 0x2ce25dbc101175d) (w 0x2edc0d18b39811a 0xab41924bb98426 0x2ef602983269777 0xab41954bbf829a)) (q (w 0x1df41aa87689783 0x53459983249787 0x2f162fa86429667 0x166a599cbbf1665) (w 0xcf41914bbf87c6 0x2f260d2832a978f 0x97a190c29d0641 0x8542c14bcb83d2))) (q (q (w 0x11d63058474979b 0x20225e7c5430c2d 0x2efc3224bd1909e 0x2f4e1658bbf8c86) (w 0x2bda5eac1d104bd 0x2f4444f4af7838e 0x2f5e258850697a3 0x2f6620c841f06f1)) (q (w 0x2f6e011802904bd 0x2f7613f827b1731 0xf72567cacf1381 0x82c2c743dd88aa) (w 0x2f7e2d085b88b1f 0x2f8603980790d41 0x2f8e12f80530441 0x7bc0f481b1174e)))) (q (q (q (w 0x169c13589bc97cb 0xa0c1428b9897cf 0x2fae1a1832697d3 0x262a5f6c66d06c9) (w 0x191a53dc58b14f6 0x13ea1eec64307ba 0x190a5f7c1790cda 0x22425f8c5fd067a)) (q (w 0x2fce55a85c90ab2 0x1cac376866d158d 0x543968607060e 0x16ec3f588b30c5e) (w 0x2872563c5ab07fa 0x5418386ed0cda 0x545614a1d89ea 0x12843768ac389ea))) (q (q (w 0x2874317848117eb 0x13242fe86070e56 0x12b448e862e943b 0x16f450e872d10ea) (w 0x2fc41f18ac717e6 0x18ba563c5fd156a 0x170c2e4863903de 0x22cc2568bf38ab6)) (q (w 0x2fd2459c5ab10ea 0x12043f585c30b2a 0x22cc39684c90ab6 0x2fa45f786d097eb) (w 0x12245614bef87fa 0x18e431783090dda 0x2fd45f98bef0b8a 0x5439686070e56)))))) (q (q (q (q (q (w 0x2b0e2ad84c91166 0x4a41bc84590c89 0x10841a1803b0612 0x5dc36887090dda) (w 0x2fbe0a9817902e2 0x1ad415a845f03c1 0x12141b8869d0d7e 0x13ec27e83c90882)) (q (w 0x1ca4336856f17de 0xff430c85ab0e5e 0x17242e283df0b0a 0x180c39b863111a6) (w 0x156c5d287330b46 0x1cac27786050e62 0xd0c0c741e18c0e 0x17ec31786450612))) (q (q (w 0x1cb44e084230a0e 0x7862ad85c903c2 0xec215ac9c10a09 0x234c2ca837916ba) (w 0x17ec2a7883d0b86 0x1c8c31785a7037e 0x7845ee81ef03e2 0x1c943018ac30ab6)) (q (w 0x78630287310c12 0x5c417b866d06c1 0x1c2444f86ed0e5a 0xcb41a184a11342) (w 0x18a432086450b2a 0x2b0c304872503c2 0xdc646985d483c3 0x78656381e11731)))) (q (q (q (w 0x86a1b8c3710e6d 0x15ec5d2805717ba 0xa541b8858b0afa 0x267430287250e62) (w 0x17ac2ad81b30c12 0x1c9c2fa87370c66 0x1b4c399437183c2 0x1cdc5d286330cda)) (q (w 0x18bc301873103de 0xd4c39383710c0a 0x540f0855b0c12 0x22cc100437189ea) (w 0x26d21b8c3710e5a 0x1cac39b86ed01ba 0xbc4183872506a6 0x18bc30486070c06))) (q (q (w 0x116a1e4c5fd0e4e 0x162c321445f922e 0x165422f83788d7f 0x191432088d3059a) (w 0x1cdc31988911316 0x180c3928737052a 0x1cc41e485590c12 0xdc45cc85fd0c0a)) (q (w 0x18b41b8c1e10e4e 0x117e31f85c28793 0x165450e89a10e59 0x1fac22f85fd0c86) (w 0x117c5618b9888bf 0x291222fc3c906e2 0x2fa436881790cda 0x1724392835304c6))))) (q (q (q (q (w 0x2684376872d0c12 0x18a432085950942 0x16fc4e7854e86a7 0x19b4517472386a6) (w 0x268437680150e5a 0x1c8c2e285950942 0x7841a983fd0902 0xd4e22f83c906e2)) (q (w 0x1b4a1e4c5fd0c81 0xd2c30287310cda 0x16544d0872d002a 0x262c39986350792) (w 0xdc422f83530bfa 0xde20f0c1e10e4e 0xcf419243538842 0x117e1de83f686e3))) (q (q (w 0x1c8e209807f07ed 0x1bd2459c8e90ed5 0x1be2474c79d091a 0x1bca48bc6f30c2a) (w 0x159a50ec78b091a 0x123437d4a2f874e 0x12243e34ac3890e 0x1be2561cac30e0e)) (q (w 0x2b0c3dd87af0926 0x15c02a8260958f 0x1f04244870096bb 0x1c1424487c497df) (w 0x2fd6029825897e7 0x97a5a8c08516a1 0xf9c0304bf597ea 0xdcc4fb885c97ef)))) (q (q (q (w 0x2fee305873697f3 0x2ff60f981ed04bd 0x2ffe33582770b6d 0x3ec1508bb502a1) (w 0x300614e8324976b 0xc9419382131681 0x30161a6877c9807 0x20ac36881790e59)) (q (w 0x301e10a89fc9057 0x20fa604c66917bd 0x2524285483f89ae 0x303609583189817) (w 0x1982607c0cf0251 0x17fc1bc4c118b4a 0x20a62d288289827 0x3056199817106c5))) (q (q (w 0x305e2508307181d 0x306607480ef1119 0xf6a0dbc23d036d 0x22bc44f43db80a2) (w 0x2b6e03f8ada915f 0x2dba08cc34d0231 0xb458b4b6f8206 0x224e3098892962f)) (q (w 0x30625f0c07d17c1 0x17dc51e4c1981e2 0x28ee07d8a3a947b 0x2e22365c0110d95) (w 0x13cc5c54b89881a 0x2ea60778ba89717 0x2f9a278c4f11625 0x13bc5074b138cc6)))))))) (q (q (q (q (q (q (q (w 0x2d460038b50941f 0x2b9a4d3c451134d 0xd3c5b44ae7869a 0x1d461b9875096d3) (w 0x92a3aac4d90ea9 0xd345224be7869e 0x28ae2798a2a9837 0x13f25a2c5a31689)) (q (w 0xd3c40f4c1d8cca 0x30863338a4c983f 0x25fa4fdc66713f5 0x24085497f8c62) (w 0x13bc3904107820e 0x1c863f589a68217 0x2b9a4d3c00d1695 0x19ac60f4ae78cd6))) (q (q (w 0x307e11b859a9697 0x1c8a548c5df1521 0x167c5094c23877a 0x309626484c29427) (w 0x2c72613c3bd1321 0x15ba29ec02d0a7a 0x8dc1104c298766 0x171a615c25917ea)) (q (w 0x23412f4c2d8b16 0x30c602b8670985f 0x1f82555caab05dd 0x15c10d4c338c1e) (w 0x34a10dc57d0af6 0x224467445988b2 0x3ec07f8b4e986b 0x20ce03d8832986f)))) (q (q (q (w 0x30e604580850d41 0x1fba61dc08b1285 0x30fe2128c3d877a 0x31063eb85470fc9) (w 0x2d3a621c3490c89 0x242c3df4c458022 0x3c00886ba988f 0xf043384c498016)) (q (w 0xefc4c84c4b800e 0x311e62386e0989b 0x542627c37b13ad 0x11cc1f94c5181ae) (w 0xf9e1f3806288e7 0xbba629c07f0155 0xfb42bd4c55838a 0x191a62bc58b0b8e))) (q (q (w 0x21fc5654c598b2e 0xa6c365487f8b2e 0x317600881a098b7 0x1a4262fc5110bb1) (w 0x26041fd467f8cfe 0xe9c2b146918116 0x1df24c0c62f0a0a 0xe9c1e54a1d943a)) (q (w 0x2e8c19243cb8ac6 0x2e8e1e085828ac7 0x13e2630c17109f5 0x2f744634c63958e) (w 0xd2c1b8872697bb 0x1c9c1038b9905c6 0x319644f88c70696 0x151c39a8b2f0b89))))) (q (q (q (q (w 0x22ac39988d30c4a 0x194c0fa81ef118e 0xd2c393865d0cb2 0x184c39882e505e2) (w 0x1854395848d0c1e 0x319439c81170dda 0x6d45e942e583f6 0xc345d388c6965f)) (q (w 0x227c30482e5057e 0xafe08b834b0e4e 0x1802172c3411731 0xc365df8b9b0d66) (w 0xb960e2833d05c9 0x227c359c2a10655 0x231a5e9c34b0e4e 0x227c1a5872705ca))) (q (q (w 0x231c61c826085cb 0x1ada172c2e517a6 0x8f45cd4bd392ea 0xb941934c65861a) (w 0xc32172c34b0e4e 0xd2c3938215040e 0x319e44f860905ca 0x2f7412f801d03f1)) (q (w 0x316c17486a118ce 0x227c15f829b0542 0x1c9c1728213040e 0x1c9c46383250696) (w 0xc943934bdd8696 0x22c5fe4c678696 0x319c1508c5b0d42 0x84c103889f17ba)))) (q (q (q (w 0xb941a58727118e 0x5a41a1870897bb 0x1bb4180836786ce 0x2f6c07a873904c6) (w 0x194c0e682ef0c12 0xcb4463889f057e 0x1c9c1728bdd063e 0x194c1b34c678696)) (q (w 0x98c196834b0e4e 0x227c30487390602 0xbb4075825f0dda 0x84c63386a117ba) (w 0xb941a58727118e 0xcf45cc4367913e 0xd2c3938207038a 0x26ea634c89f05ca))) (q (q (w 0x5a408886250062 0xd0c19e87091732 0x1bb41288301091a 0xbbc06b80eb06ce) (w 0x194c304873918d2 0xc7c103889f057e 0x84c63386a117ba 0xb941a58727118e)) (q (w 0x183c44f86150e56 0x109c6124031913e 0x14c02b83f6857f 0xb9617d88ee80a7) (w 0x2d521b3c4d50029 0x1bba477c45d0202 0x1b124ddc0fb01fe 0x2d56008800f0016)))))) (q (q (q (q (q (w 0x2f76008800b0345 0x1f4a612c34b0635 0x24a633c5a70b4a 0xd2c4144c69905a) (w 0x18c427c87c498d7 0x18ba636c0150c9a 0x16942b94c6f8942 0x23da2b9c63503fe)) (q (w 0x106c1bc48f78c66 0xd540df898498e3 0x6e40fd825898e7 0x18cc318879698eb) (w 0x39406c86f898ef 0x44005886498f3 0xd2c4c24c7b801e 0x94110825c930b))) (q (q (w 0x240c0ed8c7d800e 0x36c3be490383d2 0x1b7a63ccc790de6 0x1a920aec15d02c2) (w 0x31fe00780110016 0x1f625c7c011171d 0x1982640c78b037e 0x10542e44c83802a)) (q (w 0x321e07282de990b 0xb92644c34b0631 0x8c0a542e5837e 0xbdc0af83609917) (w 0x323e2fe88b4991b 0x32463e0859d0f85 0x232a649c5a70cc1 0xd440184c9584d2)))) (q (q (q (w 0x32661ac8030992f 0x191264dc54f1079 0x322264ec71309be 0x327e3958c898256) (w 0x20a43c281bf0fa5 0x199c3f14829849a 0x139c4fb4ca18cd6 0xa22651c49f0e26)) (q (w 0xa2605680a903e2 0x329637f815f0e61 0x26d2422c1831089 0x329e1a5877d18f2) (w 0x32a63da859d0f6d 0x97a655cab70b2e 0x1a43954cad838e 0x2cce599814a995f))) (q (q (w 0x1a3a025c04b0409 0x932658c27904fa 0xd82025c2490096 0x1ec5864cb3911e) (w 0x32de2ea87b8996b 0x117a65cc07f0db9 0x1e44784cbb80fe 0x32fe03d814c997b)) (q (w 0x16220ccc6890331 0x82c45843d387a6 0x1a26042825c8b13 0x287a458c08b129d) (w 0xef450f4cc18a9e 0x33161df83f69987 0x22c4c84cc780e6 0x332e3018cb29993))))) (q (q (q (q (w 0x32ca666c3bd1445 0xd2c1b04cb38696 0x9fc13d868e999f 0x334e1a5866099a3) (w 0x142a66ac08b10a1 0xd2c6414cd78826 0x205c1df8cd49907 0x1d441bc839f15a6)) (q (w 0x138e2718bd899ab 0x286c4fb850b0a0e 0x336e36e871319b3 0x1c4a66ec603111d) (w 0x141c28586dd09c6 0x54c0b181590962 0x138e64683610df2 0x58c0ac8cdb0f5d))) (q (q (w 0x57c37c815302ce 0x5cc45286f899b7 0x21c04086dd10a2 0x53266fc15300f6) (w 0x337e66f8ce182a6 0xb7a671c4050ea1 0x1c4a18dc31b18ea 0x182c3d94c75981a)) (q (w 0x339e563862299cb 0x318a674c57718f9 0x332a675c0150c06 0x38c3374ced8696) (w 0x19be20289f681c7 0x246a59dcb3b0df1 0x9fc677c7b70b3e 0xd1c3474cf18b9a)))) (q (q (q (w 0x15545d24cf3868a 0x1ebc3368cec99eb 0xdfc3d94cf78312 0x47408d87b50b46) (w 0x190c169858b09da 0x17e4067828b0c8a 0x2d6267cc187036a 0x33e4347823d178a)) (q (w 0x1ebc336826319e2 0xdfc4814cf18312 0x1eda1bfc58b1856 0x47408d837f100a) (w 0x190c16984ed05e2 0x6d42fc80cf0c8a 0x61c36e878f0696 0x46e0c487af0cda))) (q (q (w 0x4763238a8509d9 0x164c2c4437f8b2e 0x16742cf87b50f66 0x1eca2c4c37f0f6e) (w 0x1ed461585a30392 0x47608e88058b16 0x46c2c4868f19de 0xd2c67b832d19e2)) (q (w 0xd9208dc5cd0f1e 0xd2c131858999ba 0x33b2677c66d0f1e 0x19b4678c78f065a) (w 0x162c52887b499ef 0x137c3c7834b0c8e 0x1ebc08d8cf70cda 0x162208dc189002a))))))) (q (q (q (q (q (q (w 0x19b408d87b704ee 0x6240c387af0dba 0x153a08dc78f0696 0x33b22c4c6410bee) (w 0x33cc13f87b70cd6 0x33bc3d74a51865a 0x17e43228cef89d2 0x33de13d827f0d1e)) (q (w 0x98c32285f516b1 0x33dc3db8cef0cd6 0x29463c7834b14a2 0x141a2c4c5890b8d) (w 0x199c35587af13ee 0x16543018937111e 0x1cac3c7834b0b12 0x2a122c4c32d0b9a))) (q (q (w 0x16262c484ed0c7e 0x33c2677cced0f1d 0x29442c487b70cd6 0x31c08645898236) (w 0xfc63e81270252 0x1a3c6158be511ca 0x17e42ca858b06f2 0xdfc32286470bee)) (q (w 0x173448d4cf189be 0x17ac2fa87bb122a 0x17d444786450f6e 0x137c3db866b0c8a) (w 0x46c528858919e2 0x162658b83f88237 0x48c08f801f125d 0xd8a497c2c7059a)))) (q (q (q (w 0x29461a587af0cda 0x2c72678ca851121 0x199c49b4b1d804a 0xccc2e6878f19da) (w 0x46e3c7811b0e26 0x33b6389833319d9 0xbdc1a58bed0f5d 0xcb41ae4bed84c6)) (q (w 0x98c3be82f70696 0x1eec333836499ef 0x13a467b86450bea 0x1df417b834b17da) (w 0xccc1ae4bed84c6 0xd2c1318bed0e26 0x25525f6c77d05ee 0x1ebc336878f0696))) (q (q (w 0x1be417b8cce99ef 0x144c3dd4cf98efa 0x1be43be85eb0bea 0x132467545138f5e) (w 0x19b467b85130c8a 0x1df437c82f70f5e 0x199c30187ba8a27 0x33ae3c7832d19f2)) (q (w 0x262434781ed1855 0x13a4323837f0b16 0x222466a850499ef 0x19142fb860b109a) (w 0x46c28984e919d6 0x3234326831a8a27 0xccc09582f70696 0x31e45f685130e26))))) (q (q (q (q (w 0x1df43c7811b0df2 0x168c3da411b8e56 0x1ecc2cf87b7174a 0x27da0f6c1c903da) (w 0x19ac1b2431b87be 0x2e9644485048a27 0x17525f6c66d1829 0x98c528456d8ada)) (q (w 0x33cc2df8ace8bab 0x1edc258827f0a1a 0x216c333866b0f76 0x175613185d50312) (w 0x294613d8ab71951 0x1edc55bc59f1261 0x17f4528868f04fe 0xd9444782f90c8a))) (q (q (w 0xcb4131877d0696 0x2ffa528c7af0cda 0x29442784acf8806 0x13c63dc86330f5e) (w 0x29463dc863319a5 0x13c45ffc18910e1 0x2ffc00a44f18e56 0x13c627885d49953)) (q (w 0x1edc12f82771971 0x1904679880503da 0x156c2e245d58c8a 0x1a3a65cccf30c76) (w 0x17f465c837f023a 0xdfe30287b2823b 0x168c3d94cd58b3e 0x335408e87b699d7)))) (q (q (q (w 0xd8442d888f0baa 0x476327878f0696 0x1ecc2a9840d0b91 0x1ed42ff85a306f2) (w 0x20142ca858b0d1e 0xd942d786208bab 0x181432787bb111e 0x17543db859f0f66)) (q (w 0x17ac3c7834b1956 0x47419686450c8e 0xc242ad862e8b5f 0x1ebc3dd87b70962) (w 0x294433686670cd6 0x175467986448bab 0x17ec65c8cf68bab 0x1ebc3dd87b70bfa))) (q (q (w 0x294433686670cd6 0x1e3c2788ca90baa 0x1e3c27885af0bab 0x33a41fd44f18236) (w 0x9743028b1703b6 0xc620f6c25f03da 0x18cc64f45af8c66 0xccc3be87b9052a)) (q (w 0x1c4c1998c0c900b 0x18cc395834b09e2 0x1df408d87b9052a 0x193c54444f18f1e) (w 0x294408e8c7494a3 0x1cac3c7834b0caa 0x175208ec4f1051a 0x26ca528c11d19de)))))) (q (q (q (q (q (w 0x17d44e88645047e 0x294438988051966 0x17524d9c78f09e2 0x199c3dd811d0c06) (w 0x26cc3268c751366 0xa34395878f0696 0x61c5fb411d89e2 0xb1409e81410c96)) (q (w 0xaac00680bb036a 0x177c32242af855e 0xcb41998713055e 0x4763c784f1023a) (w 0xa3414a811b0f71 0xb7208dc77d0f1e 0x1cac63c82f70696 0x175a157c6f90efa))) (q (q (w 0xaba278c4c30bd6 0x4763c7811b023a 0x9fc2ac85510d1d 0x1edc43a84b104f6) (w 0x19ac178888f0f5e 0x98c42d835d0cda 0x16bc3dc42af8696 0xd2c1b0888f0c06)) (q (w 0x15644c445518256 0x1edc43a84e10b5f 0x199c33587af0f76 0x1c4c15785510cda) (w 0x2d6a157c72b09be 0xc62157c2af0666 0x1c4c199812b13ba 0xabc37c82f709be)))) (q (q (q (w 0x1e3c1a5811b023a 0x1cac66d872b0efa 0x2e4c02a88508237 0x5ec5b688a5029a) (w 0x5340748852823b 0x47408d42af8296 0x1e3c1a58b3b0633 0x129c28345518efa)) (q (w 0x1eec3db817f1546 0x19b4333866b0f5e 0x175466f85508bab 0x1ec67045518236) (w 0x214e1a5895a8baf 0x26ce37c82f70baa 0x339c0bf85010a0d 0x17ac2fa85f70f76))) (q (q (w 0x6e44c245018c8a 0xbdc046825f14a3 0xbdc28087b90df2 0x154419689b30df2) (w 0x1df408d85d50632 0x18cc64143198f1e 0x46c66f83188a03 0x6045a986dc8633)) (q (w 0x60c3d7866d04c6 0xc64389878f0236 0x17561a588f68aa3 0x98c3c7831913b5) (w 0x1ebc5eb87ba91ef 0x154447b866d0cce 0x14242548bd88aa3 0x337c2a848f78a0e))))) (q (q (q (q (w 0x8c4ea45518236 0x26ce0a5814d0986 0x1be417b816906b9 0x1df41a582630aa2) (w 0x1e3c18c87130666 0x1e3c18c8cec8aa3 0x7b41e4834893ab 0x333c447808d1102)) (q (w 0xc6438983330236 0x18cc330878f0aa2 0x60c00a89d50f72 0x7b63c7811b0696) (w 0x31f41a481b303b5 0x2cea1e4c23f1856 0xccc3be834b03da 0x7b63c783190e26))) (q (q (w 0x7b44d98b93055d 0x13c432241ed8236 0x27543dc82950c66 0x7b63c7877d03da) (w 0x18ec157c6270b89 0x19044c583c889e3 0xad21e4c60509e2 0xf2432285fb0c52)) (q (w 0x19ac3d787bb0f6e 0x154418c866d0cce 0xc6466f81ec8633 0xc6626a81ed8236) (w 0x21d400a8c610f5d 0x13242e38a8507fa 0x18cc40743c98e26 0x18641a589351262)))) (q (q (q (w 0x1ebc0bb885289e3 0x154608e86f909d2 0x156430289030c5d 0x165c61584f9158e) (w 0x239454286390b16 0x5dc00a84ed0992 0xbdc2a884e90f5e 0x7b43be811d0df2)) (q (w 0x318a2a8c78f0236 0x1be43d78177002a 0x24c42cf850090a7 0x1edc4298619126a) (w 0x1e3c274811d0aa2 0x4760f684c90236 0x1c4c1a58c150f5d 0xc64131878f023a))) (q (q (w 0xd2c47f87ae8a03 0x1e3c08e87130666 0x1ed22a8c319111e 0xf24319858b0da6) (w 0x13c43db89351262 0x14043c781ed0696 0x47400a85510c32 0xbdc1ae411d8632)) (q (w 0x54c19982630df2 0x217438985af108a 0x21d427084ad1382 0x1ebc3dd87b709d2) (w 0x47433686670cd6 0x46c3be878f0696 0x11b83da 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048975366),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,1835103),(12,98531217857770063810674760),(24,10603716638),(37,6044430440735662447284741625708582),(39,6494024117452704669832),(41,13960044683),(73,95663820357678),(92,534854176828936409132123234440),(113,963137299869344482792256454666),(118,7933045819780329840787),(131,963870386419859607),(133,436896998114123801),(139,12416393279),(140,14564114495),(141,963872587053916246),(151,9135411188751258165245873797788206449078548275226),(152,6309281903255759478798),(155,121508719665298),(174,1008885483583037465),(204,14352026281799475060742),(206,37178785752499914044407826),(207,194620672491619),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(219,130307833077937),(225,1468229558448218118),(234,100067437764751),(235,1035927981531660455),(236,1035925232752582790),(237,1035927981128999046),(240,1121528809910419486),(241,16309379219),(242,891355518376336011034943488072),(254,74962330094197556970348682),(256,132506252443864),(257,2028384577127457100133599765872650),(258,10994736881380184383498),(269,8707921672960638042284),(270,1053944579064430763),(271,1053937981860438154),(272,1053944578930204810),(274,9530122311),(278,1116992766971658265),(324,594274089419844137426158207116),(328,1117025764334338260),(331,15839494325),(332,11289920815357093109778),(340,837769598330101906),(341,1089973376620331187),(342,1089971177462849682),(343,1121531013564825776),(346,1085491220020134100),(348,129205167079599),(349,21270102386402460536704071311141961794),(351,761939),(363,121510599155912),(370,36573806464468972835561497),(390,74962330121231250302075052),(395,36876185380734129878220847),(397,1067476821309268121),(400,846779546430947475),(425,1085484072456257681),(435,1810527),(440,12550840498),(446,30226318708690562383929350),(447,136903559790678),(455,1035947225669755014),(483,100616052662419),(485,1080992019110248616),(488,4722803379867624931353),(489,269902968788200383292715319340),(493,111611974123661),(494,129756399468732),(499,1067447680156934282),(532,1843405),(533,20273079979990426452629258706205868098),(546,129205167079563),(556,1103480874954039442),(559,15772287118),(560,87420973473838),(567,14430060686),(569,119311441723594),(570,614092012926716688527107997874),(571,5030636811183554904424198909476938),(583,129206576070795),(584,16309108883),(587,136903762043084),(592,136903761952921),(601,8892389116998885998797),(604,1117015867454570648),(606,16308986013),(615,30226576963107594317611036),(617,9150675060877478756552),(625,41376785440843353783466045517228072991),(630,14832697501),(639,1103452285570842680),(649,508940846511816736),(651,15705358563),(652,1859799),(653,16242262243),(654,6420115522525302939728),(664,4464621033075656671270),(670,128106460790951),(671,1925330),(676,129206374768782),(678,1022384193340588082),(679,16174973137),(689,111063292403859),(690,9150670557827942711496),(694,36876517660846277668519979),(697,486447588594638895),(700,1058470720626450610),(707,132505581207753),(708,936848789326848142),(711,1085496717980590253),(724,14462751817976563679278),(746,517946946456313882),(747,96217938927649),(752,9039999100585275785418),(759,1058472370632261837),(760,1675403390463148084),(761,16443597013),(781,129756936372424),(782,132506923507916),(795,1837536275583549498),(823,123709622460569),(824,1035945575596540038),(825,2312442300355490579888528234397714),(826,14315123789751604543522),(827,15089887040847405711394),(828,3318025),(829,1117015867454570701),(830,133603213525139),(831,11695686131284848214050),(832,269902968788123804504984715298),(833,14499591248083033849922),(834,3187043),(835,1802379),(836,96768768688267),(837,3186987),(838,3186995),(839,963869287847886934),(840,111062486999175),(841,80273610948675),(842,851282595832750218),(843,130306356682952),(844,132506923581645),(845,3318087),(846,14942313105852063088706),(847,15052993570294320398402),(848,711649014735487006),(850,1035908187906162790),(851,1925213),(852,87971601784967),(853,4722803366122387603487),(854,1089951383434608754),(855,1080944184179867760),(856,1099010266179010769),(857,102816619511955),(859,1058448728514674830),(860,702641815480746012),(861,1116972981198831736),(863,134156593750204),(866,1053922586415644778),(867,396364600662482975),(868,136904298856608),(869,98968060395688),(873,4722915980854969483326),(887,684627416971264024),(901,1053958323832209555),(902,9150675064176013582536),(912,14832836750),(913,123708615549073),(925,4243016880121228550169),(926,1049409090042396728),(928,1053945129088696458),(930,508958988453543953),(931,391843957598208031),(933,131953073455153),(935,4464580492431599271961),(936,126458200195277),(938,1990869),(940,38690090808142421167611936),(942,9150670554527931408584),(944,4722911452513444298777),(950,1022377595532795942),(952,7748209025042938003488),(1011,8264925050529462878257),(1012,1099010815867715793),(1013,14832836817),(1014,13557153873),(1015,13557637262),(1016,114362699333767),(1017,131956831797359),(1018,33247747651866065744683025),(1019,4722645736836022140945),(1020,4058747620858488348719),(1021,9150621011627119288416),(1022,9150621011629736509529),(1023,6420237140058287759494),(1024,14765695123),(1025,129206375014545),(1026,73147908112890612129685533),(1027,119311441690777),(1028,12215238719),(1029,4722911452512638992409),(1030,53332220182559),(1031,4722915984153504366654),(1032,66524144877606),(1033,15772385490),(1034,119311240405195),(1035,119311240315022),(1036,14228791441),(1037,130303873360014),(1038,33249260347934903160397866),(1039,4722875423716157022240),(1040,1080949679992578107),(1041,131951059410991),(1042,12483739711),(1043,131956831281259),(1044,4746653354682745509547569660157966),(1045,123155906691105),(1046,12483674175),(1047,2454451369739769748374696164196384),(1048,1094477525801844870),(1049,1013406134097330321),(1050,118209782210702),(1051,4169459590705384341542),(1052,4722911480553876947000),(1053,16375980203),(1054,132506923630800),(1055,15100805277),(1056,132506923581642),(1057,576493740873744415),(1058,1013424278857834649),(1059,132506252411040),(1060,12550815901),(1061,118208238706841),(1062,16309256339),(1063,11745362079),(1064,963850593868234838),(1066,819742552952848430),(1067,1013397337601654926),(1068,55314591967526261657600136),(1069,576493741612072992),(1070,1085491219751575712),(1071,123155906568222),(1072,14764843069),(1073,123157785616442),(1074,1008886590141939808),(1075,837749804301860922),(1076,15101305041),(1077,15101264032),(1078,127008023118026),(1079,1085497268072218825),(1080,15100805273),(1081,8892375600151817486536),(1082,15101305032),(1083,1802445),(1084,205),(1085,1843360),(1086,8264857497636577525856),(1087,9150675064173530349741),(1088,103915594293390),(1089,4464621029226829250616),(1090,1103452285570973752),(1091,1099010266179010764),(1092,15101231313),(1093,52593586392052479543836752),(1094,819735405792378934),(1095,1117010367546572857),(1096,1810632),(1097,127008626122806),(1098,1843410),(1099,1117015865104793657),(1100,11745353878),(1101,10738720907),(1102,96768768688287),(1103,12215107647),(1104,120956950569102),(1105,96218006151307),(1106,87971601784979),(1107,120958024523918),(1108,11208482951),(1109,1058448728581857446),(1110,96217938968715),(1111,12214984767),(1112,8633913992245169700999),(1113,9150593984535890436142),(1114,16644833409),(1115,963865988372881454),(1116,7674737343057508827270),(1117,8301989710652933456032),(1118,14765670539),(1119,1080992564033478686),(1120,1040432130981970062),(1121,1035930179346415677),(1122,1089973374874959933),(1123,11678236735),(1124,1117010365936238687),(1125,576491541850488863),(1126,783706608773414958),(1127,132504641192071),(1128,16309215434),(1129,8929278060856559296542),(1130,96218677321870),(1131,116560246309013),(1132,118211057279118),(1133,102816149790859),(1134,4058499894839288782862),(1135,9150670557827942449320),(1136,131957099716711),(1137,8486340030308973068315),(1138,132505715417264),(1139,131957100232815),(1140,9150422813659485626426),(1141,1053965465556877359),(1142,8486322025257252348046),(1143,7932816107608877383704),(1144,127007552815239),(1145,427872754080153617),(1146,4722911482202070384665),(1147,1013430873176088721),(1148,87421711753366),(1149,136351858475181),(1150,614090803521065516708879917104),(1152,833263249520951440),(1154,123709890961608),(1155,117658415726731),(1156,118207768846479),(1157,4169401061505165950993),(1158,129207717478605),(1159,118211057139847),(1160,65289669010057027776749704),(1161,3800457151388492054542),(1162,4722911482203815600184),(1163,83568655515672),(1164,1089988771796639923),(1165,7651246166),(1166,12550873269),(1167,121510599164104),(1168,65977879126102),(1169,114362766712991),(1170,1117025764669882573),(1171,15101255827),(1172,1080963428250878096),(1173,851250702478344224),(1174,123709555343560),(1175,467996044942069503757403734160),(1176,8053899350),(1177,1117021357562339383),(1178,16711041110),(1179,8053997654),(1180,7651115062),(1181,73753330487613782870368460),(1182,6899847965876930609184),(1183,806178421851078678),(1184,8264857503134739775631),(1185,114359343890567),(1186,8265082707855723954328),(1187,279253416017076246),(1188,123709622509772),(1189,391847256132993049),(1190,1053944579265749130),(1191,8633913992245169733770),(1192,797207506949996576),(1193,132506722107441),(1194,851250702478409760),(1195,6899883994673949638688),(1196,1013430876397363357),(1197,797207506949963808),(1198,252231819058208790),(1199,136349642858551),(1200,36876480744837932821069866),(1201,15101264080),(1202,4722911482202070376473),(1203,132505379938508),(1204,33249260347934903093248014),(1205,132506990682288),(1206,14094516424),(1207,16242229475),(1208,87971601760391),(1209,15772205198),(1210,129207784038539),(1211,4722911452513108885536),(1212,1745106),(1213,132506923581610),(1214,1103448986633388082),(1215,990855147322957922),(1216,5050924178592472893719550153392296),(1217,4722645738485893562397),(1218,517946396499173414),(1219,8117143917510097567776),(1220,1085495068646342832),(1221,134156593750236),(1222,8117288055794293702795),(1223,1654984),(1224,1654926),(1225,1058470172078719165),(1226,963858291859071062),(1227,4501523521823851372599),(1228,8744333213820420489264),(1229,100616052662425),(1230,2040035),(1231,1859767),(1232,136904298930380),(1233,1117027414004408500),(1234,34156212967058508525740046),(1235,1089973926376104075),(1236,14765416595),(1237,1720525),(1238,1720477),(1239,33249260347934903160397838),(1240,252231819058208793),(1242,4243030392569445408790),(1243,1103514963975757970),(1244,1103514964378435730),(1245,6752224486891466080280),(1246,38690090848701209583083568),(1247,111063963394207),(1248,132506252378321),(1249,128107333427404),(1250,87971601719435),(1251,34156212967058508257304590),(1252,133603213631658),(1253,123709823721632),(1254,15101141152),(1255,15839469781),(1256,136905507045596),(1257,123705729622155),(1259,436897548205604886),(1260,1925325),(1262,67623992098848),(1263,123705729687699),(1264,15772287174),(1265,4538335941879778246681),(1266,16376406204),(1267,6715263390866586460175),(1268,436900847076180000),(1269,553991138517336086),(1270,8154037394664548139040),(1271,544969643799281696),(1272,549501284328915006),(1273,1103510010401333336),(1274,1121528813870252208),(1275,123709622419609),(1276,132505110650929),(1277,72845455022300008533983257),(1278,134702725243050),(1279,4722911475605671706649),(1280,4464621029226963206169),(1281,70427603630808318149271692),(1282,576527279736946713),(1283,72544035462848368970809406),(1284,15772434637),(1285,114362498146449),(1286,716156463458951310),(1287,436896997308817433),(1288,66498742218955219549749388),(1289,544997684231815238),(1290,430846659170219523820350717984),(1291,10671538315),(1292,10671538209),(1293,123708816728209),(1294,9150548930945954291766),(1295,13960298631),(1296,1121528814205984976),(1297,132506252296327),(1298,134156258123976),(1299,1035945575999684808),(1300,8006463442074871758880),(1301,396364600662286361),(1302,16175079640),(1303,1117024664621293736),(1304,1053937981860438159),(1305,7453061119863585177632),(1306,103366643802251),(1307,4722645739035649351705),(1308,544999334170386520),(1309,5866744739803985289270),(1310,16309387477),(1311,544969643799085081),(1312,134156258123989),(1313,133606502310101),(1314,4722645736286333435929),(1315,4722875423716425334801),(1316,4169459615997977436240),(1317,123709354016928),(1318,72846488431803294082859040),(1319,1117025214175502509),(1320,752164363649351735),(1321,52896777140706607632973856),(1322,8486466158589485056139),(1323,6752292044734167334958),(1324,1745084),(1325,134155184070813),(1326,66495642990271411838713888),(1327,1925340),(1328,1080994217462431916),(1329,4722875423716425457696),(1330,720663361621205127),(1331,119309226336310),(1332,36876480744838482845556810),(1333,132506252443861),(1334,15771746375),(1335,833236303968862240),(1336,4722884457306241089595),(1337,123709890822301),(1338,9187559541275551695048),(1339,136905037021384),(1340,1085496718383251629),(1341,132506923532469),(1342,129757137477805),(1343,1117025764334338265),(1344,14905419600110645796898),(1345,132506990485703),(1346,132506990485680),(1347,74054676273597726984421512),(1349,123709823385745),(1350,14352192925980401221638),(1351,15772385419),(1352,136355885252787),(1353,133603280773267),(1354,833236303968960544),(1355,1089975025887764626),(1356,8929066404873313271954),(1357,1089973926376063122),(1358,73148756901833528810324114),(1359,132506923507913),(1360,129205234262155),(1361,1085491220020101280),(1362,73148646126798443791212718),(1363,977351496004599833),(1364,103916399665322),(1365,453139857702416674403895803992),(1366,72541969292404120653070368),(1367,134156593627341),(1368,1121528814004502732),(1369,134155184070837),(1370,136903963140277),(1371,65978281877590),(1372,12550840490),(1373,65288783422205408773849233),(1374,797232803033186448),(1375,819754099772031030),(1376,1085496718383653076),(1377,1117015863091470423),(1378,16376365229),(1379,1117015867252736089),(1380,53199119357155448965939336),(1381,134156593365165),(1382,10671595665),(1383,508967238280945681),(1384,10738720913),(1385,1035947225669828810),(1386,15772360917),(1387,129206845006024),(1388,8670987639222433071242),(1389,80274080784430),(1390,569517707961641409315949715604),(1391,9150670557277784318166),(1392,13557629085),(1393,127007553306825),(1394,134155184021661),(1395,508936997617008665),(1396,4722911444814983847961),(1397,15089945614031377539106),(1398,1777877),(1399,1121528814205870288),(1400,1049465718582927530),(1401,68010084159073726296719504),(1402,129757137559709),(1403,792729753027223687),(1404,1085463728873414798),(1405,129205234262191),(1406,8892380109248801398926),(1407,87421443268750),(1408,8486322025257252274310),(1409,134155184021683),(1410,1040440927074992270),(1411,896312544523829383),(1412,14564294856),(1413,1085463728604979342),(1414,123705729720462),(1415,114362498277535),(1416,990894733097410708),(1417,544997684567400495),(1418,96768768655505),(1419,109413622153383),(1420,14765400237),(1421,896316391606640786),(1422,1049465169229701263),(1423,1040428282691272873),(1424,1085497266528559277),(1425,127007821758663),(1426,15503884487),(1427,136355885244596),(1428,1720520),(1429,990855147121557599),(1430,132504708784326),(1431,1080992566047350965),(1432,1103514961828012178),(1433,103366643679391),(1434,36876296263881447094837295),(1435,129207784300717),(1436,118209245339795),(1438,427872204525608982),(1439,6899906538517858279566),(1440,98416425255046),(1441,14027407560),(1442,517972787932479526),(1443,38687913889675890307342361),(1444,118208238706835),(1445,62126165450784),(1446,752135226322731030),(1447,788210208669253766),(1448,968388281309192331),(1449,576493191117905937),(1450,1053941280395296874),(1451,3225264648998692824950036951924768),(1452,614082943732089349876553744416),(1454,111612175630475),(1455,103364831715468),(1456,15772434602),(1457,11031603344631304355874),(1458,8929287084553790709906),(1459,65288783458239153595138196),(1460,508967234186854414),(1461,116009148244110),(1462,1654941),(1463,824246153117778006),(1464,133055269912722),(1465,133055269453963),(1466,963870386017198219),(1467,7489927593561005318186),(1468,8486511180284925698087),(1469,963853891261874233),(1470,16309125320),(1471,123709554950301),(1472,127007552954503),(1473,4722645739035045396497),(1474,1013431426153185422),(1475,544987784935637017),(1476,136905372827849),(1477,396364601467789343),(1478,8855274911783164182555),(1479,1089970077414260850),(1480,837768498281513018),(1481,788217906391621767),(1482,810744701695393960),(1483,103366643802285),(1484,810742502202261534),(1485,1117025764334076084),(1486,846779546699489450),(1487,594267438372170602137740836889),(1488,8892118868581690892434),(1489,129207784259723),(1490,123709823844564),(1491,101716571013289),(1492,87421443252359),(1493,12550774954),(1494,65289410570967669760229511),(1495,96217938968711),(1496,102816082665614),(1497,788217355763310608),(1498,6899906538517657018515),(1499,118209245339783),(1500,968376735967305887),(1501,8929070911221921120402),(1502,103366643540107),(1503,1099010266178748588),(1504,8929066404873380380818),(1505,963870387493060671),(1506,136905507045564),(1507,102816485359786),(1508,842266598605668486),(1509,833262699832221838),(1510,1058470170803527855),(1511,614091408057942482793086238886),(1512,12215124031),(1513,8670987630975357599883),(1514,1040428282691043463),(1516,123709286916241),(1517,96768768532615),(1518,810742502403670154),(1519,4722875446807511826479),(1520,80274080784414),(1521,70729023428980979902275750),(1522,1053944579802652841),(1523,495422350444281870),(1524,8892141388778314014750),(1525,12550750365),(1526,436883252675215389),(1527,8634085116382599127127),(1528,136905036882101),(1529,8929233021562488823895),(1530,96768768655499),(1532,1085491218744606873),(1533,127004197142558),(1534,128104850071694),(1535,15100780697),(1536,103366643851411),(1537,846779546028138630),(1538,117659958689855),(1539,1103511113872875695),(1540,4169432588351288246319),(1541,1013428127618662560),(1543,65288783476248604570755208),(1544,4722915980854365241391),(1545,134703866249397),(1547,75263159357832243644145800),(1548,716156463526002742),(1549,576490992094674969),(1550,4464548966684519170080),(1551,1080994218401956011),(1552,72846488431799445792161824),(1553,129207717191825),(1554,549472143847800858),(1555,1925262),(1556,7489927593561005318242),(1557,8744810635517526139046),(1558,132506923434160),(1559,96768768655519),(1560,8486466138244425801862),(1561,131953677189232),(1562,132504641331335),(1563,6752296548333794738314),(1564,788216806007496734),(1565,114360954577031),(1566,15772229774),(1567,72544220155513623159111822),(1568,9150675058121249792105),(1569,9003002002154945085596),(1570,54408119017795615619891334),(1571,569520123230344601755026391072),(1572,1116991675178483832),(1573,1058472370631721099),(1574,1163403),(1575,896269658066968598),(1576,10671472663),(1577,7674638264414590042248),(1578,6789226075725204103318),(1579,1085496717980598415),(1580,132505916637357),(1581,842273747646120104),(1582,6641602578041531351174),(1583,4501523526773063172146),(1586,74962330121231250302075057),(1587,128658296397871),(1588,102266259095598),(1589,481917598943272974),(1590,73148276782031671162241056),(1591,9187577554573475643545),(1592,1085484072456224913),(1593,4243215040154167599151),(1595,128655343706227),(1596,963870386016215063),(1597,1008905284121591904),(1599,1035926881885814886),(1600,9150620988537844391975),(1601,1008876693463351355),(1602,132506721845393),(1603,3210012722792375828511),(1604,4501275802401721540637),(1605,87971601703047),(1606,4722645739035582259225),(1607,134705208270977),(1608,1080992568462663776),(1609,4722915978655341985839),(1610,4722618710289448951825),(1611,1294399),(1612,10603716655),(1613,132506923630804),(1614,1098995969439744028),(1616,16644964481),(1617,8302030247994227081244),(1618,1035914785915191329),(1619,529893348547263382932085473311),(1620,10537345119),(1622,792729753027199111),(1623,7895918079570966880271),(1624,7896017208799139078230),(1626,1013406134097387665),(1627,73147907842651545548800050),(1629,129206576341137),(1630,127007552839815),(1631,96218006151313),(1632,132505379881095),(1633,15772287111),(1634,13959807115),(1635,13959831691),(1636,13557424263),(1637,601703543339235547127562600480),(1638,132506923573383),(1639,576493741612138528),(1640,8892294512816187367510),(1641,576527829895462971),(1643,123709554950289),(1644,1013397887625928849),(1645,117653515804703),(1646,1094492369409720377),(1647,963866538195730465),(1649,126458938441933),(1650,133605024907350),(1653,1035945569489346646),(1656,132506990649520),(1658,1085496718316142761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565329,get4 s2565329 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565329 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee208ec6330f71 0xc6631981ed8c06 0x18643b485a71261 0x23941f183788793) (w 0x280c2e544f18b8e 0x268425883e307ca 0x614211850b0a12 0x9ac13487b70dba)) (q (w 0xd2c16d450184c6 0x16be4c287b88aa3 0x2612429c2951235 0x37c07148ff848e) (w 0x38e64987b281bf 0x2682481c34b1821 0x139e284850b09ce 0x169c4c2c66d19a5))) (q (q (w 0x2a144ec8b7c9367 0x98c13587b70b16 0x1ed43dc866d06be 0x26cc4eac6350c66) (w 0x1ebc00a834b111e 0x1ebc3368c8293b7 0x276c18c8a038b4e 0xc6608d87690f1e)) (q (w 0x1df43c7860b0b5d 0xd2c123835e8b5f 0x1e3c1a585af0cc2 0x19b400a811b0ed2) (w 0xc644ea87b30f5e 0x46c3b487af111e 0xd7a2d7c78f0696 0x17ec2a749d58696)))) (q (q (q (w 0xc641bf85ae93b7 0x13b42a98c9a8633 0x1ed42c5864709d6 0x19842d085a50f6e) (w 0x1da41a589b30f66 0x1ebc33680150236 0xc641998713065a 0x2c4c48d45af8f1e)) (q (w 0x191c2c2858b0f6e 0x18d431987b509be 0x46c3b487bb0b5e 0xc641998713065a) (w 0x280c1bf45af8f1e 0x32742fa87b886ff 0xccc2d7837f0c66 0x1da43c78319065a))) (q (q (w 0x1ac00243198236 0x334c3c7400580da 0x1b62fb864480d7 0x169c1bfc66719a5) (w 0x1b742118c2c8b5f 0x98c13582690f6e 0xd2c3da835f1367 0xeb443a4a038cce)) (q (w 0x6142858509015e 0x1e7c03380050e56 0x1b7421189130e92 0x9ac1348a810f6e) (w 0x280c0ff835f04c6 0x1d243d8828f0526 0x15442d786670696 0x62c551428f837e))))) (q (q (q (q (w 0x9ac13487b70dba 0x1ee432285f70492 0x169c1a582950622 0x1c4c274832d037e) (w 0x1422124c28f0666 0xa4e0c2828f8846 0x9260df82491021 0xc643dd888f10a6)) (q (w 0x1e3c3be811b0ed2 0xc4418b8a028623 0xc643dd888f0696 0xc5e3c7811b0ed2) (w 0x1a140cf860b196d 0x1ec440881bb0cea 0x19142f587b30e92 0x13120cfc4e90492))) (q (q (w 0x13a4323858516ee 0x92663c872a8377 0x67c2d281ff0375 0xccc19787130622) (w 0x223c18b832d0662 0x46c3b4877d0f1e 0x33920cfc7bb0632 0x114427841bb837e)) (q (w 0x190c287897c8623 0x7fc3da858b12f6 0xcb41a5831d03f6 0x141c18d8a7e862f) (w 0x172218dc4d50a12 0xd2c27143318822 0xd2c654866089c7 0x31e459e866089e3)))) (q (q (q (w 0xccc38984f10df2 0xa54395834b09c6 0x2ffc38944e38efa 0xc5c2ea84f18256) (w 0x19ac3db8ca709e2 0x1df414a872b09c6 0x6244028712862f 0xc5c17b86f910e2)) (q (w 0x1e3c1e486030f72 0xc6408d87690efa 0x108c36e4317833e 0xd740a981730d92) (w 0x26841f0813e86bb 0x13a40bf84e70a0e 0xf2619683330e26 0x60c5fc88750a0d))) (q (q (w 0xd7437c44e38962 0x275433587b709c6 0xf243b485010696 0xf260c1886a86bb) (w 0xd7417b86f90962 0x46c3be878f062e 0x27520cfc19f0632 0x18d43da89b30c9a)) (q (w 0x1da40dd877c862f 0x67c31987b90236 0xc4c40841bb8f1e 0x1eec44781bb062e) (w 0xc643c7819f0efa 0x18cc49a811b0ed2 0x269208dc78f033e 0x19b4355419f80d2)))))) (q (q (q (q (q (w 0xc5e4ba89908377 0x160218cc55b0d1d 0x2ac21aec231047a 0x138e2e385c90b32) (w 0x138c1a9c41b06a5 0xa14141868e8837 0x162c1de857a89c7 0x1ecc2d187b509e3)) (q (w 0x140608d8613133e 0xb2e16582c70c85 0x140449c863300d5 0x19b400a82d50f1e) (w 0x1ae3db811b0f5e 0x14062e38a8507b9 0x26122a8c0eb10a1 0x24e43d986330b3e))) (q (q (w 0x5416a878f0c26 0x1ae035811b0f5e 0x188431284430be1 0x154c21085c88887) (w 0x16be2fe8bbe8b33 0x1ecc342c54717bd 0xd2c40746ab8f76 0x20164fb85048d93)) (q (w 0x1be2369c6d30f65 0xccc180871317fe 0x199c1a5885b06ca 0x1edc2c5896a90a7) (w 0x3342489c7b30b3e 0x167c48987b714f6 0x1ac26a837f0f66 0x18cc30987bb0f1e)))) (q (q (q (w 0x1e3c08d860f0f72 0x1ed430986d286ff 0x183c3dc863306fe 0x199c08d878f0696) (w 0x26cc429437f8f76 0x214e2ae83788da7 0x1ecc4b083b30989 0x46c30787b90c26)) (q (w 0x1e3c0ff85a50c6a 0x1da426a86d30f6a 0x1ac3c787bb06fe 0x130a1bfc11b0c12) (w 0x190414886d3889a 0x1ac08d860f09aa 0x25ae6148ad29227 0x1ed428884110402))) (q (q (w 0x161432b865b0b16 0x1ee403584d51226 0xdfc30987b30c1e 0x9dc4de49758236) (w 0x14124becc230dba 0x27944d184c507da 0x166c0da881b047e 0x16143dd842912fa)) (q (w 0x1ecc4ba87b709aa 0x1ac08d860f0c26 0x244c1bf865b0ca2 0x2c4c30987b286ff) (w 0x244c2c287bb0236 0xdfc3b489750f6e 0x141a1bfc11b0c12 0x142420c881b9342))))) (q (q (q (q (w 0x23de0c688f68833 0x12a4489c1730df1 0xa4c2838aa30dba 0x25d666d872b02a6) (w 0x10740b488450df1 0x1cac27488750e26 0xdfc0358cdb12ea 0x336c66f872a92eb)) (q (w 0x12c448986dc92fb 0x10660a985070832 0xff433586130d55 0x25f43b481530a12) (w 0x10644ba87b70236 0x1da4135806b06fe 0x25d43db837f12fa 0xd7602a835c8833))) (q (q (w 0x1be436e841f1089 0x5640b4816d0e56 0x106427488750e26 0x482035c37f00d6) (w 0x23843e9437f8752 0xbe41b04419904e 0x211617c870e8d57 0x2afa470c1b9127d)) (q (w 0x25da4bac33b067e 0xbe4465497d84d2 0x26962aa8c84930b 0x11aa4d9c08b04bd) (w 0x210a4eac36906da 0x22c5ea4a0384d2 0xce633f83389503 0x98233fc08511a9)))) (q (q (q (w 0x238412c4a898116 0xebc02148e18656 0x156c14285c88087 0x9e412e4ab1882a) (w 0x17c1bc4279840e 0x257c11686f29677 0x31e406e86ec845b 0xd3c3784b3d88ba)) (q (w 0x2dde0078bdc96b7 0x198256bcad70af5 0x169c4d74bd598ce 0x2f5e17c8746935f) (w 0x2f76372858b0dc5 0xc8a40fc2f9103d 0x132451441318262 0x30361a08c5897ef))) (q (q (w 0x304637482f90dad 0x30561b1836104d2 0x2032614c55d0b91 0x18c43f04c5987fa) (w 0x23361a788cc98c3 0xd82631c03f0249 0x87c1934c75866a 0x1334265869e98fb)) (q (w 0x1c9435587389907 0x326e33687ae9927 0x1cc254ac32d1529 0x147c30f4c9d97f6) (w 0x17409f451f8a46 0x3c62d83708a47 0x327e0fd8be68c3f 0x90a653cc590161))))))) (q (q (q (q (q (q (w 0xd1c2914243865a 0x148e068813a868f 0x33c08f44db89b6 0x33c1a2813c9953) (w 0x2aee1828aba9957 0x269240fc667103d 0x157464249a5850a 0x16c0544c85850a)) (q (w 0x20460df88109967 0x18c439b4cb78e62 0x5c40bc86ce9973 0x337e07586a099ab) (w 0x19b417c84870c49 0x33960778a6499c3 0x1c7a673c33b0d1d 0xbe46244845908a))) (q (q (w 0xd3c1b14ce9957e 0x29c6538873699db 0x3c00580110d5d 0xde42c88ad699df) (w 0x24fe49f832295af 0x2dda510c5951441 0x18d45aa4cf38462 0x18d43ee4cf79722)) (q (w 0x1ed267ccc770f36 0x1e7267dc7b90c62 0x24563ca8799122a 0x33f63ce86350fbd) (w 0x33fe39986350e4d 0x34063bc86350f09 0x171a681c6330e6d 0x5dc3814d05880e)))) (q (q (q (w 0x59c0bb86ec9a0f 0x32e665c87329a13 0x342e37a84930f39 0x5d60b281750dd9) (w 0x5d436881610d99 0x5d624486fe82c3 0x3436381816b0e35 0x1fca56cc3bd15b1)) (q (w 0x18d43cc4d0f8c26 0x162c10d4d118fb6 0x344e3098c668437 0x34563ca86350fa5) (w 0x130c1928a591231 0x2c62e491989be 0x2e7c3ca4c5d801e 0xe2440b4b9f8f3a))) (q (q (w 0xb0e16181249a2f 0x25fa68cc11d0f1d 0x29c4393497f8a22 0x1c0c24487b694e3) (w 0x2fbe5f787b49a37 0x1bd268ec0ff14c9 0x9041f34b9f973e 0x30e60468c3887cf)) (q (w 0x26ea477c0f311dd 0xb5459e49bb81e2 0xc761a5831c967b 0x2712597c2c7165d) (w 0x2fc1924d1f82fa 0x32361a68c8c9a43 0x24ba4dec6631379 0xd3c3fb492f8366))))) (q (q (q (q (w 0x24ee270893a8fef 0x80a43fc1b510fd 0x18d4481419b8336 0xf4e29083d28407) (w 0x25f2290c18719b1 0xd544d74903869e 0x26be0b18a0292fb 0x207a501c1631929)) (q (w 0x1994311481f86aa 0x20a61a58828992b 0x25da66cc34f06bd 0xd0c48c4d23869a) (w 0x28a63278a289233 0x324a692c5a312c1 0x147c15d4c938062 0x147e1ab8c868577))) (q (q (w 0x26f24dac34b1369 0x17dc49d49bd8b3e 0x240e33389029277 0x20a25f6c34b17d9) (w 0x199c691482998ce 0x6ee1a881ba990f 0x28a220dc2830835 0x18c469244ef89de)) (q (w 0x348e02a8b709453 0x349607f80fb0345 0xf1c0118d231792 0x2dda693c14d0296) (w 0x24946094d29846e 0x87a695c8910c8a 0x16144de4d2d8462 0x1b9c31986d89a5f)))) (q (q (q (w 0x1c1431986f49a63 0x1c0431a86f49a67 0x1a413688dc9a6b 0x34de07f897084db) (w 0x1312474c8e90f1d 0x2a8a69cc509102a 0x141a551c5070952 0x1e7a69dc4d514fe)) (q (w 0x12343804d3d93aa 0x13542844d3f8f6a 0x350e0e288aa9a83 0x1e426a2c2a10349) (w 0xd2c3cc86d91216 0x1e3c24387909a8f 0x1f8c36487d88f1f 0x168c3eb46c98f3a))) (q (q (w 0x33ac3da4d498fba 0x352e0428c4a99d7 0x35363cb85a30f29 0x353e38b85a30e31) (w 0x6e297801b06f9 0xdf62c0825107ed 0x24a297c4330981 0x167c3ca4d5197aa)) (q (w 0x167c3df4d538f32 0x2f8c12c4d558f86 0x340e681872697c7 0x355e5c88633171d) (w 0x35663c886330f89 0x1f846adc6330f31 0x311e2cf8c469abb 0x1f8c3db84870f85)))))) (q (q (q (q (q (w 0x3586319879c9abf 0x4743c74d638fca 0x4766ac8d63090e 0x297a697cd2f0c8d) (w 0x1e3c3ce4d6589aa 0x33f431a8d3e8f1f 0x18d43e04d3f91d2 0x2dda6b4c7911acf)) (q (w 0x167c3ec4d6b840e 0x7145fa4d6d8fc6 0x35c61808b4a9adf 0x1bba6b9c6af0dde) (w 0x3043b84d758602 0xbae175832a9aef 0x35e6109808102a2 0xbba6bdc90b0025))) (q (q (w 0x2ed615080fb176a 0x5345d9c1791765 0x34241e38d0902a6 0x5dc37a4d7d82a6) (w 0x36060be83c69aff 0x360e357859f0d49 0x3c45da88ad0d5d 0x361608b83510062)) (q (w 0x54c0788bb3029d 0x18541a788b29b0f 0x60445248b389ea 0x362e49583249b13) (w 0x357a6c3c8a51b0d 0x54c6c34d8d8c2a 0x283603d8a0c9b1f 0x283436c827711f9)))) (q (q (q (w 0x185403548fd81e2 0x13244f44d91890e 0x151c5028b5a9b27 0x266a3b7c34f0ede) (w 0x2852502c8c70302 0x1dbc50286d502f2 0x187a36ac8b3069e 0x1a923b7c3270682)) (q (w 0x28163778d751402 0x52c1a1807b032d 0x3ec50ac32502a2 0x13d46bc8a050542) (w 0x22b45068d7a940b 0x281408b80f1176a 0x2142502c3510062 0x45c0788bb5115a))) (q (q (w 0x185427a8487158e 0x35d66c78d7c96b7 0xd440188b5b140a 0xc045cf46d58daa) (w 0x351a502c34b0dea 0x13d450280f1141a 0x1b541a88031105a 0xd2c47e8d0a940b)) (q (w 0x35fa47ec3510062 0x23f450281531336 0x1b5441683510062 0x9f412b46d58696) (w 0x1dbc1a182e7032e 0x204601832b029a 0x95e07d86af0426 0x22b435782a11429))))) (q (q (q (q (w 0x1dcc0188d8504ae 0x1b543cc834f06a2 0x131212bc4f50696 0x187a36ac3bd1326) (w 0xc3230fc76f041a 0xa8c0d28aa1041a 0xc9c19282a10536 0x1614324476f8686)) (q (w 0x132454787008ee7 0x1c144f889e90c62 0x1fcc3078b4b0602 0x362a47ec2570126) (w 0x9ac47e8d730542 0xde247ec2570126 0x245a4f4c38110f2 0xb5447e84870926))) (q (q (w 0x28161a18b3291fb 0x5c40bb8d090dd6 0x2dca47ec8fd02a6 0x2d6e30a8a15801a) (w 0xa840d14b738c1e 0x24ac5cfc327064a 0x95c049826b16e6 0x35ce30a8b709a8f)) (q (w 0x1c2207cc0f90aa1 0x54c47e899b0ede 0x15466a3816702e2 0x1f6a3b7c0f119bd) (w 0x267c36a48fd8c62 0xa845cf87410dab 0x15462a88b730d5e 0x337e27c84c90d0d)))) (q (q (q (w 0xd1a247c073091d 0x2a4144803d09da 0x337e6c88cde8513 0x15446c88d930d0d) (w 0x13b429183789a8f 0x1cc144840f0812 0x2714366428980b6 0xa2438444099336)) (q (w 0x5dc2048d091056 0x54c0b8817902ce 0x47a144c4f51a8e 0x355a204c0c7030e) (w 0x6ac0d681af0c1e 0x25bc56c8cf88a47 0x15443f989f10c1e 0x42144c2570512))) (q (q (w 0x13b41a3813d068a 0x1a843b7814a9a8f 0x137c426476f8dde 0x30ca6bcc3c71a06) (w 0x95c5038c338c66 0xa262a882890f32 0x187a2a8c3010fed 0x2fd2503cbd3038a)) (q (w 0xc9c196836304c6 0x2f4e30f81c50426 0x1642c880a10849 0x21412e83f70fde) (w 0x106410b83c10b02 0x35ee3078d028783 0x337a5d1c2171745 0x2f4e144825717a6)))))))) (q (q (q (q (q (q (q (w 0x33e266fc2570cc1 0xbc462a4d7f8c1e 0xcb41a083610022 0xa845cf80f906e2) (w 0x1aca07cc8510df2 0x1fc62346b3842a 0x106427a83bd1322 0x13f42d88364988f)) (q (w 0x1acc6c88c468b63 0xa2466f84191b06 0x68c1954c4797a6 0x148e2918c55834a) (w 0x121c1508d771555 0x183c67d8b77038a 0x2e7c19583710682 0x2922555c2a10d66))) (q (q (w 0x1fc2c28d310806 0x19541de86710af6 0x2aac6bf860f12de 0x183c3eb4a498a8e) (w 0x1acc3e9863119bf 0x1e543198cde9aef 0x148c30a8a491aee 0x29265e98289188e)) (q (w 0x2d822d8c5b10cc1 0x59c3844bd3842a 0x59c3b74c4782e2 0x43c6238343146a) (w 0x337e0a98d7d1b1e 0xf0627a83c10cc1 0x1dba6bbc1670e61 0xf040b3876f82ee)))) (q (q (q (w 0xd0c5cf43c182a6 0xec01e8d469afb 0x121c41c82f10812 0x20ac30a80c700d6) (w 0x34240758c4709ea 0x35f46bb8153078e 0xf0400683c7188e 0x29240a9828904ae)) (q (w 0x10260b386a08783 0x3466f81671af5 0x35f40b38d7899bf 0x311c0a98cdf0a46) (w 0xa2452483c11aea 0x10641de8a328783 0x13d46c682570cc2 0x281c47e42578782))) (q (q (w 0xcac151896f0fc2 0x30cc3cc45238426 0x3182291c52311fb 0x1abc35987db0c1e) (w 0xa2412b852311fa 0x361c39a42578782 0x95c0a98d0702ce 0x203a12bc2890782)) (q (w 0x1f643f18777069e 0x183c3f2428984ae 0xcac1518b5a8783 0x148e14482a38426) (w 0x1ce4407c0fb1131 0x71400848fd86a2 0x1aec47e8660940f 0x1f8c3ec859f0a46))))) (q (q (q (q (w 0x95c364828904ae 0x148e04088348513 0x2dc431883c30fbd 0x1b26006860f0fca) (w 0xf0247eca630eed 0x23f435987df0c62 0x1aec32c8b9f065a 0x95c3f182890d92)) (q (w 0x33f40f18d628783 0x95c36486bb0782 0x1aea0f1c6150512 0x1ba439c83c71a3e) (w 0x5c40bc81670e3e 0x78e12b81e302a6 0x2f2212bc07115f1 0x1b12144c6b3042a))) (q (q (w 0x3e21e0c6a50b46 0xbba07cc4870926 0x1d741bc46c981d6 0x29262d1870091fb) (w 0xff44c589f31079 0x27ce27c8c1d0992 0x21fa57cc27f1add 0x86e10d897b0466)) (q (w 0x2f261bb840711f9 0x307613f81c504b1 0x15c619c00d16e1 0x28d651a8b9e98c3) (w 0x1acc14483c316e1 0x15c59f88ac99bf 0x2cfe0068b7100aa 0x982683c147186d)))) (q (q (q (w 0x15402b832b05d2 0xc9a6a3c00d16e2 0x38a6b7cb9f18c2 0x38e0498615090e) (w 0x2d6c3a082a11199 0x1d026bac96f09e2 0x35d46a84d79834a 0x27ce0f189f303c6)) (q (w 0x38e4f988b301c5 0x3152459c63f19e1 0x1ec0cb8117176a 0x2cfc6938d0702a2) (w 0x30a208bc3510062 0xde44f9c54f04fe 0xf042188011167f 0x364c26189250cc2))) (q (q (w 0x13d41a181171a8e 0x28d419e861519be 0x3e40f180e3149e 0xd0c30a81171a8e) (w 0x38e27a80e3146a 0x2f5207cc2c51605 0x78c634882d0436 0x1dc208bc0e312de)) (q (w 0x2d7443342c5890e 0x131444c80c105da 0x262c53d8b268ee3 0xb144f68770905b) (w 0x1ac243834b192e 0xb1607181170c2a 0x19823b8c3450281 0x64c49742c5858a)))))) (q (q (q (q (q (w 0x2d541fc834500fe 0xbbc2188c1d0a9e 0x1c041e082210c8a 0xefc2f5828d05e2) (w 0x174c2ec862501b6 0x168c29585270e66 0x35c213861500d6 0x1ac233846306f6)) (q (w 0x492293c4270c2a 0x149a2e9c39f0746 0x13141df83c1101e 0x111c0f245278986) (w 0x1a8c34d86830d6a 0x1f243d284270032 0xf0421883790722 0x13f41e68527077e))) (q (q (w 0x16ac27a8d4909f2 0x130c30a806b090e 0x130c492882d098a 0x78c08b8a4f01c6) (w 0x1ac24389ed058a 0x6630780e30c2a 0x1c12071cd450e81 0x33ea08bc7010c62)) (q (w 0xef46c984870c2a 0x79600c84c3098e 0xb163eb86310fa5 0x20b426283bf01c5) (w 0x35ca071c1e503c6 0x79407184bf0e16 0x79407184bf1082 0x33e2071c96f03c6)))) (q (q (q (w 0x640f180e30436 0x2be430f40e392de 0x149e13f85c883cb 0x10c4008854f0a8a) (w 0x130c0f28c551556 0x28d4243833d1b26 0x293c00c8cf919f6 0x7960f180e30c2a)) (q (w 0x4744f6882d0985 0x38c30a81e519be 0x183c00c81e309ea 0x38e2a783f28033) (w 0x1cca0ddc2f10375 0x19020f2c7310b46 0xb1c1a4461f836e 0x1b1431a88668d47))) (q (q (w 0x5e40bb86cc8d6b 0x54c07889c50f93 0x5141e3814b0ede 0x1054247476f82a6) (w 0x185421c89ac901f 0x54c684805b09b6 0x1dbc4158409188e 0x29c2416c01909ea)) (q (w 0x346be492f82ce 0x1cca4f6c76f188e 0x1cdc26f821b12fe 0x25bc41689ed02ce) (w 0x35dc2d38c4703c6 0x643b788c70126 0x35f4623482d8c1e 0x2b401e8c70918f))))) (q (q (q (q (w 0x16c038804f09b6 0x231c027c28104ae 0x342427a882b188e 0x640a9882d0ede) (w 0x325c497425783c6 0x95e00c876f04ae 0x7941de807f1321 0x13d4415816704ae)) (q (w 0x95e00c882d0ede 0x95c21b82a50189 0x13c20480eb018e 0x3424416815303c6) (w 0x1dbc62384f51056 0xecc4b040198032 0x78e20a8cc6809f 0x5212bc40b0a09))) (q (q (w 0x13cc3da42a590d6 0xed44d044db8e66 0x231e04481508edf 0x2a9c376492f81fe) (w 0x14441b38b2a92ff 0x1cc426d84f30e6e 0x1c56c806b09e6 0x184c307899f125e)) (q (w 0x22c613894e93db 0x27b600389ed039a 0x27dc28283fd0a39 0x54c5c386ed031a) (w 0xd046974a71802a 0x27dc5bd8b4a954f 0xff4209851c9557 0x13cc5384af98a0a)))) (q (q (q (w 0x34ec553859a94e3 0x232400a836714e2 0x13cc45b873504d6 0x27b430484f30e62) (w 0x543098ce30c1e 0x2aac57c4aa7925e 0x54671836719b6 0x184c3d9872b116e)) (q (w 0x1edc304892f1192 0x11dc1004aa7954e 0x182432b865b06ce 0x11de00a8a230766) (w 0x136c279873111a6 0x11da32bc6130c1e 0x195c49c87b30a22 0x183c26d82d5154e))) (q (q (w 0x25e223bc92f0c26 0x1904148833d164e 0x136e60f83670c8e 0x184c671860f0c12) (w 0x27b40e68a89002a 0xcf4695465788ee 0x195c467827f0016 0x22c544825f040e)) (q (w 0x18243078477039a 0x102c5a1447793da 0x5423b83bd143e 0x195e0e688b088ef) (w 0x97c13081ef1ad5 0x11de30a84768cb7 0x52469c08d169d 0x13cc350492d925a))))))) (q (q (q (q (q (q (w 0x13cc39846a190a2 0x13cc39a49798f66 0x25fc15249ed8f6e 0x151c1b38a710636) (w 0x5421486511192 0x27b427988b704d6 0x288e150874092ff 0x11dc350897f00d6)) (q (w 0x25fe4bc860f0c12 0x281a3a7c3010e9d 0x116c4a788a70bfe 0x22241f684310196) (w 0x1d3c37689f70a0a 0x23242a380150852 0xd9c26289ed0c12 0x1a844bf897909e6))) (q (q (w 0x136c19540cb88ee 0x182400a84290542 0x136c065806a89b7 0x32e23b86a10c1e) (w 0x32c1de83670989 0x131426884388197 0xefc26dc015098e 0x1854065860f001a)) (q (w 0x8fc4d189e48197 0x8fe26a8a7f036a 0x10a426a8a7f14c2 0x22845a7474f802a) (w 0x11dc483851d011a 0x32c15281850306 0x183c3a7850507fa 0x1a9228ec01509aa)))) (q (q (q (w 0x60c23b851d120e 0x14144448801054a 0x5426a860f0e9e 0x200435d86af0196) (w 0x11dc3a785051112 0x135434386150c1e 0x1312065c609002a 0x183c26d42a587b2)) (q (w 0xf6623b86a1077e 0x26c4728aed11f9 0x4226dc3f91172 0x26b460e80bd0ee2) (w 0x1840c789190442 0xe3c1fc84db00fe 0x27dc30e860f047e 0x135410085091342))) (q (q (w 0x54208875108ee 0xf661ec800d0196 0x127424a849b11f9 0x98c5f344db8822) (w 0xf6630a83d88a3b 0x23940ec890105dd 0x2bb421c80c30976 0xfe458781470986)) (q (w 0x14244fb838f047e 0x135430482010526 0x183c671841108ee 0x1854065801507b2) (w 0x7661dd84c48197 0x32a11fc4350985 0xed44a440cb8c26 0x130423683f287b3))))) (q (q (q (q (w 0x54282801507b2 0x1c94279877c88db 0x7545e744778196 0xeac1cf88e507f2) (w 0x1d3c26184490976 0x27dc4d08a5f0a36 0x5423684290196 0x130a214c0150a0a)) (q (w 0x542148889085a 0x1b7427986d088db 0x1dc6302896e89e7 0x27b423b82f90e89) (w 0x54c464841309e6 0x1044236874f10d6 0x29d2236c0150852 0x1014236874594be))) (q (q (w 0x5421484110816 0x11b61db89488853 0x21b42b2858d1291 0x1d3e100849b08da) (w 0x11da453c60d0851 0x2cf4124447785f2 0x22e627f88868493 0x13cc0a988f3116d)) (q (w 0x22c42686a089e7 0x239440b809b09e6 0x142423b88fd073e 0x229c30586871192) (w 0x13ce00a85050852 0x13cc4f684771105 0x1204305897915da 0x232400a84290a0a)))) (q (q (q (w 0x24ec4444477914e 0x1a8620884f3880a 0x180c214801508ee 0x10a61b38a5f0852) (w 0x299223bc16d0d99 0x10cc48648838202 0x10ce24a84d31292 0x2832453c9630029)) (q (w 0x5cc36740f381e6 0x11dc37548b782d2 0x1b940b9870288ef 0x11b623684729193) (w 0x541ec89050989 0x2dd40a84473914e 0x12ec2248b2891e7 0x5426a85090306))) (q (q (w 0x11ce49684730852 0x2d2a482c1831a81 0x126c453490782a6 0x102453c01508e6) (w 0x1062e483b103e2 0x2d5a486c4bf0a09 0x205c04484c3086e 0xd9c3438505073e)) (q (w 0x6140a9847306ea 0x542148183045a 0x2394556492d8196 0x197c328854303aa) (w 0x60c116818502a6 0x146c1d580cb002a 0x10a41ba839f102e 0xe7c4f08b0f0c2e)))))) (q (q (q (q (q (w 0x11cc49683670a0a 0x32c00a8429114e 0x10a611683648197 0x32c23989cd0029) (w 0x8840d88b168197 0x1dbc2624473929e 0x32c00a83670a0a 0x194624f85068197)) (q (w 0x2c0232fc1830a0d 0x113459448a78426 0x24ee1bc8887125b 0x102c208840506ce) (w 0x26d2065c0cb002a 0xf7c4e8436781ba 0x25e62058a74880b 0x3524bfc101118d))) (q (q (w 0x268e09081270592 0x5600a8d650195 0x1c42065c8b708ed 0x198223bc6f502d2) (w 0x30ac2e34661802a 0x1de44be8794916f 0x58c0ac86ce939b 0x274617b88ca8d9f)) (q (w 0x58437d815d0e59 0x5860b387c082bb 0x1b8a4f6c15f0df5 0x5427d4a0782f2) (w 0x29860b0873289f7 0x1c02532c15f0dd5 0x5427c4a7182ee 0x2a9e00a8bf689f3)))) (q (q (q (w 0x2176539817f10b9 0x1b7a503ca070f81 0x1f263e486fb02e6 0x334a555c17710c9) (w 0x347c3624af9802a 0x2cae13b86e09607 0x142a532c15914c9 0x1f0259ec41f031a)) (q (w 0x5643964a7194e2 0x2a125abcc470e2a 0xccc6674b5d8b16 0x2e1e24d887496f7) (w 0x1c225dac2f91841 0x299653286ed02d2 0x1b5a531c34f14c5 0x1b2a5e7c6e1037e))) (q (q (w 0xc9c192829f040e 0x2f9e418874097ab 0x2fde02d805d043d 0x32b2614c2631195) (w 0x8b466c4c2b84fe 0x31c668f86ee98ab 0xc9a663c2130345 0x334e1b08ccf865a)) (q (w 0x33663ea81bf0f0d 0x337e20f81850a15 0x1882678c2771195 0x5b4368419d833a) (w 0x5c43e14d078e12 0x207c3e14d278e36 0x1f1c0b387389a5f 0x1dfc0b387249a77))))) (q (q (q (q (w 0x354603b802e9a8f 0x35ae2c583dd0ac9 0x118a367c6cf1a0d 0x5427e4463802a) (w 0x13de00a84f689fb 0x11aa234c01508d1 0x54233446b802a 0x119600a846488cf)) (q (w 0x242a417c015105d 0x54049490b802a 0x31a600a8c688127 0x2752101c0150405) (w 0x544f849d5802a 0x341e00a8d3c93e3 0x62416c0151059 0x542d84019802a))) (q (q (w 0x5600a8a328b63 0xb9c0d2802304c1 0x18143eb4a338542 0x31e412487249a7b) (w 0x31e606e84668493 0x1274208876f15a5 0x35ce21384628edf 0x11a26bac0dd08d1)) (q (w 0x109c2334d7b86f6 0x252e0df894a9afb 0x76013801d0761 0x9612e802503b5) (w 0x2c7612c8b1d04b9 0x24a657ccaf0db9 0x132427d4a0d941a 0x361602d813a9aff)))) (q (q (q (w 0x28826c3c32d14c5 0x5cc3fb4417882e 0x362e1ef86469443 0xfe26c6c15306c5) (w 0x184c3c44d8f80e6 0x364e188850a9b23 0x1c726cac3fd09f5 0x2f40a04d9797da)) (q (w 0x366e1fe84fc9b33 0x165c5c74d9d8b92 0x2c862cb8b209b3f 0x21826d0c17d0295) (w 0x1bc35648618992 0xff427b4da380ea 0x59c0a5873689ef 0x347c3564da582a6))) (q (q (w 0x1b9c6d280e901de 0x5e439b87050e3a 0x36960b3817702e2 0x369e07780e90d59) (w 0x1422050c0a10285 0x13a428441438622 0x5b459e86e69b53 0x13a443a871d095e)) (q (w 0x32ca6d5cda50f8a 0x19bc2834cb380e6 0x36943e2866f8a12 0x1dd26d5c1531b56) (w 0x1cda6d6c34f196a 0x5cc373815f0bae 0x21722ebcdab0e0a 0x1f8421182930622))))))))) (q (q (q (q (q (q (q (q (w 0x98c2eb877504d6 0x36943e2815f0e6e 0x5a438e81730dce 0x1dca2ebcdab0e0a) (w 0xc041af85b7065a 0x268433585a10fca 0x1f841fe8bd908a6 0x13a414985090a0e)) (q (w 0x57c39b8dad02a6 0x1b9c6d287c51436 0x1c140b4871d02e6 0x32fc04947739b56) (w 0x36b40a985d70ee6 0x5cc37381690e3a 0x36ac382815f0e6e 0x29ca2ebcda50f8a))) (q (q (w 0x2db23b9c50719be 0x261c47a485d877a 0x261e18086590c9a 0x297632c864d14b9) (w 0x1124f8c34f13e1 0x35243304045875a 0x369630287e499bf 0x18443dc8dab890e)) (q (w 0x36be30887b89b5b 0x16844f84db1890e 0xe941cf89e093e3 0x32642d0819e9b67) (w 0x316c5e3419f828a 0x25040a84bc7971e 0x30dc61882609283 0x23430982ed01fe)))) (q (q (q (w 0x32660e686b685db 0x36d654480850349 0x982691cd2304c1 0xb9c62d825906ba) (w 0xba4544435d8426 0xcaa62dc2a1034a 0x2ec400742e385c6 0x27926dbc21311aa)) (q (w 0x1d1a4dcc4d51372 0xb1c3224db9852a 0x36f65b584389b77 0x76c00f8b170761) (w 0x3c0058c449b7f 0x2ac02883e6988b 0xa046294dc187ee 0x37163368c7a9b87))) (q (q (w 0x371e336866b0f85 0x1efc3e28c730efd 0x37260498c738cda 0x22d465084db1459) (w 0x1e726e5c6110c0e 0x28b46504dcd8cce 0x2146184dcf916a 0x87610e8221000e)) (q (w 0x87c51880071861 0x374633687be9863 0x1dfa6e9c66d0f81 0x19b43e28dd59b72) (w 0x31cc19388629baf 0x31ce17886090c06 0x1722012c02504b1 0x37126ecc55b03de))))) (q (q (q (q (w 0x1f126edcb21058e 0x15c42888ddd8cda 0x7fc6e8864f0c9a 0x377e04988631ba6) (w 0x191c14b8b211b89 0x378e4ce857c9bc3 0x1414671840b0e89 0x372c3028dc709aa)) (q (w 0x2f946e447459b9e 0x2f96178865310c6 0x2ca43a08431152d 0x28545a183ed04be) (w 0xb1c6e281e917ca 0x18242dd85bf0c5e 0x19146e586050c06 0xddc1ba8a77158a))) (q (q (w 0x28b46e785fb1316 0x37643174b438e8a 0x9242354be58ab6 0x37261fc814d06f6) (w 0x16f410e8b1d1bbd 0x376c6e2862f156a 0x262c2c28b4317ca 0x17ec53b8645158a)) (q (w 0x1824329837506ee 0x373c6e586030c0a 0x18ba5a1c745145a 0x37966478ddf860e) (w 0x37946e28dd916cd 0x6546e44b678b92 0x2d9c02083f11b7a 0x10e405e80090182)))) (q (q (q (w 0x326c30484c3084e 0x2e242cb85590a9e 0x180c26283b506f2 0x373c5168b431b96) (w 0x7446741958e8a 0x14c0428058803b 0x375c4314053877e 0x1824491856310be)) (q (w 0xbc431f86031936 0xa1c02981af0c5e 0x137c26e80650b92 0x18e45f28dc51b96) (w 0x156400e8b890b2e 0x654448840d1b9e 0x253a42fc745145a 0x14c42f83f1123a))) (q (q (w 0x36fc14383070082 0x1945f2862f1b8a 0x18e42c585c9003a 0x2e2420685590b2e) (w 0x65444884dd09be 0x18243028745145a 0x12b46e340419b9e 0x1c2c62140539942)) (q (w 0xa1c0d981ab164e 0x63c61a808d0986 0x165c1ba881711ca 0x278402983ab0b86) (w 0xe9428484ad073e 0x19602084af09aa 0x5020cac6670fbd 0x34c6358dcd0686)))))) (q (q (q (q (q (w 0xa1c04781b30012 0x19c13186530126 0x1d163338c4881a7 0x6bc42fcd990985) (w 0x9fc0458745068a 0x1944ac819501a6 0x239425684d5095e 0xe7c4f08375102e)) (q (w 0x170c2cb83db077e 0x10402983a50756 0x18145348dd080cb 0x1614327864d1bba) (w 0xe7c4f08dd30766 0xe942e18065116a 0x180c02083ab00a6 0x376a032c065116a))) (q (q (w 0x38a069c8b51bb2 0xdd41cf805300ca 0x2c2402040538082 0x263a020c3b500a6) (w 0x1cd2020c04100a6 0x19ac38140538cd6 0x263e33587b680cb 0x28ac1bd83b507e5)) (q (w 0x105c0298065131e 0x1414240849d1342 0x104284818d030a 0x12ec04d8d1680a7) (w 0xdcc1bb85950b8e 0x105e437861a80cb 0xe7c30dc09b102d 0x24a2ccc3790b32)))) (q (q (q (w 0xf9c1d985731b86 0x37342c281e30982 0x114c2248645067a 0x105c2cb87450b32) (w 0x114032861d032a 0x32f40298ca1134a 0x6340c585050ca6 0x1412022c0410a12)) (q (w 0x186c472405395da 0x136c02984bb073e 0x14240c685051942 0xde2029c0450082) (w 0x127425684a719c6 0x116282804500a6 0x193c326849712d5 0x377428885950b0a))) (q (q (w 0x37442c58dd30c06 0x371c5588de10c0a 0x14e02288b50082 0x1e46e0802107f1) (w 0x116c52a8431035e 0x16f43038379144e 0x1814029862f0ab2 0x19140698345059a)) (q (w 0x165c2ca8dc5191e 0x22d46e38ab11bc2 0x371a010c041008a 0x11602084150826) (w 0x18bc0498c3118e5 0x20f431f86390502 0x2e2420d86050b92 0x194c44884d90ab2))))) (q (q (q (q (w 0x371c45a80450082 0x22d430380450042 0x31ac190886280a7 0x19c03c8a31035e) (w 0x374c1cf88171b1e 0x16542c5863f06f2 0x114420d8dc504c6 0xa0404988b51562)) (q (w 0x11401080530622 0x2bbc3298dc70082 0x11445a8dc700a6 0x86022802109aa) (w 0x11d2020cc61043d 0x2492022c5e9133e 0x62c283405389ca 0xb1c4f2406589d2))) (q (q (w 0x5fc28340d38bfa 0x15c5e0419589d2 0x17ec52041e3801a 0xf9e26a82b48643) (w 0x172220bcbcb1729 0x36ec317441b8ab2 0x162c2dd8b550bfa 0x125e3f4862e88eb)) (q (w 0x17f42828645058e 0x12b641489cc894f 0x1982260cc670cc1 0x24c633832719f2) (w 0x2c742608c6889b7 0x15ce448864489cb 0x27b22ccc0211195 0x186e0a98d0910d6)))) (q (q (q (w 0x18bc31d83270959 0x23403e80931202 0x12b61318067115e 0x44450863917c9) (w 0x22340df8b448e8b 0x1fa635686a50d8a 0x2c1bc85fb17c9 0x1fa40494829919e)) (q (w 0x1d144148b4f119a 0xfe41fb837b077e 0x181c3a886090c06 0x9a44be47458b16) (w 0x1fa6352888d0026 0x442ad84ad0b91 0x1f40498c310fd2 0x22bc04680830112))) (q (q (w 0x181c304874500ce 0x20023a2c58b0c0a 0xd923f4c3791122 0x884256814d02a6) (w 0x98c178891d104a 0x1fa42ac85c90c5e 0x1d443048021035e 0x17f42c586050c0e)) (q (w 0x20c66244ad8e8a 0xfe401581508e8b 0x12b63a284ad0112 0x13923a2cb8914ed) (w 0x88467c862f0b7a 0x840058ab5058e 0x2f94322889f0b16 0x116a272c5970bf6))))))) (q (q (q (q (q (q (w 0xb3616681af0862 0xf0422dc6310cc1 0xb345c7801116aa 0x17ec3228be509ca) (w 0x289c1bc8891077e 0x227c2c586030042 0x1d443a285970c12 0x6ec63d44e58c0e)) (q (w 0xcb431d8be50c5e 0x116c36248018b2e 0x227c01083c10d5a 0x9fc61884da904b) (w 0x1a1c40088250022 0x181c51686030042 0x784304889f0b16 0x18ba26dc5c90b2e))) (q (q (w 0x137c31c8b5714de 0x227c516802109b6 0x136e2e482630c12 0xbc4183861b0b31) (w 0x98c26d85fd0c5e 0x13942ac801d0b92 0x1d142cb84ad03c2 0x12b630286070ea2)) (q (w 0x180c2d1845b0d59 0x2c007801118fe 0x29dc2cb863f08ea 0x12b4203840d0042) (w 0xf7222dcc970c0a 0x31ea23ac40d0b2e 0xff4010847509f6 0x116c20a84111056)))) (q (q (q (w 0x10342b9445b895a 0xd8223ac54f0bf6 0x8433044db8042 0xbc44aa847489cb) (w 0x156c2a785fb0c5e 0x1044415802108b6 0x116e64b84ad082a 0xb1c31785bb14ed)) (q (w 0x15cc2fe8407081a 0x12b4206845b0bfa 0x104441584da88b7 0xbc41968c97082a) (w 0x13244ed8645092e 0x13ea22dc4ad08b6 0x16ee1fe84758042 0x1f0230dc40d1121))) (q (q (w 0x162c1ee48018b46 0x20a64ed8644904b 0x2a5c272832b19f1 0x202463384070fd2) (w 0x181c61886031052 0x276c3208597048a 0x1fa630d840d0c12 0x105a431c8090125)) (q (w 0x18ac32085970b7e 0x2344ed8497058e 0x1fa44ed898a882f 0x186c414841710c6) (w 0x8426044178c12 0x12b420b845a8c37 0x57c60d44178c0a 0x1fa610a8cd2895b))))) (q (q (q (q (w 0x321a414c2f90a3d 0xbec39e489f84ee 0x8464b8660915f 0x233620a85c6916b) (w 0x1a3a480c60f19b9 0x96458f853914f2 0x1caa29cc21519a2 0x25ae0a98cdb1666)) (q (w 0xa4a4c7cc0110a1 0x1ebc39584231b26 0x54c0bb815f134b 0x347c6c48850939b) (w 0x336c39549e59752 0x273437c89e513db 0x5c40ac89a4939b 0x26960a989cd0e26))) (q (q (w 0x277c5d489d310a1 0x5c40ac87af0e56 0x138c19d896a939b 0x1caa4b5c06b134a) (w 0x5dc0b386f913ca 0x273437c49a58f5e 0x25ac38989cd82d2 0x29061968c5492d7)) (q (w 0x9ac4288d210ed2 0x1da403a8b6f1342 0x274c6d08a1b0ee6 0x54c65a8521161a) (w 0x1ac010896b0f6e 0x26944f689cd0e26 0x1eba3b9c9cd0e26 0x25ae3b986dd02f2)))) (q (q (q (w 0x1caa4d2c1530d51 0x1dcc36e89a502c6 0x244e3b986dd1226 0x26965fc8a731545) (w 0x2dfc65181151319 0x1cac452814b10a2 0x5b40b186f90e26 0x1b744b5891302e6)) (q (w 0x265208ac1530ee6 0x3d442c477382f6 0x12845ac4859806e 0x8ac15983389227) (w 0x263640f87b692d7 0xd824cac33f19cd 0x35c4ae88cb12d6 0x1ec4094812105e2))) (q (q (w 0xc3c3be81150e92 0x840ee8bd1025a 0x26320eec72b0236 0x1da43dd896b86a6) (w 0x1c418481ef0162 0x4340d5812700b6 0x31c068877d022a 0x26360c3803b03ba)) (q (w 0x25ac05883b11675 0xc240f781f50f76 0x8c0138769024e 0x774068898d00ee) (w 0xec0c3877d022a 0x7762aa85c8804f 0x45427c84c91621 0x61c02681ab018e)))))) (q (q (q (q (q (w 0x46c01085210f5e 0x329c01380790902 0xec29087af030e 0x7d639580270902) (w 0x6ac4b5c0c70275 0x27c27c8cb30992 0x120403c81f5012e 0x1ebc0c38115004e)) (q (w 0x9e010803b0a42 0xff4054805f1225 0x61c5e8811509fa 0x8401d85210f5e) (w 0x2eea04bc263004e 0x2d2c196888f0c06 0x8408d811514c6 0x25c09480c7013f))) (q (q (w 0x61c13e81ef0ed2 0x2ba04bc03b0366 0x61c04b81f598b2 0x1cac01d85210f5e) (w 0x138c0fa4097804e 0x1ebc0c380970f6e 0x1cac01d81b30a42 0x35fc09e4097804e)) (q (w 0x2bc1fe8361065a 0x45409482f103de 0x14843d7818717a2 0x120401380210076) (w 0xe740174129812e 0x16c02f81ab06f2 0x44c0f781e9014e 0x31c068803b030e)))) (q (q (q (w 0x7e402f89c28227 0x27c3b441e9814e 0x43401481e904fa 0xd4c3db8113024e) (w 0x9c01d81b3030e 0x31c06880970902 0xac1d8409f8252 0x17c09381ab06f2)) (q (w 0x2a40f781f300b6 0x344063809f015e 0x9c04b84810252 0x9e3b9803b030e) (w 0x2a204bcaa7181d 0xde401e809f9032 0x2144106805907ae 0x4e409f80d1018e))) (q (q (w 0x46c013899500ba 0x16c4c74059830e 0x61c34780cf0272 0x16408d8027132a) (w 0xff461480ae80b3 0x1cac08a82f109f6 0x1eec33284c913ca 0xd402e868f182e)) (q (w 0x4e409e83e500b2 0x46c0138995030e 0x199404b85210f5e 0x1743478c170f76) (w 0x45409e813907ca 0x46c01389950f5e 0x16401a81870a42 0x1a3c02e809e812f))))) (q (q (q (q (w 0x9c04b80d1019e 0x16602c8035030e 0xb7c11581df0671 0x84447836506c2) (w 0x25434782b1182e 0x4f409c83e500ba 0x35c011810d018e 0x1df408a87490f62)) (q (w 0x61c5e8812d061e 0x46c013899513ca 0x8427c409780b2 0x2540908481013f) (w 0x45409e81390992 0x265429087af030e 0x25c02c811b004e 0x1e45de8850812b))) (q (q (w 0x265402c8095018e 0x352013c11b004e 0x2b9c37c405988ae 0x87c51888f2812b) (w 0x44e20184fa812f 0x2772094c5eb1929 0x22145df4139865a 0x7a613584ac830f)) (q (w 0x53204ac1150129 0x35fc34341f58302 0x100c0a880ef10a2 0x25457f81f50dba) (w 0x19c3b4877d022a 0x223c5a540958cd2 0x19a408a8364873b 0x113c56e43d784d6)))) (q (q (q (w 0x12843f7881912da 0x15241de845f12e6 0xf9467d866087cb 0x1be429285a10b9a) (w 0xf5c44781ed03d2 0x19a4033877d1786 0x1da404a872b195e 0x7b660d86f8812b)) (q (w 0x7b41ebc18310e1 0x9ac0108115195e 0x4540fa81ec87cb 0x142c258839c83db) (w 0x7a437c8413031a 0x9ac1f281ed0e56 0x19c04a87af0042 0x2563b4877d022a))) (q (q (w 0x1da43be826b12f9 0x16844e34095812a 0x7b62d088dc83d3 0x2c8a0fac1151695) (w 0x20641fb83f9076a 0x115e06182ac87cb 0x1da408a86050739 0x2cf204ac0950f66)) (q (w 0x138e43a839d895e 0x7d43b4454991ee 0x198204ac09505e2 0x9c40ce41f59786) (w 0x1eec2a3836504ea 0x1ee408a80b50c06 0x61e2a38186816b 0xb6c16f80b50f65)))))))) (q (q (q (q (q (q (q (w 0xc3c3d9859f0cc2 0x24dc1038186816b 0xd8419685ab19a6 0x240405a41878fd2) (w 0x46c3be87b90c16 0x1d4205acc050042 0x97413c8b770392 0x2ad4658807f04be)) (q (w 0x13f426486dd07fa 0x12843d784f91216 0x25408a84810962 0x17ac215419d8236) (w 0x29d444389210722 0x13141de87b519f6 0x16ac3cf87b110ee 0x132426584cd0b9a))) (q (q (w 0x223c3be80b505f2 0x24c41bd8b4484e3 0xb6e22f83f90f6a 0xb6a215c59d0cc1) (w 0x44c1fe86dd00fe 0x4543d7827109f6 0x1df417c8021012a 0x1982138c713016a)) (q (w 0x17ec44442db8b3e 0xcb426a85050c8a 0x152436e827706c6 0x674602811504e2) (w 0x223c3be82f70df2 0x6245bf42718042 0x100c55b85b6899b 0xce411784cd0f5e)))) (q (q (q (w 0x9c36e827706c6 0x1be40ce8271025a 0xbdc17c82f505e6 0x4543a487b1111e) (w 0x8408d830f0efa 0x33ec2154027980a 0x9c08a87e90f6a 0x8460280b50b9a)) (q (w 0x2a22013c11b012a 0x6d42d740b583a2 0x167460284e4825b 0x1ecc66e8186833b) (w 0x6743188cfb0c16 0x8408d8095022a 0x1d420c3c569180a 0x676320888707be))) (q (q (w 0x301401081151279 0x46c10a825904c6 0x61c3da80270372 0xfbc2a14027812a) (w 0x72404ac25f0b92 0x61e3478cd10aaa 0x9c619e89fd0c85 0x25ea19cc115190d)) (q (w 0xce43be43ef842a 0xb2e1658b9a8673 0x1edc47d891d030d 0xb4a266c11b004e) (w 0xcf414e85ff019a 0x17142a78597030e 0x74429d88510b92 0xcf460040cd91b6))))) (q (q (q (q (w 0x22c0c3885105a7 0x33412c825f040e 0x1edc30c88db099a 0xce4131811b004e) (w 0x15c42c28500819b 0xd84669832d03f6 0x3343d98ceb0a22 0xce41318c05111e)) (q (w 0x1ee408a86190042 0x1edc1f78cfb0f6a 0x1712066c11b004e 0x15c42c28bf10632) (w 0x1be20c3c1fb040e 0x165431d831998de 0x334c5d385c505ee 0x61c1938025163a))) (q (q (w 0x301408d877d022a 0x61e01387b70042 0xbdc2ca85bd0631 0xd942fe8bf105e2) (w 0x14440c3826319a2 0x45408d87b319d6 0x301401087b50efa 0x1eec30280270f6e)) (q (w 0x1ee41f78cfb019a 0x33601387b70236 0x9c20c3c1891349 0x25bc29c82150b16) (w 0x1edc08d80cd0a36 0x841b140cd804e 0x33d419682630633 0x9c45d5868f064e)))) (q (q (q (w 0x25bc0668bc3022a 0x1edc28d858b0236 0xa1c5ae4271804e 0x223c52683dd06a6) (w 0x2f0c08a868f0bfa 0x190c32384550042 0xce601387b70b16 0x6cc2c586051735)) (q (w 0x454495851b12de 0xce21eec2630042 0xce608d868f067a 0x2f0c19c83dd19e9) (w 0x25bc01387b7019a 0x146c08d8271041e 0xce617c89ee84e3 0x125a1eec9030db9))) (q (q (w 0x125e2fd8645152a 0x1ed20fac0cd03e9 0x1da40fa85a5077a 0x16943da8841019a) (w 0x1da401387b703ea 0x33ea066c271019a 0x9c3db80cd09e2 0x7541fc40cd84e2)) (q (w 0x169433041d58a86 0x33601080cc83eb 0x32b2138c1b317a9 0x84c42884cd8116) (w 0x9c43478cd1064e 0x1edc08d80cd1526 0x4546654271804e 0xcb46028021019a)))))) (q (q (q (q (q (w 0x4544aa427184e2 0x29341a983dc8a03 0xd4c2e443dd822a 0x240c1b286dd04c6) (w 0x16541bc855d0a73 0x17dc3dd888f07ba 0x1edc3be81150bea 0x301401080cd004e)) (q (w 0x14e22b8c2710ed2 0xf8c1bc855d022a 0x13643b486430c8a 0x173449b82f90c8a) (w 0x3340108c050a02 0x33743be80270f6e 0x9c4066868f0ae2 0x9c414f837084e3))) (q (q (w 0xf72138c11b019a 0x17dc3b487bb111e 0x165c5658b97178a 0x1edc3be82710682) (w 0x8408d80cd004e 0x169c40e4027980a 0xcec5ca40cd83f6 0x26c0c7411b867e)) (q (w 0xde44728c35119e 0x213425e888d0eaa 0x198468086310f12 0x1a1c533811913ee) (w 0x135451685950a12 0x46620887850042 0x273c1d5860b11f9 0x170c26a8a2d14fe)))) (q (q (q (w 0x1a7a08cc4110232 0x1e0a138c483090a 0x1dfa19dc6631072 0x35ec01343dd89f2) (w 0x140c1ee44838c22 0x54c50e848307f2 0x5440a680d71832 0x181401086110992)) (q (w 0x84404866087bb 0x23430587890c62 0xf743c288550b4a 0x1dfc44984f887bb) (w 0x5345ba81530306 0x13241ee805502a2 0x2d021eec0210c22 0x120e35b82b90052))) (q (q (w 0x80225ec25107f1 0x269c44645019292 0x140e306810101fa 0x84c4d3860b11d9) (w 0x15c631e84c28a73 0x16be30185ab808a 0x1e0c33885a3009d 0x1e24318832b03f6)) (q (w 0x2d0444680c10b5e 0x120c3c285031806 0x13e44c808d0a72 0x130c281c3dd1321) (w 0x120c44680c1009e 0x13e04688990a72 0x16be2e08bfd0515 0x17d6305851b0a85))))) (q (q (q (q (w 0x168c3c4863112c1 0x25d45ea45fb8f06 0x180c08c827f032e 0x1dfc52188888233) (w 0x8b408c87871402 0x1e0c2fd86030f16 0x1e140db85af0bea 0xecc37988990906)) (q (w 0x2340a680a507f6 0x840a984288233 0x1dfc19088888907 0x54c010848307a2) (w 0xff413186f3004e 0x1de44a785770696 0xfec11881fb0232 0xac5ed8c3b1512))) (q (q (w 0x534454810101de 0x466003808d1132 0x2c02118c02115f1 0x275a190c08d160a) (w 0x9c0c1877f1126 0x35c23e8b1b043a 0x3450b82091146 0x2341bd832108e6)) (q (w 0x76a104c119009e 0x253c0d888a10a06 0xfec02b8221111a 0x464027808d0412) (w 0x22341ee88a083b7 0xfec0ed8b01077e 0x76e08c808d0412 0x464046832112e5)))) (q (q (q (w 0x9dc5a9420983b6 0x1b5c38787870042 0x1de40c2817f0822 0xf7601084fc8643) (w 0xc843bf8a3b02a6 0x2341fe8899029a 0x82410b888d009e 0x76c22f811903b6)) (q (w 0x15c46c404f811a 0x76e2c582908233 0x10ca104cc6b0fb5 0x5644c143218936) (w 0x28d2219c145192e 0xd046774473839a 0x11ce0e28473067a 0x1b9223ec4190cc1))) (q (q (w 0x349c0b687351066 0xcaa241c71b02b2 0x185469142e985d2 0x84c00684730c1e) (w 0x2e9c11c8cee8a07 0x325a2d7c2c704b2 0x2e7417745fb9132 0x96418f830c8d1f)) (q (w 0x22c35b469f9156 0x58c1b146dd98ca 0xc7c13080870e6a 0x9f437286dd065a) (w 0x1a7e0d8869f04c6 0x8e411e857d18c9 0x1a7c677820704b2 0x183c309896f0c12))))))) (q (q (q (q (w 0x1abc14d85fb08e6 0x8f601085030542 0x8f417785af0d1d 0xd0c241450388e6) (w 0x17ec196802106c2 0x8f423982ef05e2 0x120c597830c8907 0x18242818215040e)) (q (w 0x11cc307823d05de 0x1cd40b18842847b 0x98c04086e50042 0x98412c8a3300e2) (w 0x8f4196832b05ce 0x184c23e4071864e 0x184c20c88b485cf 0x1f8431882131a4a))) (q (q (w 0x8543ed823d0c1e 0xbe43ce407180e2 0x1e2440f87e4847b 0x111410c8a9888e7) (w 0x17742b88324888b 0x165c46f44838bbe 0x9fc58f45038362 0x177e2468d748b5f)) (q (w 0x13e22fdc61d082d 0x2d1c38e468f890e 0x365c3e2469f8e0a 0x90432346dd89be) (w 0x1c4e17c8da48df3 0xd823a4c0e51b5d 0x1c4c1b247738e26 0x1df6072846a8e27)))) (q (q (q (w 0x153c44885f31315 0x13403147af881a 0x13601d80af0162 0x642057c9990af5) (w 0x18c05680ab007a 0x2ae26a84df1122 0xd8a056c3bd062d 0x25ec3f04191918a)) (q (w 0x1f5c4b78d490b3e 0x1ec642e8cf8862f 0x207661681f31079 0x96a419c26b0b6d) (w 0x2f4092425b838e 0xc2430384390182 0xdd41b9803f0942 0x21560bf89ca807f))) (q (q (w 0xc043c486090fc9 0x9740f386b6910b 0x31042dc41e7842a 0x6d40d98bc6911f) (w 0x22a65ae88249127 0x2d435648d9985a 0x23b617b89b091bf 0x47c09183ad123d)) (q (w 0x195432c8130875b 0x4c6135864d1b0e 0x134e25484af09a5 0x173e32685cf12c9) (w 0x282479cd2102a1 0x164463740a1814a 0x2961838bf10bfa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,122406174417886809864421391),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,909797499983298592),(12,74961887142613322904313953),(13,18278994567687247880379334151190937671),(14,8892375597402769924231),(16,129),(18,8486322025807343861928),(19,14362787926),(24,10603716638),(31,9187568535829147361433),(32,8929278091647650201771),(33,1049431081818857606),(34,74962403921718345767469234),(37,6044430440735662447284741625708582),(38,4219246330294658387534535309074577),(39,100067303481398),(41,1117025764669923533),(44,995394484165582994),(50,123709554925713),(53,14362820694),(54,133605428469948),(56,1080966727188471920),(73,11677450286),(74,72846340961487379557114022),(75,579420622632305915048553078936),(79,53332488683552),(80,66498631664601462463430801),(82,9187537022175688433817),(85,4482927567125072710852741300338826),(86,15772434571),(87,581900130225998084411711160368),(90,127005338452103),(92,534854176828936409132123234440),(101,85772108693537),(102,6309250378058837655599),(105,136904298668213),(111,117570471175457090184601610),(113,132505379881158),(118,7933045819780329840787),(121,968370137823649937),(124,14765433011),(131,963870386419859607),(133,436896998114123801),(137,4722875442960026304529),(138,14362001441),(139,1089999762885664792),(140,968367938800304267),(141,6973711529761297465501),(142,74962330049162661013184601),(148,1103448435669532728),(150,1121528264315601077),(151,9135411188751258165245873797788206449078548275226),(152,56523849661879034245808142),(155,121508719665298),(156,103912103673888),(161,8892344072755133939872),(174,1008893188151312417),(176,1053965465220816927),(186,8486186877131357364311),(195,132506251927705),(200,599219199820696807733807415328),(202,123709554942109),(204,14352026281799475060742),(205,247605539200129040543652315146),(206,9003092100539127398614),(207,508932599234945041),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(219,130307833077937),(221,101711335620639),(225,1468229558448218118),(234,70126220951338424229871793),(235,1035927981531660455),(236,14765629579),(237,9150675064176684794068),(238,1085494517749383337),(240,1121528809910419486),(241,8929138465216331677835),(242,1053968767246000158),(243,1058448728514699406),(244,4169243409676329164814),(246,4169180359281546092558),(250,576527829693874223),(254,74962330094197556970348682),(256,132506252443864),(257,70375925309487),(258,10994736881380184383498),(260,72544182757539843632652302),(269,74962330125735402235445422),(270,8634112172070593200299),(271,1053937981860438154),(272,1053944578930204810),(274,9530122311),(278,136351656902713),(280,8188182587),(286,1116994966062047287),(287,14765711507),(289,8707655931444491026493),(292,963870386419859479),(299,123709823844553),(301,6494042137350382928007),(310,4169459582458443063313),(312,123314123386405015691821122),(316,842269349196734606),(324,8670811988390866665606),(327,1085491220019675281),(328,1117025764334338260),(329,1085491220019667089),(331,15839494325),(332,11289920815357093109778),(337,102816619552907),(338,15906603213),(340,837769598330101906),(341,1089973376620331187),(342,1089971177462849682),(343,1121531013564825776),(346,1085491220020134100),(348,129205167079599),(349,2596448045215144054438988616368194),(351,761939),(353,65288783476259049662759048),(354,1089999768120156262),(357,1117025764334076089),(358,604181238061297189234534334598),(361,12550840467),(363,121510599155912),(365,576527830096863294),(369,102816753836202),(370,36573806464468972835561497),(371,8855491098307294347326),(372,102816619511975),(373,102816619511959),(374,963870937316581527),(390,74962330121231250302075052),(392,1085489020795486384),(395,1089997565070295151),(396,34088887386144),(397,1117025763595649177),(398,549471593488007194),(400,1117021915305418967),(408,132506722246832),(412,544969643799273504),(413,69519949787681691047231542),(419,990887036516016273),(425,132505379938449),(430,581888342498510284646044065931),(435,4243142982560129671193),(440,12550840498),(446,8707921663066107158703),(447,65289705903524282327285908),(455,1035947225669755014),(462,123708548259985),(470,66800678634040638034854036),(480,8634112134683976319087),(483,100616052662419),(484,123709554942105),(485,1080992019110248616),(488,4722803379867624931353),(489,32947139713123221101887532),(491,15100797081),(492,123709622509771),(493,111611974123661),(494,53332220182560),(498,127007821275278),(499,132506252411092),(503,1085496717980688559),(514,1121529912643690701),(516,5829828728713110102049),(523,16712081624),(524,131957100691567),(525,1121528812326690992),(532,74960116115567355374207008),(533,576527830096896062),(537,576493191654793245),(545,112434824135641616947281972),(546,8929282580404407255179),(555,1089987120515678387),(556,1103480874954039442),(557,136905372663966),(559,15772287118),(560,87420973473838),(561,48384350765126),(562,396364601467912214),(563,48384350765078),(564,48384350666774),(565,47834259308566),(566,1058469622054576336),(567,14430060686),(569,74962329859956496182665248),(570,53332488618016),(571,837755302798901281),(574,8855491124145817600062),(577,16443662523),(583,129206576095371),(584,16309108883),(587,5050916744907091520481442268692512),(592,136903761952921),(595,9187564039927376838837),(598,576490992094666777),(601,8892389116998885998797),(604,1117015867454570648),(606,936857586023915691),(608,8634112124787297337391),(614,96768768680071),(615,30226576963107594317611036),(617,9150675060877478797465),(621,34088887451680),(625,123709890437265),(626,8188182590),(627,1121520016233332893),(630,14832697501),(631,8006386880881072201760),(632,16175161570),(633,1094506666551681233),(635,941322697374924888),(636,576514084792107040),(637,576514084792041504),(638,576514084523606048),(639,1103452285570842680),(640,1085491220020125900),(641,1117025214175510701),(649,508940846511816736),(651,15705358563),(652,1859799),(653,16242262243),(654,797197610338566158),(655,391843957598109727),(656,123705595469969),(657,968374536943952011),(659,1085495067505189033),(663,133605428486346),(664,4464621033075656671270),(668,6899902034916955766923),(670,128106460790951),(671,1925330),(676,15100747921),(678,1022384193340588082),(679,16174973137),(680,4722911444265227984913),(689,111063292403859),(690,9150670557827942711496),(694,36876517660846277668519979),(696,16443392189),(697,16376201404),(700,1058470720626450610),(707,132505581207753),(708,936848789326848142),(711,1085496717980590253),(716,30789547065375),(724,14462751817976563679278),(725,74962366987686806317146290),(727,1085494515534741673),(728,316949526463956654768890773536),(733,114905475416096),(743,37178933583177474428526617),(745,7416487435122425118868),(746,517946946456313882),(747,16241279009),(751,544983388365709337),(752,9039999100585275785418),(759,1058472370632261837),(760,1675403390463148084),(761,16443597013),(762,1053969871657287846),(765,136905372819660),(781,1053968764829679663),(782,132506923507916),(783,1099006966704513201),(795,1837536275583549498),(808,1013430876867133593),(811,8633913996643820191879),(813,6899915548466227757198),(815,1013430876934234265),(816,70376932360254),(823,123709823385753),(824,1035945575596540038),(825,2312442300355490579888528234397714),(826,14315123789751604543522),(827,15089887040847405711394),(828,3318025),(829,1117015867454570701),(830,133603213525139),(831,96218677321867),(832,269902968788123804504984715298),(833,14499591248083033849922),(834,38690090848697359412887599),(835,1802379),(836,96768768688267),(837,3186987),(838,3186995),(839,4722911471757045719072),(840,111062486999175),(841,80273610948675),(842,851282595832750218),(843,130306356682952),(844,132506923581645),(845,3318087),(846,14942313105852063088706),(847,4908729407319865306524227962593312),(848,133606368092369),(849,851282596570955932),(850,1035908187906162790),(851,1925213),(852,87971601784967),(853,4722911452513444487200),(854,1089951383434608754),(855,1080944184179867760),(856,1099010266179010769),(857,1058448729051619475),(858,8633913976300372017275),(859,1058448728514674830),(860,702641815480746012),(861,1116972981198831736),(863,134156593750204),(866,1053922586415644778),(867,396364600662482975),(868,6789226075724599992467),(869,98968060395688),(871,86871888756769),(873,16443474133),(874,15772131511),(878,8929233059495639736368),(887,684627416971264024),(892,120958896939149),(901,1053958323832209555),(902,9150675064176013582536),(905,599232799203086725201732698144),(912,14832836750),(913,123708615549073),(925,4243016880121228550169),(926,1049409090042396728),(928,1053945129088696458),(930,136905372827852),(931,391843957598208031),(932,8929264525865199591447),(933,131953073455153),(935,74962293205220159091564752),(936,126458200195277),(938,1990869),(940,38690090808142421167611936),(942,9150670554527931408584),(944,4722911452513444298777),(950,1022377595532795942),(951,1121528813803282649),(952,16712089827),(953,599232799203086725202068299808),(958,391858252256043039),(967,9150593984536695742522),(983,16175161553),(984,133053390495867),(996,123155504037921),(1011,8264925050529462878257),(1012,71031291772843339081515040),(1013,14832836817),(1014,13557153873),(1015,13557637262),(1016,114362699333767),(1017,131956831797359),(1018,33247747651866065744683025),(1019,576491541783379985),(1020,4058747620858488348719),(1021,9150621011627119288416),(1022,9150621011629736509529),(1023,6420237140058287759494),(1024,1053965465556934752),(1025,129206375014545),(1026,1013430876397731993),(1027,119311441690777),(1028,12215238719),(1029,4722911452512638992409),(1030,53332220182559),(1031,132506922918027),(1032,544992183452057647),(1033,15772385490),(1034,119311240405195),(1035,119311240315022),(1036,14228791441),(1037,1121520017038999712),(1038,132506923434153),(1039,544997681010171936),(1040,1080949679992578107),(1041,131951059410991),(1042,1085496716839944380),(1043,131956831281259),(1044,544983387358937119),(1045,123155906691105),(1046,614087779472468488516239564897),(1047,299615645720186729164356059168),(1048,1094477525801844870),(1049,4722875450107926020143),(1050,118209782210702),(1051,4169459590705384341542),(1052,4722911480553876947000),(1053,16375980203),(1054,132506923630800),(1055,15100805277),(1056,132506923581642),(1057,576493740873744415),(1058,1116992773615460380),(1059,132506252411040),(1060,12550815901),(1061,118208238706841),(1062,16309256339),(1063,11745362079),(1064,963850593868234838),(1065,1085495617529675945),(1066,1013430875927601309),(1067,1013397337601654926),(1068,6752269527285920596103),(1069,576493741612072992),(1070,1925277),(1071,990895282651816076),(1072,7315628093),(1073,12215238702),(1074,1008886590141939808),(1075,837749804301860922),(1076,15101305041),(1077,15101264032),(1078,127008023118026),(1079,1085497268072218825),(1080,15100805273),(1081,8892375600151817486536),(1082,15101305032),(1083,1802445),(1084,205),(1085,1843360),(1086,8264857497636577525856),(1087,1117025764669620397),(1088,103915594293390),(1089,968361891486376071),(1090,1089933785812090905),(1091,1099010266179010764),(1092,15101231313),(1093,52593586392052479543836752),(1094,819735405792378934),(1095,5030636814202585896988503995711536),(1096,1810632),(1097,8929066405423203303538),(1098,1843410),(1099,1117015865104793657),(1100,11745353878),(1101,10738720907),(1102,96768768688287),(1103,544997681010049041),(1104,120956950569102),(1105,96218006151307),(1106,87971601784979),(1107,69520134529876093897367686),(1108,1085496716839846064),(1109,1058448728581857446),(1110,96217938968715),(1111,8596759265627313987609),(1112,8633913992245169700999),(1113,132505983754416),(1114,10604200046),(1115,72846414644858892733243558),(1116,594281949134916184891351302200),(1117,8301989710652933456032),(1118,14765670539),(1119,1080992564033478686),(1120,1040432130981970062),(1121,1035930179346415677),(1122,1089973374874959933),(1123,10671538311),(1124,1080947483117223969),(1125,576491541850488863),(1126,132506990280849),(1127,132504641192071),(1128,16309215434),(1129,788217355763269766),(1130,96218677321870),(1131,116560246309013),(1132,132506923270320),(1133,102816149790859),(1134,4058499894839288782862),(1135,73148535270670521959792754),(1136,56523776109121257119080470),(1137,8486340030308973068315),(1138,132505715417264),(1139,131957100232815),(1140,9150548933144977547322),(1141,1053965465556877359),(1142,30239925461017),(1143,968361341193633816),(1144,127007552815239),(1145,846779544954364046),(1146,4722911482202070384665),(1147,123709823328401),(1148,87421711753366),(1149,136351858475181),(1150,9150670554528199868616),(1151,34760712756848120325087279),(1153,544965794635972625),(1154,123709018071193),(1155,88518269796399),(1156,118207768846479),(1157,508960090112655377),(1158,1013428677575835851),(1159,118211057139847),(1160,65289669010057027776749704),(1162,614090803521065507914061922360),(1163,83568655515672),(1164,133055269789853),(1165,7651246166),(1166,12550873269),(1169,114362766712991),(1170,1117025764669882573),(1171,15101255827),(1172,1080963428250878096),(1174,16443416776),(1175,12282224775),(1177,1117021357562339383),(1178,16711041110),(1179,8053997654),(1180,7651115062),(1181,1080992568194990280),(1183,56826413369817163788238870),(1184,1008893738175627414),(1185,114359343890567),(1186,8265082707855723954328),(1187,279253416017076246),(1188,123709622509772),(1189,3800421126440300699673),(1190,1053944579265749130),(1191,8633913992245169733770),(1192,797207506949996576),(1193,132506722107441),(1194,851250702478409760),(1195,6899883994673949638688),(1196,1013430876397363357),(1197,797207506949963808),(1198,252231819058208790),(1199,136349642858551),(1200,36876480744837932821069866),(1201,15101264080),(1203,132505379938508),(1204,33249260347934903093248014),(1205,8117288054694513631372),(1206,14094516424),(1207,16242229475),(1208,87971601760391),(1209,15772205198),(1211,4722911452513108885536),(1212,75264487762132069338718412),(1213,132506923581610),(1214,463901001410535438),(1215,14429708423),(1216,5050924178592472893719550153392296),(1218,4722911448664348295199),(1219,8117121401712661495833),(1220,1085495068646342832),(1221,134156593750236),(1224,1654926),(1225,1058470172078719165),(1227,4501523521823851372599),(1229,100616052662425),(1230,2040035),(1231,1859767),(1232,136904298930380),(1233,534854175943384603354314457224),(1235,1089973926376104075),(1236,14765416595),(1237,1720525),(1238,1720477),(1239,576493740806627345),(1241,96768768655495),(1242,517946396499173398),(1243,1103514963975757970),(1244,1089994819244621970),(1245,824246153117777944),(1246,544997684567400496),(1247,111063963394207),(1248,132506252378321),(1250,87971601719435),(1252,133603213631658),(1253,123709823721632),(1256,4722614207239577395225),(1258,5839020054),(1259,436897548205604886),(1260,1925325),(1261,136905641304273),(1262,67623992098848),(1263,123705729687699),(1264,15772287174),(1265,4538335941879778246681),(1267,6715263390866586460175),(1268,14430142663),(1269,553991138517336086),(1271,544969643799281696),(1272,8188207151),(1273,1085484071919149225),(1274,1121528813870252208),(1275,123709622419609),(1276,132505110650929),(1277,72845455022300008533983257),(1279,4722911475605671706649),(1280,4464621029226963206169),(1281,576491541783371793),(1282,102815075917981),(1283,1053965467771551777),(1284,15772434637),(1285,114362498146449),(1286,5866753748655728476206),(1287,436896997308817433),(1288,66498742218955219549749388),(1289,544997684231815238),(1290,16242098315),(1292,10671538209),(1293,123708816728209),(1294,9150548930945954291766),(1295,13960298631),(1296,576491541783322641),(1297,8633918500243380527242),(1298,134156258123976),(1299,1035945575999684808),(1300,517972787932512298),(1301,396364600662286361),(1302,16175079640),(1303,1117024664621293736),(1304,1053937981860438159),(1306,846779546565206150),(1307,4722645739035649351705),(1308,544999334170386520),(1310,16309387477),(1311,544969643799085081),(1312,74960374505105574697762863),(1313,133606502310101),(1314,4722645736286333435929),(1315,4722875423716425334801),(1316,1053925883138334744),(1317,123709354016928),(1319,1117025214175502509),(1320,752164363649351735),(1321,52896777140706607632973856),(1323,6752292044734167334958),(1324,1745084),(1325,134155184070813),(1326,8117121401712728801312),(1327,1925340),(1328,1053965468711075873),(1329,576522878737309728),(1330,86871888822305),(1331,119309226336310),(1333,132506252443861),(1334,15771746375),(1336,1053965468308422689),(1337,123709890822301),(1338,9187559541275551695048),(1341,132506923532469),(1342,129757137477805),(1343,1117025764334338265),(1344,127005405601927),(1345,132506990485703),(1346,132506990485680),(1347,74054676273597726984421512),(1348,96218677297287),(1349,123709823385745),(1350,14352192925980401221638),(1351,15772385419),(1352,136355885252787),(1357,1089973926376063122),(1358,73148756901833528810324114),(1359,132506923507913),(1360,129205234262155),(1362,73148646126798443791212718),(1364,103916399665322),(1365,8264798946442770391065),(1366,72541969292404120653070368),(1367,134156593627341),(1369,134155184070837),(1370,136903963140277),(1372,12550840490),(1373,65288746528717261354746001),(1374,797232803033186448),(1375,819754099772031030),(1376,1085496718383653076),(1377,1117015863091470423),(1378,16376365229),(1379,1117015867252736089),(1380,53199119357155448965939336),(1382,10671595665),(1383,508967238280945681),(1384,10738720913),(1385,1035947225669828810),(1386,15772360917),(1387,129207784603848),(1388,1058470169729679498),(1389,80274080784430),(1391,9150670557277784318166),(1392,13557629085),(1393,127007553306825),(1394,134155184021661),(1396,4722911444814983847961),(1397,15089945614031377539106),(1398,1777877),(1399,1121528814205870288),(1400,1049465718582927530),(1401,68010084159073726296719504),(1402,129757137559709),(1403,792729753027223687),(1404,70376932360251),(1405,129205234262191),(1406,8892380109248801398926),(1407,87421443268750),(1408,8486322025257252274310),(1409,70728027219216661935603818),(1411,896312544523829383),(1413,1085463728604979342),(1414,123705729720462),(1415,114362498277535),(1417,544997684567400495),(1418,96768768655505),(1419,109413622153383),(1420,14765400237),(1422,8597218666330316988586),(1423,1040428282691272873),(1424,132505111339181),(1426,15503884487),(1428,1720520),(1429,1035907086716551217),(1430,132504708784326),(1432,1103514961828012178),(1433,103366643679391),(1434,36876296263881447094837295),(1435,129207784300717),(1436,118209245339795),(1439,1085484072120475817),(1440,98416425255046),(1444,118208238706835),(1445,62126165450784),(1446,752135226322731030),(1448,968388281309192331),(1450,1053941280395296874),(1451,123155906789409),(1453,16241844363),(1454,132506923376816),(1455,103364831715468),(1456,15772434602),(1457,11031603344631304355874),(1458,8929287084553790709906),(1460,508967234186854414),(1461,116009148244110),(1462,1654941),(1463,824246153117778006),(1464,133055269912722),(1465,1499275),(1466,963870386017198219),(1467,98967590625448),(1468,8486511180284925698087),(1469,576493191654801437),(1470,16309125320),(1471,123709554950301),(1472,127007552954503),(1473,4722645739035045396497),(1474,1013431426153185422),(1475,123709890961623),(1477,396364601467789343),(1478,8855274911783164182555),(1479,1089970077414260850),(1480,837768498281513018),(1481,788217906391621767),(1483,103366643802285),(1484,810742502202261534),(1485,1117025764334076084),(1487,846779546564903046),(1488,8892118868581690892434),(1489,129207784300683),(1490,123709823844564),(1491,101716571013289),(1492,87421443252359),(1493,12550774954),(1494,65289410570967669760229511),(1495,96217938968711),(1496,102816082665614),(1497,6457076578413041164321),(1498,72846488431799445792153632),(1499,118209245339783),(1500,968376735967305887),(1507,73146911993221933660700786),(1508,1117025214175748296),(1510,1058470170803527855),(1511,8486322008206566809616),(1512,12215124031),(1513,129207784399023),(1514,1094478076094832808),(1515,544983387359035423),(1516,123709286916241),(1517,96768768532615),(1518,1067432284041068560),(1519,4722875446807511826479),(1520,80274080784414),(1521,8633913992795529773222),(1523,8966171564951662051462),(1524,8892141388778314014750),(1525,12550750365),(1526,53330273763357),(1527,8634085150470546735193),(1528,136905036882101),(1529,8929233021562488823895),(1530,96768768655499),(1531,8633859946850014077069),(1532,1085491218744606873),(1533,127004197142558),(1534,128104850071694),(1535,15100780697),(1537,846779546028138630),(1539,1103511113872875695),(1540,4169432588351288246319),(1541,1013428127618662560),(1542,132505916629165),(1544,1116992772810154000),(1545,134703866249397),(1546,614073270923579870046956412960),(1548,716156463526002742),(1549,576490992094674969),(1550,1085468127255675049),(1551,1080994218401956011),(1552,72846488431799445792161824),(1553,129207717191825),(1554,549472143847800858),(1555,1925262),(1557,1085463728806281351),(1558,132506923434160),(1559,96768768655519),(1560,8634112172069787893931),(1561,133055269912715),(1562,132504641331335),(1563,6752296548333794738314),(1564,96217066496030),(1565,114360954577031),(1566,15772229774),(1567,72544220155513623159111822),(1568,9150675058121249792105),(1570,810744151738220686),(1571,86871888371745),(1572,1116991675178483832),(1573,1058472370631721099),(1574,1163403),(1575,896269658066968598),(1576,10671472663),(1577,7674638264414590042248),(1579,1085496717980598415),(1581,6899906540717217235082),(1582,98967590600871),(1583,4501523526773063172146),(1585,65289410679062857111486612),(1587,128658296397871),(1588,12483674158),(1590,73148276782031671162241056),(1592,48060594291948071934803992),(1594,4722645736836424794141),(1595,128655343706227),(1596,396364601467789337),(1598,8633923006042031358090),(1599,1035926881885814886),(1600,9150620988537844391975),(1601,123314123386407213708361757),(1602,132504641413265),(1603,66524144861216),(1604,4501275802401721540637),(1605,87971601703047),(1606,576493741343498265),(1608,1080992568462663776),(1609,74960116142588953004081182),(1611,1294399),(1612,8670811988390866698375),(1614,86869069840414),(1615,770176012641493006),(1618,1035914785915191329),(1620,55617266144289887205113992),(1621,990891434562527385),(1622,792729753027199111),(1627,69519064343934264601337886),(1628,1089999763288317982),(1629,129206576341137),(1630,127007552839815),(1631,96218006151313),(1632,132505379881095),(1633,15772287111),(1635,842269349062525062),(1636,13557424263),(1638,132506923573383),(1639,12550750269),(1642,85771571437601),(1643,123709554950289),(1644,8855473083357954695207),(1647,73148646198809852367487038),(1648,544992736026746935),(1649,126458938441933),(1650,720663361822531719),(1652,9150404814659709632569),(1654,576493740873867296),(1655,1080962878159519856),(1656,4722875420416011395089),(1657,98967926169768),(1659,8633913994994351669371),(1660,133056611958907),(1661,1089999767046414422),(1662,1117021362931589240),(1663,1053944577990287390),(1664,1053944579600900150),(1665,1089973375009251358),(1666,132506990518448),(1667,14361845782),(1668,86871619936289),(1669,9150422813660022513722),(1670,8855139800492855271457),(1671,131953677680751),(1672,1080992565912625264),(1673,128655142281263),(1674,1053968769125146726),(1676,1089988770051088470),(1677,8855401009271242760281),(1678,824246703410520199),(1679,87421711687819),(1680,103366643605651),(1681,73147908081372017177280651),(1682,824252750724522122),(1683,1080987066341130273),(1684,130304208887976),(1685,9150675064174335721653),(1686,1053939631262097546),(1687,72543813863211107522830368),(1688,1089973374069727248),(1689,1089973374606598168),(1690,1053944577587634200),(1691,100616052662407),(1692,1013430877001777312),(1693,1117015863494377505),(1694,136905438937190),(1695,74962034856206089942163545),(1696,15101198496),(1697,8670811988390934077609),(1698,842273747645841542),(1699,1008906382692761633),(1700,1089999768120082543),(1701,1058472370631991435),(1702,1053968769125048378),(1703,1053968767111782428),(1704,59848285179029953738506375),(1705,1080990366889271354),(1706,1080990369439408224),(1707,8929061900173704495227),(1708,1089994267609227360),(1709,1080966173405634672),(1710,1090003063702249584),(1711,9150666047630171045977),(1712,1116994970424639603),(1713,1117025760978100344),(1714,1925345),(1715,1053965466362183739),(1716,1053965470590263392),(1717,9150670557278186832060),(1718,1117024664419237999),(1719,8929188005362324136070),(1720,544997680473178137),(1721,116004383023174),(1722,396364600662482969),(1723,1035914782559707169),(1724,8633918495293699080326),(1726,116004383023126),(1728,824246153520504977),(1729,8855473063568490938479),(1730,8117288054694178070667),(1732,87421443268753),(1733,120960306487484),(1734,725149912912068656),(1736,133056410042422),(1738,941322697374924832),(1741,941322697374892064),(1742,72846340713735518679662624),(1743,8929309629489828135026),(1745,8928940284290255675506),(1746,133056410091634),(1747,8928940288138948984946),(1748,123709018079389),(1749,8929264525868018638935),(1750,1089998111067873369),(1751,133056410042454),(1752,8929264529717450252377),(1753,15772360905),(1754,6604722601792438943887),(1755,842272098109997195),(1756,4243142982560129671199),(1758,8929188018558074085518),(1770,554652147967826359132396912671),(1775,9187577554574280925337),(1777,136905037275306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2565329 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc42480c64d06c9 0x9ec36543118fd6 0xa6c60e82591227 0x1bec0af872c923f) (w 0xafc23349219a12 0x62c40d42bf89f2 0x1cd240dca731436 0xd3c330492b84d6)) (q (w 0x346c3e149318042 0x2d5c6c2882a927b 0x16843e1496582a6 0x260e10a857c92eb) (w 0xe561c983950b65 0x1bc402b87ed07a1 0x20d40788a570ed2 0x54c150846102a2))) (q (q (w 0x194c5998327064a 0x2502378c34b0eca 0x1da630a8a1514ae 0x224304882d0eed) (w 0x1da4078861302a2 0x1d941a184f50ca6 0x26e2329c6f10696 0xc941508461106a)) (q (w 0x295a378c34b0eca 0x54441a8769942a 0xd2c3b282a108c2 0x1da63b481508eef) (w 0xcac3b48d651461 0x1bc41a087770c2a 0xd2c3b286530ed6 0xd3401887630c1e)))) (q (q (q (w 0x13c0184653869e 0x2302378c653069a 0x40c61b8d4b042e 0x40c1764765811a) (w 0x194c01886f11132 0xbb662789be8063 0xc60188145192d 0xf561fd83d507f1)) (q (w 0x1f0c3f381ed0e59 0x194e2088d4083db 0x1c02378c48709f9 0x5640b487331336) (w 0x268412b476982a6 0x233a12bc37909aa 0xb3c192476b8116 0x1b4c3bbc6011522))) (q (q (w 0x1b4c22a87768da7 0x9fc5c746d399f2 0x1b4c31484168eef 0x153c57684168c53) (w 0x2e3c13f855b0b92 0x31b2369cab5158a 0x13243ee84170902 0x1f1426f871d02e2)) (q (w 0x18a467c86d309aa 0x97c1f684c48da7 0x1f9e13f81dd0392 0x185c0e289b30031) (w 0x1fb613f864d0fce 0x1ab4416c08b1855 0x1f9c30b4835934e 0x194a3f3c835047e))))) (q (q (q (q (w 0x1f140468a2d15e6 0x7143f6825f162a 0x24943f287e70c2a 0x2e3c13f83430da6) (w 0x33e431486450682 0xcf431486448fcf 0x22ca314ccf90fce 0x1dde19e83410eee)) (q (w 0x136444889f3171d 0x33e4314877710fe 0x1dac0d246d38da6 0xc9c1098325053a) (w 0x33e431487771122 0x113c59446298da6 0x1b4e1bc8aed024a 0xdc07a81f90aba))) (q (q (w 0x193439e41f9860a 0x17246cd87c48e7b 0x45c180873d0662 0x1045e3887903f2) (w 0x193430986150a06 0x1cf630c8cf90c52 0x140c0e58041178d 0x1864309873d0c2a)) (q (w 0x7e239eccf90c52 0x1c145e380530396 0x121c24680410f8a 0x184c30a89390a06) (w 0x33e416a86290e7a 0x28b20fcc6090fca 0x261c08b473d93ee 0x1f1402984d50e7a)))) (q (q (q (w 0x7e430980191272 0xb5430487e50bae 0x3e415641f98c9a 0x1dde02b87410ed7) (w 0x130c262870b1536 0x131438587768fcf 0x214c4c447778986 0xde447282b48fdb)) (q (w 0x13540298a6b106b 0x1dde3bb832690a7 0x239617c848714b9 0x33e431481f90eed) (w 0x1ddc19686aa8eef 0x7e43c486590c9a 0x36523bbc7e50bae 0xb0a4a0c5d70c9a))) (q (q (w 0x3643828325123a 0x2e3c0df82df01ae 0x15741d782f9058a 0x33e44a085c90aa6) (w 0x1e2432c86290126 0x214c3e287e503f2 0x21fc44883110992 0x4620fcc7771166)) (q (w 0xc9c020821f1462 0x22cc43f81f90e6e 0x4663148cf90eee 0x15643e289410b91) (w 0x7e6264889109aa 0x19142ad89db0b91 0x191c6cf811903f2 0x33e408c81f9156a)))))) (q (q (q (q (q (w 0xde457684968587 0x17242e283df081a 0xb0c1a08b8f0ab6 0x175c08c81f9156a) (w 0x46632c8cf90c9a 0x175c32689d10f11 0x1f920fcc11904c6 0x19340fc860915d2)) (q (w 0x7e608c82630bae 0xb0e20b88790941 0x25da1d7c1f90e0a 0x98c2eb86590c9a) (w 0xebc3f287890232 0x175c2438c6c875f 0x121c3e244978f8a 0x1dde26484d518da))) (q (q (w 0x49c08f8aed01a9 0x7bc00480f50326 0x224c00c828503e2 0x1cf402087c5178e) (w 0x1f943bb89251632 0x182430a89391232 0x1c141d782d50c26 0x33e4326814503f2)) (q (w 0x18a408c85d70fba 0x1414092819683f3 0x6dc14281f10296 0x19045e382e305d6) (w 0x26dc020891915da 0x18543858aa5089e 0x1cdc3f384c31632 0x18a408c8cf903f2)))) (q (q (q (w 0x184c61a80188083 0x2c940ea42858c9a 0x146c30b8553081a 0xc9c0768a4085c7) (w 0xefc25f8d2d0d5a 0x193461a85870702 0x196404984dd05c6 0x13543e287e5050a)) (q (w 0x33e4020889109b2 0x46413181f90e6e 0x34b419341f98c52 0x181c3a28a150c7e) (w 0x46402084dd03f2 0x2372020c62919f2 0x369208cc65504d6 0x181423941f98eee))) (q (q (w 0xb142eb80410fc2 0xb543f08119037e 0x20641fc41198082 0x19c03486e7070a) (w 0x1f8208cc3750232 0xc8a142c0411402 0xa445988c1f0c76 0xb8e1ba8373110e)) (q (w 0xbae60f8bab0b35 0x190a142c2fb0509 0xb2e1658b9b150e 0x4840e38d510325) (w 0xcf41a08137171e 0xe440380f70596 0x137c3e282850e0a 0x24d449b82e309aa))))) (q (q (q (q (w 0x24c17581450012 0x1041b986590232 0xb54013838719f2 0x6ec31740399236) (w 0xe9c192832d0c7a 0x22c1c283f9102e 0xab41ba82570f8a 0x46404982eb17e2)) (q (w 0x33e402083730cb2 0x10e426182d50012 0xdd4004803908ba 0x132426a84968233) (w 0xe408c87e505c6 0x1043ee8cf905aa 0xff444740398012 0x97c1fc861304c6))) (q (q (w 0x195432681cd0116 0x175c3bb87dc8233 0x1e2430487e519f6 0x15ac58941378072) (w 0x6e40e98837058a 0x1f843ee86550cb2 0x2a4444341bb8082 0xc0438280f505de)) (q (w 0x1f941ba837305e2 0x6ec02087e11696 0x46404941bb8fca 0x182409b83850376) (w 0x175c02087e10cb2 0x1e2430a80390f12 0x6d415640398072 0x240038741043e)))) (q (q (q (w 0x26b444489448233 0x5346de8da71876 0x4640438bb902a2 0xe439b892f1536) (w 0x240038cf906ea 0x4de4aa86488073 0x46600481191535 0x6ee045838b07a9)) (q (w 0x24ec01c889110ed 0xe602080391122 0x9145ad8a230d59 0x2e3a0e9c03919f2) (w 0x157c32182858682 0x33419342cb8c4e 0x9ac32c862f0c7a 0x3342508704819b))) (q (q (w 0xb2c5a582f105ee 0x130c59482c505d6 0x1c2c302829d10f2 0x175c02087e10e82) (w 0x33e40e98789048a 0x29d2066c0390d5a 0xca2165c89103b2 0x30ca106c341041a)) (q (w 0x166c5f8860703c6 0x334165837303a6 0x832165ccf90082 0x3416581b5055a) (w 0x11cc0e98cf9019a 0x175c02087e103a6 0x24c15189a6819b 0x74e67c8659019a))))))) (q (q (q (q (q (q (w 0x45a106ca470dcd 0x95c01f87c50216 0x18243c4887906f2 0x33ec21884270c02) (w 0xd041b88b8f047e 0x1ab426180c3064a 0x42e67c803903a6 0x42c44382a50c81)) (q (w 0x9f4679410b8082 0xbac58080ab17e2 0x18246c4807f04f2 0x1f945f983fd0dce) (w 0x1ddc63684fb0226 0x1043f087dd0c9a 0x196406680930bae 0x1f1426e84c90d5a))) (q (q (w 0x74c0858cfb09aa 0x33ec0fc8cf90072 0x33608585d70fba 0x45c4af8c4113fd) (w 0x3b449a89371272 0x117421a86110702 0x224426a87c5019a 0x1f84326810b09ba)) (q (w 0xe40e986ad0082 0x1060068a228073 0x3d4066ca3f022d 0x18243ef832d0cb2) (w 0x1b8a085c0390c62 0xcb43268079135e 0x1b4a0e9c0390c62 0x21e401b802f070a)))) (q (q (q (w 0x7e43b0811683f3 0x42c4638cb903a6 0x18243ef832d0c9a 0x6ac0e586590126) (w 0x18c41a08b550082 0x10667c833d0072 0x18c41a187690e31 0x102085ccf90072)) (q (w 0x10630a810b142a 0x74e1ba842d1651 0xbc41828a37022d 0xcb432c864d0082) (w 0x1c6419e834116aa 0xe43188cf90686 0x7e615086c88083 0x3d4177831f18b5))) (q (q (w 0x71418281f90356 0x95c1098d2284af 0x1040e2830503f2 0xe4318834116aa) (w 0x33430a8cf9067a 0x1f7c19686590216 0x10601c86310c12 0x141420b887712f1)) (q (w 0xbdc51b40cd89aa 0x1c6419686590c9a 0x1043c28cf90686 0x35e2085c0390c62) (w 0x130c262870b03c6 0xc6c3e041198232 0xbe44f7815302e2 0x1c6419686590fbe))))) (q (q (q (q (w 0x1043c28cf90686 0xe4318810b0e02 0x28540318c5283c7 0x1b8c43b827d0076) (w 0x13f448584c907fa 0x2d5432687db09f2 0x1c640b8833d0682 0x42c38086070686)) (q (w 0x78c67c80390c62 0x18c408587010586 0x78a031c1e30072 0x18c408587010586) (w 0x298c3ed41f98072 0x5c4031809303f2 0x1c6419686590c9a 0xe43188cf90686))) (q (q (w 0x1f0425880cc80c7 0x42c38081e300c6 0x1f7a031c0390c62 0x193435540cd92ee) (w 0x1f6a0fcc65903c7 0x1f7c42182770586 0xcb432686e303f2 0x42c38080410f0a)) (q (w 0x17220fcc0390c62 0xffc13842578ab6 0xff412b87db15d6 0x95e3d387530f96) (w 0x320c20b8aeb0fb5 0xd84179825709f6 0x181c67d84851086 0x1d4c3e586590c9a)))) (q (q (q (w 0xd045aa832d0f4e 0x33e41a18719067a 0x18c24080410f0a 0x95e01c86310f82) (w 0x193412b86ab0fbd 0x1043c2832d0cb2 0x18c41a08b5504fa 0x152467c833d0072)) (q (w 0xe4318810b0e02 0x12fc23f41f983f2 0x2bfc07781aa84af 0x32e44d3808d02a2) (w 0xcf41a08b5503f2 0x18c408587010082 0x1b8a0fcccf90072 0x5c40b687c10a92))) (q (q (w 0xcb40f142718e32 0x9c432c80410f0a 0x33e41a1810b0e02 0x4620f1c0390c62) (w 0x1c0413881f91122 0xd0c19e80410216 0x10667c80390c62 0x157c01f85710c5d)) (q (w 0x78c3ef83090082 0x42c38080630902 0x33e419e834116aa 0x542020c0390c62) (w 0xc92031c08701fe 0xc32085ccf90082 0x34a411b821f105a 0xa6c5cd8007064e)))))) (q (q (q (q (q (w 0x42c304804119f2 0x42c30a8d6e8217 0x34e2085c04119f2 0x233a08cc50708a6) (w 0xbac5b241e380f2 0x235c1d641f9864a 0x7ec17887010652 0x9a41258a0313a2)) (q (w 0x24c65c86e30326 0x22c011808900f2 0x195432c864d00ce 0x5c426e804119f2) (w 0x137c38c84d50f82 0x7e2138c0390c62 0x33e40048271119e 0x10452c810b0f0a))) (q (q (w 0xe4318889109ba 0x6a41118c7c83f3 0x9ac0df88dd000a 0x181465c87db058a) (w 0x1f7c57f84a1082e 0xbd417982f90e02 0x1d4c3e5865505ee 0x10408587850f4e)) (q (w 0x285436280b309ba 0xe431881f919f2 0x2402002c6590126 0x1c6426a87c102e2) (w 0x196401c863109be 0x1f6c2cb88cc8447 0x88c131826b0156 0x32e450186e31032)))) (q (q (q (w 0x13740208a590c9a 0x24c01c8631142a 0x1c02002c0050cb2 0x1d1c17882f718c6) (w 0x2ec14e872116aa 0x300c5cb8325051a 0x1b144798cb9000a 0x10467c8cfb142a)) (q (w 0x18c4448810b0f0a 0x95a002c1f90072 0x29641c087ef102e 0x348436240ab9122) (w 0x1405587ef077e 0x18c4448804119f2 0x1f6a002c1f90072 0x1cc07186e303d2))) (q (q (w 0x10452c8659077e 0x1e140df800500ce 0x2ae01c86310216 0x2ac30381fd064d) (w 0x19640498611058a 0xe040208a5919f2 0x23b408b40ab9122 0x1b1465c828d1212)) (q (w 0x2ac4d3808d064a 0x42c3c2804119f2 0x140fc80390c62 0xbc41d687008157) (w 0xa3405d874711da 0x2341928cb90326 0x10467c807f1806 0x18c426f84d509ba))))) (q (q (q (q (w 0x2da43ed41178072 0x34b410f8237150a 0x10432a832703f6 0x45c04980671122) (w 0x33ec67c8a150d8a 0x1e140fc80050156 0x196401c86310216 0xc94061876a800b)) (q (w 0x10467c80050986 0x359c3c740058216 0xe630c806b090e 0x2d5a020c0db13d5) (w 0x18d43c840ab935a 0x1b8a06dc16102ce 0x12085c6d90c6a 0x125402241178c1e))) (q (q (w 0x58600285f7085e 0x17ac0f4c2f90c45 0x5841bc83df144a 0x45c680864d19fa) (w 0x135428384811396 0x58420289a082c3 0x58600284d50a0e 0x1120fcc6030009)) (q (w 0x142fb842f0c1a 0x88e0bc810a83fb 0x95e1ef888706a6 0x34d2138c3df12cd) (w 0x2d7c47d81770172 0x9c42cd824102a6 0xea412b85f90c76 0x141ef8379074a)))) (q (q (q (w 0x121c0f442419ad2 0x14326860d004e 0x19042f58d691a02 0x1ad20f4ccfd0482) (w 0x7a2120cba9138a 0x58408b81f903fa 0x18d438c41e982a6 0x229412042578e22)) (q (w 0x5bc085816b1a6a 0x5ae0a9815b19fe 0x5ac12b84df03d1 0x5be0a981611ad2) (w 0x13d406d8acd19fd 0x36e111816b04ae 0x5bc06d8d411ad1 0x213c51840db82a6))) (q (q (w 0xd045ab832b029a 0x21240a9887b02a6 0x12ca06dc0db064a 0x1374492416b86ee) (w 0x7a63358a6282df 0x14c2089c6690225 0x199400c42238b3e 0x9061f182a48033)) (q (w 0x92a138c34f106d 0xd64127424b86b2 0x9e6208874e849f 0xb7a151c5a712d1) (w 0x19ac67842c386ae 0xb2e1ac87f4858b 0x1a12171c4b109a5 0xb3c16643058cc6)))))))) (q (q (q (q (q (q (q (w 0xd5e1a78c14859b 0x16c21acc00d0889 0x59c47243af8cda 0x1016333866087c7) (w 0x621a8c3510631 0x168413840198c32 0x1116331883884e3 0xb12151c3550545)) (q (w 0x127419042c582c6 0x114e0408db68643 0x70a239c60d004d 0x98c1a841c38a52) (w 0xb2e13482ca890b 0x17a224bc60b0009 0x3bc5d744b38906 0x19040db850489a7))) (q (q (w 0x119c2408ac709aa 0x114213845d04be 0x35c22e80050906 0x1430181510052) (w 0x54408b845d0212 0x14a406085aa8a53 0x14301845d02a2 0x112294c08d064a)) (q (w 0x25a27fc42709fe 0x14a4192832b0682 0xd5a04bc45d022e 0x28c40a681810c06) (w 0x1432c864d0126 0xcb404b80db022e 0xd5e19583250682 0x134c0d180e91131)))) (q (q (q (w 0x25c19583570426 0x1964326895a812f 0x4fc56683da86af 0x6c426f817b16da) (w 0x14c6481810a8a53 0x33f46a0867b009a 0x19645c980930362 0x5841d284b4809b)) (q (w 0x340406d8121009a 0x1360fe80ef022e 0x24a12dc08704b5 0x604085825b1206) (w 0x4e429480d5009a 0x19640d8822106ae 0x7f4004800701b6 0x45c6808cfd05f2))) (q (q (w 0x33f40c08530809b 0x137c37c8b5e84b7 0x2412d811f01aa 0x20e4688425b81de) (w 0xbc0e88d15149e 0xe409284b50ba6 0x21c47c885701aa 0x3bc004845d0c9a)) (q (w 0x96c04940d599fa 0xc2c67b813901aa 0x117406d8659009a 0x340467e82f903fa) (w 0xe2026c117012e 0x344206ac4810792 0xd9404982771742 0xdc0858cf71206))))) (q (q (q (q (w 0x1934026801f006a 0xbe400480db0cb2 0x25c67e81171a02 0x19643268136803f) (w 0xa9444880050bf2 0xbe406d889106f2 0x166a01bc1171a02 0x1361b981b5186a)) (q (w 0x132426a84f91ad1 0x142fc864d0c82 0x35400f8037009a 0x117406d8cfd03fa) (w 0x7e0028603012e 0xde17b864d11e9 0xdc2f58d7d0089 0x3740fc8cfd1a7e))) (q (q (w 0x1174002801f1a6a 0x7e08b80971a02 0x219c01bca8d0ce9 0xdc362404d8e86) (w 0xde02686350ea6 0x9cc1338a0d0215 0x1540a4404d8cb2 0x219c12b817b16da)) (q (w 0x1e4a06ac32f066a 0x27aa09bc7cb0c6a 0x18d43c64139890e 0x13401b41fd8f4e) (w 0x19341b083650456 0xde0fe81370cb2 0x34d401b80d506c1 0x35c06e80e101ce)))) (q (q (q (w 0x193421384370272 0xde17c80050cb2 0x121c01b81290089 0x7c22e80db000a) (w 0x25c6808cfd05f2 0x584482401f822e 0x34fc63c40378306 0x225421380371a6a)) (q (w 0x340422e801f1ad2 0x143018097022e 0xde0b08d40803f 0x3442020c48d0081) (w 0x119c24082b5058a 0x10469a818d0216 0x4e46b484d5006e 0x3940028427085e))) (q (q (w 0x340417c801f19fe 0x13545d24037822e 0x1142fb84810072 0x1430c845d006e) (w 0xdc02285eb0c46 0x14326861905f2 0xde08b8d0108ba 0x1401b860319f9)) (q (w 0x84c66481a2806f 0xc9419583411862 0x182c21b845d097e 0x2cfa01cc037000a) (w 0x10bc22e819d155e 0xd0419e8c49000a 0x30c419540418c8a 0xe432283410082)))))) (q (q (q (q (q (w 0x7e401b845d0c16 0xe600285dd000a 0xe430184830089 0xe601b845d000a) (w 0x1dfa020c2f90e49 0x2e2a026c64d0d1e 0x13cc2824097890e 0x19344ab40d58402)) (q (w 0x225c01b80db0cb2 0x121c002848101aa 0x38601c8619022e 0x2de0e180b708d5) (w 0xe2073c2770a25 0x13fc5c5410b87c6 0x186422e80050c9a 0x4de07080390253))) (q (q (w 0x1a1c36b8cbd1119 0x4e640683fd0806 0xf3426584010575 0x1e0c2a3868f09fa) (w 0x36c00285cd0c9a 0x186401b8849108a 0xbe408b87870ef6 0x3843c381390072)) (q (w 0xe417c8005109a 0xcdc5c14139822e 0x304404586770126 0xe440f188cf1906) (w 0x17dc217804482c3 0xe430c845d000a 0x19041ef8a1e831b 0x193409c8622833b)))) (q (q (q (w 0x22340ce85eb01c2 0x21340ec803907c6 0x33041da8117000a 0xed40ec83e3111a) (w 0x21340c68039022e 0xbfc0b0419d800a 0x1a3c5c18a5d056e 0x233c36b808b0126)) (q (w 0x1934343888d03c6 0x1cfc3bd86190cb2 0x4e445c41618f02 0x45c326870f02c2) (w 0x2134070803901b6 0xde401b8849000a 0x42e085818d033a 0x4de01c82f9026d))) (q (q (w 0xed40ec8a1f1119 0x222452e822d13ee 0x42c09b877f01aa 0x45c00280e1109a) (w 0x63401c861901b6 0x36c08b804c81c3 0x38426a84c90072 0x13417c8128809b)) (q (w 0x405b410b8072 0x1b0c34684430532 0x6a433b86750d36 0xd940ef82b3066e) (w 0x39428f874706c2 0x1ef43a6871505f2 0x193408584870916 0x36c00285cd0cb2))))) (q (q (q (q (w 0x137c26a8037061e 0x601c804d01c2 0x133c3608c750be1 0xf3422383990d3a) (w 0x1a3c27e86250c46 0x142e686590c9a 0x104397872901b6 0x121c08b801f0002)) (q (w 0x2f8440b40398072 0x27dc1bc818f073e 0x21346a0860b19c6 0x1cb426a80d51112) (w 0x63400088490072 0xdc00f845d000a 0x1408b84730003 0x1fbc34b83f6803f))) (q (q (w 0xe606c82c2806f 0x1360a9813f16ad 0x1de2020c0410e71 0xbe43f140b7847a) (w 0x10428940d58f0e 0x36e39a826b192e 0x244a070c5f915c9 0x36d4130410b84fe)) (q (w 0x1e0c07287308253 0x1de43198788826f 0x5861de80048273 0x181456987eb0989) (w 0x16020c6c1610c0e 0x2764002419d8d2a 0x18cc0b887108387 0x27820ecc7b10bae)))) (q (q (q (w 0x77e00283a70742 0x18bc18389e31a65 0x19142b984c903be 0x181c68c818d0bfa) (w 0xef41e541d983b2 0x6cc0c68005082e 0x764163862f0c0a 0x26020ecc18d0bfa)) (q (w 0x356426a80d3094e 0x6cc2fe860503b2 0x224452f40d3831a 0x15f20efc00503b3) (w 0x355c2c986271076 0x77c2ab855f12de 0x2b620efc0d3000a 0x355c108820b0ee2))) (q (q (w 0x164c6f1800501a6 0x34e06980051aae 0x1ec42eb863308ed 0x1a8c315864483c7) (w 0x7e606987b10362 0x356430389e31a31 0x78c0fc84c909aa 0x34e06983091a66)) (q (w 0x1431c81610af5 0x5860b084c483c7 0x34c317899d03c6 0x21ca069c18d03be) (w 0x1b7a0c6c4510fd6 0x77e66a871502da 0x4ba069c60301a5 0x107c40d412f872e))))))) (q (q (q (q (q (q (w 0xe7416b41e389ce 0x7e63918cd711ee 0x84650d84131815 0x9a115c5a71261) (w 0x167c595423d8c22 0x230c2cf871a84b7 0x319c04942998666 0x1e642ce8796854b)) (q (w 0x33606687848567 0xade09382c90241 0x27ea163c2fb0e8d 0x58c36b42c9891a) (w 0x1cd40ac871a860f 0x6e00d852c8613 0xd8427d812f09f1 0x4be199834b10b6))) (q (q (w 0x1c1c37485490f8d 0xcbe0b4816d02e2 0xd5e3e381790dd1 0x7a1cbc9f70791) (w 0x106a1ccc005053e 0xf4a1d2c3790a9e 0xe6c2dc43cb8736 0x1b6275806c8737)) (q (w 0xf8e37581710df5 0xde220dc1690e29 0x1fe2221cad51b66 0x29cc4ac44478b4e) (w 0x30b440e828688e7 0x122e24384668907 0x10a253c8310571 0x58c39a404383ee)))) (q (q (q (w 0xc1c39241f78dca 0x58c0c386cc860f 0x8437844cb82be 0x139e645814c899f) (w 0x13ae0a98d371241 0x3262279c03109c9 0x168c37f44ff8116 0x247432d45298e02)) (q (w 0x1bfc40587d88a5b 0x1f7c40587008a63 0xecc41585311452 0xac61d83fb0822) (w 0xa6c14582ef01ea 0x7ec01080310366 0x97c1318a89040e 0x182427f86130116))) (q (q (w 0x9fc23e428b839a 0x84018828b188a 0x22c12f8a89040e 0x183c27f8613000a) (w 0xc42968cdf039a 0x22c0e680630042 0x183c27f8613000a 0x1430984c080c7)) (q (w 0x18c049860f0042 0x222c5ee428b8062 0x7ec16585850042 0x24c4b7857b0b06) (w 0x287c1fe80310ad2 0x1ebc3f9429b877a 0xa6e1de8a1f0536 0x169c3d780af0e69))))) (q (q (q (q (w 0xa6c368873104d2 0x287c1fe861312de 0x18c049828b077a 0x24bc30780210062) (w 0x183c1de8b7080c7 0x183c00282e6815f 0x1054145c0310042 0x14279429b815e)) (q (w 0xa92173c60f0597 0xfe401682e71616 0x184c03c80310516 0x24031829b015e) (w 0x2be243846280c7 0xa2e0a98d371055 0xa6e37280690e69 0x1ecc3ec86f10f7d))) (q (q (w 0xbbe40687c4854b 0x1fea23ec7f31261 0x9ac5ef83051aee 0x1f0a182cd3b0042) (w 0xc14260c73502ce 0x13fe0118942860b 0xd941b082630485 0xc0e1818ca88487)) (q (w 0x34409084510141 0x17411c80a91032 0xe1425a40a19592 0x216455d802f01a2) (w 0xc0c050800b0396 0xd430a8d3716ae 0x18240a9828b00f2 0x1c32b407981ea)))) (q (q (q (w 0xef43d78a1e8143 0x9ac60441cb822e 0x1e603c84ea8517 0x1914435832d1b19) (w 0x34c42268ad504ee 0x135420988891026 0x4741ee43038062 0x18546ac80790c12)) (q (w 0xff43078d5d0606 0x330c08b81cb0042 0x18540314117822e 0x267c4c94117822e) (w 0xef45ad84c5173e 0x72e3078005022e 0xe0c08e84f713c1 0x22446ac80190c22))) (q (q (w 0xef426284c909aa 0x45c01080051ac6 0x45e30781cb01a6 0x229a08ec0c10a7d) (w 0x1b1a0e5c007010a 0x6cc494430386f6 0x12d61bd877c88a3 0x522275c54719c1)) (q (w 0x84c55444f780de 0x13da229cc0308a6 0x5d43df44f782fa 0x14b6027880882eb) (w 0x1aea298c1831335 0x73c3ec45578c12 0x8422adc5a304b2 0x1427242118316)))))) (q (q (q (q (q (w 0x21c04086ac8abf 0x15ce01886608ae3 0x34f22c1c53f0009 0x368c0a645938b4e) (w 0x7d43ee459b914a 0x16ae018800503eb 0x1ab22d8c0ad15b1 0x177635488a51136)) (q (w 0x17a648d84870fc9 0x189e00283bd0029 0x13e42648a5f03e9 0x843ba80310c4e) (w 0x7d6382849302ee 0x189e3ba80210b55 0x24dc3c4894b0fad 0x1dd401886090c0a))) (q (q (w 0x7d638281f50fca 0x22122a8c1770aa1 0x843fb862985ee 0x1c1437381730eea) (w 0x8401883648c57 0x211a31dc5d70c73 0x98c61641438286 0x1f14211863b0c93)) (q (w 0x1f820fac62b03ea 0x175c3ba81f51696 0x1dd42d587050c52 0x2af42bf41f58042) (w 0x6342c681f30a6e 0x27dc18882d71176 0x10442858bf91496 0xbe4501418d8a92)))) (q (q (q (w 0x60c39b86130f12 0x18143f28021031a 0x16943ee85a70fae 0x16843f085490dce) (w 0xa1a0c6c1f50eea 0x171c1f485550476 0x27dc2c6816b076e 0x10442a4818d0402)) (q (w 0x169c3ee87e10fae 0x7d43ba85a50b42 0x636171800482d7 0x5ac27981f50402) (w 0xce0198090850f 0x1902048c4d5050d 0x20cc2c288890be6 0x1f8426a850507fa))) (q (q (w 0x1401087750122 0x7d40b584f3031a 0x175c2dd87c48123 0x1ee20b5c4c90122) (w 0x10d4213818d8efa 0x123c356837b0b06 0x5840b58cc313c2 0x198408b8789000a)) (q (w 0x843ba80310b42 0x5ae0728d9082c3 0x16943ee84150c91 0xa1e0b087e10eea) (w 0x48a16bc5930ee9 0xbc406481250146 0x162c1418c21171e 0xc4616881d15be))))) (q (q (q (q (w 0x1ab430887e50bae 0x2444078415197a 0x26143c440a383ea 0xb5c3f280a301d6) (w 0x105465e86ad050e 0x169c3ee87d7101e 0x175c01087750b4a 0x3260b087e103ea)) (q (w 0x1ab408e86190145 0x5843f0880f1986 0x28e06484f3000a 0xef4051896f1081) (w 0x1f8406484f3000a 0x5843f0841502c2 0x3242c184f28147 0xdec21a818c81d7))) (q (q (w 0x203c66189e10d5a 0x143048789082a 0x28c3f280c909e6 0x3ac21381610fc2) (w 0x44c26484c48147 0x1f143d787e1077a 0x28c37380910bae 0x8a40cf40c98c4e)) (q (w 0x20cc1cd844107a6 0x9a4201890b0226 0x30b453e848281d7 0x162c2c041238b16) (w 0x117c1de8cc30ffe 0x1dd43d580eb0fc2 0x2442eb87c50042 0x15a405186e7028a)))) (q (q (q (w 0x23a075c0c90c4e 0xef4661886d1866 0x3ac2d387d708be 0x28c0a287750192) (w 0x2c8443f40a38c4e 0xc41b140c98906 0x5862eb80eb8042 0x166a0c6cda70295)) (q (w 0x1cdc0fa819f8302 0x17740fa42878146 0x1ab216bc0a30e6e 0x2a842b18da7118e) (w 0x1cdc0fa832d118a 0x7a41b1c3bd0146 0x13cc00287af0fc2 0xb5c0bd87750bae))) (q (q (w 0xe6e0fa80a30e6e 0x16940b083630fb9 0x9a416b817b0736 0x7d43ba82870dce) (w 0x1b9a051c0a30e6e 0x3220b0c2871706 0x48c41e88910ab2 0x1dd401881608247)) (q (w 0xf2a0b0c5d70042 0x20cc5ef8441045e 0x168413481131216 0x1ec446241f58806) (w 0x48c0fa87e085af 0x1f1401087ab0ad2 0x58405180910bae 0x16ac3ba82870dce))))))))) (q (q (q (q (q (q (q (q (w 0x16da048c0210eea 0x9dc201802110c2 0x100c01085d709f6 0x2bfc46f83168147) (w 0x28c0468aa1042a 0x60c0bd87c5118a 0x1f84373832d0122 0x28e0cf8091109e)) (q (w 0x1e22091ccbf0121 0x19ac07f81619836 0x67e37387e104ee 0x1ab407d8a450f11) (w 0x9dc3358031033e 0x175c0a586e70fc2 0x7d657d8090833f 0x28c3828123033d))) (q (q (w 0x124c1d741239136 0x1f5c30287e50602 0x1ec43e284f30b3e 0x175c01888c502fe) (w 0x1f84196809115f6 0x28e09180a30e0a 0x193c2eb8db109f9 0x167c3eb86050fca)) (q (w 0x121c15d41238fc2 0xe241bc87b90876 0x1fc40183f90706 0x10041ff85ad0dce) (w 0x1eac09183fd0806 0x1f5c30287e50c9e 0x48e04887e10b3e 0xb7c35e80170331)))) (q (q (q (w 0xaf421f85f10222 0x11a431286230a96 0xc424682fb1716 0x3942eb8091048a) (w 0x231200bc7370f12 0x1c14438818915f6 0x1f14309891b002e 0x1f5c30287e50246)) (q (w 0xcb4048864f0b3e 0x1b9a00bc0a30fc2 0xfe2088c549113e 0x100c373807f0606) (w 0x1f146d882ef07fa 0x18143f285d70222 0x1cdc3f08d910122 0x15ca051cdaf0146))) (q (q (w 0x1fa416b41118cc6 0x28c38281110602 0xc430287e50cc6 0x5c2eb87e10122) (w 0xcb457d82d68147 0xf3c34041118122 0x44400b84f28333 0x5ec451818c802f)) (q (w 0x2d0415c41118122 0xd742428d42831b 0x2bec15c8a9b065a 0x67e0488213001a) (w 0x15540e4827f0129 0x150c2e087e0812b 0x146c6a4859d09fe 0x2f6c014802b0fba))))) (q (q (q (q (w 0x8c35b42878122 0x2440c682bb8052 0x114c0cf8736831b 0x175c0c680910576) (w 0x6340028572831b 0x1aac3f2419f8042 0x352430986050f12 0x300c1968021033e)) (q (w 0x6342eb80910062 0x67c0c68286833f 0x634002803109ca 0x167404a87e0831b) (w 0x81c28d87dd171e 0x2e3a0cfc091042a 0x16743f0809504f6 0xaee048851b0fba))) (q (q (w 0x262a142c33d0509 0x14ec6a442ef9166 0x24461685c9116e 0xd7601889508607) (w 0x13f424084170bd1 0x1f742d184110f8a 0xcb418183fd1152 0x13b42ff864a86c7)) (q (w 0x1e221c4c40d0a9e 0xe221cdc6130e26 0x9fc13d8b8f0b7e 0x2ed43c443898122) (w 0x35242fe86130fca 0xf2e0188a7b0c96 0x21bc54184bd062d 0x9ec5c783cb09da)))) (q (q (q (w 0x352218bc09104fe 0xe2418b858b0736 0xcb41b18263118a 0x2be41878031184a) (w 0x1ebc61643638042 0x135436e43cf800a 0x9ec13f8b8f14f6 0xd8c00283cf04c6)) (q (w 0xc435543638122 0x2a0414e86ac879f 0xc9c1928d49033e 0xf4e04888db15f6) (w 0x24410a819f1a91 0x150411187d6833f 0x2c541fc81b906f6 0x24420186e700fe))) (q (q (w 0x14f41fc422387fa 0x115c29f43e984be 0xb041ffc005022e 0x1e22200cafb0572) (w 0x175c4ee82f9022e 0x13cc06987e505ae 0x24427980050802 0xe2c04583fa85af)) (q (w 0x98c5f64401877a 0x23446081608877 0x842eb80911a92 0xc5a21fc26305ae) (w 0x175c2c583450712 0x9fc13d8b8f05ae 0x63444c43178122 0xefc17644418122)))))) (q (q (q (q (q (w 0x1ab430887b91b56 0x226414380d71a92 0x1c12143c2d70122 0x34074894d087e) (w 0x11040488899050e 0x842eb8c1a850f 0x3a43c4870504c6 0xbb6048889901f6)) (q (w 0x1e6c088843b0e39 0x1d940b041118882 0x15c40a881110e0a 0x244131828705da) (w 0x309a088c0210bae 0x17220b0c091011a 0x31444a3428787d2 0x5846a481cf0f12))) (q (q (w 0xc4046825f0372 0x1c1408882d70122 0x369c02b899082c3 0x58444e808d1132) (w 0x172a088c0910222 0x5042768553081a 0x8841198237046a 0x58408d83d282c3)) (q (w 0x16743f08095018e 0x2a04356851b0fba 0x46e04882d71a92 0x2a0435682d3033d) (w 0x58604882d71a92 0x5843cd812b06c5 0x1cdc2eb811b0e3a 0x1f742ce87e10222)))) (q (q (q (w 0x275a08dc1fb05ae 0x1ee41bd87491b56 0x73c30883fb0f12 0x46c5fa808500ae) (w 0x352408887370122 0x175c6cd405785ae 0x283c3c4411b8042 0x97c1fc81cf06f6)) (q (w 0xb5c6a487050122 0x150c457878882c3 0x954515837b0c26 0x46c4fa87e502c2) (w 0x1cdc01084f517e6 0x16743f0851b0222 0xb5c6a487050fba 0x168c02b891b0122))) (q (q (w 0x367202bc2d70fba 0x15c12c8dad0a76 0x1f746a4859d0fc2 0xb5c01085d70122) (w 0x10f434185a880af 0x1a3c1c98223079a 0x1eac234846709fa 0x175c04882450f9e)) (q (w 0x39448d82d70042 0x36b448d87e50f12 0x44439b86050c26 0x46e29280570ad2) (w 0x25bc62b8c2700ad 0x46c3eb859f0fc2 0x231202bc05705ae 0xc5c2c58643180e))))) (q (q (q (q (w 0x842eb835d065a 0x24413d827f171e 0x46e16b812300ae 0x352415d81b30509) (w 0x48e02b82d70236 0xb5c08d8dad1a91 0x48c128832682c3 0x13f2091c0570122)) (q (w 0x48c0cfc469044a 0x58430887b902d6 0x44439b80210bae 0x48e16b811b1a92) (w 0x36ac01085d7033d 0x3524088873702d6 0x150a0b0c2d70236 0xdec26483cb0b7a))) (q (q (w 0x231423484f90712 0x5841298351065a 0x842eb8dab02d6 0x146c13181110e6e) (w 0x16743f08d490576 0x24416b811b0fba 0x35246d7812300ae 0x246a02bc2d70236)) (q (w 0x175c1e741118a4a 0x1f9433186130f12 0x28e05187e10c0a 0x8542d7828503e9) (w 0x211a08dc0a30122 0x1dca091c0530c3a 0x8419685d70062 0x28a0b0c6130f12)))) (q (q (q (w 0x48a0b5c16111b2 0x840c841238c0a 0x175c018816b04c6 0x1814214411b8236) (w 0x61c2eb80310c26 0x1f1408d80210146 0x98c46c411b80ae 0x28e05181610236)) (q (w 0x1f7400280310855 0xc0a08dc0210146 0x1f1401884e50822 0xc3c051800500ae) (w 0x19ca08dc11b0fc2 0x1b9c139826f0eb2 0xbe403f895d1196 0x184c3c483e901ca))) (q (q (w 0x10442a286ad0166 0x1d6c1988a8111b6 0x842eb80310f9e 0x18143f2811b0f36) (w 0x15c3e280910222 0x2cc21587e08167 0x28c3ee80050062 0x6340a840a38042)) (q (w 0x2c340c1869e8167 0x954059879b029a 0x15c3e285d70062 0x24405187370042) (w 0x28c39b8091113a 0x28c39b8091185e 0xc41cd40a39b22 0x8405182630bae))))))) (q (q (q (q (q (q (w 0xc400b8a468147 0xb2c37387e10bae 0x1f1420e841f0042 0xc410640b380ae) (w 0x323439b41118bae 0x1f141ce81850e0a 0x8400b811100ae 0xf9a088c2cb0fc2)) (q (w 0x44408dc375153e 0x350416580570f8a 0x2ce02b87c50166 0x175c018801706c1) (w 0x9e430b40178c9a 0xbe42798875002e 0x28c02b87c50c32 0x5e05982cb05aa))) (q (q (w 0x28c4b78bd301a5 0x5c3f280910596 0x5e01080310cc2 0x2e3a059c5bd1639) (w 0x135459b8a7b103a 0x35242cf87e10822 0x15c3e28091002e 0x5e051896f0fae)) (q (w 0x162c08d86090ac9 0x2e3c26a82968223 0x10442e3827f04f6 0x24604880570f8a) (w 0x12044fb89fb0e09 0x15c3e285d70062 0x165430487e5145a 0x15c3e284110122)))) (q (q (q (w 0x1f8202bc0170f12 0x28c3eb805705b6 0x1e2408b80310042 0xdcc3ae4017802e) (w 0x2462d2893080af 0x126c43a83d90a5d 0xe542c282908147 0x17b400d8a1310ea)) (q (w 0x1bf433185471472 0xf1424d848108ba 0x127438384951292 0x14445e48703002e) (w 0x1bfc2d180a3002e 0x1c044a4849d0936 0x183400b401b8c22 0x2224236801a8147))) (q (q (w 0xd3448b401b892a 0x6c1f3416188ba 0x5ac270820082d7 0x2a74148401b8036) (w 0x13540e9823f098a 0x840b08661000a 0x167c303860d0c2a 0x6c38186110dfe)) (q (w 0x5ac699866082d7 0x183430886ff0b3e 0x840b0801b0e06 0x5861168a5c8037) (w 0x1bba0b5c60b002d 0x63668f88831692 0x31c20c8cb7509ed 0x5a0cfcd1d078e))))) (q (q (q (q (w 0x3044d641cf8c06 0x67c0c884e70dde 0x34240a9814b0f92 0xf8c0c683e30df6) (w 0x1bec0a987c91a12 0x93c0fd893e831b 0x1d1a0c8c1bf0b4e 0x1a40f6419f85e2)) (q (w 0xaa20f6cb790dbe 0x7c26a80f91352 0x83620883f683eb 0x185a111c5f9002d) (w 0x7542e442258b9a 0x8d62ed801683ab 0x1c1c3e381f90dd1 0x54c0aa815b02ae))) (q (q (w 0xc452941558e3e 0x23820abc021065a 0x23439c835104c6 0xcb4018878b02ae) (w 0x98c2ad87de82af 0x1ce41a886610d66 0x214046808b0d76 0x294c01081170062)) (q (w 0x84018832d02ae 0x333c1a84157864e 0x1ce412c816304c6 0x235403f86e9011a) (w 0x4944d5880682b7 0x39406c87bb0e0e 0x2d0417080bb0186 0x2e9c018832b051a)))) (q (q (q (w 0x7ac0dc808d0e72 0x19fc46a808b0d76 0x56e0ad81c50f16 0x18440ab80e50f75) (w 0xcfc39c802502aa 0x31243c588990472 0xcac55c82a11682 0x56c004800d064e)) (q (w 0x1a2404581ac82ab 0xc9c62482391102 0x5560aa815b1572 0x2400f88310009) (w 0x19f400b4157801a 0x29942a486ce82b7 0x1b8211bcb57038b 0x57c366424f82c6))) (q (q (w 0x58c37642538da2 0x1392129c25302e6 0x183c00b426f86aa 0x9e614f801684e7) (w 0x1802142c515002d 0x20c400b42918b9a 0xaee2e6851a853f 0xd92165c5e5002d)) (q (w 0x841af42d38042 0xab62e682ac85af 0x188a176c5f7002d 0x8431243038042) (w 0xcc60108620862f 0x10e219fc42f002d 0x10dc00b43518b9a 0xd7e2f3801686bb)))))) (q (q (q (q (q (w 0x16ca1b0c5e3002d 0x842da43638042 0xaae2e682aa86cb 0x16e2153c2a7002d) (w 0x234400b43898042 0xe562e689b68727 0x5a1cdc5cd12dd 0x28f400b439d9486)) (q (w 0xf2e2488016878b 0x5a1e6c5cd14fd 0x213400b43cf8eaa 0xf8e5be801687a7) (w 0x21fa1f3c5cd134d 0x173418643e98b9a 0xc6e2e6831a861b 0x324a101c0210405))) (q (q (w 0x843fb43f78042 0x107e0108a02883b 0x2452215c02119d9 0x1734695442f8042) (w 0x10e62e68d58886f 0x5210dc5cd0435 0x17340b740158042 0x10ee2e68d0282df)) (q (w 0x10a221ec5cd1429 0x2f5400b44298042 0x11065f38016887f 0x5a029c5cd00a5) (w 0x8425644539392 0x116022801688d3 0x10ca236c0211441 0x17340ed44338042)))) (q (q (q (w 0x120e0108b7a83b7 0x1fa21e8c02107a1 0x17341ac44858042 0xfe2e6803e86b3) (w 0xafa247c0210d1d 0x173454d42bf8042 0x162e680048923 0x5a171c5cd05c5)) (q (w 0x845c144938966 0x12762e68b70892b 0x5a0e1c5cd0385 0x173409c40e181c2) (w 0x12b62f080168273 0x4ba259c5cd0f61 0x84066412f8042 0x1b60368016819b))) (q (q (w 0xa9225ec0210aa1 0x8416d42a58042 0x13860108aac85b7 0x5a064c5cd0191) (w 0x8412144a7894e 0x90e2e684568043 0x160a00bc6a1002d 0x17341ff44578b9a)) (q (w 0x48e2e6812287ff 0x1c32273c5cd0abd 0x20843cc44f78b9a 0x13ee1a684e489f3) (w 0x13f659c8bb711a5 0x148c45680810a71 0x85c58044fd89fa 0x304a10bc0070102))))) (q (q (q (q (w 0x145632386450b2a 0x146e32e85a50125 0x148e3c2859d0f0d 0x27a292c41909c9) (w 0x299c272452f8992 0x14e647384e48a6f 0x14ba29ecc190295 0x5c45c3877f0902)) (q (w 0x14be3878b870efe 0x2232296c52d192d 0xff45a881bb047e 0x127c3bf848107ba) (w 0x1c940ac852f100e 0x120ddc70f09fa 0x1c940ac852d090a 0x6ec116870f09fa))) (q (q (w 0x14b4533878b080a 0x13dc3c341bb8c0e 0x1e2c0dd80931ae2 0x6c0b4849b0c0e) (w 0x1c3c2968949093e 0x187400284048037 0x201c3798d710f0e 0x139a11fc78b14ce)) (q (w 0x8fc1b9837715ae 0xe6c00d877f02e2 0x6ec04986070c22 0x6e296870f14ce) (w 0x299c3bc81390461 0x110c273401b8036 0x13242968a6710ee 0x12040b8809e8377)))) (q (q (q (w 0x1b5a0ddc1bb0e1e 0x5a44c3423f8a92 0x1bcc3c584d5004e 0xf3412089f709ca) (w 0x1354296870f14ce 0x6e00d81bb0efe 0x6c4d089d909cd 0x14b453381bb0efe)) (q (w 0x6ee0c1822c8037 0x14dc259824115e9 0x6c27489a1192e 0xd4406183288483) (w 0xc84261857714b2 0x141e68343098a 0x22d2190c4e90966 0x6c120832114ce))) (q (q (w 0xde41f08a108483 0xca60bf883e8643 0x1c3a120c01b0482 0x1dfc27483cd82d2) (w 0x1dfa1f0c6f302ee 0x8fe0b8816d047e 0x16c60c43e187c2 0x1c3a242c1490152)) (q (w 0x351a1f0c3e109be 0x25ac446449b8a92 0x53404c806f00ea 0x1bc29e4075890a) (w 0x32ac55f407580ea 0x126c03a803b068e 0x1c3a01dc3e102a6 0x1bca01dc03b047e)))))))) (q (q (q (q (q (q (w 0xcea03ac03b079a 0x1e2c116878702d6 0x78c14984810482 0x54c0bb877f00ca) (w 0x1d401d86f307c2 0x1d40af872480eb 0xc1c01dc03b0de6 0x12a440a8b6c80eb)) (q (w 0x1dfc3798509032a 0x54c03a817902e6 0x1d601d86d707c2 0x1b5c03a816d0e1d) (w 0x8b426d403b8076 0xec5ec806d065a 0x62c0f1852117a2 0x62c6d480650482))) (q (q (w 0x1394274816080cb 0x2874018878b0076 0x1d612080a280db 0x1d410080e70f0d) (w 0x13a401886d70076 0x1b6032806d045a 0x8043c382770851 0xc403286d70076)) (q (w 0x19603684e914ce 0x1b63b1804f0e49 0x13a42728a5f0009 0xca464b87870b3e) (w 0x13a410040758f06 0x19203ac0750482 0x1d45bf81890c0a 0x19203ac1cf0482)))) (q (q (q (w 0x82032c07517fe 0x8d43214021912e 0x22442cb8a850472 0xd3416a802080eb) (w 0x2a440004021891e 0x843ef851b09ca 0xd340ef897b0c86 0x9ec67982390476)) (q (w 0x165c0d881b50506 0x2a1426a84df0992 0x165c1e282d5004e 0x8605180751122) (w 0x191c11c816b0a05 0x860e785970042 0x15642e187eb082d 0xaba03ac5971122))) (q (q (w 0x1d43238ac50472 0x8e428140758b2e 0x266010807507d2 0x39e010800509f5) (w 0x165c2e2823315e1 0x1d41f480990472 0x17ac19841618042 0x1f7c45982f9158a)) (q (w 0x151407381610a36 0xfa411c85970b8a 0x15f2073c02100ea 0x2642e280e70a6a) (w 0x1d41f482390466 0x1c7a010c5970042 0x5c43c84075865e 0xbe44da40998e22))))) (q (q (q (q (w 0x6c4103802481cf 0x1efc4278d76804b 0x34120b0c1530ca6 0x18b42e4416d8b2a) (w 0x26843df83dd07fa 0x120428d816102da 0x1e0a0b6c7d3082e 0x197416982f70c12)) (q (w 0x10640b6826302c2 0x1d420b0c7d30a36 0x12ac25084a50a9e 0x106420b81610dfe) (w 0x5b626f8b5682c3 0x24c0b9c51b1261 0x6340bb841a8363 0x8ce26f84d503c7))) (q (q (w 0x77a11ac8e709cd 0x138c119423989aa 0x1c5a11dcb570472 0x2aa11fc7bf02e2) (w 0xff41ee40ab912a 0xa4e22180048507 0xa4e149852d0a6d 0x6c00283b915c1)) (q (w 0x24c2157c29306e6 0xc1e3b182af14ce 0x325c0bd84fd096d 0x6c1a58bd10ef2) (w 0xa4c1bb83730482 0x6e1578537060e 0x2040438bb310c9 0xabe16082aa8103)))) (q (q (q (w 0xb06009817910c9 0x218a183c2f70839 0x95447943298c26 0xcf462e4255864e) (w 0x7441f381a104aa 0x1ada0d0c6130392 0x65a0e4c1a1011a 0x228444a84d907ca)) (q (w 0x5340a88aff0182 0x17040f98a2e84ab 0x7ce5c0838d0a86 0x544601834304a9) (w 0x98412f81f3198e 0x6840e482bb011a 0xb5a0d0c3290c0a 0x28400c41c9865a))) (q (q (w 0xbe424383ae83e7 0x5dc244801484ab 0x306444686ef16de 0x20c01180670546) (w 0x12740b542a388c2 0x7fc1518c7f0c22 0xcac5c885b10d8a 0x6b40d781ab034e)) (q (w 0x118443e8b410346 0x304011808d0106 0x102443241ad897e 0x7fe4158073035f) (w 0xd92151c43d04e5 0x20043df42d784d6 0xcbe28589208653 0x25cc050861b0125)))))) (q (q (q (q (w 0xc408280630046 0x28623d81170182 0xf02082c1170455 0x45c01884e516c2) (w 0x28407a81a70346 0x2b1c23340a18182 0x28630980a081eb 0x4ea198c4d70cdd)) (q (w 0xa8c050405180a2 0x11e415140a188f6 0x1d2c18c413b8142 0x109c23588508633) (w 0x11e4015813b06f6 0x28606b80c10142 0x25cc20c841109fd 0xcfa09dc0230056))) (q (q (w 0xcee018888909ce 0xfd425f83b51009 0x25cc083833b0697 0x43409d80230056) (w 0x14e219dc0a10182 0x159c002837397fa 0x17d40b5840b0822 0xa4018833b11e2)) (q (w 0x434011802b12e6 0x139219dc0a10182 0xcfc00286050276 0xc419d834b1112) (w 0x8c0158973020e 0x4ee05080c1021a 0x18bc6ef865b129d 0xd2e00284f28677)))) (q (q (q (w 0x434015802312e6 0x26ca1bbc0a10182 0x319c049833b0b82 0x1c018842506ee) (w 0x13fc09d89730052 0x8c1ea81070942 0xe54050810d0056 0xcee060835106ea)) (q (w 0x1419d84150a49 0x8c27f89730062 0x284060810d0056 0x7c272433b839e) (w 0x153c20c803106be 0xac4b984ff067e 0x284060810d0046 0xcee19d80a1044a))) (q (q (w 0xdde3ef848b0f81 0xc420a8373145d 0x2bf40d84373800a 0xc41bb8373084a) (w 0x141d38605004e 0xf5419d85f502d6 0xa421380d709fe 0x434011802b12e6)) (w 0x28609d80a10182 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128654806835287),(2,15704481907),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,111057184686112),(11,128657961656434),(12,1035928528602734689),(13,119309226369078),(14,8892375597402769924231),(15,15704932475),(16,16174653495),(18,8486344547104082747565),(19,14362787926),(24,63),(25,43865984313248020936388526328663605254),(27,130306356625550),(28,252231818252902425),(29,12214255649),(31,9187428918740993122419),(32,1116992773749678110),(33,128102769434758),(34,74962403881174953736159346),(37,6044430440735662447284741625708582),(38,8265132240304597991457),(39,100067303481398),(40,8117481711128026448011),(41,1117025213840203891),(43,1117025214175772877),(44,995394484165582994),(49,117660295028871),(50,123707273224246),(53,14362820694),(54,100059182383134),(56,1080966727188471920),(58,136349911810081),(60,123157584338977),(64,8264929562377642434593),(72,8188157999),(73,11677450286),(74,1085494518957334697),(75,4464548962835825614879),(76,1008908581581832225),(79,53332488683552),(80,117661905436823),(81,1761394),(82,9187537022175688433817),(85,14094155809),(86,15772434571),(87,544988887064920134),(89,72846525437937515333279914),(90,127005338452103),(91,1116994974383554617),(92,534854176828936409132123234440),(100,74962293205210810155139187),(101,85772108693537),(102,74962034712046915360784416),(105,16711630971),(106,1117024661197946937),(109,74962256073004386170961950),(111,117570471175457090184601610),(112,120958427046002),(113,132505379881158),(115,544998780790300694),(117,4026925088),(118,7933045819780329840787),(121,968370137823649937),(122,74961665921305919691046934),(124,14765433011),(130,12281765935),(131,963870386419859607),(133,1085466478256726191),(136,8892389115899374338231),(137,508960090381090833),(138,14362001441),(139,1499259),(140,134705275699360),(141,132506923573449),(142,15771820179),(145,8892389116449129758835),(148,806240551976616082),(150,1121528264315601077),(151,2028481148540517493253328098009114),(152,56523849661879034245808142),(155,8486322015906839584791),(156,837769594504372278),(161,1085491219214500000),(170,1116995523670524024),(171,128655411011707),(173,102815746908274),(174,1008893188151312417),(176,1121524965511651430),(181,1892466),(182,123160134664225),(183,136355616759923),(185,95665699774511),(186,8486511163792654278743),(195,132506251927705),(198,123155503128600),(200,3813556026193334270990556856500238),(202,123709554942109),(204,269902968788146322503121567778),(205,247605539200129040543652315146),(206,71335294236808805858263178),(207,833213763510747167),(208,8523238029752802369582),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,8265136756548676280463),(215,8264852994036614610977),(216,95665699774526),(219,130307833077937),(221,9150598470542459920441),(225,13758324851),(226,123705662603297),(228,103908010033200),(229,1035930730847658123),(231,2039922),(233,1761493),(234,72846340961487381704786102),(235,1035927981531660455),(236,1925320),(237,9150670557277515841651),(238,1085494517749383337),(239,123155772473377),(240,1121528809910419486),(241,123155772538913),(242,1053968767246000158),(243,1058448728514699406),(244,62126433886240),(246,39881505382408466216133134021791440927),(249,70730646787499860863950945),(250,1053966020346560635),(251,1080950781652107297),(252,1013406134164463761),(254,128655343706179),(255,8264852994036950155297),(256,132506252443864),(257,7181131823),(258,10994736881380184383498),(260,72544182757539843632652302),(262,132506252296334),(264,123709487816849),(267,8671005642625087955083),(269,74962293205220706565341299),(270,8634112172070593200299),(271,1053937981860438154),(272,1053944578930204810),(273,16443154546),(274,1117019165787865203),(277,8188125231),(278,136351656902713),(280,8188182587),(281,14832304161),(282,1080992565107253310),(283,10604478497),(284,121506505031713),(285,121506639347745),(286,15503638614),(287,1035951070067343393),(288,1013429225384730678),(289,950359589014364275),(292,963870386419859479),(293,4058499894839557218318),(295,1035907085977788447),(297,86871620321313),(298,302093943761077187263051784224),(299,1053944577856069660),(301,1035907086716624945),(310,4169459582458443063313),(311,67077591719983),(312,62125561430054),(313,1499250),(316,102816485367922),(321,114905475383328),(322,129208120270962),(323,8892267492317867663502),(324,8670811988390866665606),(325,508963939007725615),(327,1085491220019675281),(328,1117027411990839411),(329,977393281540186166),(331,15839494325),(332,72544035516906956923576379),(333,8855148803294063091727),(335,842271545871089778),(337,14362796171),(338,74961887327304886346448928),(339,102816350888050),(340,837769598330101906),(341,837769598330101875),(342,819754100241612915),(343,851282596369686643),(345,1080992565912526906),(346,1085491220020134100),(347,7969808679346279465096),(348,129205167079599),(349,15705333875),(351,436897548205293590),(352,8264798949741574537249),(353,252231818252902422),(354,62126165319697),(355,4464503909245218185241),(356,72845455022299458778169369),(357,15235440754),(358,66498890031615083761713286),(361,34088618950688),(363,508967238281003055),(365,67077793439806),(369,1058469622054068339),(370,36573806464468972835561497),(371,15704973422),(372,102816619511975),(373,1080994218401956027),(374,16443416690),(375,1099010816001679536),(385,66528238829624),(386,614090803521236661190160408609),(387,247723820176318481),(388,1080950782457413665),(390,74962256307208068395270259),(392,132505983983792),(395,66527433523256),(396,8855220860884745682976),(397,1117016413384679539),(398,549471593488007194),(400,544757698065646727009542578328),(404,1053968771675185248),(407,7969930276536554029089),(408,123705796829337),(412,544969643799273504),(415,14295916658),(419,990887036516016273),(421,15704416366),(424,963886882650996851),(425,132505379938449),(427,1117015862554853409),(428,1058448728984215667),(430,14161174642),(431,14161436786),(432,134704335839346),(433,508967238281003088),(434,508967238281003056),(435,4243142982560129671193),(440,12550840498),(446,8707921663066107158703),(447,65289705903524282327285908),(452,508967238012370992),(455,1035947225669755014),(457,14430060658),(458,1103499570611110003),(459,123708749635737),(460,128655411290235),(461,15436898419),(462,129757473316978),(466,1121528812595151024),(470,66800678634040638034854036),(471,36876406899304394714972192),(482,15839436914),(483,100616052662419),(484,123709554942105),(485,13557194866),(487,1745010),(488,436896997979717657),(489,14765154418),(491,15100797081),(492,123709622509771),(493,111611974123661),(494,53332220182560),(497,13691846770),(498,127007821275278),(500,1117025211356913779),(503,1085496717980688559),(507,9150404802557564420126),(511,98968059994227),(512,129207046103175),(514,67078330368062),(516,5829828728713110102049),(523,16712081624),(524,131957100691567),(527,30789479948305),(532,9150404799259163885600),(533,32988570443808),(535,74962256289192566078259256),(537,32439351369757),(539,9150670538033914617971),(540,1008908579367706720),(541,837756400364838942),(543,846779546028277874),(544,8633918495293162176626),(546,544997684231733304),(547,463924642386993199),(552,131953543487632),(553,102816619511922),(555,14093869171),(556,1103480874954039442),(557,136905372663966),(559,15772287118),(561,48384350765126),(562,396364601467912214),(563,48384350765078),(564,30239791243289),(566,30789479899153),(567,14430060686),(569,1013424278790725789),(570,53332488618016),(571,837755302798901281),(574,1080990366084055087),(577,32439351377949),(583,544988887400505376),(584,842273197286113395),(585,1017928977057464434),(586,279256165400182801),(587,15705366651),(590,117661301358707),(592,136903761952921),(595,8670811983990337093746),(598,9039967574837121597554),(601,102265118482547),(602,896264160105914399),(604,1117015867454570648),(606,544988884380098577),(608,1080987066475348001),(613,8892344039765488967711),(614,96768768680071),(615,544988887064903712),(617,96217938993287),(621,34088887451680),(624,8855220860884745650208),(626,8188182590),(629,4464621029226963460151),(630,14832697501),(631,8006386880881072201760),(632,16175161570),(633,999534),(636,1080966175620202557),(638,118210050777247),(639,13959880839),(640,1085491220020125900),(649,508940846511816736),(650,1085488469898657973),(651,15705358563),(652,1859799),(653,11677851755),(654,797197610338566158),(655,391843957598109727),(657,1080992565644091446),(658,1080992568865407038),(659,1085495067505189033),(660,1053968766843346968),(664,123707340349593),(668,1080992565107310654),(671,1925330),(676,15100747921),(678,1022384193340588082),(679,16174973137),(683,824239005419749496),(689,111063292403859),(690,9150670557827942711496),(694,36876517660846277668519979),(700,1058470720626450610),(707,132505581207753),(708,936848789326848142),(711,1085496717980590253),(716,30789547065375),(727,1085494515534741673),(728,129207784390830),(733,114905475416096),(743,37178933583177474428526617),(745,7416487435122425118868),(746,517946946456313882),(751,544983388365709337),(759,1058472370632261837),(762,1053969871657287846),(765,136905372819660),(782,132506923507916),(783,1099006966704513201),(795,1837536275583549498),(796,3758489632),(808,1013430876867133593),(809,16175079584),(815,1013430876934234265),(824,1035945575596540038),(826,14315123789751604543522),(828,3318025),(835,1802379),(837,3186987),(840,111062486999175),(841,80273610948675),(844,132506923581645),(850,1035908187906162790),(851,1925213),(852,87971601784967),(855,1080944184179867760),(856,1099010266179010769),(860,702641815480746012),(861,1116972981198831736),(863,134156593750204),(866,1053922586415644778),(869,98968060395688),(871,86871888756769),(874,15772131511),(925,4243016880121228550169),(928,1053945129088696458),(931,391843957598208031),(936,126458200195277),(946,1058446529491361943),(950,1022377595532795942),(951,1121528813803282649),(958,391858252256043039),(967,9150593984536695742522),(983,16175161553),(996,123155504037921),(1013,14832836817),(1014,8892344070006086434985),(1016,114362699333767),(1017,131956831797359),(1020,4058747620858488348719),(1021,9150621011627119288416),(1022,9150621011629736509529),(1027,119311441690777),(1031,132506922918027),(1032,544992183452057647),(1035,119311240315022),(1036,14228791441),(1039,544997681010171936),(1041,131951059410991),(1042,1085496716839944380),(1043,131956831281259),(1044,544983387358937119),(1045,123155906691105),(1047,299615645720186729164356059168),(1050,8892344074404670046384),(1054,132506923630800),(1055,15100805277),(1056,132506923581642),(1058,1116992773615460380),(1059,132506252411040),(1060,12550815901),(1061,118208238706841),(1063,11745362079),(1066,1013430875927601309),(1070,1925277),(1071,990895282651816076),(1073,12215238702),(1074,1008886590141939808),(1075,837749804301860922),(1076,15101305041),(1080,15100805273),(1082,15101305032),(1084,205),(1085,1843360),(1086,8264857497636577525856),(1091,1099010266179010764),(1092,15101231313),(1094,819735405792378934),(1096,1810632),(1098,1843410),(1099,1117015865104793657),(1100,11745353878),(1101,10738720907),(1102,96768768688287),(1106,87971601784979),(1109,1058448728581857446),(1110,96217938968715),(1112,8633913992245169700999),(1118,14765670539),(1119,1080992564033478686),(1121,1035930179346415677),(1123,10671538311),(1124,1080947483117223969),(1126,132506990280849),(1127,132504641192071),(1129,788217355763269766),(1130,96218677321870),(1132,132506923270320),(1134,4058499894839288782862),(1137,8486340030308973068315),(1139,131957100232815),(1140,9150548933144977547322),(1141,1053965465556877359),(1142,30239925461017),(1143,968361341193633816),(1144,127007552815239),(1150,9150670554528199868616),(1151,34760712756848120325087279),(1154,123709018071193),(1155,88518269796399),(1158,1013428677575835851),(1159,118211057139847),(1160,65289669010057027776749704),(1167,72844680538322124993282214),(1168,123155906756641),(1169,114362766712991),(1171,15101255827),(1173,1080950775276232734),(1174,16443416776),(1175,12282224775),(1176,8188182575),(1177,1117021357562339383),(1182,8855446079355061403737),(1191,8633913992245169733770),(1193,132506722107441),(1200,36876480744837932821069866),(1201,15101264080),(1202,8265132223811252477985),(1206,14094516424),(1208,87971601760391),(1209,15772205198),(1210,1080987063321100335),(1213,132506923581610),(1214,463901001410535438),(1215,14429708423),(1217,1062978719843836079),(1221,134156593750236),(1224,1654926),(1227,4501523521823851372599),(1229,100616052662425),(1230,2040035),(1231,1859767),(1232,136904298930380),(1233,534854175943384603354314457224),(1237,1720525),(1238,1720477),(1241,96768768655495),(1242,517946396499173398),(1245,824246153117777944),(1246,544997684567400496),(1248,132506252378321),(1250,87971601719435),(1253,123709823721632),(1258,5839020054),(1260,1925325),(1262,67623992098848),(1263,123705729687699),(1264,15772287174),(1267,6715263390866586460175),(1268,14430142663),(1272,8188207151),(1275,123709622419609),(1276,132505110650929),(1277,72845455022300008533983257),(1282,102815075917981),(1283,1053965467771551777),(1284,15772434637),(1285,114362498146449),(1289,544997684231815238),(1292,10671538209),(1293,123708816728209),(1295,13960298631),(1299,1035945575999684808),(1300,517972787932512298),(1302,16175079640),(1303,1117024664621293736),(1306,846779546565206150),(1316,1053925883138334744),(1319,1117025214175502509),(1320,752164363649351735),(1325,134155184070813),(1327,1925340),(1328,1053965468711075873),(1330,86871888822305),(1334,15771746375),(1336,1053965468308422689),(1337,123709890822301),(1341,132506923532469),(1345,132506990485703),(1348,96218677297287),(1349,123709823385745),(1351,15772385419),(1365,8264798946442770391065),(1369,134155184070837),(1372,12550840490),(1374,797232803033186448),(1375,819754099772031030),(1376,1085496718383653076),(1377,1117015863091470423),(1383,508967238280945681),(1384,10738720913),(1385,1035947225669828810),(1388,1058470169729679498),(1389,80274080784430),(1393,127007553306825),(1397,15089945614031377539106),(1398,1777877),(1399,1121528814205870288),(1403,792729753027223687),(1406,8892380109248801398926),(1407,87421443268750),(1408,8486322025257252274310),(1409,70728027219216661935603818),(1411,896312544523829383),(1414,123705729720462),(1415,114362498277535),(1417,544997684567400495),(1419,109413622153383),(1422,8597218666330316988586),(1423,1040428282691272873),(1426,15503884487),(1430,132504708784326),(1433,103366643679391),(1434,36876296263881447094837295),(1440,98416425255046),(1444,118208238706835),(1445,62126165450784),(1446,752135226322731030),(1451,123155906789409),(1454,132506923376816),(1456,15772434602),(1457,11031603344631304355874),(1460,508967234186854414),(1461,116009148244110),(1462,1654941),(1463,824246153117778006),(1465,1499275),(1466,963870386017198219),(1467,98967590625448),(1468,8486511180284925698087),(1471,123709554950301),(1472,127007552954503),(1474,1013431426153185422),(1477,396364601467789343),(1478,8855274911783164182555),(1481,788217906391621767),(1483,103366643802285),(1484,810742502202261534),(1487,846779546564903046),(1489,129207784300683),(1490,123709823844564),(1491,101716571013289),(1492,87421443252359),(1493,12550774954),(1494,65289410570967669760229511),(1496,102816082665614),(1508,1117025214175748296),(1510,1058470170803527855),(1511,8486322008206566809616),(1513,129207784399023),(1515,544983387359035423),(1517,96768768532615),(1521,8633913992795529773222),(1524,8892141388778314014750),(1525,12550750365),(1527,8634085150470546735193),(1528,136905036882101),(1531,8633859946850014077069),(1533,127004197142558),(1534,128104850071694),(1535,15100780697),(1537,846779546028138630),(1542,132505916629165),(1544,1116992772810154000),(1550,1085468127255675049),(1551,1080994218401956011),(1552,72846488431799445792161824),(1553,129207717191825),(1555,1925262),(1562,132504641331335),(1563,6752296548333794738314),(1564,96217066496030),(1565,114360954577031),(1566,15772229774),(1567,72544220155513623159111822),(1570,810744151738220686),(1571,86871888371745),(1573,1058472370631721099),(1574,1163403),(1582,98967590600871),(1583,4501523526773063172146),(1587,128658296397871),(1588,12483674158),(1595,128655343706227),(1600,9150620988537844391975),(1602,132504641413265),(1603,66524144861216),(1604,4501275802401721540637),(1608,1080992568462663776),(1611,1294399),(1614,86869069840414),(1615,770176012641493006),(1618,1035914785915191329),(1622,792729753027199111),(1627,69519064343934264601337886),(1629,129206576341137),(1630,127007552839815),(1631,96218006151313),(1635,842269349062525062),(1638,132506923573383),(1644,8855473083357954695207),(1648,544992736026746935),(1649,126458938441933),(1650,720663361822531719),(1652,9150404814659709632569),(1655,1080962878159519856),(1662,1117021362931589240),(1663,1053944577990287390),(1664,1053944579600900150),(1667,14361845782),(1669,9150422813660022513722),(1670,8855139800492855271457),(1671,131953677680751),(1672,1080992565912625264),(1673,128655142281263),(1674,1053968769125146726),(1678,824246703410520199),(1679,87421711687819),(1682,824252750724522122),(1683,1080987066341130273),(1687,72543813863211107522830368),(1691,100616052662407),(1693,1117015863494377505),(1696,15101198496),(1698,842273747645841542),(1702,1053968769125048378),(1703,1053968767111782428),(1705,1080990366889271354),(1706,1080990369439408224),(1709,1080966173405634672),(1711,9150666047630171045977),(1712,1116994970424639603),(1714,1925345),(1716,1053965470590263392),(1717,9150670557278186832060),(1718,1117024664419237999),(1720,544997680473178137),(1721,116004383023174),(1722,396364600662482969),(1723,1035914782559707169),(1724,8633918495293699080326),(1728,824246153520504977),(1729,8855473063568490938479),(1732,87421443268753),(1733,120960306487484),(1753,15772360905),(1756,4243142982560129671199),(1770,554652147967826359132396912671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2565329 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c3e981bf04d9 0x28209dc7db0f0a 0x1fcc27240a188f6 0xcee018852484db) (w 0x1460a9805116ad 0x1a944338511132d 0x153c27f43738d8a 0x222448683f486ef)) (q (w 0x187c4d943c1885a 0x197c0848c270052 0x22242258449089a 0x30423d80a1011a) (w 0x73c0dd84e08053 0xa4050803102a6 0x112c28384110826 0x309a0ddc8890892))) (q (q (w 0x104411a80a1028e 0x141c0dd80310052 0xa644484490896 0x42606089050211) (w 0x11e4285814707f1 0xa427f810908e2 0xd4413940298142 0x304282844b0213)) (q (w 0x6ee05080290206 0x3040dd84490211 0x42605080290206 0x2dba0ddc11709e5) (w 0x8d605081030546 0x309c151c1170675 0x112c28381470c26 0x42444484110892)))) (q (q (q (w 0x1192014c0a10052 0x20c62641099586 0xc061808556828f 0x109c06b837b08c9) (w 0x2844dd82350912 0x282c2368012879b 0xc44698093079a 0x28407f89bb0602)) (q (w 0x12240bb82830182 0xa0e11a80a11376 0xfea084c6050211 0x51c1414301877e) (w 0x42433841478142 0x21f411a842701ae 0xa407f814701e2 0x40e06080a10206))) (q (q (w 0x3040a383bf10c9 0x40c01480a101fe 0x21f4432830106f6 0x28406080ff028e) (w 0x2b0c23340ff8052 0x112420b88868207 0xd4443c84bf077a 0x3d40134109872a)) (q (w 0x3fc014842701ae 0x3d408481ce81eb 0x6c207ac47b0182 0x234c5a086c5003e) (w 0x3d407783bd077e 0x3d605080c10062 0x28426281ad1322 0x1392014c0f50052))))) (q (q (q (q (w 0x1a6400240a18966 0xe617b803881eb 0x341a07fc5a71939 0x51e3cf810981ca) (w 0xdac634851b1669 0x1e342b481fd06de 0x1ca407289d4835b 0x8d62b484968363)) (q (w 0x6c20b9c17310c5 0x18443cf80210342 0xb540b9824502d6 0x35c44c4173846a) (w 0x6c44ea8173035a 0x6b6308879e82e7 0x51c394417382e6 0xda43be81ac8363))) (q (q (w 0xcb446c41ad86da 0xbe4169833904c6 0xdbc3198996846b 0x60c091428386da) (w 0x123424386f70f42 0x1eb41b6836908c6 0x5ac308879f0c0a 0x5cc3d381ad0e52)) (q (w 0xdb41b480ae8247 0x60c2ef86f6815f 0x1eb442780af0f42 0x1ca2057c369039e) (w 0x28c3cf80af0212 0x1e32084c283015f 0x2bc1cd810907de 0xa0c3c640af8246)))) (q (q (q (w 0x2bc22387668213 0x48c3d2836f06d2 0xdbc1b48446815f 0x1fe43b341738f4a) (w 0xc063038d06835b 0x2a1caca830ac9 0x42c010808b195a 0x7c0028399053e)) (q (w 0x48c16a81cb015e 0x9fc1588010879b 0x9640cd869304f6 0x6e40de82291512) (w 0x15d40fd85330ade 0xda418781cb079a 0xc3d1836f06d6 0x2bc3d385a305aa))) (q (q (w 0xe12281230f4a 0x168c00181fd09e5 0x48c3d280af0f4e 0x2bc3d385a3035a) (w 0xdbc1b481230f4a 0x2be1af84c28007 0x73c3d28a130f59 0x48e1b7836902d6)) (q (w 0x1b6c3d085490ded 0x57e0b1816702be 0xb4a0b1c5a104dd 0x1ea4135835502be) (w 0x241c599415f8006 0xc3d4815f0e52 0xbe40e487ad05f2 0x1ea413583550f5a)))))) (q (q (q (q (q (w 0x18140b9415f8006 0xd920afc76702be 0x58c3b341738a8a 0x28a0b1c0030f52) (w 0x66e0af878d0506 0x1ca437b83c90f41 0x51c2ef8481090e 0x1e7c1b6836908c6)) (q (w 0x66c0b180d30f5a 0xa142d8414782be 0x58e61e896c82bf 0x1e7c44c80d713a9) (w 0x28c0d881470146 0x6b65e980048337 0x17643d682d90601 0xda40d68a130a66))) (q (q (w 0x167c0a3836d06de 0xe6c08480030f52 0x48a084c7a50336 0x48e00187a90506) (w 0x42412281a10361 0x42430881471756 0x18cc3c68005042a 0x66e084816b028e)) (q (w 0x5ac2ec828d0571 0x1e9c1b6836f0212 0xd340cd84e50b3a 0x48c3c680030f52) (w 0x9cc3bd4003828e 0xda423141098006 0x18243d6412386da 0xc3bd8123090e)))) (q (q (q (w 0x48c30a879e8247 0x48e3d080030ef6 0x51e00186130ef5 0x1dea0cdc3331911) (w 0x169c2728003022e 0x1d9c1a781470f4a 0xc088877a828f 0x1ea420885a30f4e)) (q (w 0x6c609187a50b3e 0x277c5c988ad0d25 0x325c0a3818301e2 0x3c609180030ef6) (w 0x3c437b848d08c5 0x6c427286150f3e 0xc3bd836d06d2 0xc3bd86130f5a))) (q (q (w 0x3c6001877b0c12 0x26f413182e91155 0x260c1f785850f52 0x184c3d6899f0f4a) (w 0x143c682150c12 0x4240a380f10c66 0xa22001c0030ef6 0x1162078c1cd1746)) (q (w 0x42609f81410312 0x1e62091c3530b8d 0xef4237413f80e2 0x51e00280670283) (w 0x6261bc842d12d9 0x79c5d88ab91889 0x5a424141b1842a 0x726122847c837b))))) (q (q (q (q (w 0x5220e6c0e50479 0x34c27941e782fa 0x5d60ba87b283fb 0x8a626f834510bd) (w 0x1f0c22e893d0029 0x8f601882dc802b 0x132426a848f0f85 0xa0e17d831684df)) (q (w 0x1f0a142c6130f0d 0x7c2794289825e 0xb66038874085a7 0xce416ec9ad09f1) (w 0x1cd444a87c302ce 0xba601887e306ba 0xd7426184c9091d 0x28c3e187e30f6e))) (q (q (w 0x34343e142fb839e 0x130c45289ad09aa 0xba60a982e906ba 0xd74174889505f5) (w 0xba61398787039e 0x2414f85790925 0x341ae84c705d2 0x124c0b5851685f7)) (q (w 0xba4004829f05f6 0x1492174c00d06ba 0xba4018853f1ab6 0x1e62180c0c305f7) (w 0x136a1a6c7db0406 0xb74055834f81aa 0xd340498899025a 0xc0430982af0556)))) (q (q (q (w 0x14fc004800d1682 0x4b601882e90186 0xeb409988950325 0x2e9c03f88ed0e06) (w 0x1cd43c3832711aa 0x3b2155ccef1132 0xc7c32140ed8702 0x130c05d828d0556)) (q (w 0xa8429f82eb053a 0x240068b411356 0x2eaa155c0c3025a 0x14e409682ab040e) (w 0xa74174853f07fe 0xaae01880c3025a 0xce43c386130031 0xb7622b82e8855f))) (q (q (w 0x52157c031055d 0x12fc15787e3007e 0x2452f84f5065a 0xde421a87b705d2) (w 0x35943e189d90862 0xc941b8820f19de 0x55c16e82ab0656 0x21246b28d26807f)) (q (w 0xfe0ab82ab007e 0xaac15c860504d9 0x1492107c031007e 0xc401f820f0c0a) (w 0x18145d28d5e807f 0x10c425f8b8b0902 0x1f0a107c7b7084e 0x9b61fe888908ea))))))) (q (q (q (q (q (q (w 0x356c006854d15b1 0xb62157c42705d2 0xbea150c00d0542 0xb7629f82a10c26) (w 0x24a101c2030fb5 0x14fa175c031069a 0x1e6414a82eb055e 0xea41f942af85d2)) (q (w 0x13bc17885d3024a 0x1b940b28747002a 0x135c4c887c300fe 0x1cd426484bf09da) (w 0x150c3ea40159132 0x10c287852b0372 0x120409285d905c2 0x3943be846706f6))) (q (q (w 0x109c17480090062 0x1cd421a87b7017a 0x24f2021c0c11132 0x1edc2338481174a) (w 0x4940cf8042824b 0x1cd40728431084e 0x10d43db80c11132 0x309c1f284188087)) (q (w 0x9b41f9412580fe 0x54184877d06f6 0x109c02184c9097e 0x1cd421a87b7017a) (w 0x49432a80c11132 0x12fc4c840158862 0x4965a6894e8087 0x7c00ac01509c9)))) (q (q (q (w 0x5960188c270186 0x1e1c3098c5f0fa9 0x7c3ed842702ca 0x5961748c270186) (w 0x7ec514820f0fa9 0x1e64262832b0766 0x1cd421a80c3052a 0x1f6c02180c11132)) (q (w 0x10e0b282e9184e 0x10c3c386130a49 0xc40618c27003e 0xc441384e48087) (w 0x1c6c5c6828882cb 0x297c26484df09aa 0x4fc0fb81650fb6 0x1d5c08b861300e2))) (q (q (w 0x1fc06088990f9a 0x1492021c0030086 0x1c601882b902ae 0x1e646ad82950029) (w 0xc4021878705d2 0xfcc4448d5e802b 0x119c1bd820f0c0a 0x39400a80710efa)) (q (w 0x226439a80430f0e 0x30c21880c1084e 0x14e200ac4350f6e 0x23c6138043803e) (w 0x54061800d0012 0x5418c40718062 0xc40618325065a 0x59625a89e0827f))))) (q (q (q (q (w 0xc406184270086 0x67e03e81508087 0x2416c86d5173d 0x1cd20dcc0c3001a) (w 0x30440c819f0086 0x5421a87b70862 0x4fa021c1b90f0e 0x30402180711432)) (q (w 0x10c00a82ae8087 0x19c5b5829a80e3 0x30601880150126 0x4fe01882090125) (w 0x2b6403882850735 0x24c0068823027e 0xba40218799002a 0x14e2038c0310182))) (q (q (w 0xba40218d5b002a 0x2c941cd40c18062 0x20640608ad913c2 0x10c400a804300e2) (w 0x13ca00ac2e9001a 0x14fc101404388ae 0xc43cc8093002a 0x23406b812480e3)) (q (w 0x5429f800d1132 0xba43cc829500e2 0x181420c40718062 0xb5406a84e50a7e) (w 0x1e6422b89b50062 0x30600a82e901ae 0x31c38182f70e75 0x1e6417480c1018a)))) (q (q (q (w 0x5409680710e6a 0x130c13787e28183 0xcec30887b70c0a 0x304184853f08ae) (w 0x1c6174801500e2 0x1c43c3801505b9 0x213c4d6830880e3 0xc426d801502a6)) (q (w 0x30401f80d48183 0x130c192832d0c7a 0x1c400a853f0542 0x181451487d4807f) (w 0x1154148832703f6 0xfc155829d0c7a 0x130c174853f0fb6 0x5403884c70766))) (q (q (w 0x5422b853f0a72 0x52200ac03105d2 0x1c0a01fc18100fa 0xbdc236407187a2) (w 0x3160be8cbe8183 0x6f2092c2f70905 0xc4172412d85ee 0x5260188338827f)) (q (w 0x9320bec031069d 0xc416f419f8062 0x6f601884da8373 0xb82101c031105d) (w 0xc461042098062 0x93601889fa841f 0x12a049c0310125 0xc06f404b8062)))))) (q (q (q (q (q (w 0x9b6018851281bf 0x1012137c031075d 0xc421442858062 0xa6e01884948513) (w 0x332001c003025d 0xc416d40cd8062 0x6460188190825f 0x952150c0310591)) (q (w 0xc405042558062 0xc601882348143 0x1aba11ac32d0379 0x132c36742ab810a) (w 0x319c27942af9056 0x1b3c0fc8a648593 0x31320fcc15316ae 0x167438c42d9810a))) (q (q (w 0x24c0f6872c85b7 0x3400381fe83db 0x94a0ffcc4d0106 0x313404180730662) (w 0x1cc36781ff02a6 0x2b20ffcc4d0106 0x135434342cb8596 0x2b4633834a85bb)) (q (w 0xefc1c986110736 0x40a056c2d90126 0xe8c0e789a30492 0x9c16e8b25071e) (w 0x20c5b98007021a 0x2b4006849d189a 0x2244263844b084e 0x40e1df84c509be)))) (q (q (q (w 0x43639a81130da1 0x15ac5e78acf19b1 0x4ec12584f311ba 0x7b4086882300ce) (w 0x40c071816b0fe6 0xb6404984df0326 0x7fc626808300e6 0x3424e8b7305ba)) (q (w 0x131422584c9015a 0x131c16583bf098e 0xefc056800d093a 0x2b62dd816480e7) (w 0x319a081cc7709e5 0x8f2086c0930b62 0x44e17c83030ba2 0x289a09dcb850a11))) (q (q (w 0x98c31c4165965a 0x46e08d8d6a83db 0x1d1c0ffc61100d5 0x3a450c4249852a) (w 0x54c44d86a90026 0x13d40bb818d1056 0x54c4e242cb82f2 0xb6435486ae85b3)) (q (w 0x213c04985a1002a 0x213c04942d982a6 0x5dc16c818c85bb 0x79a16cc2cb09ea) (w 0x105422f41e781d2 0xb66165807d05b2 0x203c20a8cbd0811 0xb860b3873485bf))))) (q (q (q (q (w 0xb641c680730811 0xb842d08adb12e6 0xb2e16c82cb05be 0x145216fc1670e4d) (w 0x9b2170c34509da 0xd415b426d84c6 0x18cc27942e581ee 0xbae5bc81b885d3)) (q (w 0xbee25180f71759 0x406080815312e1 0xde400583871221 0xc2a005c05f00ba) (w 0x2c430381ef0c2a 0x54c01a82e5024e 0x142c415405d81ee 0xcbc080815300ba))) (q (q (w 0xcba02ec10102a6 0xbea180c10102a6 0x4d62868a73026a 0x49c09080d10015) (w 0x4d4415803505ca 0x54c02e830101ee 0x142c5ab400b8202 0x2e08081530016)) (q (w 0x67a02ecd770f7d 0xb7c3c84135837e 0x1744be803a85bf 0x98c04986110c2a) (w 0x2a4058806700ee 0x2d5c415803500be 0x4040a9849f100e 0x844129400b8016)))) (q (q (q (w 0x248403bca6500bf 0x141a005c1010016 0x20ac367849f14e6 0xea4080815304a6) (w 0x84453240a98016 0x40405480351242 0x1de0808076806b 0x54c03b849f16fd)) (q (w 0x2a402c85068153 0x3dc24f82b70242 0xd4004815300ee 0x2bdc182809280b3) (w 0x1854303830b03de 0x184409382e507fa 0x3dc09080d106a6 0x2d5c490803502a6))) (q (q (w 0x2c08080591056 0xf7c3f58640806b 0x1644908035100e 0x28a03bc1010016) (w 0x129403b82cf0522 0x16449080350932 0x201c3f58d8b0202 0x16449080350016)) (q (w 0x10d4055400b8202 0x1665b68b56806b 0x29c0f7847b024d 0x201c1bc800f007a) (w 0x22f406780d1068e 0x16c02880550776 0x54c01a81af09be 0x20ac5ab89210016)))))))) (q (q (q (q (q (q (q (w 0x54c328400f80b2 0x3c02f800f09ae 0x52a007c00f038a 0x2c35c816911de) (w 0x32a01ac1531692 0x54c01a884b138a 0x21541908472806b 0x10b401a884b09ae)) (q (w 0xfa01ac153112a 0x5dc009818d11de 0x2d24005886502f2 0x1cc007803502a6) (w 0x3e03f80928017 0x242009c2810125 0x3a45814035800a 0x5c438c8ba90296))) (q (q (w 0x13d45308a71140e 0xa40a7403f82a6 0x7444584051811a 0x16e3088c6680b3) (w 0xfc06689f9062d 0x1f6c1ee83fd0c32 0xb54002803f04de 0x1de103809280bf)) (q (w 0x1c52053c5cf058d 0x2d2c3c340a989be 0x2c667e84f28157 0x119a066c1b10125) (w 0x2f3404940cf8226 0x3de07280ce81a3 0x1cd2080c43b09e5 0x1cd2089c04104de)))) (q (q (q (w 0x13ca090c731025e 0x168c3ef41278652 0x168c3c2412f8fb2 0x79409b80e502d3) (w 0x9613d8024826f 0x5e63c3859f0f05 0x1c6a0d7c2b309e5 0xccc1fb41b185b6)) (q (w 0x88c1a286be840f 0x6f413b8c108423 0x974049422381d6 0xa46018877884f7) (w 0x1aa0eec27f03b9 0x9dc31c42c78e8e 0x9dc2018202859f 0x9de308878e8407))) (q (q (w 0x36e20ffc48703fd 0xb7c309803b112e 0x2c0b38115028a 0xaae04582aa85b7) (w 0xbba16fc4e91515 0x23645ae8379125a 0x3dc03542e582de 0xbbe13b87790c22)) (q (w 0x1e443bf88970491 0x131c21380ac8493 0x297c264861100d6 0x2b61de878b0f8e) (w 0x1324308848f00d5 0x184c056824914be 0x29c14240ad82d6 0xb1436c85490dea))))) (q (q (q (q (w 0x21d44348ae2814f 0x2b4124c3bd14be 0xfca162c2db015b 0x5aa16dc383081e) (w 0xa3c15742c5858a 0x297a147c153028a 0xb140a281c509ae 0xabe1a580ad815a)) (q (w 0xb160a280a116ad 0xde4592855303a9 0x7564d684310a9e 0x8840ea80b50d75) (w 0x1cc15d816f0042 0xa540cd871f0f16 0x1e743ef878b0a36 0x2b41578613000a))) (q (q (w 0xbec30982ee85f7 0x75405a888c85df 0xccc1f4870f0442 0x5bc03982bb065a) (w 0xde41668514816b 0x17242cb855319d2 0x13241fe81dd0b8e 0x98c039848f099e)) (q (w 0x146c05a805901d6 0x225c17c87850036 0xbbc308806b00e6 0x2b417d82af0c26) (w 0x36e43c241d582de 0x3dc05a81bc83bb 0x146c308806b090e 0x1ac0ea81dd1baa)))) (q (q (q (w 0xabc30982ef0c22 0x1f8a05ac0ad05f6 0x1aba0eac7df0b3a 0xbe40ee859d002a) (w 0x239c035805903aa 0x2d429186110566 0x1cc05682af0c26 0x1fc1408286816b)) (q (w 0x105430982c50a36 0x2b40a28a611056 0x16741a542af816a 0x29840b382af0f86) (w 0x5ac0568145016a 0x4643588d40816b 0x13ca08cc4d50ca6 0x3dc3ce42af83ea))) (q (q (w 0x27dc035822d1b72 0x28b428082930902 0x184c05a84d502de 0x2dc053879881ef) (w 0x2d43ce82b30ef2 0x3dc308806b0c26 0x104c11140a7815a 0x1c3c3c389630666)) (q (w 0x752111c0650482 0x88c07284f301ce 0x3dc308806b014e 0x2d4056861303ea) (w 0x63c1da89f6814f 0x29c0b540e7898a 0x2d40568118814f 0x94a053c0a702a6)))))) (q (q (q (q (q (w 0x2d60a98bff1516 0x3de053839b09e1 0xd2a08cc5870311 0x62607b80a71a9a) (w 0x29c111c12f09e5 0x5a43c14241800a 0x10d4045837282d3 0x27a44d683f9084e)) (q (w 0x4ac0e98d4f0a9e 0xe6c0868073000a 0xfb44a986388527 0x23542df8588858b) (w 0x2cc162825d129e 0xccc6a784df0c8e 0x46414985d5065a 0x43403981dd00d6))) (q (q (w 0x2ce0b482f90736 0x19142f5856d0639 0x175419688c309be 0x25a08cc5a3052a) (w 0x238c4d6806b084e 0x2cc2d181190526 0x293c11081f302d2 0xe6c0a2834b021a)) (q (w 0x1cc0b78005014e 0x49c07b81890482 0x25e05380f7000a 0x32ea059cd6109e5) (w 0x80c1b186d907fa 0x16c41de857b0b0a 0xe6c3cc87950a8e 0x2ce05380970166)))) (q (q (q (w 0xdec0358d5f1ae5 0x30f44b9890f12da 0x1cc00a82ab0d5e 0xba405940f7877a) (w 0x2cc21c84f28167 0x1854004849c8167 0x2242086c3bd0032 0x360c52f843501da)) (q (w 0x9543fe806b0802 0xbe407b859f04de 0x1fcc32a810d02f2 0x1cc1cd8a091ada) (w 0x25c05380b31aaa 0x3b620c834a8167 0x25e05380970166 0x24a059cd6d09e5))) (q (q (w 0x43663380f783e6 0x14c08cc61d1459 0x29c6b080970446 0x14e0538d610166) (w 0x2ce38b81870dfd 0x76c1a4844d1359 0x46c26a898b14f6 0x29c1cd821b0b1e)) (q (w 0x2924059411b812e 0x1204208824c8167 0x14a40b7c4d50402 0x1044100805713ee) (w 0x25c05384f309aa 0x662029c11b00a6 0xd6c4de8389045e 0x46e2a382fd05fe))))) (q (q (q (q (w 0x1062075c25b01d5 0x29c02984f31aca 0x35940024053812e 0xfe2029c09700a6) (w 0x135405440978a9e 0x61e02982728153 0x132432283610985 0x52400f848f065a)) (q (w 0x187415a41898062 0x13540fa833f13b2 0x1e740c48791112a 0x7d20c4c77900d6) (w 0x33843c884d514be 0x1de40c487990a8e 0x1e54051806b030e 0x13cc02980a70f3a))) (q (q (w 0x66642289dc8313 0x1e120edc3bd19f9 0x13140ed83bd0292 0xc540c3819909be) (w 0x13cc0c486350256 0x233c1fe85648257 0x15920c4c019099e 0x6662c5883d0742)) (q (w 0x76e0de83130479 0x2782001c0030e3d 0x33f40eec7af0332 0x34041468bd683e7) (w 0x28c03581dd003e 0x13cc053805303e6 0x137c00141dd830e 0x1f1c3af87d10992)))) (q (q (q (w 0xe3ce8a5f09aa 0x52431c82bd15d5 0x2dc3cc8637085e 0x7ce3c987430ef2) (w 0x132426a848f0efd 0xbe40ed420194be 0x14c05381f30402 0x1a9c24741db8ad2)) (q (w 0x76c072820083e7 0x4ac00180a300d6 0x774029818709e6 0xa3417c82c68007) (w 0x33f400f8d010146 0x14c27981870006 0x14c13982908007 0x29c6a68d530f3a))) (q (q (w 0xbb44c5412b8006 0x13541ce82b4830f 0xf1454180e283b7 0x4bc2c583bd03b2) (w 0xa0446640e39ada 0x2b041d588fc83bb 0x162c1ce81db1382 0x1ebc541816483b7)) (q (w 0xef4051858b03b2 0x109c2f5804482cb 0x38423383030552 0x10cc2648d4f07a6) (w 0x1ac09b8487091e 0x4340b480a305f2 0x27dc0594045828a 0xbe4671816f0866))))))) (q (q (q (q (q (q (w 0xca40b480a3145a 0x38c0b2804504e6 0x14c05380030256 0x35940f98d54808b) (w 0x11420c80a300d6 0x14c053800301c6 0x93c2a48ca48007 0x2a452f4045828a)) (q (w 0x13cc0b381591ad2 0x135c05a40538006 0x51411b80530153 0x32ec04940538006) (w 0x355419485a7082a 0x7da02ec05d1056 0x167c3f984191846 0x71426b8045051e))) (q (q (w 0x5140b3805300ba 0x1814001c003014e 0xbd413a8638808b 0x1762cb8abe80a7) (w 0xdfa059c4df0475 0x14fc4f0815d017a 0x13b41c18db305b6 0x2d608e83bd02a6)) (q (w 0x2c0201fc03f0f81 0x13ca05ec3fb160e 0x1fc14340e382d2 0x8ac3c1407f882a) (w 0x1440468162821b 0x2a0c4f04051877a 0x4763d781d90b16 0x3600683c30939)))) (q (q (q (w 0x8942d8808d0281 0x30fc491412b8736 0x26744ec85b1011a 0x1643574137877a) (w 0x1bd4141879c8283 0x4062cf8100828b 0x24a0acc24503ad 0x854049415d8416)) (q (w 0x22e045809282c7 0x24a0b7c1d10125 0x21c04941c7838e 0x23e122808e810f) (w 0x24a0e8c2590125 0x9fc04941d784be 0x7de122821e83b3 0x24a100c2610125))) (q (q (w 0x9143f942038426 0x1ee03d80928417 0x24a042c0850125 0x944049408d811a) (w 0x85613e80928427 0x24a10fc24511cd 0x2bf4049422391aa 0x8ee5808092845f)) (q (w 0x24a11ecb1f0125 0x2e9c0494241949e 0x94661c8092849f 0x24a12ccc030125) (w 0x30dc049425b9132 0x97e5ed809284bb 0x24a130c6910125 0x30ec049426f961e))))) (q (q (q (q (w 0x9f65fe809284eb 0x24a13fcb970125 0x91410d428186fa 0xa0e12285b08437) (w 0x24a147cc1d0125 0x9146bc4291946a 0xaa621f80928527 0x1102155c2450e81)) (q (w 0x9145fb42bd848a 0xb1e1228abc858b 0x24a166cb1d0125 0xae404942ed988a) (w 0xbbe44e80928573 0x24a027c04f0125 0x16bc04940f381e6 0xbee48f809285eb))) (q (q (w 0x24a17ec4d30125 0x133404943018eca 0x4a609480928607 0x24a085c10b0125) (w 0x9140644095812a 0xc1625380928193 0x24a0e5c1cb0125 0xa1c049415582aa)) (q (w 0xc266638092850f 0x24a012c0250125 0x234c0494217842e 0xc4e27e80928617) (w 0x24a18ac8ad0125 0x2f8c04940818102 0x6b60d68092862f 0x24a078c0f10125)))) (q (q (q (w 0x31404943198a4e 0xc761228d0e818b 0x6720fcc1f90125 0x144049419d848a) (w 0x57e122815e80a3 0x24a03fc07f0125 0x16404941418282 0x2f605e809280b3)) (q (w 0x452049c1dd0125 0x1db414141158016 0x20e0418c4a83bb 0x9a071cd0101c5) (w 0x28c395424599c2 0x1cd40808445090e 0x10439887390e5a 0xc2080c2d50006))) (q (q (w 0x86c2c580931056 0x40400187390736 0x8445f481228127 0x162c3968c471056) (w 0x24c018816d030e 0x24e00187390202 0xb72080c1f3004d 0xb54095412382f6)) (q (w 0x28c080412b8126 0x3cc68581448203 0xb3c36c82450f22 0x151c16a80b70f22) (w 0x3ce04987950f3a 0x3cc0a2c15305b9 0x2dc5a540f38126 0x338408a40b785aa)))))) (q (q (q (q (q (w 0x1e742a380f3016e 0x2de3c887950f32 0x3ce16a812b0201 0xef4338826d04c1) (w 0x4ac07987c30146 0x514049808d05f2 0x3cc697417b8126 0x111411f40f382f6)) (q (w 0x61e17c83bd16da 0x121c0c3885d1a4d 0x1fec0ee4187822a 0x61c3df87c316f2) (w 0xb540bd820b01e6 0x12b41a4864a81e7 0x75c40c803708a2 0x25b40ae802d067e))) (q (q (w 0x2db405e86711122 0xef461e845f12e6 0x4ac16a808d0146 0xccc215402d8126) (w 0x9ac1de8b6d0e3e 0x339435d40378fc6 0x20c03e818d03ce 0x2c1ab807502ee)) (q (w 0x1f1c016803702a6 0xb604980b701e6 0x59201bc0a30489 0xfe2016c02d0256) (w 0x105403e80758332 0x54c10582dc8127 0x54c5bf8236816f 0xb66b2802c81e7)))) (q (q (q (w 0xe52095c17f05b9 0x23409d415d8b0a 0xe5c23b413b8822 0x5de0e186330966) (w 0x1c5a0bdc1fd0059 0x217438d418790ba 0x34c0cd81870b3e 0x61e0168d53052a)) (q (w 0x666398859f0e69 0x6640168187039d 0x604075418782f6 0x61c09180510532) (w 0xd9a028c17b1aa6 0x167c02886ff05ee 0xb43038027039e 0x1460bd8d5305aa))) (q (q (w 0x35d2075cba9026d 0x3ac381893d14da 0x23402880151b06 0x181c013821702f6) (w 0x14616a802d030e 0x61c02880b702f5 0x359401680d30392 0x94c50d8a6480a3)) (q (w 0x2de07984b11342 0x171a075ca090bf5 0x163420383b70502 0x1441cd80ea81e7) (w 0xb601681cf005a 0x7b2028c01300fd 0x3cc2fd407f85ee 0x3ce0468c2681d7))))) (q (q (q (q (w 0x44a09bc0ad0e4e 0x3cc39c872d090e 0xc52079c611004e 0x18cc079411396ea) (w 0xb5401680ad026e 0x297a079c02d0492 0x1cb427982cb016a 0x2b421d80f316ae)) (q (w 0x2a40fc40b5805a 0x54c16e80f3016a 0xb8c0ca40a981e6 0x152411c865e816b) (w 0x47405440f385c6 0x4de0a986528153 0x5ee39a843b13e1 0x2a43ce881f0f31))) (q (q (w 0x18e447f8230830f 0x61c05482f90c66 0x6544f887e2832b 0x61e0c386330152) (w 0x28205ac0b501e5 0x2a43cc80990b42 0xb644ba4099830e 0x2a40bd809905d2)) (q (w 0x2660c3802d015a 0x28605489f10f31 0x2d446482331515 0xef424e40b582a6) (w 0xba42d080b481e7 0x5ec04c81770142 0x61c01680ad0152 0x10545054099823a)))) (q (q (q (w 0x194c0c280c88143 0x6045ba40a98822 0xb404c816a815b 0x191c547819c8133) (w 0x2d62c884dd0772 0xb601686050131 0x266380812d0e31 0xb7a081c02d0205)) (q (w 0x31dc19d412d8316 0x9543e04177805a 0x48c089417b8b3a 0x5403981408247) (w 0x9c0ea8c7702f6 0xb540bb802d0c22 0x49458681b08303 0x44c0a041258e02))) (q (q (w 0xf5c092859d002a 0x184445f808d0302 0xacc0bb82d5014e 0x5dc302802d0206) (w 0x20445287c8814f 0x324203dc07b02a6 0x22fc0018167016e 0x29c0a9810305ba)) (q (w 0x31c1a84081805a 0x137c4d6813d089e 0x20410f84f2814f 0x73c040c02d18ee) (w 0x44e01681ae818f 0x20468a8547006d 0xb540168cfd0f32 0x1e44089816b01a6))))))))) (q (q (q (q (q (q (q (q (w 0xb5415740378102 0xde01b802d0566 0x95a089c02d0675 0x1b8c0de8333018a) (w 0xbe401f8b4b059e 0x33f4688863519fe 0xc01b802d0226 0xde063808102d6)) (q (w 0x2040fa816b0675 0xde16a802d006e 0x1cc57f80590615 0x166016803f811a) (w 0xb4110807f04f5 0x9c06e80ce8103 0x9dc02c86f50c22 0xb416a81031a9a))) (q (q (w 0x16600187270f3a 0x54c37a88e90499 0x194c20883d70c22 0x1c9c02c81031a9a) (w 0xb401b80030f3a 0x172420682e080b3 0xc5c04a853b1732 0xaec01b8021005a)) (q (w 0xb40f28003005a 0x81c38481ed0006 0x10408180511056 0x16401b800305aa) (w 0xbbc0398220818b 0x98c01b8021005a 0xb409782f90c72 0xc5a063c103018a)))) (q (q (q (w 0xb401b802114a2 0xbe40f682f900b2 0x3761318288819f 0x120c04081230e3d) (w 0x184401f822d0e0e 0xb5406380cf011a 0x16401680370042 0x1ec0a6403f818a)) (q (w 0xfe062803f02a6 0x16544fb824d0dd9 0x10444b18481041e 0xb54020803f006e) (w 0xdc09b80030e72 0x120c6a74041807e 0xb409782f90256 0xdec2408d7480f7))) (q (q (w 0x9bc4b18707004e 0x33c20883d70c22 0xdc16a810300f6 0x166020803f00b2) (w 0x10402c81530275 0x1ce201fc037007e 0x5ac0f24041850a 0xc0168cff0082)) (q (w 0x6dc1e24041807e 0x80458b826f012e 0x23410e827b0446 0x5ac010802d05aa) (w 0xfc02080370146 0x106028882a807f 0xb43998cff0121 0xfa02cc03f0006))))) (q (q (q (q (w 0x204468a407b9262 0xb400f828d007e 0xb463b816a8103 0xb4058807b0102) (w 0x24cc02f816a80f7 0x23ac3ef81ff0fbe 0xb403d8c670b4a 0x5fc04c4081807e)) (q (w 0x16943cb865307ae 0x20402c803f00f6 0x7f401fc037005a 0x9c252870080b3) (w 0xb544da874701b2 0x73c20b8d4d052a 0xfc01681610b46 0x35c12d407b806e))) (q (q (w 0x8403d81e1136a 0xb40e78d4d18ce 0x2bba03dc037007e 0x1c042508595080e) (w 0x168c20b807b05ee 0xfc01b802d02c2 0x181401f402d80b2 0x4c0a1402d805a)) (q (w 0xcfc26140138846 0x1ce407b872c806f 0xfe001802d0e4a 0x234039825d04b5) (w 0x1ee180814e80b3 0x1de400180d30461 0xb4036802d02f2 0x45c00181208103)))) (q (q (q (w 0x25e04086090102 0x20604b80590101 0x1c9203dc08d00f5 0x13c0168081008a) (w 0x1160408613005a 0x11439280eb0005 0x13e016804f005a 0x38a036c00300d9)) (q (w 0x1b2027c04f005a 0x13e027802d0c0a 0x64045858b0311 0x11430a806b0e72) (w 0x442035c003009e 0xc035872d0822 0x13a035c04f008a 0x15ba035c06b0c12))) (q (q (w 0x8341fc83b302ba 0x8a4073406d8822 0x2e643298a2d09aa 0x15c0308221051e) (w 0x21400784110482 0x1cc4288806d04a2 0x1ac01f873303ca 0xc022804f022e)) (q (w 0x13a007c04f0c12 0x13c139800f00b2 0x3c309804e801f 0x1e400c872c801f) (w 0x17bc4fb8252809f 0x13c2088013108e 0x2c0a9807b0e72 0x94c2578874809f)))))) (q (q (q (q (q (w 0x104400988470a12 0x1140278145007e 0xb4007803b02a6 0x3c01d86130006) (w 0x3c01d8609005a 0x4e4498400f805a 0x4043bf4013805a 0xfe016878b0076)) (q (w 0x35c401f83970de5 0x1e2c3928013016a 0xc016803b0f0e 0x722009c00f0416) (w 0x4e0078013022e 0x82c0168d011261 0x3a009c013001e 0x4e00981170392))) (q (q (w 0xb439281050e61 0x432001c003001e 0x59201fc00f005a 0xfc0168d010272) (w 0x1160dd803f8026 0x643df80a904e5 0x3c02285a70fb2 0x13e001803f0026)) (q (w 0x3c0278c670089 0x18541fe82a4809f 0x333400780450b4e 0x1d4009804f007e) (w 0x4c001804f0112 0xfc08b800f0592 0x1aec6c0871e807f 0x13d400c817106ae)))) (q (q (q (w 0x219407d8a18808b 0x11432981531a6e 0x4c00180831a6e 0xfc01d800b02a6) (w 0x45c00782c9005a 0xe016803f0076 0x4e129812d14c9 0x1cca01fc15310e2)) (q (w 0x4e44f840458122 0x1e1c007815f005a 0xa027c003005a 0x47402780038c26) (w 0x1e14048800e809f 0xc027802d1a02 0x3c302810c8007 0x3e001802d01a6))) (q (q (w 0x224461e82db011d 0xb603983bd14be 0xe0018609001d 0x63468e8d1f1555) (w 0xa007c1530f92 0x22c0d3404f861e 0xef405e83cb01a2 0x9cc00181630396)) (q (w 0xc1de80d10736 0x28a424787de80c3 0x30c26183b30992 0x3b2035c0030ac6) (w 0xa74001406d80c2 0x1e613c800280eb 0xa03dc33d0005 0x58c00140818432))))) (q (q (q (q (w 0x23e14f8002810b 0xa04bc3230005 0xc940014099864e 0x2c61a180028153) (w 0x81205ac32b0005 0x1dc00140bd809e 0x316101800280ef 0xa063c2a70005)) (q (w 0xd0400140cf863e 0x34e0ad800281a3 0xa06ccbf10005 0x96400140e397d6) (w 0x3ae2b1800281cf 0xa025c04f0095 0x9fc001404f86e2 0x3de148800281db))) (q (q (w 0xa07dc2930005 0xaac00141018552 0x41615e80028207 0xa088c4530005) (w 0xd6400141138572 0x4864248002822f 0xa091c2fb0005 0x29400141258922)) (q (w 0x4ae0988002814b 0xa096c4930005 0xe6400141319756 0x4e652d8002826f) (w 0xa09dc3050005 0x18c001413d981a 0x5060ab800280c7 0xa0a1cab90005)))) (q (q (q (w 0x2814001414f82aa 0x55e0c8800282ab 0xa0adc3090005 0xc4c0014025804a) (w 0x57e0d0800282bb 0xa0b0c1ad0005 0x351400140f181e2 0x336066800282c7)) (q (w 0xbb2001cab30005 0xd8432541718446 0x137c43c89ad183e 0xcea0bbc0b10242) (w 0x2e4083417980c2 0xdd41c2802f102e 0x7bc0f883e30326 0x71c43c80a3042a))) (q (q (w 0x68c5bb808b0606 0x5dc0bc8141026e 0x31403b806d00c2 0x23c1ae812c8173) (w 0x4c40b8410782b6 0x4dc00f808f0116 0x1b4030841909e6 0x18a05cc0730172)) (q (w 0xa8c05c41778c2a 0x21416940b980c2 0x5a40a4812e82f3 0x2a4196808502f2) (w 0x5e60ec830282d3 0x153c467875106f1 0xfac143417f8116 0x606188847f07e2))))))) (q (q (q (q (q (q (w 0x27c243806b0fb1 0x9c06184c30992 0x130c0858181024e 0x2d04061807501d6) (w 0x3140fd80b902b6 0x2140028169019e 0x33c467843680d7 0x1ac0458009055a)) (q (w 0x402035c0b902d2 0x33c035808f02f2 0x1ae05c80c502d2 0x131c16683ed0631) (w 0x30c085801102e2 0x940928143016a 0x31603580b9013f 0x6ac02a835f098d))) (q (q (w 0x1b2c0e8827b038e 0x2d403c80c70216 0x2e4012806b018a 0xfe2012c0b90082) (w 0x5fc2a78213071e 0x21e422d8aed074a 0x940e7809f0c0e 0xe6c07840258172)) (q (w 0x21408981110246 0x4bc00c83288083 0x18240bb82730696 0x9605c80250082) (w 0x4a406881c718b9 0x50c04c80b5034a 0x321c392404181a6 0x4406880ec80ab)))) (q (q (q (w 0x940ae82248023 0x4ec04380cc80d7 0xbf406e4079842e 0xa4096808f04be) (w 0x1e428b807304b6 0x940a2802500d6 0x1ac02c802480d7 0x3e00781e280b3)) (q (w 0xafc5f7896102e9 0x1440cb406b804e 0x2bfc096806b0832 0x2d040fd81330282) (w 0x57411d80e70616 0x18428b82dd00e6 0x2344c883b301ae 0x9412d80290986))) (q (q (w 0x1442dd827480a3 0x96c01484c30992 0x5042794051804a 0x1fc37d406b90ca) (w 0xca403582fd04be 0x94039806104b6 0x92028c0510efe 0x96028815305ba)) (q (w 0x92028cd2502a1 0x249c012c0590c12 0xcea02cc15b044a 0x5840308059013e) (w 0x21a426140598736 0xf641c583f90782 0x16404582251322 0x1fc41bc4059804a))))) (q (q (q (q (w 0x134401b406b9112 0x338c045806a806f 0x10428b80a3020e 0x9401b807300c2) (w 0x33c186403780b2 0x15602a87388083 0x1660f881eb03a1 0xdc036876f1459)) (q (w 0xde01b81cf004a 0x186030841905ce 0x4421881d90fd9 0x338c0ad889500f6) (w 0x3dc0b18615016a 0x9401b817700e6 0x44c169401180c2 0x148c0bd81d4804b))) (q (q (w 0x1844013801f004a 0x2d5a01bc1130022 0xde00a80370242 0x75417c82350151) (w 0xfc08980250a46 0x9f42b34025806e 0x22c1fc8543074e 0x940ad816f071a)) (q (w 0x5ac08980110576 0x4840e240258022 0x9601280b4806f 0x23c40d98a2f0be9) (w 0xab40b7838d0116 0xfe042801102b6 0xfc03a80850081 0x94a01fc077004a)))) (q (q (q (w 0xfc0b54041823e 0x90c29f403f8022 0x9401f814300c3 0x13cc0a4852280d7) (w 0xfc0a78099065a 0x1b2a035c06b000a 0x94036c1310286 0x2fc0204079807e)) (q (w 0x16415682150176 0x1e40d9823d049e 0x94008806b02a6 0x96008816b007e) (w 0x22c2a1822f07f1 0x2dda01fc16f071a 0xaec0088095009e 0x1d403b8025010a))) (q (q (w 0x2545bb803f02b6 0xaec03b80250022 0x1b405a403f810a 0xfc008802505ea) (w 0x44309801102d6 0x5aa012c0110c0a 0x94008807702be 0xfc098815e807f)) (q (w 0x440b58011004a 0x2d5a012c1c90023 0x51c5b44037806e 0x94008820b044a) (w 0x2c401b817d03f6 0x2a201bc32d019e 0x72201bc03700c2 0x4401b803f800a)))))) (q (q (q (q (q (w 0x4401f839b16c2 0x89c5b1804a806f 0x309c033812a807f 0x94002801107fe) (w 0xef4303849c8083 0x12e0208015006e 0x12c00280910fb5 0x29a020c0110082)) (q (w 0x12e5ab89210162 0x13e0058153016e 0x47401bc0370082 0x1472020c0110592) (w 0x444bd82e503f6 0x16600286550736 0x16602c81470449 0x16400280f50bf5))) (q (q (w 0xde01b80410736 0xb5c37f85450149 0x16140b9862e8083 0x46c3c580d90bfa) (w 0x16617887810e7e 0x9401b858b01b1 0xb1c210820e80c3 0x25ec2c588d91ad6)) (q (w 0x1843ec82f900f6 0xdc0d9839b0022 0x434008822b004a 0x9600882c90022) (w 0x3642c284690081 0x1f62020c7d50022 0x1f540088041103e 0x1f52020c731023a)))) (q (q (q (w 0x10413188d904d6 0x309a020c01100f6 0x4d4008406180ce 0x1954002804100c2) (w 0x2362035c037004a 0x55a036c00500f6 0x44303802701ca 0x2741d8407580f6)) (q (w 0x11c3578387005e 0x37c251803d056e 0xe4161870301ae 0x20a401381d306f2) (w 0x1d42b087e301aa 0x1d5c3e680150cea 0xac4135826704ca 0x1040df81b302b2))) (q (q (w 0x184008882313b2 0x9432a800500da 0xbe0358263006e 0xbc03d88d91255) (w 0xdc008806b04c6 0x2d2a017c025000a 0x443c3842b00b2 0x9ac00d86310caa)) (q (w 0xbc3c1811d0f0e 0x4401b8025000a 0x272c4b281f68037 0xc28a809705a2) (w 0x1ec0598a7b01f2 0x54c01b81b50022 0x15dc04b40038036 0x131403d80f9052e))))) (q (q (q (q (w 0xd2c00d80370166 0xe00880030416 0x7a200dc2470371 0x9ac0298271007e) (w 0x6c2cc402585e6 0xd2c2d28933039a 0x11400180110c0a 0x1e1200dc0050022)) (q (w 0x6e008801b006a 0xbe1e180810b01 0x3ca01ac6110005 0x6c01a802d0012) (w 0x184c001c0110006 0xb630a80028037 0x2a3c017863f0131 0x1824001402f8102))) (q (q (w 0xde0dd8002806b 0x4401b831d0005 0x6408c87be8073 0x6c1cd87d90d32) (w 0x4401b85a7006a 0xc01680630072 0xc00880371a26 0xc6c41f8a648007)) (q (w 0x54c025800302a6 0xc02780030016 0x660d181248007 0x53200dcc9f0169) (w 0xb60378151015a 0x49415681b503ed 0x19c00d40358206 0xa402140378186)))) (q (q (q (w 0x362400c4029918e 0x5540ef81e3005a 0x52c0a680230016 0xb02005c00302a6) (w 0x226c03e87c901d2 0x8e0a5814d0046 0x1422b8037184d 0x5413589310022)) (q (w 0xa400880730032 0x58c00d40298006 0x140088147005e 0x2d40338050805b) (w 0xb400681630036 0x3600280030022 0x9ac00a802f0d5d 0x13cc0088005001a))) (q (q (w 0xa4001892f0052 0xff40778070801b 0x68c0138b81118e 0xc09281170c22) (w 0x82c10f87c30c26 0x4400685a1002a 0x3a005c00b001b 0x2c0a983c71336)) (q (w 0x62005c00d0006 0xfb4064400d822e 0x146404981511082 0x2a007c61101fa) (w 0x2c44124015823a 0x6e00a834a8033 0xc0068607001d 0x4402d80110016)))))))) (q (q (q (q (q (q (w 0x121c02f400f8036 0x1e1430289330fbe 0x9c00a8c6711d6 0x4400d85a5001e) (w 0x3c00a8d12801f 0xd2007c0110036 0x13fc05081970032 0x18c0a680ef0056)) (q (w 0x30d404488c712fe 0xc00780070012 0x8a003c0110016 0x614568400982a6) (w 0x3e6b280068017 0xd2a00ac0910d89 0x3043c24019801e 0x642d287010dc6))) (q (q (w 0x1c005800f0022 0x1044150401b8006 0x87c38087b50fbe 0x185430480190b4a) (w 0x1c008800f0036 0x1444d8014801f 0x60c0a580ef001a 0x4400789df0a62)) (q (w 0x1a001c0070006 0xe001815310f6 0xc1394005839e 0x3600180a2800f) (w 0x20a2007c00302d5 0x563f1878719b2 0x2d2a00ccb4b0e05 0x5439a401b845a)))) (q (q (q (w 0x3401380050036 0x3c00182730022 0xc0078165002b 0x8e05580108037) (w 0x1b2c047855d0039 0x844988001026e 0x172000c0030022 0x13cc1078c85026e)) (q (w 0x107c000878b0dae 0x1cc00182730022 0x1bb415087388003 0xf3c2a788fd0002) (w 0x446338015004e 0x9cc116800f0036 0x1400684b90006 0x38408481388003))) (q (q (w 0x26c0c783db0162 0x20d41e9839f07f2 0x135456984bb027a 0x194c0068a2d079e) (w 0x6c000801700ae 0x54002800f0006 0x400989208003 0x1cc46380fa8003)) (q (w 0x4fc3f140138022 0x3c1168b4b0faa 0x340138011000a 0x4400c800304e6) (w 0xc1398005045a 0xc418386e8802b 0x5c0188706802f 0x1400080110126))))) (q (q (q (q (w 0x1dfa00bc015001e 0x1b5c1078411097a 0x2d2c3c380930b16 0x4400b86f30f16) (w 0x3c002822d0002 0x41200bc00304e6 0x1cc00983cf06ee 0x4009c0110282)) (q (w 0x13cc00a80170006 0x3c008801718ce 0x541168022802b 0x660018273000a) (w 0x6414280030025 0x5c63380150f16 0x3c00280010022 0x2d82009c00304e6))) (q (q (w 0xf2c04481a70346 0x5600183bd184e 0x54c0aa800b0195 0x600080130012) (w 0x260088c810411 0x2e64081f316f1 0x1d7c3f180250585 0x15a400881f30fa2)) (q (w 0x225c28f401381ca 0x44105800b0026 0x287a005c00d004e 0x22342a3828b07fa) (w 0x1dfc3c587870f06 0x1cc1e580db0016 0x3c0018011077a 0xc139811d000a)))) (q (q (q (w 0x237417c8c808017 0x304416140138b32 0x76c1054017979e 0x5c03482690026) (w 0x1524006802701ca 0xc0b580010022 0xca009c00b000a 0x70405e83910092)) (q (w 0x67c33c868b1ad6 0x46c0d486750f0e 0xcb419b833505fe 0x9a414d86390496) (w 0x43c2a486d713ce 0x1e0439f85690002 0x443c185a70f16 0x5ac00980650e1e))) (q (q (w 0x4e0058003000a 0x1b44134800500a9 0x2c00080178a92 0xc13980110026) (w 0x162c0b686468017 0xbe400782ea8027 0x45401d80e502ce 0x4400580051a76)) (q (w 0x1cb427587308033 0x4c260801917f6 0x8dc05880051a76 0x2c08a803b0006) (w 0x660a988708027 0x2c00380130002 0xa340728008800f 0x7c1468bd7003e)))))) (q (q (q (q (w 0x4463384f30013 0x3c003800d004e 0x1324057400b800a 0x1dfc003801f091e) (w 0x28c01380050f16 0x319c27980030016 0x2e00780070022 0x7c146800f196d)) (q (w 0x1c14287250022 0x1ce4001801101fe 0xc13980050016 0x13416280e28017) (w 0x8dc00880b109be 0x2e005882b000e 0x1c0068009004d 0x2da2004c005001e))) (q (q (w 0x19540088b130ad6 0x27dc2578bc88027 0x1e0c0098787056a 0x243c289e70f16) (w 0x4426a83cf000a 0x3c00085490006 0x4400b80070016 0x319c279800b0002)) (q (w 0x640038011001e 0xc139800b0002 0x41407788c6800b 0x4001801100e6) (w 0x3404180148003 0x140008005001e 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h77 h95 h96 h97 h103 h109 h114 h123 h125 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2565329 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1039,Z2028,(R Z3015 u114 114)⟩,⟨Z340,Z1218,Z2223,Z3491⟩,⟨Z556,(R u32 Z1413 32),Z2474,Z3935⟩,⟨Z808,(R u103 Z1777 103),(R (R Z2750 u119 119) u125 125),Z4042⟩⟩,⟨⟨(R u65 Z118 65),Z1074,Z2056,(R (R Z3093 u59 59) u188 188)⟩,⟨Z395,Z1273,Z2257,Z3642⟩,⟨Z613,(R (R Z1494 u77 77) u95 95),(R u34 (R u18 Z2560 18) 34),Z3962⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),(R u63 Z2815 63),Z4085⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1121 82),(R u34 Z2128 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3848⟩,⟨(R Z722 u77 77),(R u126 Z1535 126),(R u123 Z2640 123),Z3984⟩,⟨Z936,(R u103 Z1894 103),Z2904,Z4136⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1181 u95 95) u119 119),Z2183,(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z528,(R (R Z1367 u59 59) u155 155),(R u126 Z2367 126),Z3912⟩,⟨Z784,(R (R u32 Z1629 32) u160 160),(R Z2695 u114 114),Z4014⟩,⟨(R u18 Z974 18),(R u98 Z1944 98),Z2946,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1052,(R u103 Z2041 103),(R u127 (R u123 Z3051 123) 127)⟩,⟨(R u103 Z344 103),(R Z1230 u96 96),Z2230,Z3498⟩,⟨Z562,Z1440,(R (R Z2485 u111 111) u128 128),Z3940⟩,⟨Z816,(R u103 Z1789 103),(R Z2778 u62 62),Z4047⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1083 18),Z2067,(R u123 Z3100 123)⟩,⟨Z401,Z1282,Z2262,Z3697⟩,⟨Z617,(R (R Z1498 u77 77) u125 125),Z2604,Z3967⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),(R Z2829 u39 39),Z4095⟩⟩,⟨⟨(R u1 Z200 1),(R Z1151 u151 151),(R u98 Z2145 98),(R u126 (R Z3228 u125 125) 126)⟩,⟨Z488,(R u82 Z1328 82),Z2329,Z3868⟩,⟨(R (R Z772 u77 77) u111 111),(R Z1547 u96 96),Z2656,Z3995⟩,⟨Z950,(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128),Z4141⟩⟩,⟨⟨Z308,(R u32 Z1190 32),(R (R Z2195 u59 59) u171 171),(R u63 Z3272 63)⟩,⟨Z539,(R u123 Z1382 123),(R u126 Z2371 126),Z3916⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1663 1) 34),Z2700,Z4023⟩,⟨(R u82 Z998 82),Z1955,(R Z2963 u125 125),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1059,(R u103 Z2045 103),(R u127 (R u123 Z3061 123) 127)⟩,⟨(R Z374 u136 136),Z1239,Z2240,Z3602⟩,⟨(R Z590 u140 140),Z1452,Z2499,Z3945⟩,⟨(R Z826 u96 96),Z1799,(R u126 Z2787 126),Z4056⟩⟩,⟨⟨Z141,(R u82 Z1103 82),(R u109 Z2097 109),(R u63 Z3135 63)⟩,⟨Z405,Z1288,Z2268,Z3793⟩,⟨(R Z695 u142 142),(R u32 Z1502 32),(R (R Z2619 u59 59) u179 179),Z3975⟩,⟨(R u82 Z906 82),Z1850,Z2869,Z4116⟩⟩,⟨⟨(R u65 Z227 65),Z1158,(R u98 Z2154 98),(R u63 Z3235 63)⟩,⟨Z498,(R u82 Z1334 82),(R u109 Z2356 109),Z3897⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R u63 (R u32 Z1563 32) 63),Z2678,Z4006⟩,⟨Z962,(R u34 Z1918 34),Z2922,Z4149⟩⟩,⟨⟨Z329,(R u32 Z1197 32),Z2200,Z3318⟩,⟨Z544,Z1394,(R u63 Z2392 63),Z3922⟩,⟨(R u32 Z793 32),(R u34 (R Z1729 u2 2) 34),(R Z2722 u181 181),Z4029⟩,⟨(R u82 Z1008 82),(R u103 Z1997 103),(R Z2990 u62 62),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1069,Z2052,Z3071⟩,⟨Z383,Z1260,Z2253,Z3635⟩,⟨Z598,(R Z1470 u157 157),(R (R Z2538 u97 97) u114 114),Z3956⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),Z2795,Z4061⟩⟩,⟨⟨Z176,(R u82 Z1113 82),(R Z2114 u97 97),(R u126 Z3220 126)⟩,⟨(R u65 Z434 65),(R u18 Z1302 18),Z2272,Z3820⟩,⟨(R Z718 u77 77),(R Z1525 u62 62),Z2624,Z3979⟩,⟨Z917,(R u109 Z1886 109),(R Z2884 u184 184),Z4121⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),(R u63 Z3240 63)⟩,⟨Z518,Z1355,(R u126 (R u109 Z2361 109) 126),Z3902⟩,⟨(R u32 Z780 32),(R u63 Z1573 63),Z2690,Z4010⟩,⟨Z966,(R u98 Z1937 98),(R (R Z2938 u59 59) u185 185),Z4156⟩⟩,⟨⟨(R u103 Z333 103),Z1211,Z2211,Z3357⟩,⟨Z548,(R u32 Z1401 32),(R Z2458 u176 176),Z3929⟩,⟨(R u32 Z797 32),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2745,Z4034⟩,⟨Z1021,(R (R (R u103 Z2009 103) u111 111) u119 119),(R u126 Z2998 126),Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1044,Z2031,(R u127 (R u123 Z3045 123) 127)⟩,⟨(R u103 Z341 103),Z1224,Z2224,Z3493⟩,⟨Z557,Z1423,Z2476,Z3936⟩,⟨Z810,(R u103 Z1778 103),(R (R Z2752 u119 119) u125 125),Z4044⟩⟩,⟨⟨(R u65 Z125 65),Z1076,Z2057,(R (R Z3094 u59 59) u188 188)⟩,⟨Z396,Z1274,Z2258,Z3644⟩,⟨Z614,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3963⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),(R u63 Z2817 63),Z4087⟩⟩,⟨⟨(R Z190 u66 66),Z1126,(R u34 Z2131 34),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3849⟩,⟨Z723,(R u126 Z1536 126),(R Z2643 u119 119),Z3985⟩,⟨Z940,(R u109 Z1898 109),(R (R Z2906 u119 119) u128 128),Z4137⟩⟩,⟨⟨(R Z298 u66 66),Z1182,(R (R Z2191 u59 59) u171 171),(R u63 Z3269 63)⟩,⟨Z529,(R u123 Z1371 123),Z2368,Z3913⟩,⟨(R u32 Z785 32),(R (R u32 Z1630 32) u160 160),(R Z2696 u114 114),Z4017⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z2948,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1053,(R u103 Z2042 103),(R u127 (R u123 Z3055 123) 127)⟩,⟨(R u103 Z345 103),(R Z1234 u96 96),Z2231,Z3517⟩,⟨Z563,(R Z1442 u96 96),(R (R Z2486 u111 111) u128 128),Z3942⟩,⟨Z818,(R u103 Z1790 103),(R u126 Z2781 126),Z4048⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1087 18),(R Z2086 u45 45),(R u123 Z3101 123)⟩,⟨Z402,Z1283,Z2265,Z3745⟩,⟨Z621,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2606,Z3970⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),Z2859,Z4097⟩⟩,⟨⟨(R u1 Z206 1),(R Z1153 u151 151),(R u98 Z2148 98),(R (R u126 Z3229 126) u128 128)⟩,⟨Z489,(R u82 Z1329 82),Z2342,Z3872⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u63 (R u32 Z1557 32) 63),Z2665,Z3996⟩,⟨Z951,(R u34 Z1912 34),(R Z2911 u128 128),Z4143⟩⟩,⟨⟨Z314,(R u32 Z1191 32),(R (R Z2196 u59 59) u171 171),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z541,(R u123 Z1383 123),(R u126 Z2374 126),Z3918⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),Z2709,Z4025⟩,⟨(R u82 Z999 82),(R u103 Z1985 103),Z2965,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1063,(R u103 Z2046 103),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R Z376 u136 136),Z1247,Z2242,Z3613⟩,⟨Z594,Z1454,Z2511,Z3950⟩,⟨(R Z827 u96 96),(R u34 Z1800 34),(R u126 Z2788 126),Z4057⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1107 82),(R u109 Z2102 109),(R u63 Z3137 63)⟩,⟨Z406,(R u18 Z1293 18),Z2269,Z3794⟩,⟨Z713,(R u32 Z1503 32),(R (R Z2620 u59 59) u179 179),Z3976⟩,⟨(R u82 Z907 82),Z1852,(R Z2880 u184 184),Z4118⟩⟩,⟨⟨(R u65 Z232 65),Z1161,(R u98 Z2157 98),(R u63 Z3236 63)⟩,⟨(R Z509 u66 66),Z1337,(R u109 Z2357 109),Z3899⟩,⟨Z777,(R u63 Z1566 63),Z2679,Z4007⟩,⟨Z963,(R u34 Z1922 34),(R (R Z2933 u59 59) u185 185),Z4153⟩⟩,⟨⟨(R u103 Z330 103),(R u32 Z1199 32),(R u123 Z2204 123),Z3324⟩,⟨Z545,(R u32 Z1395 32),(R u63 Z2401 63),Z3923⟩,⟨(R u32 Z794 32),(R u98 Z1735 98),(R Z2724 u181 181),Z4030⟩,⟨(R u82 Z1009 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R Z2991 u62 62),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1070,Z2053,Z3085⟩,⟨Z387,Z1262,Z2254,Z3637⟩,⟨Z608,(R Z1471 u157 157),(R (R Z2539 u97 97) u114 114),Z3957⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R Z2802 u114 114),Z4062⟩⟩,⟨⟨Z184,(R u82 Z1114 82),Z2117,(R u126 Z3221 126)⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),Z2273,Z3823⟩,⟨(R Z719 u77 77),Z1532,(R u123 Z2629 123),Z3981⟩,⟨Z922,(R u109 Z1887 109),Z2897,Z4122⟩⟩,⟨⟨Z275,(R Z1178 u119 119),Z2166,(R u63 Z3244 63)⟩,⟨Z519,(R (R Z1363 u59 59) u155 155),(R u109 Z2362 109),Z3904⟩,⟨Z781,(R u32 Z1617 32),Z2691,Z4011⟩,⟨Z967,(R u98 Z1938 98),(R u123 Z2940 123),Z4158⟩⟩,⟨⟨Z334,Z1212,(R u123 Z2212 123),Z3359⟩,⟨Z550,Z1404,(R Z2459 u176 176),Z3931⟩,⟨Z804,Z1746,(R (R Z2747 u119 119) u125 125),Z4036⟩,⟨Z1023,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u126 Z3003 126),Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1048,(R u103 Z2039 103),(R u127 (R u123 Z3049 123) 127)⟩,⟨(R u103 Z342 103),Z1227,Z2228,Z3495⟩,⟨Z560,Z1428,(R (R Z2482 u111 111) u128 128),Z3937⟩,⟨Z812,(R u103 Z1779 103),Z2753,Z4045⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1077 18),Z2063,(R (R Z3096 u59 59) u188 188)⟩,⟨Z399,Z1277,Z2259,Z3649⟩,⟨Z615,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2594,Z3964⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R u63 Z2821 63),Z4091⟩⟩,⟨⟨(R Z191 u66 66),Z1129,(R u34 Z2132 34),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨(R Z455 u77 77),(R u82 Z1323 82),(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3854⟩,⟨Z724,(R u126 Z1545 126),Z2647,Z3986⟩,⟨Z948,Z1905,(R (R Z2907 u119 119) u128 128),Z4138⟩⟩,⟨⟨(R Z299 u66 66),(R u32 Z1184 32),(R Z2192 u171 171),(R u63 Z3270 63)⟩,⟨Z531,(R u123 Z1376 123),(R u126 Z2369 126),Z3914⟩,⟨Z786,(R (R u32 Z1631 32) u160 160),(R Z2697 u114 114),Z4018⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),(R u123 Z2952 123),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1057,(R u103 Z2043 103),(R u127 (R u123 Z3056 123) 127)⟩,⟨(R u103 Z346 103),Z1235,Z2233,Z3553⟩,⟨Z564,(R Z1446 u96 96),(R Z2487 u128 128),Z3943⟩,⟨Z821,(R u103 Z1791 103),Z2782,Z4051⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1088 18),(R u109 Z2091 109),(R u123 Z3105 123)⟩,⟨Z403,Z1285,Z2266,Z3756⟩,⟨Z671,Z1500,(R (R Z2615 u59 59) u179 179),Z3972⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),Z2865,Z4099⟩⟩,⟨⟨(R u65 Z221 65),(R Z1154 u151 151),(R u98 Z2151 98),(R u63 Z3232 63)⟩,⟨Z495,(R u82 Z1331 82),Z2344,Z3895⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R u63 (R u32 Z1560 32) 63),Z2670,Z3999⟩,⟨Z960,(R u34 Z1916 34),Z2912,Z4145⟩⟩,⟨⟨Z317,Z1192,Z2198,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z542,(R u123 Z1387 123),(R u126 Z2375 126),Z3919⟩,⟨(R u32 Z791 32),(R u34 (R u1 Z1668 1) 34),Z2713,Z4026⟩,⟨(R u82 Z1000 82),(R u103 Z1988 103),Z2968,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨Z88,Z1064,(R u103 Z2047 103),(R u127 (R u123 Z3063 123) 127)⟩,⟨Z380,Z1248,Z2250,Z3632⟩,⟨Z595,Z1457,Z2525,Z3952⟩,⟨(R Z828 u96 96),(R u34 Z1802 34),(R u126 Z2793 126),Z4059⟩⟩,⟨⟨Z172,(R u82 Z1108 82),(R u109 Z2103 109),(R u63 Z3139 63)⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2270,Z3799⟩,⟨Z715,(R u32 Z1512 32),(R u123 Z2622 123),Z3977⟩,⟨(R u82 Z910 82),(R u109 (R u103 Z1880 103) 109),(R Z2881 u184 184),Z4119⟩⟩,⟨⟨(R u65 Z233 65),Z1167,(R u98 Z2160 98),(R u63 Z3238 63)⟩,⟨(R Z510 u66 66),Z1341,(R u126 (R u109 Z2358 109) 126),Z3900⟩,⟨Z778,(R u63 Z1571 63),Z2680,Z4008⟩,⟨Z964,(R u98 Z1932 98),(R (R Z2934 u59 59) u185 185),Z4154⟩⟩,⟨⟨Z331,(R u32 Z1200 32),(R u123 Z2206 123),Z3325⟩,⟨Z546,(R u32 Z1399 32),Z2435,Z3924⟩,⟨Z795,(R u98 Z1736 98),(R Z2726 u181 181),Z4031⟩,⟨(R u82 Z1011 82),(R (R u103 Z2006 103) u111 111),(R u126 Z2992 126),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1071,Z2054,Z3091⟩,⟨Z388,Z1267,Z2255,Z3639⟩,⟨Z610,(R Z1473 u157 157),(R u34 (R u18 Z2551 18) 34),Z3958⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),(R u63 Z2808 63),Z4063⟩⟩,⟨⟨Z185,(R u82 Z1115 82),(R u34 Z2122 34),(R u126 Z3222 126)⟩,⟨(R u65 Z441 65),(R u18 Z1306 18),Z2274,Z3842⟩,⟨(R Z720 u77 77),(R u126 Z1533 126),Z2630,Z3982⟩,⟨Z926,(R u109 (R u103 Z1892 103) 109),Z2898,Z4133⟩⟩,⟨⟨Z287,(R (R Z1179 u95 95) u119 119),Z2170,(R u63 Z3245 63)⟩,⟨Z522,(R (R Z1364 u59 59) u155 155),(R u126 (R u109 Z2363 109) 126),Z3907⟩,⟨Z782,(R (R u32 Z1627 32) u160 160),Z2692,Z4012⟩,⟨Z970,(R u98 Z1942 98),(R u123 Z2941 123),Z4159⟩⟩,⟨⟨(R u103 Z335 103),Z1214,(R u123 Z2216 123),Z3488⟩,⟨Z551,(R u32 Z1407 32),(R Z2460 u176 176),Z3932⟩,⟨Z805,(R Z1768 u39 39),(R (R Z2748 u119 119) u125 125),Z4039⟩,⟨Z1027,Z2011,(R u126 Z3004 126),Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1051,(R u103 Z2040 103),(R u127 (R u123 Z3050 123) 127)⟩,⟨Z343,(R Z1229 u96 96),Z2229,Z3496⟩,⟨Z561,Z1436,(R (R Z2484 u111 111) u128 128),Z3938⟩,⟨Z814,Z1781,Z2763,Z4046⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1081 18),Z2064,(R u123 Z3099 123)⟩,⟨Z400,Z1280,Z2261,Z3651⟩,⟨Z616,(R (R (R Z1497 u77 77) u95 95) u125 125),Z2600,Z3965⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),(R u63 Z2824 63),Z4093⟩⟩,⟨⟨Z194,Z1136,(R u34 Z2134 34),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z486,(R u82 Z1325 82),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3866⟩,⟨Z755,(R u126 Z1546 126),Z2652,Z3991⟩,⟨Z949,(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128),Z4139⟩⟩,⟨⟨Z300,(R u32 Z1187 32),(R (R Z2193 u59 59) u171 171),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z532,Z1381,Z2370,Z3915⟩,⟨(R u32 Z787 32),(R (R u32 Z1632 32) u160 160),(R Z2699 u114 114),Z4020⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),(R u123 Z2954 123),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1058,(R u103 Z2044 103),(R u127 (R u123 Z3057 123) 127)⟩,⟨Z347,Z1236,Z2235,Z3559⟩,⟨Z565,Z1447,Z2488,Z3944⟩,⟨(R Z824 u96 96),(R Z1796 u97 97),Z2783,Z4054⟩⟩,⟨⟨Z139,(R u18 Z1094 18),(R u109 Z2096 109),(R Z3123 u128 128)⟩,⟨Z404,Z1287,Z2267,Z3765⟩,⟨(R Z694 u142 142),(R u32 Z1501 32),(R (R Z2616 u59 59) u179 179),Z3973⟩,⟨(R u82 Z903 82),(R u98 Z1841 98),Z2866,Z4115⟩⟩,⟨⟨(R u65 Z226 65),(R Z1155 u151 151),(R u98 Z2152 98),(R u63 Z3234 63)⟩,⟨Z497,(R u82 Z1332 82),(R (R Z2354 u45 45) u62 62),Z3896⟩,⟨(R (R Z775 u95 95) u111 111),(R u63 (R u32 Z1562 32) 63),Z2673,Z4000⟩,⟨Z961,(R u34 Z1917 34),Z2919,Z4147⟩⟩,⟨⟨Z328,(R u32 Z1196 32),(R u123 Z2199 123),Z3317⟩,⟨Z543,(R Z1388 u95 95),(R u63 Z2388 63),Z3921⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),(R Z2721 u181 181),Z4028⟩,⟨(R u82 Z1007 82),(R u103 Z1991 103),Z2969,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1065,Z2051,(R u123 Z3068 123)⟩,⟨Z382,Z1251,Z2252,Z3633⟩,⟨Z597,(R Z1469 u157 157),(R (R Z2537 u97 97) u114 114),Z3955⟩,⟨(R Z829 u96 96),(R u34 Z1810 34),(R u126 Z2794 126),Z4060⟩⟩,⟨⟨Z175,(R u82 Z1109 82),(R u109 Z2109 109),(R (R Z3149 u45 45) u62 62)⟩,⟨(R u1 Z426 1),(R u18 Z1299 18),Z2271,Z3813⟩,⟨Z716,(R u32 Z1514 32),Z2623,Z3978⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u103 Z1881 103),(R Z2883 u184 184),Z4120⟩⟩,⟨⟨(R u65 Z239 65),(R Z1176 u95 95),(R u98 Z2161 98),(R u63 Z3239 63)⟩,⟨Z512,Z1343,(R u109 Z2359 109),Z3901⟩,⟨Z779,(R u63 Z1572 63),Z2681,Z4009⟩,⟨Z965,(R u98 Z1936 98),(R (R Z2935 u59 59) u185 185),Z4155⟩⟩,⟨⟨Z332,(R u32 Z1202 32),(R u123 Z2210 123),Z3328⟩,⟨Z547,(R u32 Z1400 32),(R Z2456 u176 176),Z3926⟩,⟨(R u32 Z796 32),(R u98 Z1739 98),Z2736,Z4032⟩,⟨(R u82 Z1012 82),(R (R (R u103 Z2008 103) u111 111) u119 119),(R u126 Z2997 126),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1072,Z2055,(R (R Z3092 u59 59) u188 188)⟩,⟨Z389,Z1268,Z2256,Z3641⟩,⟨Z612,Z1478,(R u34 (R u18 Z2557 18) 34),Z3959⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R u63 Z2811 63),Z4081⟩⟩,⟨⟨Z187,(R u82 Z1120 82),(R u34 Z2125 34),(R u126 Z3223 126)⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),(R u109 Z2307 109),Z3847⟩,⟨(R Z721 u77 77),Z1534,(R u123 Z2634 123),Z3983⟩,⟨Z935,(R u109 (R u103 Z1893 103) 109),Z2901,Z4135⟩⟩,⟨⟨Z288,(R (R Z1180 u95 95) u119 119),Z2172,(R u63 Z3246 63)⟩,⟨Z524,(R (R Z1366 u59 59) u155 155),(R u126 (R u109 Z2365 109) 126),Z3909⟩,⟨(R u32 Z783 32),(R (R u32 Z1628 32) u160 160),Z2693,Z4013⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),(R u123 Z2942 123),Z4160⟩⟩,⟨⟨(R u103 Z336 103),Z1215,(R Z2218 u111 111),Z3489⟩,⟨Z555,(R u32 Z1412 32),(R Z2461 u176 176),Z3934⟩,⟨Z807,(R Z1769 u39 39),(R Z2749 u119 119),Z4041⟩,⟨Z1038,Z2025,(R u126 Z3010 126),Z1038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
