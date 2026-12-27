import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s1871527 : Store4 := (node (node (node (node (node (lf 548871) (lf 811075) (lf 136905574121656) (lf 138554169589866)) (node (lf 14161436819) (lf 133605361344659) (lf 3457383) (lf 14161436819)) (node (lf 2214797329) (lf 123709890977997) (lf 117658213859356) (lf 2214797329)) (node (lf 7583703081) (lf 15772442827) (lf 1876154) (lf 7583703081))) (node (node (lf 2617434119) (lf 1630279) (lf 3482023) (lf 2617434119)) (node (lf 12282159251) (lf 1540279456911376406) (lf 3506547) (lf 12282159251)) (node (lf 1417385) (lf 1843297) (lf 1335363) (lf 1417385)) (node (lf 12685090997) (lf 1974479) (lf 1876163) (lf 12685090997))) (node (node (lf 10403029131) (lf 15638012041) (lf 3350935) (lf 10403029131)) (node (lf 10537361555) (lf 119311441764505) (lf 11678122000) (lf 10537361555)) (node (lf 8486285992611741450374) (lf 860261) (lf 13825851470) (lf 8486285992611741450374)) (node (lf 136901614297269) (lf 1666395090623021106) (lf 131955220676686) (lf 136901614297269))) (node (node (lf 11745222795) (lf 1695823) (lf 3391835) (lf 11745222795)) (node (lf 846763051944411276) (lf 1558296054712647706) (lf 12215058456) (lf 846763051944411276)) (node (lf 8633859947400709554314) (lf 62129454243881) (lf 14362787926) (lf 8633859947400709554314)) (node (lf 8389107757) (lf 136905641320629) (lf 138553095848026) (lf 8389107757)))) (node (node (node (lf 1138823) (lf 1859779) (lf 1711436585663037532) (lf 136355683172466)) (node (lf 954862087519248530) (lf 8929206034056095482002) (lf 3359083) (lf 954862087519248530)) (node (lf 319523) (lf 139103053766861) (lf 15369207836) (lf 319523)) (node (lf 102816619602099) (lf 68727060930667) (lf 16241868914) (lf 102816619602099))) (node (node (lf 13355835527) (lf 118210990497927) (lf 3522841) (lf 13355835527)) (node (lf 14429642887) (lf 118761685926086) (lf 3449251) (lf 14429642887)) (node (lf 1876141) (lf 1843420) (lf 14631067738) (lf 1876141)) (node (lf 101717107957927) (lf 1925295) (lf 15705071722) (lf 101717107957927))) (node (node (lf 11476885643) (lf 58829979639883) (lf 3293509) (lf 11476885643)) (node (lf 102814874558603) (lf 136903762043081) (lf 113259361976336) (lf 102814874558603)) (node (lf 15637881001) (lf 1941733) (lf 1425509) (lf 15637881001)) (node (lf 1116994424628740248) (lf 134156727894226) (lf 15369683030) (lf 1116994424628740248))) (node (node (lf 13892968591) (lf 6510206993) (lf 3539291) (lf 13892968591)) (node (lf 10403111055) (lf 990912328639266970) (lf 117657945423896) (lf 10403111055)) (node (lf 12685025453) (lf 136905372803303) (lf 15436529766) (lf 12685025453)) (node (lf 103916399665309) (lf 139104933028021) (lf 138553498501216) (lf 103916399665309)))) (node (node (node (lf 1204363) (lf 1745091) (lf 139104597410012) (lf 1204363)) (node (lf 10268893331) (lf 14832836821) (lf 3506539) (lf 10268893331)) (node (lf 1368227) (lf 123709890863261) (lf 133051376877596) (lf 1368227)) (node (lf 133603213631667) (lf 132507057873101) (lf 13826023502) (lf 133603213631667))) (node (node (lf 7305658333200028598407) (lf 8486466157489772093634) (lf 3326245) (lf 7305658333200028598407)) (node (lf 48929945346069) (lf 1777753) (lf 3375485) (lf 48929945346069)) (node (lf 1324080283297005574) (lf 106993846205060452603936802) (lf 15704809578) (lf 1324080283297005574)) (node (lf 828762948696850582) (lf 1080992568866095278) (lf 16643981379) (lf 828762948696850582))) (node (node (lf 918820095555379338) (lf 120410416439435) (lf 3490127) (lf 918820095555379338)) (node (lf 12550627467) (lf 123709622493337) (lf 126453501706256) (lf 12550627467)) (node (lf 1342096881098178570) (lf 1612345848116068390) (lf 16107552880) (lf 1342096881098178570)) (node (lf 103916399648923) (lf 1099011914909499570) (lf 136353804124246) (lf 103916399648923))) (node (node (lf 3422740499) (lf 50033618231379) (lf 3440993) (lf 3422740499)) (node (lf 1261710) (lf 1810525) (lf 133051108442136) (lf 1261710)) (node (lf 8707709976289488486540) (lf 136905372803241) (lf 16912924796) (lf 8707709976289488486540)) (node (lf 139100906021021) (lf 9298276040562678857908) (lf 16108003440) (lf 139100906021021)))) (node (node (node (lf 1597587) (lf 1745101) (lf 3162371) (lf 1597587)) (node (lf 14429659287) (lf 16443416725) (lf 3359091) (lf 14429659287)) (node (lf 10773348927599370633250) (lf 9298167940976811344076) (lf 1491107) (lf 10773348927599370633250)) (node (lf 7852171315) (lf 139104127393965) (lf 14631329882) (lf 7852171315))) (node (node (lf 900812294652502150) (lf 14564270279) (lf 3162411) (lf 900812294652502150)) (node (lf 972861642219094152) (lf 66526426882073) (lf 3383707) (lf 972861642219094152)) (node (lf 100617059360903) (lf 8634112179769926238370) (lf 1491118) (lf 100617059360903)) (node (lf 100617260679318) (lf 64329148555347) (lf 117661569302606) (lf 100617260679318))) (node (node (lf 9731956875) (lf 1679437) (lf 3473751) (lf 9731956875)) (node (lf 120409073868939) (lf 9150562459341049888920) (lf 136349106503696) (lf 120409073868939)) (node (lf 102816082649227) (lf 15504007335) (lf 1523894) (lf 102816082649227)) (node (lf 103366643826842) (lf 66528306159669) (lf 126458467762266) (lf 103366643826842))) (node (node (lf 12013723795) (lf 133605092925651) (lf 3342691) (lf 12013723795)) (node (lf 2214830105) (lf 51133398294557) (lf 12215091228) (lf 2214830105)) (node (lf 11745452199) (lf 1630362445917274154) (lf 14362820694) (lf 11745452199)) (node (lf 1597507) (lf 1693419987324829752) (lf 131956831289446) (lf 1597507))))) (node (node (node (node (lf 548875) (lf 1630403) (lf 136905573990584) (lf 133057014022256)) (node (lf 15944596496403) (lf 8043744303020015894674) (lf 3506535) (lf 15944596496403)) (node (lf 6509830169) (lf 139103322218715) (lf 119857237147676) (lf 6509830169)) (node (lf 7583703057) (lf 15772442795) (lf 15436562534) (lf 7583703057))) (node (node (lf 9597689991) (lf 56630687948871) (lf 3383707) (lf 9597689991)) (node (lf 14429642899) (lf 1540278906820018198) (lf 3375481) (lf 14429642899)) (node (lf 1482921) (lf 1585320401323098144) (lf 1597603) (lf 1482921)) (node (lf 16443187381) (lf 1974447) (lf 15435874371) (lf 16443187381))) (node (node (lf 10403045515) (lf 1044953874296258696) (lf 3375425) (lf 10403045515)) (node (lf 10537361547) (lf 123709622509769) (lf 12214992912) (lf 10537361547)) (node (lf 7046766631) (lf 958565) (lf 14362722390) (lf 7046766631)) (node (lf 101717107875993) (lf 134706483716307) (lf 133054732320846) (lf 101717107875993))) (node (node (lf 13892706443) (lf 1504245711217672206) (lf 3440987) (lf 13892706443)) (node (lf 990878240020267148) (lf 1558296054712582170) (lf 12483493912) (lf 990878240020267148)) (node (lf 7315234859) (lf 66528037642313) (lf 14631223386) (lf 7315234859)) (node (lf 8389107741) (lf 139104664576213) (lf 15369764960) (lf 8389107741)))) (node (node (node (lf 1204359) (lf 598083) (lf 1711436585662906428) (lf 138554706460786)) (node (lf 1237015) (lf 14564368595) (lf 3391851) (lf 1237015)) (node (lf 352291) (lf 139103322218709) (lf 126454307012636) (lf 352291)) (node (lf 133602945179827) (lf 68727060930637) (lf 16644522104) (lf 133602945179827))) (node (node (lf 11208417415) (lf 127007083520135) (lf 3522845) (lf 11208417415)) (node (lf 14429905047) (lf 118761685926038) (lf 3506553) (lf 14429905047)) (node (lf 1876149) (lf 1843416) (lf 15033720928) (lf 1876149)) (node (lf 101717107957911) (lf 1892559) (lf 16107044931) (lf 101717107957911))) (node (node (lf 13624369291) (lf 50033081278475) (lf 3408207) (lf 13624369291)) (node (lf 120409073885339) (lf 119311441666201) (lf 117657408552976) (lf 120409073885339)) (node (lf 15637749897) (lf 2007269) (lf 1876142) (lf 15637749897)) (node (lf 1116994424628641944) (lf 134156727894194) (lf 128657222615126) (lf 1116994424628641944))) (node (node (lf 792713258540826760) (lf 7583948817) (lf 3318163) (lf 792713258540826760)) (node (lf 10335993998) (lf 120960977617050) (lf 123155503644696) (lf 10335993998)) (node (lf 11879686285) (lf 136904835915977) (lf 15704965226) (lf 11879686285)) (node (lf 139100906021045) (lf 9298276040563618513076) (lf 15436914790) (lf 139100906021045)))) (node (node (node (lf 1335435) (lf 1679561) (lf 139104597409980) (lf 1335435)) (node (lf 100615582834835) (lf 16443449557) (lf 3285391) (lf 100615582834835)) (node (lf 1400995) (lf 139103322218653) (lf 138548935098396) (lf 1400995)) (node (lf 133602945163411) (lf 132507057873069) (lf 14362001475) (lf 133602945163411))) (node (node (lf 13745036271623) (lf 7896134315035445444742) (lf 3211559) (lf 13745036271623)) (node (lf 31338296188951) (lf 66526963769431) (lf 3391869) (lf 31338296188951)) (node (lf 100617059377319) (lf 106994141352965631956762658) (lf 16107462768) (lf 100617059377319)) (node (lf 101167352135846) (lf 7584194665) (lf 16644595832) (lf 101167352135846))) (node (node (lf 918828892453707914) (lf 129207314768011) (lf 3359063) (lf 918828892453707914)) (node (lf 14698111115) (lf 136904298930377) (lf 128652524994576) (lf 14698111115)) (node (lf 102816082665643) (lf 1612345298024710182) (lf 16241770610) (lf 102816082665643)) (node (lf 102816351084699) (lf 133605831098546) (lf 123159932829786) (lf 102816351084699))) (node (node (lf 10134659219) (lf 63227623530515) (lf 3490145) (lf 10134659219)) (node (lf 1228942) (lf 68725987057755) (lf 136349643374616) (lf 1228942)) (node (lf 97318524510351) (lf 8855486620552901755048) (lf 1523779) (lf 97318524510351)) (node (lf 851282596235411612) (lf 2039929) (lf 16241279077) (lf 851282596235411612)))) (node (node (node (lf 873787397950750854) (lf 1876173) (lf 3260675) (lf 873787397950750854)) (node (lf 100615582834823) (lf 1761367) (lf 3391859) (lf 100615582834823)) (node (lf 1384611) (lf 9298167940976811344028) (lf 1523747) (lf 1384611)) (node (lf 12416622771) (lf 8855504637150434525356) (lf 15033172035) (lf 12416622771))) (node (node (lf 900812294652559497) (lf 15638012103) (lf 3162419) (lf 900812294652559497)) (node (lf 972878684850667668) (lf 66526963769369) (lf 83572547584016) (lf 972878684850667668)) (node (lf 127005875364007) (lf 8929260084949279064226) (lf 1523886) (lf 127005875364007)) (node (lf 1515577) (lf 1666395641519816786) (lf 119860592590926) (lf 1515577))) (node (node (lf 9731956871) (lf 14832738507) (lf 3490135) (lf 9731956871)) (node (lf 8043618171440365453450) (lf 9150593986187708924056) (lf 85772107743256) (lf 8043618171440365453450)) (node (lf 129205167055019) (lf 1044962122311188646) (lf 1491011) (lf 129205167055019)) (node (lf 103366643761306) (lf 68727597867061) (lf 128657491050586) (lf 103366643761306))) (node (node (lf 14161207443) (lf 133605361361107) (lf 3359079) (lf 14161207443)) (node (lf 53328528777241) (lf 68725718605901) (lf 12483526684) (lf 53328528777241)) (node (lf 11745452175) (lf 1630361895557480490) (lf 14631256154) (lf 11745452175)) (node (lf 581699) (lf 136905641238745) (lf 133056342933606) (lf 581699))))) (node (node (node (node (lf 548883) (lf 1663171) (lf 136904768684216) (lf 136355548954736)) (node (lf 46731190542357) (lf 8929188018558074372242) (lf 3309929) (lf 46731190542357)) (node (lf 6509830161) (lf 123709890977949) (lf 123155772080156) (lf 6509830161)) (node (lf 1466419) (lf 1062978719843958954) (lf 15704997994) (lf 1466419))) (node (node (lf 10134610055) (lf 47834057990151) (lf 3293455) (lf 10134610055)) (node (lf 118209782145171) (lf 119311441748119) (lf 3408249) (lf 118209782145171)) (node (lf 1876137) (lf 15101296856) (lf 13825761358) (lf 1876137)) (node (lf 12685058197) (lf 1925351) (lf 15436636262) (lf 12685058197))) (node (node (lf 11476787339) (lf 1663051) (lf 3547567) (lf 11476787339)) (node (lf 12550643867) (lf 136904298930391) (lf 12483428368) (lf 12550643867)) (node (lf 12416524455) (lf 1876195) (lf 14631157850) (lf 12416524455)) (node (lf 136901614297257) (lf 134706483585203) (lf 123159664394326) (lf 136901614297257))) (node (node (lf 11745222791) (lf 7583948873) (lf 3473755) (lf 11745222791)) (node (lf 990895282651873420) (lf 1558295504352788506) (lf 10201096216) (lf 990895282651873420)) (node (lf 12684992683) (lf 66528037642281) (lf 15033876576) (lf 12684992683)) (node (lf 68723570810909) (lf 139104664576181) (lf 128657893703776) (lf 68723570810909)))) (node (node (node (lf 1335431) (lf 11953940565911115726914) (lf 1711436585126035516) (lf 1335431)) (node (lf 47830433718291) (lf 14832804051) (lf 3441003) (lf 47830433718291)) (node (lf 417827) (lf 123709890928797) (lf 128653330300956) (lf 417827)) (node (lf 133603213615283) (lf 68727060930605) (lf 16912957564) (lf 133603213615283))) (node (node (lf 13355901063) (lf 127008023109831) (lf 3178789) (lf 13355901063)) (node (lf 118209782145159) (lf 118761685827734) (lf 3187075) (lf 118209782145159)) (node (lf 1026919682631073954) (lf 1859683) (lf 15436374118) (lf 1026919682631073954)) (node (lf 101717107859607) (lf 1892527) (lf 16107724912) (lf 101717107859607))) (node (node (lf 13624500363) (lf 129207314784459) (lf 3440975) (lf 13624500363)) (node (lf 12550627475) (lf 136903762043033) (lf 119856431841296) (lf 12550627475)) (node (lf 8560118009301034123400) (lf 1892455) (lf 15436464230) (lf 8560118009301034123400)) (node (lf 1116994424494424216) (lf 134156727763122) (lf 131955757547606) (lf 1116994424494424216))) (node (node (lf 79724123619464) (lf 7584096273) (lf 3375457) (lf 79724123619464)) (node (lf 10335993998) (lf 120960977551514) (lf 15369175064) (lf 10335993998)) (node (lf 15906250925) (lf 136904835915945) (lf 16107618416) (lf 15906250925)) (node (lf 103916399599773) (lf 9150688575524852891828) (lf 15704342629) (lf 103916399599773)))) (node (node (node (lf 1597579) (lf 1745097) (lf 139104597278908) (lf 1597579)) (node (lf 10268893319) (lf 16443482325) (lf 3457393) (lf 10268893319)) (node (lf 1466531) (lf 139103053717661) (lf 1425443) (lf 1466531)) (node (lf 133603213598867) (lf 139104127639725) (lf 14362894422) (lf 133603213598867))) (node (node (lf 40133852274697) (lf 8486430125394151096454) (lf 3309863) (lf 40133852274697)) (node (lf 84628054252200188107210772) (lf 53332287348761) (lf 3416479) (lf 84628054252200188107210772)) (node (lf 100616656707719) (lf 106994141370980030466244642) (lf 16241680498) (lf 100616656707719)) (node (lf 101167352135830) (lf 1657386792527921200) (lf 16912449603) (lf 101167352135830))) (node (node (lf 1171471) (lf 8043708269824413548682) (lf 3408215) (lf 1171471)) (node (lf 14698373275) (lf 123709622395033) (lf 131951059927056) (lf 14698373275)) (node (lf 102815948431499) (lf 15638257891) (lf 16644423800) (lf 102815948431499)) (node (lf 846779546229620890) (lf 2007157) (lf 14630559834) (lf 846779546229620890))) (node (node (lf 10403094675) (lf 63228026216531) (lf 3514795) (lf 10403094675)) (node (lf 10335993998) (lf 53332555816989) (lf 10940022812) (lf 10335993998)) (node (lf 11879702695) (lf 1925227) (lf 1597626) (lf 11879702695)) (node (lf 1135011022027194524) (lf 1693419988130267224) (lf 16242221170) (lf 1135011022027194524)))) (node (node (node (lf 1105927) (lf 1876181) (lf 3350935) (lf 1105927)) (node (lf 118207768879239) (lf 1540279456911474758) (lf 3424627) (lf 118207768879239)) (node (lf 1417379) (lf 9298167940976811278492) (lf 1523875) (lf 1417379)) (node (lf 12685058227) (lf 1974507) (lf 15033983072) (lf 12685058227))) (node (node (lf 2885804043) (lf 15638143177) (lf 3195187) (lf 2885804043)) (node (lf 1269787) (lf 123709622509781) (lf 85771570872336) (lf 1269787)) (node (lf 127005875298439) (lf 8929278099347788546210) (lf 1425475) (lf 127005875298439)) (node (lf 8120639513) (lf 1666395641519816754) (lf 126457662455886) (lf 8120639513))) (node (node (lf 11745239183) (lf 15906611405) (lf 3539287) (lf 11745239183)) (node (lf 85837127663781805736280084) (lf 1794139) (lf 10939990040) (lf 85837127663781805736280084)) (node (lf 129205167022219) (lf 1908841) (lf 1597622) (lf 129205167022219)) (node (lf 102816283967642) (lf 139104933028083) (lf 131956025983066) (lf 102816283967642))) (node (node (lf 12013756563) (lf 133605361377491) (lf 3408231) (lf 12013756563)) (node (lf 2214830097) (lf 68725718605853) (lf 10469531676) (lf 2214830097)) (node (lf 11745419407) (lf 15906726115) (lf 15033909344) (lf 11745419407)) (node (lf 614467) (lf 136905641107641) (lf 131957099724906) (lf 614467))))) (node (node (node (node (lf 9518817198302440800262) (lf 1728707) (lf 2072701) (lf 138554572243056)) (node (lf 954862087250813074) (lf 8929206032956583854226) (lf 3342697) (lf 954862087250813074)) (node (lf 1335331) (lf 139103053766869) (lf 10469810204) (lf 1335331)) (node (lf 1378130076700524562) (lf 1941613) (lf 16107651184) (lf 1378130076700524562))) (node (node (lf 11208351879) (lf 127008023060679) (lf 3211543) (lf 11208351879)) (node (lf 12282159239) (lf 119311441649815) (lf 3424633) (lf 12282159239)) (node (lf 1482925) (lf 15101296856) (lf 14362632278) (lf 1482925)) (node (lf 16443220149) (lf 1925327) (lf 15704342595) (lf 16443220149))) (node (node (lf 13624270987) (lf 50033081294923) (lf 3178821) (lf 13624270987)) (node (lf 102814874558611) (lf 123709622509721) (lf 13087408144) (lf 102814874558611)) (node (lf 12416524425) (lf 1908965) (lf 15033811040) (lf 12416524425)) (node (lf 136901614297241) (lf 133605898215603) (lf 14362124374) (lf 136901614297241))) (node (node (lf 13892706439) (lf 7584096335) (lf 3490139) (lf 13892706439)) (node (lf 8117414155484147122316) (lf 120960977617098) (lf 13087473688) (lf 8117414155484147122316)) (node (lf 15906218155) (lf 108807751488355205353373736) (lf 1876150) (lf 15906218155)) (node (lf 68723570745373) (lf 139104933028053) (lf 136354475212896) (lf 68723570745373)))) (node (node (node (lf 1597575) (lf 1646787) (lf 139104664395965) (lf 1597575)) (node (lf 1252013892092182534) (lf 16443416787) (lf 3457387) (lf 1252013892092182534)) (node (lf 811043) (lf 139103322218701) (lf 131951865233436) (lf 811043)) (node (lf 102816619585683) (lf 139104396091627) (lf 13825065027) (lf 102816619585683))) (node (node (lf 13356032135) (lf 127008023044231) (lf 3309861) (lf 13356032135)) (node (lf 1253401) (lf 118211594469526) (lf 3219847) (lf 1253401)) (node (lf 1368103) (lf 63229100089443) (lf 15704342563) (lf 1368103)) (node (lf 100617327796375) (lf 1695919) (lf 16241942642) (lf 100617327796375))) (node (node (lf 95118293049483) (lf 120410282221707) (lf 3457359) (lf 95118293049483)) (node (lf 14698111123) (lf 136904298930389) (lf 123154966773776) (lf 14698111123)) (node (lf 1400875) (lf 1612345848116297798) (lf 15704899690) (lf 1400875)) (node (lf 103916399648939) (lf 1099011914909499570) (lf 133055269191766) (lf 103916399648939))) (node (node (lf 96766755192968) (lf 1728595) (lf 3408225) (lf 96766755192968)) (node (lf 1261718) (lf 120410617757850) (lf 128653061865496) (lf 1261718)) (node (lf 15906349229) (lf 136905372803273) (lf 16241836146) (lf 15906349229)) (node (lf 139100906021037) (lf 9298262528114529304756) (lf 15705350250) (lf 139100906021037)))) (node (node (node (lf 1335443) (lf 1876169) (lf 139104060407996) (lf 1335443)) (node (lf 12282175639) (lf 14832803989) (lf 3482023) (lf 12282175639)) (node (lf 1859747) (lf 139103053652125) (lf 1425571) (lf 1859747)) (node (lf 6863008549520194945170) (lf 139104396091565) (lf 14630469699) (lf 6863008549520194945170))) (node (node (lf 900812294115631238) (lf 1646665) (lf 3326247) (lf 900812294115631238)) (node (lf 84628054252200188107210760) (lf 48934106505241) (lf 3441021) (lf 84628054252200188107210760)) (node (lf 127005875314855) (lf 133606435250403) (lf 16644333688) (lf 127005875314855)) (node (lf 101167352037526) (lf 1990771) (lf 16913031292) (lf 101167352037526))) (node (node (lf 1215980696489771014) (lf 8634004080183119200394) (lf 3424599) (lf 1215980696489771014)) (node (lf 120409073868947) (lf 8265118743802991411352) (lf 133050571571216) (lf 120409073868947)) (node (lf 129205167038635) (lf 15504007367) (lf 16912859260) (lf 129205167038635)) (node (lf 103366643826858) (lf 68727597867123) (lf 15369715802) (lf 103366643826858))) (node (node (lf 10403111059) (lf 50033618214931) (lf 3195235) (lf 10403111059)) (node (lf 18143888220177) (lf 68725718605909) (lf 11678220316) (lf 18143888220177)) (node (lf 96218744414351) (lf 1630362445917470794) (lf 13825949774) (lf 96218744414351)) (node (lf 1441184869865881632) (lf 1693419988130136120) (lf 16913309820) (lf 1441184869865881632)))) (node (node (node (lf 1543626759) (lf 1026937276964864194) (lf 3449251) (lf 1543626759)) (node (lf 118209782161559) (lf 1540279456911474710) (lf 3473779) (lf 118209782161559)) (node (lf 1482915) (lf 9298154428528259072156) (lf 1597475) (lf 1482915)) (node (lf 16443154611) (lf 1974503) (lf 827459) (lf 16443154611))) (node (node (lf 9597722763) (lf 14564270217) (lf 3277107) (lf 9597722763)) (node (lf 50029725442059) (lf 136903762043093) (lf 10939924496) (lf 50029725442059)) (node (lf 6715398561535624495238) (lf 827491) (lf 1597614) (lf 6715398561535624495238)) (node (lf 101717107974297) (lf 1666395641519685682) (lf 128656685744206) (lf 101717107974297))) (node (node (lf 13892722831) (lf 14832738445) (lf 3359067) (lf 13892722831)) (node (lf 121508719730843) (lf 1558296054712647754) (lf 11678187544) (lf 121508719730843)) (node (lf 8633913991695816810658) (lf 66528037642343) (lf 13825917006) (lf 8633913991695816810658)) (node (lf 1548349) (lf 136905641320661) (lf 133055537627226) (lf 1548349))) (node (node (lf 14161240211) (lf 133605092909203) (lf 3424615) (lf 14161240211)) (node (lf 6509830173) (lf 68725987057693) (lf 13087506460) (lf 6509830173)) (node (lf 792729753094504590) (lf 15906726091) (lf 1523813) (lf 792729753094504590)) (node (lf 680003) (lf 136905574121688) (lf 136355146301546) (lf 680003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3a0c1c1830981 0x11ea306c1fb0402 0x12a4253460f8972 0xb2e165821e8c23) (w 0x184e25384a908e1 0x128a30ac35f07e9 0x18541a786178c1e 0x11ac217461986be)) (q (w 0x10be10681190892 0xd4c30dc4210901 0x187e0a281b48c3b 0x6a04ec09d0559) (w 0x10ea310c115032a 0x2ac07a443b895a 0x18960d183f08c47 0x104a0cbc19b032d))) (q (q (w 0x11ba313c16502ce 0x3ba314c4b3096a 0x149c00d40998132 0x1a42af462b8b2a) (w 0x18400d462d8a72 0x18be29c855d0a32 0x113a239c47508e5 0x11d4228444f892e)) (q (w 0x18c625c845e88a3 0x14a400d463388da 0x18c425845298b32 0x14ac2ce801a8c6b) (w 0x15d428e801a8a57 0x18de18783288a3b 0xcac16a82d1043e 0xc3c185821e8c73)))) (q (q (q (w 0xb0616082ca8c77 0xd241a581f30825 0x6a0f9c1290256 0xb9a165c0cf01a6) (w 0x104231ec205040e 0x115a31fc3490696 0x12e422944578952 0x157428c801a8c83)) (q (w 0x157622b844c8a33 0x87a321c13b0371 0x190423643098612 0x191e25a84b28c8b) (w 0x3c2324c06901e9 0x1936068864b80c6 0x149e2e485270259 0x107608c841d0861))) (q (q (w 0x3ba218c06101e1 0x100a2e4c0cd0122 0xd2c1e5464f87ba 0x194e02281dc8ca3) (w 0x150232ac0d501e9 0x6e232bc06300c2 0x14a232cc111022a 0x196e06a80d1019a)) (q (w 0x1976068806101e9 0x197e1018207055d 0x198606880cd0a31 0x6d4021807d0035) (w 0x198e05580f301de 0x1154230c4b508c1 0xca2333c2e10ccb 0x186c22c46698c76))))) (q (q (q (q (w 0x19b612d83288cd7 0x1762128c25105cd 0x155a337c5fb04ea 0x6a338c4f703c6) (w 0x6a339c5170a7e 0x19d632f86598cb2 0x14962c885250035 0x19de1a2834b0791)) (q (w 0x10020a0c1110281 0x6d233cc3470696 0x19f6049867b831e 0x1552210c4210929) (w 0x174a24ac5430566 0x17a628285e905fa 0x722244c4b90911 0x12720e4c1cb0246))) (q (q (w 0x12e424c41cb8952 0x127625183f88933 0x129c205841f096d 0x66c0d081d8883f) (w 0x10662568418894f 0x11f233fc4b50935 0xd4c24dc49b096a 0x28400d46818782)) (q (w 0x3541754683814e 0x1a1e1eb840a8d0b 0xcea344c08b01e9 0x170219dc117068a) (w 0x114078468b84da 0xb9c18383088d1b 0xb2e16582ee860f 0xfb2184c07b01dd)))) (q (q (q (w 0x125c247468f8526 0x10440d383ec8d23 0x12d42454693882e 0x1a5614782848917) (w 0x105a34bc23f0299 0x81c1774699852a 0xc0c192469b840a 0x19c03486728d3b)) (q (w 0x1a86067851c8d3f 0x10320c1c1830aa1 0x28407746a38712 0xa2c14683248d4b) (w 0xbba354c21f0d4f 0x12a423f46ab84fa 0x12a605580ee88ff 0xc9230fc61f0281))) (q (q (w 0xbc15746ad8602 0xbc15646af8056 0xaf4161821e8d63 0x1ad6169821e8d67) (w 0x115235bc1210399 0x1fc07746b9896a 0x1af603e80ee8d77 0x1afe1eb82b907ed)) (q (w 0xffc201814906e5 0x1b060a2814086e7 0x6a361c61f0371 0xcaa26ec4e709ba) (w 0x12c420646c5858a 0x106422344238846 0xcc20cc20d000e 0x2dc0428083006a)))))) (q (q (q (q (q (w 0xce2019c0f7016a 0xfc201ac3ad0752 0x6a041c40f034e 0x16407840858236) (w 0x2de0c881b8816b 0x84c10c82d90655 0x46e0c881dc81ef 0x111e20781a703e9)) (q (w 0x8ca19cc3450671 0x86418e42338472 0x9ac2a8431b8636 0x276160809c863b) (w 0x19ca160c2950791 0x3cc03e8043004e 0x52420146c781de 0x96c17546c987fe))) (q (q (w 0x6441e946cb85de 0x91c12584188d9b 0x1b4616282aa8d9f 0xbac173804b04ad) (w 0x67c1e283ec8097 0xb7c211845e8da7 0x117e1c483768847 0x9c613b82710831)) (q (w 0xb4616a82d1043d 0x119216ac2cf0d69 0xdec16f848f092e 0x67c0d381d68833) (w 0x8b611682ae891f 0x1ad617086330645 0xf2a0c0c1810769 0xd940c043b58322)))) (q (q (q (w 0x1b5613385468303 0x1302075c05901d5 0xe4c09646d784d2 0x1b660ae811a8727) (w 0x137a36dc2bb0645 0xa840dd80b30176 0x11bc22a83f70646 0x102425984b5094a)) (q (w 0xf8c14c855705e6 0xa82059c3d50526 0x102404584b30d72 0xf8c2ab82f30166) (w 0xc942a340b387aa 0x1b241c9837287c7 0x12960cb84028727 0xe4e252818d0725))) (q (q (w 0xd7c1a7861707f1 0xf22252c54d0aa2 0x12ce149837d86fa 0xf7c1be44b58552) (w 0x116e23a845a8d73 0xe1c11180b306f9 0x1b260ae86208167 0x15542a184950165)) (q (w 0x1b7e14a83248dbb 0x151c1be86e18526 0x8d425a86b90dba 0x15141d385410a7e) (w 0x1b7c1be44b58a9a 0xb2c25a46b98562 0xb2e1bf853f0a2e 0xaaa25ac2670a81))))) (q (q (q (q (w 0x12cc36ec2a9005a 0x2cc1d385408967 0x151a059c3df0aaa 0xdf42a680b30dc2) (w 0x151416584b30a86 0x152c28b83928167 0x71c201439387be 0xf7c26f83cd0726)) (q (w 0x150c0058495056a 0xb2e15882cb0966 0x2cc16586b90a8d 0xb9c14a837c8167) (w 0x14ea059c37f0166 0xc92165c1df03ae 0xe94059437d8562 0xdfe1d384b48167))) (q (q (w 0xe4e36e82350551 0xe44259c37f0aa1 0x152c29f80b3043e 0x1ae616283728723) (w 0x151a36ec2c50649 0x9741c886df8652 0x2cc2a5853f043e 0x48c01581408167)) (q (w 0x151a091c1b3036a 0xe461ce855106fe 0xca2370c25d0649 0xa3c1b946e384ba) (w 0x1302372c21f05aa 0x1b8c1c846e784d6 0x152c29f86a88dc7 0x2ce05983910dc6)))) (q (q (q (w 0xa7a354c35f069d 0x6d2371c47108ae 0x69c0ec46e980f6 0x1bb61ee84108dd7) (w 0x6d225ac4b50aa1 0xac419546ef87fa 0x1bce17883288de3 0xff406886830369)) (q (w 0x6441c183cd03ba 0x145c195853b0d9a 0x12cc2a385390a7e 0x150436a85508d07) (w 0xabc04f82da8dab 0x112410646f58552 0xf4c0cf83f0841b 0x1abc0db44498792))) (q (q (w 0x6ec29c86630156 0x155429f8517094a 0x152c2038449065a 0x1bde05585388cc7) (w 0xac43318221055e 0x1a0c29f83a70726 0x1b1c0db85388cc7 0x6ec1ea808b079a)) (q (w 0xac425286190542 0x120424b84590a86 0x15442aa835f069e 0x1504111832b0a9a) (w 0x15441bf8547074e 0x101c224832d0a9a 0x198c2a1854b0d06 0x8d401480f286ff))))))) (q (q (q (q (q (q (w 0x14fc29c80ab055e 0x9341834663874e 0x84057808e860f 0xd4407b842704ee) (w 0x11ec257829d0542 0xcd425c847708a6 0x14f41fa86190946 0xdd41db85490a2a)) (q (w 0xdf42a1855506be 0x1504208822307aa 0x12cc2a383a70c76 0xc1c2a286630a86) (w 0x1534059837f0aae 0x1a0c2a5853f043e 0x50c1b340218aa2 0x82047c34f06a6))) (q (q (w 0xe7425a4021873a 0x11d423340f7874e 0xb541ce837284ef 0x86429f854b0722) (w 0xbba183c02107be 0x3dc1f1433581b2 0x3de01082950526 0x8601082bd0721)) (q (w 0xa8404586c7036d 0x120424b84590a72 0xd7c252834f0376 0xe742a085510446) (w 0xcb41e6854d074e 0x842a182b10792 0x8607b83070aaa 0x1544133832b0a8d)))) (q (q (q (w 0x841d38541073a 0x14ec0c885388043 0x1534354855081ef 0xdd606a853a860f) (w 0xdfe19482910655 0x1a9c010c3a50041 0xa0c03d86ba8723 0x14e21f1c53f07bf)) (q (w 0x6c07980270372 0xa94213c5170a7e 0xc041f1827f0656 0x152c29f8391043e) (w 0x3ca233c021078e 0x11de07784758086 0x119c195847b854a 0x87c010830107c6))) (q (q (w 0x119e2a5853f0722 0xa9413f83c7084d 0xf8c23383270042 0xc92193c0210722) (w 0x841f1832708f6 0xa72193c4670722 0x120424b845906fa 0x9f42a18223060e)) (q (w 0x15341378467064e 0x8419683a70a82 0xdd41764307873a 0x1b9414583e30602) (w 0xc1c2aa83730d72 0x14fc2a583c30702 0xf7a183c39d0042 0xc9e010853f0722))))) (q (q (q (q (w 0xc1c059866d0709 0x841938279043e 0x36a1bec54b0a7e 0xa9423b80ef03a6) (w 0x87c188827f0656 0x36e2a5853f04f2 0xb1431281b50a71 0x36c1e5832b054a)) (q (w 0x9e410f8307061e 0x152c29f8021064e 0x14ea06dc32906fa 0xac0d9427983a6) (w 0x18542aa83fd036a 0xa7422984b90946 0x88c29c86ad0562 0x6c13c83cb07aa))) (q (q (w 0xc041c282ed0092 0xa042a1821f049a 0x145c06d827d04f6 0x9bc059853f0a96) (w 0xe9c2a0854d0042 0x86183839d0aa2 0xce2059c2090675 0x44409f40db822e)) (q (w 0x9361038282827f 0xfba13cc34b07d9 0x45c19e427b8696 0x8c6101823084fb) (w 0x57a141c207050d 0x44c0b0415f8226 0x956102825482c3 0xa22142c2070509)))) (q (q (q (w 0x80c11a4287840e 0xa261a583ea846b 0xfc2183c34b0c49 0xd241cd43278696) (w 0x95e10282568673 0x1a7a0cbc115032d 0x81c34a433b80c6 0xdf61a5868e867b)) (q (w 0x8ca01ac1170069 0xd2c36942338406 0x20e14a80828703 0x61a1a0c34106cd) (w 0x424098410d821a 0x54608581508263 0xcc20c3c10f0665 0x7f43674331821e))) (q (q (w 0x9c60ff82708667 0x462003c41b000d 0x11142144119885a 0xe46222842a86cf) (w 0x10f21cdc4ad0871 0x124c00343df895e 0xf8e2358424800f 0x10da106c46b0419)) (q (w 0x44400d43eb8882 0x47e08f801a8223 0x6a08bc1170035 0x44c00d4107820e) (w 0x45608a801a8227 0x6a08ec11d0035 0x14b400d43ed8a42 0xfc629a801a87df)))))) (q (q (q (q (q (w 0x6a20dc5330035 0x14dc00d442589ea 0x10a6298801a884f 0x4b200dc4bf0035) (w 0x4c096400d801a 0x5e00b812c8027 0x61a096c5230259 0x80419841878402)) (q (w 0x61e19f81868663 0x36a198c33f0661 0xd1413e442b8412 0xd61a2803484fb) (w 0x20a1c0c28f0701 0x82408b40838696 0x41e28f8106822f 0x4b21f6c1f907d9))) (q (q (w 0x16941f7412d8b42 0xfc62d783f087df 0x109220dc5ad0835 0x16cc213442589fe) (w 0x10a62d48428884f 0x8200dc4c70035 0x11842254021874a 0x152c1bf821e885b)) (q (w 0x6ac0cb437f8a7e 0x10e60148234886f 0xf2a1e7c0f7079d 0x10f629f80db01ee) (w 0x10f2220c0270371 0x3408a443d8042 0x3dc1e944458026 0x36e010853f01b6)))) (q (q (q (w 0x49c229c04902c1 0x20c19381d903ae 0x152c29f853b0c76 0x5940b044678652) (w 0x1fc235c1dd03b2 0x93429d847b8022 0x841958467058a 0x36c1e2837f0432)) (q (w 0xc0419440db887a 0x35412782ec878b 0x36c1e2837e887b 0x119e2ae826281b7) (w 0xf4a160c28d0581 0xb92240c3cb051e 0xd5c15444938cca 0x10540b78338892f))) (q (q (w 0x12b606281d8894b 0x12be05380a1022d 0x1124244832d06ed 0x108c206826f0962) (w 0x152c17883110ce2 0x932259c4070432 0xf541e744b580f6 0x191c22f8409065a)) (q (w 0x9c21e7c3890916 0x112c1318265044a 0x2fc0788055079e 0xb7c171826f017a) (w 0x2fe12485150a92 0xb2c1e480810499 0x1024196814f07aa 0x12c422f8379081a))))) (q (q (q (q (w 0x2fc23286310d22 0xb7412c82190a86 0x13dc17882490712 0xb1425940bf8622) (w 0xe24195837f017e 0xeac2a082490aa2 0xca4010854f01b6 0x1cc0d280868043)) (q (w 0x1ce07780e301ca 0x36a05fc04502c1 0x19ca010c021073e 0x36e0098017001a) (w 0xdfa071c26f0799 0x8601085570c6e 0x6d20d2c26b0a81 0x1512112c1930142))) (q (q (w 0x861bf8021078a 0xaba12cc26f05d5 0x8bc157426584fe 0xb7a165c0a904e3) (w 0x9242114379885a 0x113c13143ab8712 0x29c0508672878b 0xf3e19d80f08793)) (q (w 0xbf40f1841f07ed 0x16c07943f787ae 0x108e05380f2883f 0xe2e1c6838b085d) (w 0xf9c1c6c4a50821 0x10b637b80ee87cf 0x36a217c029055d 0xc5c10f40db8a96)))) (q (q (q (w 0x1540764315862a 0x10e407940ed817a 0xe242044439855a 0xf961f283ca894b) (w 0xaa2138c0ad04e1 0x18a419144b3844e 0xf5c25244b98816 0x7740f78160894b)) (q (w 0x131e3718322897f 0x48e19383070245 0x76a27ac62103b9 0xa7228ac15d0192) (w 0x20423d45178446 0x147e12b82ec88f7 0x12c142801100fe 0x148e0c881b28a43))) (q (q (w 0xab2296c1ef01b5 0xafc10f45318452 0x6b409f42bf8592 0xab41ad802b028a) (w 0xe540f78416827f 0x14d61d280b28a67 0x54608c839b02a1 0x10121cdc18f0371)) (q (w 0x15761b68537838a 0xdfe10a821906fd 0x145a2d9c02d0465 0x1bbc1e5451784ea) (w 0x18960b784148c33 0xf32314c19103b1 0x104a31bc3e1031a 0x6842964663872e)))))))) (q (q (q (q (q (q (q (w 0xf9e1f3821e8a5b 0xaaa309c6130645 0x432336c27f014a 0x9b42a8443f887e) (w 0x1a3e14582828d07 0xce234ac45b0941 0x9d414f469f8432 0x1ab613a829c8d4f)) (q (w 0x1ae616f86650545 0x19a219dc33b01e5 0xfa4201466985a6 0x19a6334832a87d3) (w 0x9ea35dc4510921 0xbfc25c46c78526 0x1b3e04b80f28973 0xeec1de82730219))) (q (q (w 0x46423c843b0662 0xd941b1838b083a 0xfd430a81e703ca 0xf5c20584a50812) (w 0x11bc323846d0932 0x150a08cc4710c22 0x1ec08841e5856a 0x2a407a41e78056)) (q (w 0xcc60ac81da84e7 0x7721b1c26b0985 0x124089436582b6 0xfd60ae81dc8717) (w 0x10ee188830d043d 0x1462236c0d505dd 0x11be2b380170026 0x11ba238c2f50d69)))) (q (q (q (w 0xca42b2446f801a 0x1ab413a86668933 0x185606280f0894b 0x127225ac28b0969) (w 0x18cc16f449d8c82 0x119c28b46338646 0x124c28b44678446 0x159c237449384ea)) (q (w 0x199e0ca81d888df 0x185e1fc861706a1 0xf2a369c1bd06be 0x5820c6c18d07c2) (w 0x75a1f0c1d701a2 0x15b2371c1db00fa 0x15a41cf805d06c6 0x28c13185610446))) (q (q (w 0x94316862f0492 0xd8e2b5853900aa 0xeea01dc1470075 0x79c156449b8936) (w 0x9408a46e58552 0x28c07746ef80f2 0x1be60ce81f48147 0x6bc0ee46fb82d2)) (q (w 0x1a3e34782ac8dfb 0x8d237fc0790229 0xabc15587018472 0x8f411d82ac8e07) (w 0xaac01487008e0b 0x9b420d4701855e 0x29c050862a8e0f 0x12fe25f81d88e13))))) (q (q (q (q (w 0xcd4142828d05d9 0x6cc05386fe866b 0x1af40da470b836e 0xe6420b46bd8142) (w 0xef619783bc8e1b 0x3ba387c3dd0769 0x3540ed4711818a 0x4c006851c8e27)) (q (w 0x3540ee47158b02 0x1c6603280f28e2f 0x99c2f8471b812a 0x1ad613a86b48e3b) (w 0xc1a38fc0d103b5 0x3ca183c3cb0902 0x25c0774721804e 0x9c03481408e47))) (q (q (w 0x1c9e0d081d68e4b 0x9e230ec61d08c9 0x189420846998d32 0x189613485468823) (w 0x151c36bc6d70a81 0x24431780f08e53 0x2460778097012a 0x198204ac19b0e4d)) (q (w 0x24429c85590e36 0xa2634c82888337 0x144a345c2690d15 0x15f2289c2f305ea) (w 0x1a662c384c504da 0x66a262c26d0989 0xe8c2c347278d9e 0x11fc1a8835f0e57)))) (q (q (q (w 0x15e41118263089a 0x4bc09d85830e02 0x71c2c58055012e 0x6e403485770336) (w 0x15ec1d485850492 0x1f4067807f0aee 0x66c04b8069019a 0x106a067c0910e4e)) (q (w 0x7bc209839704d6 0x16bc15883f70b6e 0x22413c84250172 0x196c06280370d9a) (w 0x149410782070422 0x6c08e84270a3a 0x17403480cf022e 0x6ec393806500c2))) (q (q (w 0x70c0e381bf0122 0x104a01bc19b012e 0xfdc2ab852d0732 0x9e405c82b105a2) (w 0x4a40dd837f0112 0x154c27b85550a7e 0x2e613887008113 0x130405b80890c49)) (q (w 0x8c02d80270a82 0x25c0e181bf00ce 0xdd42a2819b038e 0x31406680d10ce6) (w 0x1c9c01b80910a76 0x3342c080168047 0x2260328674806f 0x196406d80970e31)))))) (q (q (q (q (q (w 0x4b401b871501a2 0x70c0df80910046 0x6e2011c19b012e 0x3340e981130e42) (w 0xde04b865f0092 0x1c92048c0ab01e5 0x4ec29d40cf845a 0x51404880cf0e02)) (q (w 0x19d403e807f0372 0xd41e540918156 0x2ac23a8090819f 0x151a048c0ab01de) (w 0x14ea08ec4c10d06 0x24605580910e32 0x61e20e8479030d 0x28a048c0910ab1))) (q (q (w 0x18400d40a3819a 0x135200dc06500ba 0x1b2c12b419b84ce 0xf1423241bf85de) (w 0x19820e1c2df0442 0x6e20e3c0cd0cea 0x194317422d8272 0x3c4054866084af)) (q (w 0x2a6051825701e6 0x226055808901e5 0x2ac04480d101dd 0x244044c0a30152) (w 0xb46134856484e3 0x34406687210ce9 0x2ac04881a903ba 0x19d2177c2710a72)))) (q (q (q (w 0xd46055805900b6 0x19c014868f0171 0x3bc06880d50cea 0x2ac177839b016e) (w 0x3cc04882710a72 0x19e13885390156 0x2e602280290ce9 0x74c33a86af0371)) (q (w 0xabc05c862301a2 0x24205cc0a30156 0x9c421640a38146 0x5841c183ca85df) (w 0x8c0e681270346 0x36c0ab842a8733 0xa0c1cc81c10c32 0x51401782ad0516))) (q (q (w 0x74c33a81b9027a 0x28c17780d101aa 0x14e405580670172 0x98a033c2710122) (w 0xbfc2f0409186f2 0x76a051c5130a06 0x2e606880f1008a 0x74e1ce839f0855)) (q (w 0x9c607886ef03b1 0x9c2177c3dd0825 0x69426040b98172 0x9c612e8338834b) (w 0xde629c871b09c1 0x3c21ccc5c90c5d 0xde427083990cc2 0xe6606880f086f3))))) (q (q (q (q (w 0x3c21e2c0cd01e1 0x31420ec53904ae 0x11d613a84c6885b 0x99c15086f10ac9) (w 0x924171846308ae 0x15b42b4855f0446 0x22c1d183ad075e 0x158c07983a90ad6)) (q (w 0x2f4054856101aa 0xbd424c40a98a72 0x3542b180a905e2 0x10b429c825709f2) (w 0xf5407140a9883a 0x1a2c0cd84c881c7 0x95e1e280a88337 0x8f411f81c90299))) (q (q (w 0xc4410f832b05a6 0x4940578329061a 0x5cc0bb846f05a2 0x7640ee81ed03d2) (w 0x2a4066801906f2 0x95c02e84c30c5a 0xc240df414d8a72 0x8f434b42d18022)) (q (w 0xca419581c90c76 0x49413485650cd2 0x7ac0b9817708de 0x2bc0ec81dd03de) (w 0x2a4066801906f2 0x95c02e84c30c5a 0x85418f41738a72 0xf442b741c98426)))) (q (q (q (w 0xdec205832d0772 0x1184245864705be 0x8f42258362847b 0x69c03d824905fa) (w 0xb440fa80ef0ac6 0x53c0ad81530ad6 0x3340ec81dd03be 0x95c31680690152)) (q (w 0x15c40a684f90a72 0x1e4077414d82e6 0x2a605480cd029a 0x1052051c0a30bd1) (w 0xb8a0a6c41304e2 0x126c1a741738492 0x95e1b5821e847b 0x151a138c2750d71))) (q (q (w 0x8c05d42d1892a 0x162c15c84e28177 0x137415c842685a7 0x29c09c803085c7) (w 0x444385403180ca 0xacc15c84ea8613 0x13cc15a85e6863f 0xaec274431f863e)) (q (w 0xc7e18f85d10b8a 0xba21b1c6750c55 0x13ba174c301049e 0xf0215ac5e5056a) (w 0xc0613a86a70d2a 0x188c06880cd06c5 0x8ec20243798156 0x28433d423b8552))))))) (q (q (q (q (q (q (w 0xcbc30e82e48773 0xea42d443c58492 0xfbc13a8223078a 0x1984366813b0b5e) (w 0x18ac10383af0b22 0x3340e38111022e 0x4bc05e80d10cb6 0xf461d78524838f)) (q (w 0x9f220ac3af0abd 0x82401a427d8412 0x79e10381e6806b 0x1c22152c2a50969) (w 0x5c222441d8156 0x8b6056822c885b 0x27211dc2c90475 0x18f4025409d801e))) (q (q (w 0xb2633b84488097 0x10b2222c63d0a41 0xc9c1e5442d825a 0x9421743278902) (w 0x112613a8470885f 0x1ca2238c0550d11 0xcaa23cc3a30742 0x8d4156449585aa)) (q (w 0x126601281b6846b 0x6e224dc0c10d49 0x3ca25ac0a10326 0x10c438544c382fa) (w 0x130e26181b6898f 0x16f2264c0a10225 0x106a268c4d104d6 0x11de079847700ca)))) (q (q (q (w 0x88c1af849d0541 0x1356383801a893b 0xf2a274c05d01e5 0x10403644f386b2) (w 0xda42004041816a 0x1c2c09c811089f3 0x144e05080f48a07 0x3c315841d0cbd)) (q (w 0x14b6124837a8a43 0xfe22afc0670369 0x90401c45618c26 0x90603b81d88073) (w 0xeea183c191060d 0xa24331456384ea 0xc443594397872e 0x5fc0d481d68acb))) (q (q (w 0x135c13585c28ad3 0x4c00b811689af 0x10b22b5c345001a 0x5c088456d8312) (w 0x1646147827a8ae3 0x15b22dbc2d50649 0x16f60ee81db03da 0xc8a29ac5350709)) (q (w 0x6440eb41198232 0x148c01581b48b8b 0x15b40da45d18322 0x104a015c02b026a) (w 0xae435342898512 0xa2434f82788bc3 0x9c24c45e5829a 0x179e34a83be8933))))) (q (q (q (q (w 0x9ee0c8818904f5 0x6ca2f4c0a50369 0x190435346138276 0x6dc09b856c8c3b) (w 0x38c2054625836a 0x1b1c20240e385c2 0x7142b5440b8802 0x7ac0ec462d8382)) (q (w 0x196637583b48c5f 0x197e024804d0d55 0x198605080a709b9 0x19ee00b800d0225) (w 0x109429582f50a51 0x5c00683ee8a57 0x17122f5c5eb0026 0xd1c1ff468382ae))) (q (q (w 0x84416443478696 0xf32344c209040e 0xe0c0b0468b8322 0x49c35b4697806a) (w 0x31405c80ee8d3f 0xf5c1ed81868173 0xf6e06180b4830f 0x93207dc0fb0971)) (q (w 0x38a25cc3d30902 0x16e2071c64708c2 0xc4424a45b984d6 0x9f41ad43298652) (w 0x68420946ab874a 0xcbc1e041a38346 0x62e0c583e48d5f 0x6760ce81a10365)))) (q (q (q (w 0x7d21bec37d0649 0xf960ec81dd02ca 0x1ace0fd81ff0545 0x19ea35bc29504f5) (w 0x153233dc12d0026 0x15142a085530a2e 0xda61b484048a2f 0x18ba2aec55d0025)) (q (w 0x1a0a365c0130ada 0x41425e468383de 0x99c2c346eb81fe 0x1c1e11183528ddf) (w 0x4c00680170835 0x1c2612d8416802f 0x1a06111832f0d01 0xfa200bc5f1002d))) (q (q (w 0x3140ed43e98382 0x39414b80868e2b 0x9405b408781c2 0xabc017870281c3) (w 0x2b408b402f836e 0x342b840e5814a 0xb6a009c013025a 0x4b615582af0472)) (q (w 0xb601682a70465 0x192a119c2b50b95 0x4f438542398186 0x29c20f42978612) (w 0x126c1ed851c854f 0xe60a58038855f 0x14e20a5c0ab0abd 0x25c33042b5882a)))))) (q (q (q (q (q (w 0x107e00a8520882b 0x9021bcc29b06f1 0x62432c424180f2 0x11de1d184768a43) (w 0x5421cbc127072d 0x43c0c341518216 0x107e00c841e830f 0xcd20c3c343030d)) (q (w 0x29c264455f808e 0xa3410c851e8993 0x77210cc1bf050a 0x942af84c9022a) (w 0x1a6c07880ef0d4a 0x6ac077451f81aa 0x10bc014868e8ae3 0x18ac35a83f0885f))) (q (q (w 0x2f4190865b0a56 0xcbc1f7452b81a2 0x1af424c86748c97 0x2ac07780f30086) (w 0x1986008855e8cb3 0x1a3e26585b90b99 0xc02265c5b90995 0xe9c12a45b9865e)) (q (w 0xb4c2bc42558a6a 0x15ec17e84fa85a7 0x1a9c11185d88d6b 0x1acc2c946bd8542) (w 0x172c15c84ee8e4b 0x1c9e0c781148b97 0x3ea003c007087d 0x151c26f84f707ae)))) (q (q (q (w 0x15f207dc5530aae 0xde21ebc58b0ac2 0x6dc281813900c2 0x2ac0a58067031e) (w 0x1bd220fc29b083e 0x87a101c2030422 0xb0416442118966 0x12ce0c785e8887f)) (q (w 0x196208cc2ff0231 0x81c10142ff80ce 0xa4c0964203841e 0x19b40c980a5079a) (w 0xc8408e412d84fe 0xf6c33880fa823b 0x3ee3398321023a 0x83e1dc8321063e))) (q (q (w 0xe6a149c0cd0d49 0x1b0407d83cd8142 0xc8418f853b041e 0xe660308398841f) (w 0x66a295c0c50a55 0x33407a864900ba 0x41400d419b8142 0x17a608184dc8ac3)) (q (w 0xa4c2b080f101a2 0x3c403084d48cb3 0x35429544d5841e 0x1964190831f09aa) (w 0x66e107819b041e 0x1a6408c82af09f5 0x15fc2b9851b0b12 0xc8418f858d0b0e))))) (q (q (q (q (w 0x40c27141198336 0x4660cd8119041f 0x554215852103e9 0xf6c08d86d903b2) (w 0x2da0cdc19101a2 0x19cc11280a10d82 0x66e08c811d0336 0xc9c2918179091d)) (q (w 0x64401a80cf060e 0x148419340cf8d12 0x5e60c886d90856 0xabe0c8861f016d) (w 0x46608c80cf0335 0x66e13383af0aed 0x46418fc53b0b0e 0x52c0c780fa8233))) (q (q (w 0x107c08c84df0576 0x29436140fb8232 0x2ac36140a5831e 0x46407d8191019e) (w 0x3ac08e40fb863e 0xee433940eb81a2 0x3ae04b802301d6 0xee4136801b01e5)) (q (w 0x4660758023012e 0xc7e1dc865d0835 0x3ac08c8023012e 0x158407940eb81f6) (w 0x1b041cd4119812e 0xd8a247c0930cfa 0xc1c18444d5813e 0x14ea183c689022e)))) (q (q (q (w 0x13a4262451b81d6 0x3ec28d8587012e 0x187c1cd40eb81d6 0x9642a240fb831e) (w 0xf242f0829f01a2 0x33429542598116 0x150c12c80f506ea 0x1b6c02f82f106f2)) (q (w 0x99c32084730a82 0x4741fc84a30956 0x154c26f8103037a 0x1c8a02fc54d06be) (w 0x17c2e4867301a2 0x19d4133865680bf 0x137c247809f06f2 0xc8402f82bb05a2))) (q (q (w 0x12e420782ec80bf 0x774215804d076a 0x34408ec6d903b2 0xabc0a580a10ce6) (w 0x17e075805f0322 0x3ae0ed81ef0d95 0x3ba12cc26707a1 0xa4c12c42bb819a)) (q (w 0x14ea02fc05f0732 0x106a02fc05f0336 0x106a0cdc0a10732 0x15440cd865d0576) (w 0x47202fc05f0b0e 0x554365411d8322 0x4408e40eb81d6 0x66e0f880b8823b))))))))) (q (q (q (q (q (q (q (q (w 0x76c0ec818f0225 0x334062842484b3 0x106a15dc0d10527 0x13721bac0d1019a) (w 0x25c26d43d18e46 0x40c07f80f30186 0x11ce26a84dc881f 0x21408f80af0399)) (q (w 0xa6c10184730612 0x2be08183d0810b 0x136208cc1190bd1 0x17c302826d016a) (w 0x47c3528426823f 0x184311411f80be 0x80e08e8178839b 0x17c2c580d1023d))) (q (q (w 0x9b4066842684db 0x17c2c5811f00be 0x334068842680bf 0xc8c3228516823f) (w 0xe8419082d10a86 0x151417a84f684db 0x80e218820304da 0x80a073c29901cd)) (q (w 0x1b5a11cc05f0472 0x80c1ed82390746 0x88c2e1420380be 0x85414582348473) (w 0xabc38082358506 0x188c0e680ab00c6 0x3ea031c2030022 0x1aba0e6c6730142)))) (q (q (q (w 0x18c0e6420384ea 0x14ea031c05f0746 0x8e42fd41cd8746 0x1c0a11cc6a70542) (w 0x18c29d4235846a 0x17a031c05f0746 0x73402f426d873a 0x13400883348533)) (q (w 0xb4634d871304b2 0xcd212cc33104b1 0x147a129c01104a6 0x1ba217ac0630952) (w 0xbd429d40818102 0xc1a17ac05f0746 0xa0414c817982f2 0xc1e03182f505d6))) (q (q (w 0x76414080830d15 0xc1c29d819102f2 0x17c1d1806305ea 0x12fc32f811c8503) (w 0x14ec0c8811b073a 0x18c17a828100be 0x14aa031c05f0746 0x18c19080d1010a)) (q (w 0x18aa08ec063019a 0xc840688281810a 0x33408e82b300c6 0xa6403180d500c6) (w 0x34e06986a0823b 0x1fc12680d10109 0xc840c886cd0902 0xa64215811d00c6))))) (q (q (q (q (w 0x1f403f83d2823b 0x47406a8062849b 0x9b402f83a30a76 0x41408184ba80bf) (w 0x2bc04b80b500c7 0x2be02f86a501de 0x41606880ff0525 0x14ea021c043081d)) (q (w 0x41602f80af020a 0x304079805d0dd5 0x2bc021811900ee 0x10ba021c10500be) (w 0x5640ee405f8016 0x64c13f83d2815f 0x4406c8334820b 0x47612782e68233))) (q (q (w 0xfda023c04701e1 0x3941324193837a 0x12a072c27d022e 0x344329404b823a) (w 0x12ea08ec3790322 0x40425e40fd81fa 0x3f426d424f81f2 0x1bc0b5805281fb)) (q (w 0x78c351405380da 0x16142c3858d00db 0x574089406f89f6 0x3f612780fc82d7) (w 0xa601480250559 0xc62132c2670af9 0x133a10ac213042a 0x18e03184eb0202)))) (q (q (q (w 0x842136c3710a6d 0x99c2e942118cee 0x4ac1a2832684fb 0xd1c12b83fe8527) (w 0xca212bc30d0622 0x1e421b4299868e 0x1e6155823b07a6 0xdca11dc0ab0871)) (q (w 0x18d40b942b3868e 0xeb409f41738d46 0x92422f413f880a 0x276114809c85cf) (w 0x18ea114c0ad0a61 0x7ce0f982c38586 0x48e1da81910245 0x14e217ac32b0635))) (q (q (w 0x10ac1d183078246 0xbd414881cd073e 0xb2419682e685eb 0xeac258826f0912) (w 0x13ec2c381e300de 0x1be2bb85850b1a 0xc6c0e483ad0041 0x2a406781228593)) (q (w 0xbd403782c90856 0xd5c1c9406f85e2 0xa3416082bd0552 0x1be18d81c900de) (w 0x33e05b86b1055d 0x72418d83a90041 0x224010406f80de 0x1bc2bd831b0392)))))) (q (q (q (q (q (w 0xaa41ab843e8043 0x2ac08e836280df 0x1b1401040898536 0x188423540218636) (w 0xab413781c2823b 0x2b405b41c38556 0x31c08941c9827a 0xaa62e286290092)) (q (w 0x14ea155c5650655 0x10ac16083a3060e 0xe8c29c42bd873e 0x64405586188593) (w 0x1b1410a82c90476 0xe7c21582bd039a 0xaf615286188477 0x61a04cc0c50131))) (q (q (w 0x12c417384090302 0x119431884210d22 0x9241d582df03c2 0x159410841818712) (w 0x9bc132830d0622 0x16342c3858b0302 0xbc42c085770b0a 0x1bdc1564181869a)) (q (w 0xd142b2843b044e 0xeb429c4187875a 0xed404182a883c3 0x61c0f082a98392) (w 0xb260638116830f 0x7b40ee80bf01e1 0x1bc1e384ad01be 0x8411d8181075a)))) (q (q (q (w 0xa4404c82da80df 0x6040c3821500de 0x1372037c0210476 0xaa429c40bf87b6) (w 0x840c083ad00de 0x89c09f406f8476 0xd1c1e1843b06d6 0xc4416282570422)) (q (w 0x9942c3413f861a 0x32404341818aee 0x31c3334187822e 0x32416440c7830e) (w 0xb3431b80c68193 0xb2c1a282bf04be 0x1bc09f8181092e 0x762063c23b0042))) (q (q (w 0x72429c41878192 0x60406383c7030e 0x84037813f075a 0x4dc0d940c78476) (w 0x14e40c3c1910c5a 0x31c0f681e90ad6 0x8ec010813f0302 0x602063c3ad00de)) (q (w 0x47212bc13f0172 0x7b40c685390aba 0x1b941b6835a84bf 0x97c004822f001a) (w 0x86c12b80df03da 0x63609f8181031a 0x8be0c882bd0d99 0xc640c0818d0a72))))) (q (q (q (q (w 0x4fc1d680c70582 0x1be11d802100de 0x177413e85d70555 0x8ec010806f0b76) (w 0x99c155857c80df 0x31e2c085770b0e 0x10ac04183b50151 0x8ec03780c70172)) (q (w 0x31413940b98042 0x65c0d58704818f 0xf541e5840307fe 0xb7c31884b10812) (w 0x10ec03c826f04fe 0xe240c082f1058a 0x16142c685870492 0x1e621585810aee))) (q (q (w 0x10c4032817b09e9 0x1e41d880c50c2a 0x8411d806f0172 0x1e60ac811280df) (w 0x16ec13e86c50171 0x1be037823b0bba 0xaac01040b98752 0x1ba0bdc581027f)) (q (w 0x5ec2be86ef073a 0xa441c9417b8aee 0x159c09f4181851a 0x8a40648178827f) (w 0x48c2b2843b0cda 0x4fc0c883a50526 0x5ec0378021061a 0xe0c19340b98172)))) (q (q (q (w 0x3260ec81dd03d2 0xe143648029018d 0xb6c1c980c9078e 0x96c0c080c50132) (w 0x840c0831904ba 0x1bc1d2821502f6 0xa5434540298172 0xb1414c4099851a)) (q (w 0x1bba05cc0290042 0xf0c15940c7873a 0xea429c40c98726 0x5ac1c2412380de) (w 0x33c064866d015a 0x171406f811a815b 0x84056822f0706 0xea412d825d042a))) (q (q (w 0x48c04c8319073a 0x1bc01480b9074a 0xe7c377402182f6 0x2a42ac40298aee) (w 0x2b60f9832a80df 0x15dc05cc1cd0ddd 0x32601080ad0afa 0x32418980b90af9)) (q (w 0xe2a05cc0210aee 0xb0c31485c50452 0xed41a580830c76 0x51c12140c9820a) (w 0x1a7c0a681eb0ad6 0xab41e18523013e 0x89c108835906aa 0x10ac0e9863b0586))))))) (q (q (q (q (q (q (w 0x8418780c9068a 0x26605c806f0132 0x5842e880370d3d 0x18a42e28049010a) (w 0x74c08283b50106 0x1242e240378746 0x72404440498c52 0xa02042c06f0172)) (q (w 0xed411680830092 0xa6c042842b0762 0x2e404c80370322 0xd5c381403780de) (w 0x9fc049810501ca 0xdc0058011025a 0x8201bc06f0132 0x31c2be4083815a))) (q (q (w 0x20e2bb80370106 0x161c0de835f07ad 0xac41ce84e3041e 0x10c2c18229013a) (w 0xc4c18a857d0052 0x841788083062e 0x162c2c0803700de 0x2dc39082ae8053)) (q (w 0xdc1d283a90156 0x15aa014c06f0052 0x1240f581ef030e 0x9fc38781c9022e) (w 0x6d201bc3dd0d16 0x1a0c316864f054a 0x64434580370856 0xa405c83dd0e1e)))) (q (q (q (w 0x1462010c02100de 0x3c00a80190d9a 0x842ba8209040e 0x96012805e8043) (w 0x16f2014c05900d5 0x3441fa40378196 0x19f432e850280bf 0x1b0a035c023012e)) (q (w 0x9bc34540838882 0x63c03b81dc810b 0x4e40c7811080ef 0x1aa2044c1b7036a) (w 0xc140fa40938c36 0x27637d817e8133 0xb7a04fc2d90dc1 0x452056c45508c2))) (q (q (w 0x5940ee818f0abe 0x24205cc0d505a2 0x6640a840c78492 0xbfc05440c982c6) (w 0x33e13a82e48197 0x46206fc6950545 0x124a072c161009a 0x57a076c46701da)) (q (w 0x34407540e581ca 0x41613a82a281d7 0x1c32071c2fd01c5 0x16cc202411183de) (w 0x1b1c1b44123836e 0xe3c229412d89f2 0x2560d18095094e 0x96209fc3e103b1))))) (q (q (q (q (w 0x51e09c85ad06ea 0x51c0f581ef002d 0x68418f41478266 0x5e09c8133002e) (w 0x31a0a8c13906e9 0x177411182fd04ea 0x173402a80b90b82 0x17f420f80f50c92)) (q (w 0x54408d86030752 0x5c0b281ed0a1e 0x4ec2fc81390b5a 0xc7a00bc1470c0e) (w 0x4e40a981d50352 0x5dc07a40b9802e 0x2e42b681d5018f 0xdd400b81330be2))) (q (q (w 0x92407640178272 0x6e40c784768173 0xdd40574017802e 0x5c05080a70836) (w 0x4ee00b81ab01db 0x6bc09d85ad098d 0x3b607681d1002e 0x1dc076871f0a05)) (q (w 0x3b609d80170b5a 0x16b407681590991 0x9d40564017802e 0xddc2d340ad8d5a) (w 0x6fa076c1fd0402 0x35e00880d708f6 0x1c7a09dc1f10e29 0x9ac00d414782ba)))) (q (q (q (w 0xeb432584288037 0x63c33941518752 0x9d406f83c082bf 0xfbc111846d0a52) (w 0x22c0c283ad02a2 0x107408a8205040e 0x63c1f883af0a4a 0x100a06fc15f0322)) (q (w 0x5462c882850516 0xf9a082c2230209 0xdac006863b0222 0x57e00786ab06da) (w 0x37a088c30f0221 0xef42ed40df814e 0x39c13d41618bbe 0x13c04340e78d6e))) (q (q (w 0x34404b818f03da 0x102c1b8842d01be 0x6240d586790322 0x150c23a8544810f) (w 0x137c2a3824f0aa6 0x22c38980a3016a 0x2ac06880970746 0xa423c40a38322)) (q (w 0xb3c05181690053 0x55400480970072 0x102c1b8842d01be 0x6440d581890cf2) (w 0x1512043c0870562 0x150c2a7854d0b72 0xb5c17480a38aa6 0x58e1588015043e)))))) (q (q (q (q (q (w 0x21c0b4c03f01e1 0x25c045818502c6 0xdbc0c7815101a2 0x37c1ce80ab0746) (w 0x62409686790816 0x151a043c1910356 0x76a096c4df03ca 0x37c0aa80d10df6)) (q (w 0x19e42058371085a 0xa40d581910312 0x25c01c80d102d2 0x62420580df0012) (w 0x39a014c1ab0322 0xa201cc1ed009e 0x100c35b8039064a 0x102c1b8842d010e))) (q (q (w 0x6ac33c81890322 0x28a014c0df01a2 0xb4355839d0d0a 0x76c09d84470742) (w 0xb615880ab0116 0x5741cf82d10145 0xac419e802d039e 0x4841b8826d0802)) (q (w 0x2ac068802901d6 0x6440c286790746 0x6bc0d5808b031e 0x37a014c0df0012) (w 0xa436a802d8c9a 0xe606f80d10862 0x9ac1a7832f09a5 0x1af411184590c36)))) (q (q (q (w 0x16ec2dc85be809f 0x13e26884d7009e 0x21e1df827502c1 0x116c11c86bd0b75) (w 0x21e26b80870942 0x176433785e70d4d 0x5c26580870bf6 0xac41ea86ab0762)) (q (w 0x2d420284010246 0xfec195408781a2 0x2ac0168039010e 0x6ac0d780df0052) (w 0xe60c881850116 0xe420182b1009d 0x6bc055808706ba 0xb406f80d1016a))) (q (q (w 0x64404581ab0052 0x5c2a84039830a 0x154201cc0290072 0x2d401c83ad034a) (w 0x37c014802d01a2 0xa401680b50d1e 0xb606f80d10156 0x3441d380b50349)) (q (w 0xa401683a90aa2 0x157c078402981be 0x64405580d10052 0xa0a014c0df031e) (w 0x129c33d402d851e 0xf2419d4039828a 0x14ec29c80d1019a 0x14e405083ce809f))))) (q (q (q (q (w 0x13e2a0804f01de 0xe6c2924087875e 0x3cc051c06502fa 0x21c15a804f0aee) (w 0x21c2bb804f0cba 0x14941cc857681bf 0xad406f80a70142 0x6da043c087009e)) (q (w 0x9c07040df8052 0x1dc0b28240804f 0x39e2b5865081c3 0x64408d81650072) (w 0x1b3201cc1a1028a 0x48e0898117040e 0x1b3209dc5c50482 0x1dc03d80e10d2e))) (q (q (w 0xe431440118022 0xe60c881b50372 0x93401a8359055d 0x2c00881b90072) (w 0xc0c2db40118322 0xe341c081dc80ef 0xbac176843d009a 0x6ca026c0d90606)) (q (w 0x29c07a40df81be 0x54606a806501c3 0x4d609a81c501bd 0x292073c0e70cf5) (w 0x12409d40a58016 0x58613480868277 0x3ea048c091010d 0x944025400b8016)))) (q (q (q (w 0x3ee06a82528097 0x21a0b1c49d010d 0x49c04a416984ce 0x5ae1e28086812b) (w 0x10a051c3af0145 0x364330404387e6 0x28e03080a282f3 0x5ee0f781eb0ad5)) (q (w 0x15f206cc0d9015d 0x6f42c5417d841e 0x6541e9418189c6 0x1aec131418784fe) (w 0x78c2c6418d8a5a 0x154131419589f6 0x24e0498458832f 0xc4c28484ff0c75))) (q (q (w 0x16941d686728343 0x16542d485af0172 0xac416a800f0b32 0x1b440758087064a) (w 0x4440948121005a 0xa437185330822 0x7bc20b816703ae 0xb431e8076805b)) (q (w 0x49c1be81110252 0x984043402d8822 0x3c0a080de80ef 0x4a409082d507fa) (w 0x51c12a41a38656 0x7bc088839502ae 0x12520d2c02d0606 0x7260888129002a)))))))) (q (q (q (q (q (q (q (w 0xcac0ba83fd01bd 0x724274805102e2 0xec40a981d70052 0x44409382890826) (w 0x694016831303de 0x6c051405180ee 0x5fa00dc4c30ad2 0x5c00d81af01d2)) (q (w 0x76c0eb86e30762 0x7bc028816d02ce 0x125200dc077034a 0x49c13c81290222) (w 0x1a7a028c02d0616 0x6a4011822b02be 0x1b8c0758297022a 0x49c028862703ae))) (q (q (w 0x69400d81ef0242 0xb601681290c76 0x3c00a80190ce5 0x6600d83ad005a) (w 0x198c1cf83a30345 0x7bc0888019072e 0x1a7c04d80f28033 0x48c17785d1004e)) (q (w 0x1714024801102ce 0x13aa008c1ef0032 0x141200cc4db01fe 0x6e00c810301f2) (w 0xe12013c4870681 0xfba016c6f902de 0x3cc066805180ca 0x160c2a6865d01de)))) (q (q (q (w 0x17cc2b185c680ef 0x26e1a1833f0baa 0x1c60cc8071000d 0xe2051c61d0885) (w 0x1b3425c807f00f6 0x29c212407b8322 0x64c2aa407f8142 0x155207fc4f709be)) (q (w 0x6741f241118d0e 0x29c1e4813b01a2 0x45629d8191016e 0x53c0d380850831) (w 0x124068811b07ca 0x21604382490322 0x21433980cd0239 0xcdc2a78115027a))) (q (q (w 0x13dc29d855305fa 0x101c104832d075a 0x52c03d408583c2 0x45629d85530322) (w 0xb740f08085075a 0x153c1d58550810b 0x150c13a83a5073e 0x13dc17e8671010e)) (q (w 0x4762038085075a 0xac416282c701fd 0x9240b081c30a8e 0x3fe27b82fd010e) (w 0x130407f83a50a9d 0x4f41bc805506a2 0x19c05584b3036e 0x2141d6853b023a))))) (q (q (q (q (w 0x11430a408580de 0x31407b811b08d6 0x4b431940ff8a76 0x1bc414f411d8a8e) (w 0x57e06280ef0116 0x57c2a381030239 0x9d416f846308ae 0x92426f853b0a86)) (q (w 0x3fc2a980cb010e 0x31439183a50a9e 0x14ea065c3ad0a76 0x32c04240ff8e22) (w 0xfc1e440cb80de 0x185439180ef00e6 0x14ec2a380c506fe 0x10c4032851c807f))) (q (q (w 0x194211407381e2 0x30e061851d023b 0xbc417983ad007d 0x216042806f0196) (w 0x1472060c0c10185 0x30e060851301c2 0x30c032849b0a39 0x156406084310ab2)) (q (w 0x30e06284308183 0x1852065c7110181 0xa8c22c844f032e 0x10a41f8824904ea) (w 0x10741d4807b0446 0x22c05080a7095e 0x30c20f80870196 0x302065c2dd0182)))) (q (q (q (w 0x126c02840e18152 0x38406180cb0c2a 0x1ae2028c0850182 0x5a048c09108e2) (w 0x78c17e83ab0746 0xb9c04740c1810e 0x1134242848b08fe 0xae4131820d0896)) (q (w 0x3d405c8055056e 0x24417b82fb065e 0x21c124822304ea 0x6e409c81c6811f) (w 0x30e11182708173 0x10a41f882750181 0x12bc20e83a900f6 0x29c050841f05ba))) (q (q (w 0x7740d7809c8183 0x1840ac80d104b2 0x1fa00ac0a7002a 0x14420380150182) (w 0x128413b82de802b 0x10a410182750492 0x63c1f7862b07e2 0x31c0d8407f830a)) (q (w 0x1fc0ee83e5094e 0x107c04380390752 0xea403f80b8813b 0x21c04e81c7016e) (w 0x101c20f8051010a 0x5438c82fd002a 0x23c39184da80ff 0xea428684fd0a0e)))))) (q (q (q (q (q (w 0x107c28080390a22 0x1c6415d409d8a16 0x5432e807f013a 0x560548051010a) (w 0x1612039c6a500e5 0x21c2c381730752 0xa8a03fc073017a 0xe4422b80dd0162)) (q (w 0x1294170846908c6 0xe8c03f409d84ea 0x1440ca82dd0d6a 0x5600a8559080e) (w 0x1b3c06884990ce5 0x8c29c85c90e46 0x150a028c0150a76 0x9841378275005e))) (q (q (w 0x51c2a7402f810e 0x4842a181f50d02 0x4bc0a08673046a 0x2c24c81850312) (w 0x3d401781b5036e 0x14e4043826105ba 0xbe1db853b0a9a 0x57420683870709)) (q (w 0x92422a854f0c8e 0x9d404882a3048a 0x1bdc1e485430446 0x153429c80870116) (w 0xbf420386710a76 0xedc059801509ee 0xb40a3407f810a 0xe7418e402d808a)))) (q (q (q (w 0xb4339805b0982 0x24404782450a9e 0x19c2a1822304ea 0x2c07a802f0106) (w 0x21c1db80b300fe 0x14ec042854d0a72 0xbf4203853d0a92 0x5427b805109be)) (q (w 0x10ac0ae84c8805b 0x154c08a811b0072 0xbe29d853f0a72 0x5404282dd005a) (w 0x150c23e8706805b 0xcb40a580e3025e 0x154c08a80f7016e 0x2142a6808705ba))) (q (q (w 0xf2405e867109ee 0x101c29d802d01a2 0x27201cc0150a72 0x150a02dc0870446) (w 0x2f401c805b05fe 0x14426f80f9005a 0x101c27b867105fa 0x54042854d0a72)) (q (w 0x8d40128622805b 0x9842a180ab014a 0xedc29d8539010e 0xbcc01f4025805e) (w 0xb400a853905e2 0x77c01481108073 0x191c2a7851500be 0xa8c06184550492))))) (q (q (q (q (w 0x88c29c808b0792 0x9413a80870a9a 0x14ec01680c5005e 0xe416e8085002a) (w 0x5600a802d01fe 0x42c087852d0a5d 0x1a402e84d6804b 0x6f415c8162805b)) (q (w 0x132401680f4805f 0x16bc2a980d90ade 0x542ef858903ba 0x13240dc402d8c16) (w 0x154c2b781590266 0x594016862f0cf6 0x16bc2fa81d903ba 0x1841f8402d8b12))) (q (q (w 0xbc278403980ca 0x25c01485fb0c12 0xe407a83ad0116 0x15bc20f818f0b9e) (w 0xb601685890aa6 0x15bc1f880390845 0x162403e80d10aa6 0x29c05c4039805a)) (q (w 0x3342a9856f07e2 0xe4016858901a2 0xb41d18602805b 0x126c05f402d8aa6) (w 0x18c00c84e1054e 0xce4109809e8033 0x17940cf814c8073 0xc0c175403f827e)))) (q (q (q (w 0x16e0bc821880a3 0xa1a031c0150b19 0x6440164069876e 0x20e366802c80ff) (w 0xb2042c6ed0059 0xedc349408f816e 0x296112802c813f 0xb2054c3b70889)) (q (w 0xed401640b18ba2 0x2de2e2802c8167 0xb205fc5230059 0xedc29a40c18d16) (w 0x31e0c5802c8187 0x952065c4f30059 0xedc0bc40d9876e 0x3861db811881bb))) (q (q (w 0xb2071c24d0059 0x12401640218042 0x3de341802c8093 0x1aaa07dc3b701f5) (w 0x46c01640ff876e 0x3961db80e48217 0xb2087c6290059 0x48c01640e781ce)) (q (w 0x45609d802c8223 0x26a08cc1870059 0x1ec016409b876e 0xb625a802c80f7) (w 0x16a01fc3b7007d 0x54300405b876e 0xeb41f7411b8bb6 0x155c00a85448247))))))) (q (q (q (q (q (q (w 0x18e031857a8267 0x1a00cc1030031 0x3e427340078332 0xc4c0be410389fe) (w 0x642ce819a8273 0x142200cc3130272 0x13da09cc4ed01f2 0x104029413b80ba)) (q (w 0x4ec07c84de8083 0xcac11f804100ba 0x4e431d80fd0036 0x64081801b061e) (w 0x6e133804e8033 0xc0c2a282490159 0x153c01c809f05e2 0x6c2a3837f074a))) (q (q (w 0x155407f82b90442 0x152c0e281370292 0xe7c2a88543009e 0xe601184df0a72) (w 0x3340dc813d0ce5 0x15b407584a70792 0x14e42a5803901b6 0x151405181f68073)) (q (w 0xfc026810103be 0x2d41d284c10306 0xae40de801b0a8e 0x34409b80df0aaa) (w 0x25c1e484df01d6 0x154401c86250116 0x14e42a58543073e 0x924292401b875a)))) (q (q (q (w 0x33432d80cf0852 0x185437c4039817a 0x35c389871700b6 0x354027826101ca) (w 0xe9400d83ad0266 0xfe181863e8037 0x544054809904b1 0x21c1d1871c8083)) (q (w 0x354020404d8bc6 0x168410e821b007e 0xd2c059808704c2 0x16041a283a9083e) (w 0x49423780db009a 0x27201fc1290256 0xbc40ef8091017a 0x18fc0d080190826))) (q (q (w 0x5413a82490bee 0x1ac276803f0bae 0x149c2f78223009a 0xeb420f83a90bd6) (w 0x11bc06d85810166 0xd2c10b8345010e 0x4ac09285a10692 0xfe31c80198252)) (q (w 0x19a2006c0190019 0x6401540418032 0x13600c867a8057 0x3aa01bc019006d) (w 0x64009404f8032 0x70401580de8027 0x99c2cd4019824e 0x99c34e859a80a7))))) (q (q (q (q (w 0x17601086dc80b7 0x1392035c3ad0a79 0xac41fc803f037a 0x16d41d7858f00b6) (w 0x183c24584a308be 0x7ec354835f08fa 0x16ac10081f903fa 0xe1c076403f8746)) (q (w 0x117c2da8303010a 0x16e2d3820103fa 0x4c421a83e300ad 0x7ec1a7835306c2) (w 0x9ac00180010402 0x124423f845104c6 0xebc2c7805b091a 0x7ec2d3803f0b62))) (q (q (w 0x168c1d185ab03fa 0xfe29e83a900d6 0x16ac01f81690b35 0x15e1d1853c807f) (w 0xc942cd403f807e 0xfc130805c80b7 0x21c02b85ab00a6 0x1ec01a853c80a7)) (q (w 0x14e2ad803f00a6 0x16d401f80150b2d 0x176055855a802b 0x7ec2d180930d65) (w 0x1ac2c985b10402 0x15c2d5808b00ba 0xd64047405d80a6 0x4c0f78048810b)))) (q (q (q (w 0x21408c80c707da 0x6d40a28015027a 0x156c02e808f00fe 0xac4133805a810b) (w 0x2142d1835f0c2e 0x16c401f81fb0042 0x6ec047812f00a6 0x156c03f805d036a)) (q (w 0x8602b85ab04c2 0x1242cd80110d2d 0x1ec0bd8267016e 0x15c2d5803f0042) (w 0x1fc0da8145002a 0x21c2ad805d011e 0x19741f640158ae6 0x14f404b85c90e36))) (q (q (w 0x432010c55b0ae6 0x4c41ec843307be 0x18341dd83c10286 0x115430d867f06a6) (w 0x139415c829d08b2 0x15cc20f85930042 0x410081fb0b46 0x14f42ad81ff000a)) (q (w 0x14f41d680150b62 0x18340a18130800b 0x410081fb06a6 0xfac1d980268003) (w 0xd4c00080ed0286 0xeec24f861b0d22 0x7fc10081fb047a 0x322000c0150416)))))) (q (q (q (q (w 0x3b41bd83c10286 0x1a4433f83530c1a 0x7ec22c84550c36 0xc2cf820103fa) (w 0xe2d3801503fe 0x61402a80b901e9 0x127c22883c104c6 0xd741a7861b0906)) (q (w 0xa7404582b107fe 0x41ea80030e4a 0x107c2d185930752 0x8040fe81fb00d6) (w 0xfcc29e801503fe 0x163c00285730ab6 0x41d7853c8003 0xe09a800c8003))) (q (q (w 0x162a880170b0d 0x15d402081690af9 0x34a006c53b0e56 0x14ec2ac8073023a) (w 0x160c0b1872a802b 0x604169808b075a 0xbfc2bc86cf01e6 0x5e29d85590b16)) (q (w 0xbfc15880bb05a5 0x18428e807501d2 0x1564039801700ca 0x1bcc25240218a76) (w 0xd407140278446 0x10c2be8021004e 0x147403e86430b06 0x5c032806101d2)))) (q (q (q (w 0x14ec0438073017a 0x15ec2ac82ff0af2 0x18c006858b002a 0x9ac002400d802a) (w 0x39c0d380ca802b 0x2fc085813702aa 0xa5c068810f00fe 0x5e00682070102)) (q (w 0x5c034804701c1 0x81c040829701a2 0x6f435f4017801a 0x12dc26f85550c22) (w 0x195403680970052 0x3742a782f109ee 0x155c07d804b006e 0xa5c0aa804f0266))) (q (q (w 0x6c0908017031e 0x862a1853f001a 0x55402787170265 0x48401081b50792) (w 0x861d6800d0036 0x69c37e81550025 0x4dc339811501a2 0x29405881b50c26)) (w 0x84060807f017e 0x9c00d002e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,9187320822455069933703),(2,16107626608),(3,35363515423647906922577926),(5,8486344547653704138899),(6,186),(8,1139534413333717165),(9,1040449174016286833),(10,131953676902417),(12,1121499123834855559),(13,1040449174217523315),(17,1515673),(18,1630431714076123171),(21,6899911046515666509959),(22,100616455217266),(23,4464621029226291863574),(24,891813343278465159),(25,3122240455364105195389349438561857214248787978),(28,7018293141068443015225189143044183),(29,900821640501395593),(33,1035928528602734689),(38,98967590625448),(40,1139534415481421978),(47,129205167079563),(51,1761465),(55,182),(56,35363515423647907258122246),(59,15436267622),(60,7158178969948368552070),(61,8338910223695779127410),(63,102816619585650),(65,1017928977057505394),(67,78),(68,58639802162356030840946826),(71,842273746773524594),(74,9335137971623983227054),(77,1666451723256750181),(87,842270998598467723),(88,842274297670066290),(92,6899906540167461298326),(95,842274297670320242),(97,1062978718233084019),(103,12765664862997775466522),(108,71335294308874645159362675),(110,8080637777418975797363),(111,1121499123901980838),(114,70730241085226080816947315),(123,9335110950026084720754),(130,103367400792108542871592982),(131,80273610948643),(133,842273747041992818),(136,56524034345510701504708722),(137,873792345753075846),(139,124804368777350),(141,138554170359914),(142,12282355847),(143,1116995522328051832),(145,788210208400785510),(150,1008923975953350745),(153,16913219758),(160,1035923583082487942),(181,284758551601751306392154980378),(198,264948790447315183715521740814),(223,8634062630277010899082),(227,6899870505321786163334),(229,3449203),(243,116009685147786),(257,111829881547431942942285874),(280,1035945575865450695),(281,8634085150470546735193),(369,74959009283906837427200087),(383,1761463),(384,34760233285634986286137366),(409,2028466290842674116885172300431366),(434,1058448728716075162),(435,3547417),(461,842273746773524627),(476,102816686727315),(484,100616992120970),(486,102816619479187),(500,1139547609419407541),(503,1035908187906162790),(522,100615448510488),(526,100615448510550),(531,1116972981198831736),(532,1053922586415644778),(533,15705358563),(536,11745312907),(548,284755528844466903997535723546),(551,3481935),(555,3449175),(557,3514711),(560,3416411),(585,284757342233196325944452268058),(588,101167351849095),(594,34760011924706101771681818),(595,102816753819802),(599,124806851911818),(622,684627416971264024),(628,11745280145),(641,7158165463547801387146),(660,981864992377716826),(662,13355924648408021327914),(693,124806650757288),(696,101717107957914),(741,8634040080387332194393),(789,963850593868234838),(790,1121521114201645228),(800,3383639),(810,120409073827982),(813,102814740168794),(814,102816082477195),(818,2842967),(821,2941271),(825,95667310641286),(831,3416435),(832,284758551601733291994249576486),(838,11476877451),(840,3481963),(863,113643639274792352479641625),(865,8486326530506415587462),(873,36574175471422335722242073),(879,14765375584),(883,95667176218703),(895,873796744135131270),(900,1139540461855793340),(901,873799495061913738),(907,120409074057386),(908,11745280135),(915,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1871527,get4 s1871527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1871527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xbfc009839f0009 0x3406e86548027 0x21c02c86e6802f 0x153c1ce800501ea) (w 0x5c2a282750d02 0x21c2a682ff0a86 0x1b0c0c2800d01a2 0x1c5a00bc0090026)) (q (w 0x116c082854501ca 0x153c19783530906 0x5c04581af00be 0x3400481410242) (w 0x153417f85430446 0x2609780870026 0x30a00bc6550019 0x55c1ca80d90e12))) (q (q (w 0x7bc13a86810a9e 0x61400b81330a8a 0x19cc0da84990056 0x21c09780090792) (w 0x153417f8543001a 0x10c2a340098026 0xf042a2826f00a2 0xe742a7832f0406)) (q (w 0x19fc25186bf0aae 0x1415084550c82 0x137c01781bd0572 0x29c04b80d1030a) (w 0x1c2c0d985550116 0x3400480df036e 0xbfc2a182230a7e 0x2604380130a9a)))) (q (q (q (w 0x19cc068868d0215 0x26004800d0162 0x3400480a10015 0x9d42cc40098026) (w 0x10a40e381bf0d02 0xea4097818500fe 0x3c10385950b4a 0x197404481b7036a)) (q (w 0xbfc009808704c2 0x2e00680090772 0x16641a9866b0209 0x20c0df8223065e) (w 0x10741f785030852 0xee4043826103ce 0x10ac09780a70116 0x6bc006800906ca))) (q (q (w 0x3405780130016 0x3e00581af0012 0x88c13a816b0b51 0xfbc28183a90106) (w 0x196c25781e7083a 0x4bc00780bd01a2 0x241dc8013010e 0x3e00580a7001a)) (q (w 0xfbc1d1802f0009 0x34408f841d082a 0x22c00483b90026 0x3406f800b014e) (w 0xc042cc4017801e 0x81c2d481bf065e 0x10741f783a905c6 0xee404382610dfe))))) (q (q (q (q (w 0x25c053808b0012 0x3405f80df0016 0x3c0d981850026 0x2400b8431002e) (w 0x41433280388013 0x12bc32d83a900f6 0x21c130808b014e 0x354068800900ce)) (q (w 0x234003400b801a 0x80c1dd801f007a 0x72c131852d0546 0x118c227869108ae) (w 0x9d4124832f08ca 0x41c26e84290072 0x33406882610cb6 0x40438223001a))) (q (q (w 0xeec01e8070800f 0xcbc296820304c6 0x9d404382230492 0xfa4001400f8002) (w 0x8cc2e580110bfe 0x8c033800d0236 0x3a009c2b10012 0x118c22786910396)) (q (w 0x5ac067810908ca 0x9d404382230492 0x8c401d8030801f 0xbe4199823709d2) (w 0x4c04684a50926 0x17b429784ef0a1a 0x31405e8067001e 0x1c00e800b0446)))) (q (q (q (w 0x3406a834d0752 0x24011808704c2 0xcc27484d2801f 0x92c277850d0026) (w 0xb9404d82470492 0x1a44230867f004a 0x117422c845506ce 0x6ec13a800f020a)) (q (w 0x2c06280bd00ce 0x3406a83a9000e 0x40048023010e 0x13341d180148003) (w 0x3406a808709d2 0x2e2000c00b0002 0x34005800100fe 0x1415c86d28003))) (q (q (w 0x15ac31680950aaa 0x4bc0a2842b01ee 0xd34033808f00f6 0x8c26f80870446) (w 0x1e00681330012 0x1b7a001c0190005 0x88c252844905e2 0x8c26f80f9010e)) (q (w 0xc2aa400b8012 0x3409682b90022 0x2401184df00ce 0x13dc003800b0007) (w 0xf2433981330a8a 0x35406880bd0002 0x600680c5019a 0x3e400884490a8d)))))) (q (q (q (q (w 0x151427b801b0006 0x153426f86730266 0x2f4004802300ce 0x31406680d501a2) (w 0x1da001c001001a 0x48a003c0a7075a 0x1c00680cd01a2 0x1532001c0010006)) (q (w 0x12bc04780b9027a 0xc03f807b022e 0x34400480670002 0x600680cd01aa) (w 0x150c315841d0e31 0x3406880cd0002 0x3d4000c00900ce 0x6ac03c81dc8007))) (q (q (w 0x400680030142 0x19c2a1811d0b2a 0xe6c31540038012 0x4740018061083a) (w 0x24033800d0a86 0x1c9c00081dc800f 0x342ca800300c2 0x240338543023a)) (q (w 0x2c0bb80068017 0x2403385430006 0x47401681108007 0x632003c00d02b2) (w 0x88c0df85290492 0x10a41f78207065e 0x404382610226 0xeb41e6814f0006)))) (q (q (q (w 0x56c0ac811d00aa 0x32005c007001a 0x3e0008009094e 0xfbc0e2802f084d) (w 0x1404580a1082a 0x3c02683a301ea 0x564003800b0036 0x19c006811d02a6)) (q (w 0xe00180010012 0x3ba002c00101e1 0x1402283c90002 0x15c40ee40038006) (w 0x2400680010006 0xc0d680ee8007 0x3780010012 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h40 h55 h59 h61 h79 h80 h95 h96 h111 h119 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1871527 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u34 (R u1 Z1669 1) 34),(R (R Z3119 u123 123) u128 128),Z4161⟩,⟨(R u65 Z452 65),Z2109,Z3789,(R u65 Z452 65)⟩,⟨(R u32 Z794 32),Z2357,Z3950,(R u32 Z794 32)⟩,⟨(R u32 Z1200 32),(R u119 Z2738 119),(R Z4058 u29 29),(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z102 1),Z1746,Z3335,(R u1 Z102 1)⟩,⟨(R u79 Z550 79),(R (R Z2195 u47 47) u59 59),Z3840,(R u79 Z550 79)⟩,⟨(R u82 Z906 82),Z2435,Z3991,(R u82 Z906 82)⟩,⟨(R u82 Z1325 82),(R u127 (R u119 Z2840 119) 127),Z4090,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1841 98),Z3613,(R u65 Z225 65)⟩,⟨(R u79 Z645 79),Z2253,(R Z3900 u23 23),(R u79 Z645 79)⟩,⟨Z966,(R u34 (R u18 Z2557 18) 34),(R Z4022 u23 23),Z966⟩,⟨Z1424,(R (R Z2938 u59 59) u61 61),Z4110,Z1424⟩⟩,⟨⟨(R u79 Z340 79),Z1958,Z3735,(R u79 Z340 79)⟩,⟨(R Z718 u80 80),(R (R Z2299 u47 47) u61 61),(R Z3923 u27 27),(R Z718 u80 80)⟩,⟨Z1072,Z2654,(R Z4039 u27 27),Z1072⟩,⟨(R u32 Z1515 32),Z2995,Z4132,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u98 (R u65 Z1695 65) 98),(R (R Z3198 u61 61) u64 64),Z4165⟩,⟨(R Z510 u66 66),Z2116,Z3801,(R Z510 u66 66)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2363,Z3954,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1262,Z2755,(R Z4062 u29 29),Z1262⟩⟩,⟨⟨(R u65 Z127 65),Z1781,Z3439,(R u65 Z127 65)⟩,⟨(R u79 Z556 79),(R (R Z2217 u111 111) u123 123),Z3861,(R u79 Z556 79)⟩,⟨(R u82 Z912 82),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3998,(R u82 Z912 82)⟩,⟨Z1369,(R u127 (R u119 Z2847 119) 127),Z4094,Z1369⟩⟩,⟨⟨(R u65 Z237 65),Z1866,Z3639,(R u65 Z237 65)⟩,⟨Z652,Z2257,Z3906,Z652⟩,⟨(R u82 Z1011 82),(R u98 (R u82 Z2586 82) 98),(R Z4026 u23 23),(R u82 Z1011 82)⟩,⟨(R Z1443 u96 96),(R (R Z2959 u123 123) u125 125),Z4117,(R Z1443 u96 96)⟩⟩,⟨⟨(R u79 Z346 79),(R u40 Z2020 40),Z3741,(R u79 Z346 79)⟩,⟨(R u79 Z761 79),(R Z2324 u111 111),Z3929,(R u79 Z761 79)⟩,⟨(R u82 Z1113 82),Z2678,(R Z4044 u27 27),(R u82 Z1113 82)⟩,⟨Z1532,Z3004,Z4140,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1732 98),(R (R Z3224 u125 125) u128 128),(R u65 Z28 65)⟩,⟨(R u79 Z539 79),(R u98 Z2154 98),Z3808,(R u79 Z539 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2370,Z3958,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1274,Z2782,Z4080,Z1274⟩⟩,⟨⟨Z139,Z1793,Z3496,Z139⟩,⟨Z569,Z2223,Z3873,Z569⟩,⟨(R (R Z938 u23 23) u27 27),Z2511,Z4008,(R (R Z938 u23 23) u27 27)⟩,⟨(R Z1388 u95 95),(R u119 Z2855 119),Z4099,(R Z1388 u95 95)⟩⟩,⟨⟨(R Z295 u66 66),Z1893,Z3686,(R Z295 u66 66)⟩,⟨(R u79 Z658 79),Z2262,Z3912,(R u79 Z658 79)⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z2619 u55 55) u59 59),(R Z4030 u23 23),(R (R Z1044 u23 23) u29 29)⟩,⟨Z1479,(R Z2963 u125 125),Z4122,Z1479⟩⟩,⟨⟨(R u1 Z420 1),Z2065,Z3760,(R u1 Z420 1)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2329,Z3937,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1126,Z2691,(R Z4049 u27 27),Z1126⟩,⟨Z1536,Z3017,Z4146,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1739 98),Z3317,(R u65 Z32 65)⟩,⟨(R u79 Z545 79),(R u98 Z2163 98),Z3833,(R u79 Z545 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2376,(R Z3984 u27 27),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1297 18),Z2799,Z4084,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1827 98),Z3517,(R Z191 u66 66)⟩,⟨(R Z613 u80 80),Z2233,Z3881,(R Z613 u80 80)⟩,⟨Z960,Z2537,(R (R Z4017 u23 23) u27 27),Z960⟩,⟨(R (R Z1393 u95 95) u123 123),Z2920,Z4103,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z328 79),Z1905,Z3721,(R u79 Z328 79)⟩,⟨Z664,Z2273,Z3916,Z664⟩,⟨Z1063,(R u119 Z2633 119),(R (R Z4034 u27 27) u29 29),Z1063⟩,⟨(R (R Z1496 u95 95) u125 125),Z2969,Z4127,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),Z2093,Z3774,(R u65 Z446 65)⟩,⟨(R u32 Z789 32),Z2336,(R Z3944 u27 27),(R u32 Z789 32)⟩,⟨(R u119 Z1168 119),(R (R Z2724 u55 55) u61 61),(R Z4054 u29 29),(R u119 Z1168 119)⟩,⟨Z1659,(R (R Z3096 u59 59) u64 64),Z4154,Z1659⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u98 (R u65 Z1689 65) 98),(R (R Z3120 u123 123) u128 128),Z4162⟩,⟨Z460,Z2112,Z3791,Z460⟩,⟨(R u32 Z796 32),Z2358,Z3951,(R u32 Z796 32)⟩,⟨(R u32 Z1202 32),(R u119 Z2739 119),(R Z4059 u29 29),(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z115 65),Z1763,Z3341,(R u65 Z115 65)⟩,⟨(R u79 Z551 79),(R (R Z2196 u47 47) u59 59),Z3858,(R u79 Z551 79)⟩,⟨(R u82 Z907 82),(R (R Z2458 u47 47) u64 64),Z3992,(R u82 Z907 82)⟩,⟨(R u82 Z1329 82),(R u127 (R u119 Z2841 119) 127),Z4091,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1850 u104 104),Z3614,(R u65 Z231 65)⟩,⟨(R u79 Z646 79),Z2254,(R Z3901 u27 27),(R u79 Z646 79)⟩,⟨(R u18 Z974 18),(R u34 (R u18 Z2561 18) 34),(R Z4023 u23 23),(R u18 Z974 18)⟩,⟨Z1428,Z2946,Z4111,Z1428⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1984 u47 47) u55 55),Z3737,(R u79 Z341 79)⟩,⟨(R Z719 u80 80),(R (R Z2300 u47 47) u61 61),(R Z3924 u29 29),(R Z719 u80 80)⟩,⟨(R u18 Z1083 18),Z2664,(R Z4040 u27 27),(R u18 Z1083 18)⟩,⟨(R u32 Z1516 32),Z2997,Z4134,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u34 Z1714 34),(R (R Z3200 u61 61) u64 64),Z4166⟩,⟨Z512,(R u98 Z2145 98),Z3803,Z512⟩,⟨(R u18 (R u1 Z836 1) 18),Z2367,Z3955,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1265,Z2767,(R Z4063 u29 29),Z1265⟩⟩,⟨⟨(R u65 Z128 65),Z1782,Z3458,(R u65 Z128 65)⟩,⟨(R u79 Z557 79),(R (R Z2219 u111 111) u123 123),Z3863,(R u79 Z557 79)⟩,⟨(R u82 Z914 82),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z4000,(R u82 Z914 82)⟩,⟨Z1370,(R u127 (R u119 Z2849 119) 127),Z4095,Z1370⟩⟩,⟨⟨(R u65 Z238 65),Z1867,Z3682,(R u65 Z238 65)⟩,⟨Z654,Z2258,Z3907,Z654⟩,⟨(R u82 Z1012 82),(R u98 (R u82 Z2587 82) 98),(R Z4027 u23 23),(R u82 Z1012 82)⟩,⟨(R Z1445 u96 96),(R (R Z2960 u123 123) u125 125),Z4119,(R Z1445 u96 96)⟩⟩,⟨⟨(R Z400 u80 80),(R u40 Z2021 40),Z3756,(R Z400 u80 80)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z2325 u111 111) u125 125),Z3931,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1114 82),Z2681,(R Z4045 u27 27),(R u82 Z1114 82)⟩,⟨Z1533,Z3013,Z4142,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1735 98),(R (R Z3225 u125 125) u128 128),(R u65 Z29 65)⟩,⟨Z541,(R u98 Z2157 98),Z3823,Z541⟩,⟨(R u82 (R u65 Z862 65) 82),Z2371,Z3960,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1277,Z2783,Z4081,Z1277⟩⟩,⟨⟨Z146,Z1794,Z3500,Z146⟩,⟨Z571,Z2229,Z3874,Z571⟩,⟨Z948,Z2512,Z4010,Z948⟩,⟨(R (R Z1389 u95 95) u123 123),(R u40 Z2871 40),Z4100,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z298 u66 66),Z1898,Z3716,(R Z298 u66 66)⟩,⟨(R u79 Z659 79),Z2266,Z3913,(R u79 Z659 79)⟩,⟨Z1051,(R (R Z2620 u55 55) u59 59),(R Z4031 u23 23),Z1051⟩,⟨Z1490,(R (R Z2964 u123 123) u125 125),Z4124,Z1490⟩⟩,⟨⟨(R u65 Z434 65),Z2074,Z3762,(R u65 Z434 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2332,Z3938,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1158,Z2696,(R Z4051 u29 29),Z1158⟩,⟨(R Z1547 u96 96),Z3071,Z4147,(R Z1547 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1740 98),Z3323,(R (R u65 Z34 65) u66 66)⟩,⟨Z546,Z2170,Z3835,Z546⟩,⟨(R u82 Z901 82),Z2378,(R Z3985 u29 29),(R u82 Z901 82)⟩,⟨(R u82 Z1316 82),Z2802,Z4085,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u98 Z1828 98),Z3553,(R Z193 u66 66)⟩,⟨(R Z614 u80 80),Z2242,Z3895,(R Z614 u80 80)⟩,⟨Z961,Z2538,(R (R Z4018 u23 23) u29 29),Z961⟩,⟨Z1394,(R (R Z2933 u59 59) u61 61),Z4104,Z1394⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1936 98),Z3722,(R u79 Z331 79)⟩,⟨Z669,Z2275,Z3918,Z669⟩,⟨Z1064,(R Z2644 u123 123),(R Z4036 u27 27),Z1064⟩,⟨(R (R Z1497 u95 95) u125 125),Z2978,Z4128,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),Z2096,Z3784,(R u65 Z447 65)⟩,⟨Z790,Z2337,(R Z3945 u29 29),Z790⟩,⟨(R u119 Z1171 119),(R (R Z2726 u55 55) u61 61),(R Z4055 u29 29),(R u119 Z1171 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3111,Z4155,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u98 (R u65 Z1692 65) 98),(R (R Z3122 u123 123) u128 128),Z4163⟩,⟨Z472,Z2114,Z3799,Z472⟩,⟨(R u32 Z797 32),Z2359,Z3952,(R u32 Z797 32)⟩,⟨Z1235,(R Z2751 u125 125),(R Z4060 u29 29),Z1235⟩⟩,⟨⟨(R u65 Z125 65),Z1764,Z3388,(R u65 Z125 65)⟩,⟨Z554,Z2200,Z3859,Z554⟩,⟨(R u82 Z909 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3994,(R u82 Z909 82)⟩,⟨(R u82 Z1331 82),(R u127 (R u119 Z2843 119) 127),Z4092,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1852,Z3620,(R u65 Z232 65)⟩,⟨(R u79 Z647 79),Z2255,(R Z3902 u29 29),(R u79 Z647 79)⟩,⟨(R u82 Z998 82),(R u98 (R u82 Z2577 82) 98),(R Z4024 u23 23),(R u82 Z998 82)⟩,⟨Z1429,Z2948,Z4115,Z1429⟩⟩,⟨⟨(R u79 Z343 79),(R u40 Z2017 40),Z3738,(R u79 Z343 79)⟩,⟨(R Z721 u80 80),(R (R Z2302 u47 47) u61 61),Z3926,(R Z721 u80 80)⟩,⟨(R u82 Z1107 82),Z2665,(R Z4041 u27 27),(R u82 Z1107 82)⟩,⟨Z1519,Z2998,Z4136,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 (R Z1729 u2 2) 34),(R (R Z3201 u61 61) u64 64),(R u65 Z26 65)⟩,⟨Z516,(R u98 Z2148 98),Z3805,Z516⟩,⟨(R u18 (R u1 Z838 1) 18),Z2368,Z3956,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1268,Z2768,(R Z4064 u29 29),Z1268⟩⟩,⟨⟨(R u65 Z129 65),Z1789,Z3488,(R u65 Z129 65)⟩,⟨Z558,(R (R Z2221 u111 111) u123 123),Z3866,Z558⟩,⟨(R u82 (R Z916 u66 66) 82),Z2488,Z4006,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1375,(R u127 (R u119 Z2850 119) 127),Z4096,Z1375⟩⟩,⟨⟨(R u65 Z239 65),Z1886,Z3683,(R u65 Z239 65)⟩,⟨(R u79 Z656 79),Z2259,Z3908,(R u79 Z656 79)⟩,⟨Z1021,Z2594,(R Z4028 u23 23),Z1021⟩,⟨(R Z1446 u96 96),(R (R Z2961 u123 123) u125 125),Z4120,(R Z1446 u96 96)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R u40 Z2031 40),Z3758,(R (R Z401 u80 80) u104 104)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R Z2326 u111 111) u125 125),Z3933,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1115 82),Z2682,(R Z4046 u27 27),(R u82 Z1115 82)⟩,⟨Z1534,Z3015,Z4143,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1736 98),(R (R Z3226 u125 125) u128 128),(R u65 Z30 65)⟩,⟨(R u79 Z543 79),(R u98 Z2160 98),Z3829,(R u79 Z543 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2374,(R Z3981 u23 23),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1280,Z2788,Z4082,Z1280⟩⟩,⟨⟨Z159,Z1795,Z3505,Z159⟩,⟨Z588,Z2230,Z3875,Z588⟩,⟨Z951,Z2513,Z4012,Z951⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2881 u55 55) u64 64),Z4101,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z300,Z1900,Z3718,Z300⟩,⟨(R u79 Z660 79),Z2267,Z3914,(R u79 Z660 79)⟩,⟨Z1057,(R u119 Z2621 119),(R Z4032 u23 23),Z1057⟩,⟨(R Z1494 u95 95),Z2965,Z4125,(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z437 65),Z2076,Z3763,(R u65 Z437 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2333,Z3942,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u119 Z1162 119),Z2700,(R Z4052 u29 29),(R u119 Z1162 119)⟩,⟨(R Z1552 u96 96),(R (R Z3092 u59 59) u64 64),Z4148,(R Z1552 u96 96)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1742 98),Z3328,Z88⟩,⟨Z547,(R (R Z2191 u47 47) u59 59),Z3837,Z547⟩,⟨(R u82 Z902 82),Z2379,(R Z3986 u29 29),(R u82 Z902 82)⟩,⟨(R u82 Z1319 82),(R u127 (R u119 Z2834 119) 127),Z4086,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1839 98),Z3555,(R u1 Z206 1)⟩,⟨Z618,Z2250,Z3896,Z618⟩,⟨Z963,Z2539,(R Z4020 u23 23),Z963⟩,⟨(R u32 Z1413 32),(R (R Z2934 u59 59) u61 61),Z4108,(R u32 Z1413 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1948 98),Z3724,(R u79 Z334 79)⟩,⟨Z694,Z2276,Z3921,Z694⟩,⟨Z1069,Z2647,(R Z4037 u27 27),Z1069⟩,⟨(R (R Z1499 u95 95) u125 125),Z2992,Z4129,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),Z2102,Z3786,(R u65 Z449 65)⟩,⟨(R u32 Z791 32),Z2339,Z3947,(R u32 Z791 32)⟩,⟨(R u119 Z1174 119),(R u119 Z2727 119),(R Z4056 u29 29),(R u119 Z1174 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3113,Z4158,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R u65 Z1694 65) 98),Z3177,Z4164⟩,⟨(R Z509 u66 66),Z2115,Z3800,(R Z509 u66 66)⟩,⟨Z830,Z2361,Z3953,Z830⟩,⟨(R (R Z1256 u27 27) u29 29),Z2753,(R Z4061 u29 29),(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨(R u65 Z126 65),Z1780,Z3424,(R u65 Z126 65)⟩,⟨(R u79 Z555 79),Z2205,Z3860,(R u79 Z555 79)⟩,⟨(R u82 Z910 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3996,(R u82 Z910 82)⟩,⟨(R u82 Z1332 82),(R u127 (R u119 Z2846 119) 127),Z4093,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1854,Z3632,(R u65 Z233 65)⟩,⟨Z650,Z2256,Z3905,Z650⟩,⟨(R u82 Z1010 82),(R u98 (R u82 Z2583 82) 98),(R Z4025 u23 23),(R u82 Z1010 82)⟩,⟨Z1430,Z2958,Z4116,Z1430⟩⟩,⟨⟨(R u79 Z344 79),(R u40 Z2019 40),Z3739,(R u79 Z344 79)⟩,⟨Z722,(R (R Z2323 u111 111) u125 125),Z3927,Z722⟩,⟨(R u82 Z1109 82),Z2673,(R Z4043 u27 27),(R u82 Z1109 82)⟩,⟨Z1520,Z3003,Z4139,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1730 98),Z3222,(R u65 Z27 65)⟩,⟨(R (R Z533 u15 15) u27 27),(R u98 Z2151 98),Z3806,(R (R Z533 u15 15) u27 27)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2369,Z3957,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1273,Z2781,Z4079,Z1273⟩⟩,⟨⟨(R u65 Z130 65),Z1792,Z3495,(R u65 Z130 65)⟩,⟨Z565,(R (R Z2222 u111 111) u123 123),Z3868,Z565⟩,⟨Z917,Z2499,Z4007,Z917⟩,⟨Z1381,(R u127 (R u119 Z2852 119) 127),Z4098,Z1381⟩⟩,⟨⟨Z281,Z1887,Z3684,Z281⟩,⟨(R u79 Z657 79),Z2261,Z3909,(R u79 Z657 79)⟩,⟨Z1023,(R (R Z2615 u55 55) u59 59),(R Z4029 u23 23),Z1023⟩,⟨Z1478,(R Z2962 u123 123),Z4121,Z1478⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z2064,Z3759,(R (R Z404 u80 80) u104 104)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z2328 u111 111) u125 125),Z3935,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2690,(R Z4047 u27 27),(R u82 Z1120 82)⟩,⟨Z1535,Z3016,Z4144,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1737 98),(R (R Z3227 u125 125) u128 128),(R u65 Z31 65)⟩,⟨(R u79 Z544 79),(R u98 Z2161 98),Z3830,(R u79 Z544 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2375,(R Z3982 u23 23),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1282,Z2794,Z4083,Z1282⟩⟩,⟨⟨(R Z190 u66 66),Z1799,Z3506,(R Z190 u66 66)⟩,⟨Z590,Z2232,Z3876,Z590⟩,⟨Z952,Z2525,Z4014,Z952⟩,⟨(R (R Z1392 u95 95) u123 123),Z2912,Z4102,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1901,Z3719,(R (R Z321 u15 15) u23 23)⟩,⟨Z663,Z2271,Z3915,Z663⟩,⟨Z1058,(R u119 Z2632 119),(R Z4033 u23 23),Z1058⟩,⟨(R (R Z1495 u95 95) u125 125),Z2966,Z4126,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),Z2077,Z3767,(R u65 Z443 65)⟩,⟨Z788,Z2335,(R Z3943 u23 23),Z788⟩,⟨Z1167,(R (R Z2721 u55 55) u61 61),(R Z4053 u29 29),Z1167⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z3094 u59 59) u64 64),Z4152,(R (R u32 Z1632 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 (R Z1745 u66 66) 98),Z3333,(R u1 Z99 1)⟩,⟨Z548,(R (R Z2193 u47 47) u59 59),Z3839,Z548⟩,⟨(R u82 Z903 82),Z2380,Z3990,(R u82 Z903 82)⟩,⟨(R u82 Z1323 82),(R u127 (R u119 Z2837 119) 127),Z4087,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1840 98),Z3559,(R u65 Z221 65)⟩,⟨Z627,Z2252,Z3899,Z627⟩,⟨Z964,(R u34 (R u18 Z2551 18) 34),(R Z4021 u23 23),Z964⟩,⟨Z1423,(R (R Z2935 u59 59) u61 61),Z4109,Z1423⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1949 98),Z3733,(R u79 Z335 79)⟩,⟨Z707,(R (R Z2297 u47 47) u61 61),(R Z3922 u23 23),Z707⟩,⟨Z1071,Z2652,(R Z4038 u27 27),Z1071⟩,⟨Z1500,Z2994,Z4130,Z1500⟩⟩,⟨⟨(R u65 Z450 65),Z2106,Z3787,(R u65 Z450 65)⟩,⟨(R u32 Z793 32),Z2345,Z3948,(R u32 Z793 32)⟩,⟨(R Z1176 u95 95),(R u119 Z2729 119),(R Z4057 u29 29),(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3118 u123 123) u128 128),Z4160,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
