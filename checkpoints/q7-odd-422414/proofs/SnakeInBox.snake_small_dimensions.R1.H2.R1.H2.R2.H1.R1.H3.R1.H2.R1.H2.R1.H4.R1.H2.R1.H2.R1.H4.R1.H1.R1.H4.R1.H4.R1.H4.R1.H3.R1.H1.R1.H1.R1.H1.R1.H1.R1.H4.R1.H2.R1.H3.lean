import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577036 : Store4 := (node (node (node (node (node (lf 548871) (lf 4094107697) (lf 14020102025498824769596) (lf 868419)) (node (lf 47830433718291) (lf 15906513101) (lf 3408207) (lf 47830433718291)) (node (lf 7046897705) (lf 136903762043081) (lf 3441023) (lf 7046897705)) (node (lf 12416622771) (lf 1630362445917470794) (lf 1335374) (lf 12416622771))) (node (node (lf 4764852231) (lf 630851) (lf 3162371) (lf 119861129461846)) (node (lf 50029725442067) (lf 63228026200147) (lf 3490139) (lf 50029725442067)) (node (lf 1417261) (lf 51133398294557) (lf 835600) (lf 1417261)) (node (lf 101167352135830) (lf 15906709713) (lf 1597486) (lf 101167352135830))) (node (node (lf 2885804043) (lf 47834057990151) (lf 3309861) (lf 1876074)) (node (lf 417827) (lf 8929206032956583854226) (lf 3457387) (lf 417827)) (node (lf 1360113478899384334) (lf 14832836817) (lf 827416) (lf 1360113478899384334)) (node (lf 136901614297269) (lf 68727597867061) (lf 119858981978166) (lf 136901614297269))) (node (node (lf 3422740499) (lf 8560262142083443769480) (lf 3391803) (lf 3422740499)) (node (lf 1368103) (lf 12617969311018801217558) (lf 3252619) (lf 1368103)) (node (lf 63225610002451) (lf 2007269) (lf 827420) (lf 63225610002451)) (node (lf 1548349) (lf 13872528070710125199448) (lf 12483117114) (lf 1548349)))) (node (node (node (lf 1204359) (lf 175930450870320) (lf 139104664395965) (lf 16643981379)) (node (lf 14429642899) (lf 52232104534087) (lf 3539279) (lf 14429642899)) (node (lf 12416589993) (lf 1794139) (lf 196624) (lf 12416589993)) (node (lf 16443187381) (lf 1941613) (lf 14631067738) (lf 16443187381))) (node (node (lf 11208351879) (lf 1679561) (lf 3350935) (lf 14362165334)) (node (lf 14698111123) (lf 63228026183699) (lf 3309923) (lf 14698111123)) (node (lf 7315267629) (lf 68725718491165) (lf 16912449552) (lf 7315267629)) (node (lf 3825655861) (lf 1666395641519816754) (lf 827438) (lf 3825655861))) (node (node (lf 11476770955) (lf 117661100425350) (lf 3440943) (lf 16644874360)) (node (lf 1466531) (lf 14564368595) (lf 3342701) (lf 1466531)) (node (lf 3288719401) (lf 14765719760) (lf 16241279000) (lf 3288719401)) (node (lf 1531963) (lf 136905641320661) (lf 12214681654) (lf 1531963))) (node (node (lf 82814444134824463330082835) (lf 50033081278475) (lf 3277117) (lf 82814444134824463330082835)) (node (lf 30239724199943) (lf 118761685926086) (lf 3506553) (lf 30239724199943)) (node (lf 133602945179827) (lf 1612345848116297766) (lf 16241279004) (lf 133602945179827)) (node (lf 8389107771) (lf 13872528070709319761976) (lf 639043) (lf 8389107771)))) (node (node (node (lf 1335435) (lf 614467) (lf 139104060407996) (lf 14630469710)) (node (lf 14429905047) (lf 12322848423038629232654) (lf 3424599) (lf 14429905047)) (node (lf 1400875) (lf 12765570287405265141786) (lf 12214255632) (lf 1400875)) (node (lf 1396146674501828646) (lf 16980484301) (lf 16241279011) (lf 1396146674501828646))) (node (node (lf 13356032135) (lf 1876173) (lf 3514795) (lf 14630559834)) (node (lf 120409073868947) (lf 133605361361107) (lf 3457383) (lf 120409073868947)) (node (lf 12685025453) (lf 139103053766869) (lf 376856) (lf 12685025453)) (node (lf 3825655833) (lf 134156727894226) (lf 16241279022) (lf 3825655833))) (node (node (lf 13624369291) (lf 7047094345) (lf 3162419) (lf 16643981414)) (node (lf 1482915) (lf 16443449557) (lf 3391859) (lf 1482915)) (node (lf 11879678120) (lf 1876069) (lf 1335324) (lf 11879678120)) (node (lf 1414163272302936090) (lf 139104933028053) (lf 12482797626) (lf 1414163272302936090))) (node (node (lf 14161207443) (lf 1679437) (lf 3473729) (lf 14161207443)) (node (lf 100616656707719) (lf 118211594469526) (lf 3375485) (lf 100616656707719)) (node (lf 133602945163411) (lf 66527500755017) (lf 1335342) (lf 133602945163411)) (node (lf 4094074909) (lf 136904835801273) (lf 14630469699) (lf 4094074909)))) (node (node (node (lf 873787397950750854) (lf 1663171) (lf 25636634718) (lf 868430)) (node (lf 10330573028832560988180) (lf 1712333) (lf 3359067) (lf 10330573028832560988180)) (node (lf 58827831894059) (lf 120960977617050) (lf 14362001424) (lf 58827831894059)) (node (lf 101717107957911) (lf 1941713) (lf 16912769148) (lf 101717107957911))) (node (node (lf 11275411590) (lf 47834058006599) (lf 3424537) (lf 133055537627226)) (node (lf 1269903) (lf 133605092909203) (lf 3309929) (lf 1269903)) (node (lf 26941189349391) (lf 1135028616763703500) (lf 1597464) (lf 26941189349391)) (node (lf 8120639541) (lf 2007157) (lf 12214362166) (lf 8120639541))) (node (node (lf 43433863536651) (lf 14564335817) (lf 3424567) (lf 16912449642)) (node (lf 1482925) (lf 48934106587159) (lf 3539315) (lf 1482925)) (node (lf 63225878454323) (lf 958565) (lf 1597468) (lf 63225878454323)) (node (lf 103366643826842) (lf 9298262528114529304756) (lf 119859250413626) (lf 103366643826842))) (node (node (lf 15944596496403) (lf 14027432139) (lf 3178821) (lf 15944596496403)) (node (lf 3825541159) (lf 14564384981) (lf 3539325) (lf 3825541159)) (node (lf 3825639475) (lf 16712016073) (lf 548899) (lf 3825639475)) (node (lf 139100906021045) (lf 136904768684216) (lf 1597541) (lf 139100906021045))))) (node (node (node (node (lf 548875) (lf 175925887434800) (lf 14020102025498287898684) (lf 1597546)) (node (lf 47832447000599) (lf 15906611405) (lf 3440975) (lf 47832447000599)) (node (lf 11879653543) (lf 16711885013) (lf 3473791) (lf 11879653543)) (node (lf 12685058227) (lf 1630362445917470762) (lf 14362001443) (lf 12685058227))) (node (node (lf 4764917767) (lf 11953940565911115726914) (lf 3187075) (lf 14362124374)) (node (lf 50029725442059) (lf 63227623530515) (lf 3539291) (lf 50029725442059)) (node (lf 4094009387) (lf 51133398229021) (lf 868368) (lf 4094009387)) (node (lf 101167352037526) (lf 129757943038128) (lf 639022) (lf 101167352037526))) (node (node (lf 5033287691) (lf 56630151012359) (lf 3326245) (lf 16241279077)) (node (lf 811043) (lf 1744981) (lf 3539307) (lf 811043)) (node (lf 1360112928808026126) (lf 1810649) (lf 1875992) (lf 1360112928808026126)) (node (lf 136901614297257) (lf 112434676543674628493180980) (lf 12214640694) (lf 136901614297257))) (node (node (lf 3422773267) (lf 1663051) (lf 3473723) (lf 3422773267)) (node (lf 30239724216359) (lf 12617996333166656798742) (lf 3375481) (lf 30239724216359)) (node (lf 92487031301390908245950482) (lf 57731273482279) (lf 1875996) (lf 92487031301390908245950482)) (node (lf 4094124085) (lf 13872528070710125199416) (lf 133053390143546) (lf 4094124085)))) (node (node (node (lf 1335431) (lf 175930450837552) (lf 139104597410012) (lf 16644595832)) (node (lf 118209782145171) (lf 12322848423588720623686) (lf 3277139) (lf 118209782145171)) (node (lf 12416524425) (lf 12765570287955625001034) (lf 229392) (lf 12416524425)) (node (lf 16443220149) (lf 68726792478797) (lf 835619) (lf 16443220149))) (node (node (lf 13355835527) (lf 1745097) (lf 3416479) (lf 133055269191766)) (node (lf 12550627467) (lf 102157552558725185994768402) (lf 3359079) (lf 12550627467)) (node (lf 11879686315) (lf 14832853205) (lf 229400) (lf 11879686315)) (node (lf 31339772813337) (lf 1666395641519685682) (lf 1876014) (lf 31339772813337))) (node (node (lf 11476787339) (lf 1646665) (lf 3457327) (lf 16913309820)) (node (lf 1859747) (lf 14832804051) (lf 3285391) (lf 1859747)) (node (lf 3288719377) (lf 63229100089443) (lf 16643981336) (lf 3288719377)) (node (lf 33539064487979) (lf 136905641320629) (lf 133053121708086) (lf 33539064487979))) (node (node (lf 12013707411) (lf 58829979607051) (lf 3375425) (lf 12013707411)) (node (lf 56628540203047) (lf 118761685926038) (lf 3539321) (lf 56628540203047)) (node (lf 133603213615283) (lf 1612345848116068390) (lf 16643981340) (lf 133603213615283)) (node (lf 68723570860085) (lf 136905641238745) (lf 1597518) (lf 68723570860085)))) (node (node (node (lf 1597579) (lf 680003) (lf 1139544861982818492) (lf 827470)) (node (lf 118209782145159) (lf 1712209) (lf 3473751) (lf 118209782145159)) (node (lf 32438747504683) (lf 121510733439131) (lf 12482723856) (lf 32438747504683)) (node (lf 1396146674501828630) (lf 16980484269) (lf 16241680498) (lf 1396146674501828630))) (node (node (lf 7305658333200028598407) (lf 1876181) (lf 3547567) (lf 15369715802)) (node (lf 120409073868939) (lf 120410819158163) (lf 3506535) (lf 120409073868939)) (node (lf 15906250925) (lf 139103053766861) (lf 12214255640) (lf 15906250925)) (node (lf 8120639543) (lf 134156727894194) (lf 16643981358) (lf 8120639543))) (node (node (lf 13624500363) (lf 14027399367) (lf 3277107) (lf 16912449638)) (node (lf 1417385) (lf 16443482325) (lf 3424627) (lf 1417385)) (node (lf 1466419) (lf 827491) (lf 376860) (lf 1466419)) (node (lf 103916399648939) (lf 139104933028021) (lf 13087752250) (lf 103916399648939))) (node (node (lf 12013756563) (lf 5436448843) (lf 3506497) (lf 12013756563)) (node (lf 92370185240710) (lf 1777753) (lf 3391869) (lf 92370185240710)) (node (lf 6863008549520194945170) (lf 66527500754985) (lf 12214255651) (lf 6863008549520194945170)) (node (lf 8389107765) (lf 136905574121688) (lf 14631329882) (lf 8389107765)))) (node (node (node (lf 1105927) (lf 1728707) (lf 8658067577) (lf 16241279054)) (node (lf 10330573028832560988168) (lf 1712329) (lf 3391835) (lf 10330573028832560988168)) (node (lf 58827026554891) (lf 120960977551514) (lf 14630469648) (lf 58827026554891)) (node (lf 100617327796375) (lf 1941681) (lf 12214255662) (lf 100617327796375))) (node (node (lf 13422895238) (lf 56630151028807) (lf 3178789) (lf 136354072559706)) (node (lf 10335993998) (lf 133605361344659) (lf 3342697) (lf 10335993998)) (node (lf 25841409253391) (lf 6376087639) (lf 639000) (lf 25841409253391)) (node (lf 3825541145) (lf 68727597867123) (lf 13087719478) (lf 3825541145))) (node (node (lf 43433863536647) (lf 15638077641) (lf 3473719) (lf 136355683172466)) (node (lf 1876141) (lf 47834326425623) (lf 3277173) (lf 1876141)) (node (lf 63225475784723) (lf 1876195) (lf 639004) (lf 63225475784723)) (node (lf 103366643761306) (lf 9298276040562678857908) (lf 12483076154) (lf 103366643761306))) (node (node (lf 29139004497941) (lf 14832738507) (lf 3227973) (lf 29139004497941)) (node (lf 7046766631) (lf 136903762043093) (lf 3359103) (lf 7046766631)) (node (lf 7852171315) (lf 16712016041) (lf 1597475) (lf 7852171315)) (node (lf 139100906021037) (lf 2072701) (lf 1876163) (lf 139100906021037))))) (node (node (node (node (lf 9518817198302440800262) (lf 1441222253529727024) (lf 139104664527069) (lf 16241279043)) (node (lf 47832446984211) (lf 8707854109071898132620) (lf 3457359) (lf 47832446984211)) (node (lf 12416524455) (lf 16711885001) (lf 3506559) (lf 12416524455)) (node (lf 16443154611) (lf 1630362445917274154) (lf 14362632278) (lf 16443154611))) (node (node (lf 9597689991) (lf 1679555) (lf 3285391) (lf 15369683030)) (node (lf 50031738724379) (lf 63228026216531) (lf 3318163) (lf 50031738724379)) (node (lf 7315234859) (lf 68725718605853) (lf 16241278992) (lf 7315234859)) (node (lf 100617260679318) (lf 1990771) (lf 14362001454) (lf 100617260679318))) (node (node (lf 2885902347) (lf 118210990497927) (lf 3359023) (lf 16242221170)) (node (lf 1368227) (lf 6241820755) (lf 3178861) (lf 1368227)) (node (lf 1450033) (lf 1810641) (lf 835608) (lf 1450033)) (node (lf 101717040857256) (lf 112434676557187076642734132) (lf 15369420854) (lf 101717040857256))) (node (node (lf 5570256915) (lf 50033081294923) (lf 3506491) (lf 5570256915)) (node (lf 56628003282983) (lf 12617996332616565440534) (lf 3424633) (lf 56628003282983)) (node (lf 92487031319405306755432466) (lf 56631493189671) (lf 835612) (lf 92487031319405306755432466)) (node (lf 4094124077) (lf 13872528070710125068344) (lf 136351925076026) (lf 4094124077)))) (node (node (node (lf 1597575) (lf 1597507) (lf 139104597409980) (lf 16913031292)) (node (lf 12282159239) (lf 12322848423588720623630) (lf 3359063) (lf 12282159239)) (node (lf 15637881001) (lf 12765570287955625000986) (lf 1335312) (lf 15637881001)) (node (lf 1499191) (lf 68726792478765) (lf 1335398) (lf 1499191))) (node (node (lf 11208417415) (lf 1876169) (lf 3449251) (lf 136353804124246)) (node (lf 14698111115) (lf 120410953392339) (lf 3408231) (lf 14698111115)) (node (lf 12684992683) (lf 14832853197) (lf 286744) (lf 12684992683)) (node (lf 66524279136309) (lf 1666395090623021106) (lf 835630) (lf 66524279136309))) (node (node (lf 13624270987) (lf 5436416071) (lf 3506479) (lf 868454)) (node (lf 10773348927599370633250) (lf 16443416787) (lf 3482023) (lf 10773348927599370633250)) (node (lf 3288702993) (lf 106994141352965631956762658) (lf 16912449560) (lf 3288702993)) (node (lf 1414163272303001642) (lf 139104664576213) (lf 136351656640566) (lf 1414163272303001642))) (node (node (lf 10403111059) (lf 120410282221707) (lf 3408193) (lf 10403111059)) (node (lf 56628003266567) (lf 972895731106496662) (lf 3187075) (lf 56628003266567)) (node (lf 102816619585683) (lf 1612345298024710182) (lf 16912449564) (lf 102816619585683)) (node (lf 68723570860077) (lf 136905641238713) (lf 14362001475) (lf 68723570860077)))) (node (node (node (lf 1335443) (lf 811075) (lf 1139544861982818492) (lf 1876046)) (node (lf 963870385950048390) (lf 44535523155985) (lf 3490135) (lf 963870385950048390)) (node (lf 58827026571307) (lf 120960977617098) (lf 1597456) (lf 58827026571307)) (node (lf 1396146674501730326) (lf 139104127393965) (lf 16643981347) (lf 1396146674501730326))) (node (node (lf 22541666230281) (lf 1026937276964864194) (lf 3383707) (lf 14630568026)) (node (lf 981886983751221386) (lf 133605361377491) (lf 3211625) (lf 981886983751221386)) (node (lf 15906349229) (lf 16980353237) (lf 12482723864) (lf 15906349229)) (node (lf 66524279136281) (lf 134156727763122) (lf 16912449582) (lf 66524279136281))) (node (node (lf 1171471) (lf 14564270279) (lf 3359031) (lf 16241279082)) (node (lf 1482921) (lf 9003002018649834406036) (lf 3473779) (lf 1482921)) (node (lf 32439284441139) (lf 860261) (lf 12214255644) (lf 32439284441139)) (node (lf 103916399648923) (lf 9298276040563618513076) (lf 12482887738) (lf 103916399648923))) (node (node (lf 14161240211) (lf 7315497035) (lf 3522881) (lf 14161240211)) (node (lf 1384489) (lf 66526426882073) (lf 3416479) (lf 1384489)) (node (lf 8929043885775664726162) (lf 13282128667113555558440) (lf 12215148598) (lf 8929043885775664726162)) (node (lf 8389107741) (lf 136905574121656) (lf 827459) (lf 8389107741)))) (node (node (node (lf 1543626759) (lf 1859779) (lf 1056893) (lf 16643981390)) (node (lf 1269787) (lf 1728595) (lf 3440987) (lf 1269787)) (node (lf 102815948431499) (lf 120410617757850) (lf 827408) (lf 102815948431499)) (node (lf 828762948696850582) (lf 1908945) (lf 12482723886) (lf 828762948696850582))) (node (node (lf 1138699) (lf 56630687899719) (lf 3195173) (lf 138553095848026)) (node (lf 319523) (lf 8043744303020015894674) (lf 3359083) (lf 319523)) (node (lf 1360113478899417126) (lf 6376087631) (lf 14362001432) (lf 1360113478899417126)) (node (lf 8120639529) (lf 66528306159701) (lf 12214452278) (lf 8120639529))) (node (node (lf 9597698182) (lf 15638143177) (lf 3522871) (lf 138554706460786)) (node (lf 1876149) (lf 12617996333166656897094) (lf 3309941) (lf 1876149)) (node (lf 32439284424723) (lf 1908965) (lf 14362001436) (lf 32439284424723)) (node (lf 846779546229620890) (lf 2039929) (lf 15369453626) (lf 846779546229620890))) (node (node (lf 12080816274) (lf 15906480331) (lf 3260741) (lf 12080816274)) (node (lf 3825606697) (lf 14564384969) (lf 3383707) (lf 3825606697)) (node (lf 7852204085) (lf 1117020815994978472) (lf 1597603) (lf 7852204085)) (node (lf 103916332548268) (lf 68727329366109) (lf 835651) (lf 103916332548268))))) (node (node (node (node (lf 1138823) (lf 175930450870328) (lf 139104664527037) (lf 16241942642)) (node (lf 12282159251) (lf 44535523139599) (lf 3490127) (lf 12282159251)) (node (lf 15637749927) (lf 1117012018962530504) (lf 3539327) (lf 15637749927)) (node (lf 12685090997) (lf 1630361895557480490) (lf 14630469667) (lf 12685090997))) (node (node (lf 10134610055) (lf 1745091) (lf 3293443) (lf 14362132566)) (node (lf 12550627475) (lf 50033618214931) (lf 3514795) (lf 12550627475)) (node (lf 4094042157) (lf 68725718556701) (lf 16643981328) (lf 4094042157)) (node (lf 1515577) (lf 1666395641519816786) (lf 14630469678) (lf 1515577))) (node (node (lf 9597722763) (lf 109964519030918) (lf 3408175) (lf 16643981413)) (node (lf 1400995) (lf 7852433491) (lf 3244397) (lf 1400995)) (node (lf 3288719405) (lf 1777873) (lf 868376) (lf 3288719405)) (node (lf 136351858458792) (lf 139104933028083) (lf 12214648886) (lf 136351858458792))) (node (node (lf 5570453523) (lf 58829979639883) (lf 3522875) (lf 5570453523)) (node (lf 56628540153895) (lf 119311441748119) (lf 3449251) (lf 56628540153895)) (node (lf 102816619602099) (lf 1612345848116297798) (lf 868380) (lf 102816619602099)) (node (lf 4094124061) (lf 13872496542763149099064) (lf 138550948364346) (lf 4094124061)))) (node (node (node (lf 1204363) (lf 581699) (lf 139104597278908) (lf 14362001486)) (node (lf 14429642887) (lf 12322848423588720590862) (lf 3408215) (lf 14429642887)) (node (lf 8560118009301034123400) (lf 12765570287955624935450) (lf 376848) (lf 8560118009301034123400)) (node (lf 31339772796967) (lf 13429788191944442740780) (lf 1335402) (lf 31339772796967))) (node (node (lf 13355901063) (lf 1745101) (lf 3482023) (lf 138552827412566)) (node (lf 14698373275) (lf 133605092925651) (lf 3424615) (lf 14698373275)) (node (lf 15906218155) (lf 16980353243) (lf 1335320) (lf 15906218155)) (node (lf 3825655849) (lf 134706483585203) (lf 868398) (lf 3825655849))) (node (node (lf 11476885643) (lf 7047028807) (lf 3522863) (lf 16241279078)) (node (lf 1384611) (lf 14832836821) (lf 3359091) (lf 1384611)) (node (lf 3288670225) (lf 125359560868002) (lf 286748) (lf 3288670225)) (node (lf 1414163272303001626) (lf 139104664576181) (lf 138550679928886) (lf 1414163272303001626))) (node (node (lf 12013723795) (lf 112163810721930) (lf 3440961) (lf 12013723795)) (node (lf 56628540137479) (lf 118761685827734) (lf 3219847) (lf 56628540137479)) (node (lf 133603213631667) (lf 1908841) (lf 376867) (lf 133603213631667)) (node (lf 68723570860061) (lf 136905641107641) (lf 14362894422) (lf 68723570860061)))) (node (node (node (lf 1597587) (lf 1630403) (lf 1056863) (lf 835662)) (node (lf 48932092846103) (lf 44535523123217) (lf 3539287) (lf 48932092846103)) (node (lf 32438747488267) (lf 990912328639266970) (lf 638992) (lf 32438747488267)) (node (lf 1396146124410372118) (lf 1135037413527748780) (lf 16644333688) (lf 1396146124410372118))) (node (node (lf 40133852274697) (lf 1630279) (lf 3522835) (lf 14630600794)) (node (lf 1269911) (lf 120410953375891) (lf 3228009) (lf 1269911)) (node (lf 26941189349415) (lf 16980353229) (lf 548888) (lf 26941189349415)) (node (lf 3825639449) (lf 133605831098546) (lf 102266795671606) (lf 3825639449))) (node (node (lf 43433863553039) (lf 15638012103) (lf 3408183) (lf 16643981418)) (node (lf 1876137) (lf 1761367) (lf 3506547) (lf 1876137)) (node (lf 63225610018867) (lf 893029) (lf 12482723868) (lf 63225610018867)) (node (lf 103366643826858) (lf 9150688575524852891828) (lf 117660227125306) (lf 103366643826858))) (node (node (lf 14161436819) (lf 7315529805) (lf 3547567) (lf 14161436819)) (node (lf 3288670247) (lf 66526426767385) (lf 3441021) (lf 3288670247)) (node (lf 8929061900174174208146) (lf 13282196222757233557544) (lf 12482723875) (lf 8929061900174174208146)) (node (lf 95509714816837451367415836) (lf 136905573990584) (lf 1876035) (lf 95509714816837451367415836)))) (node (node (node (lf 2617368583) (lf 598083) (lf 1056889) (lf 16912449614)) (node (lf 32437539397651) (lf 50033618231379) (lf 3473755) (lf 32437539397651)) (node (lf 94569476931722) (lf 1810525) (lf 1875984) (lf 94569476931722)) (node (lf 101167352135846) (lf 1712305) (lf 548910) (lf 101167352135846))) (node (node (lf 1812062219) (lf 56630687948871) (lf 3260709) (lf 1876070)) (node (lf 352291) (lf 8929188018558074372242) (lf 3391851) (lf 352291)) (node (lf 1360113478899417102) (lf 6376054863) (lf 14630469656) (lf 1360113478899417102)) (node (lf 8120639513) (lf 68727329415221) (lf 117659958689846) (lf 8120639513))) (node (node (lf 44533509398543) (lf 14564270217) (lf 3359035) (lf 138555109113976)) (node (lf 1026919682631073954) (lf 12617996333166656897046) (lf 3342709) (lf 1026919682631073954)) (node (lf 63225878470707) (lf 1941733) (lf 14630469660) (lf 63225878470707)) (node (lf 102816283967642) (lf 66528306077785) (lf 12483084346) (lf 102816283967642))) (node (node (lf 1237015) (lf 14832771277) (lf 3293509) (lf 1237015)) (node (lf 7046832169) (lf 16711885015) (lf 3408255) (lf 7046832169)) (node (lf 7852236853) (lf 58830516477995) (lf 639011) (lf 7852236853)) (node (lf 138551150149804) (lf 14020102025498824900668) (lf 1597542) (lf 138551150149804))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9a330c2b505d1 0x8d2331c20f042a 0x13f4255466584b2 0x1122333c46b0957) (w 0x13f4235466989ce 0x19b603681d88cd7 0x76223ac43308e9 0x139c272466f813a)) (q (w 0x1112339c46f0ce3 0x141420c467589fa 0x10d427d84188cef 0x117a33dc4e30cf3) (w 0x1294220467d89fa 0x19fe11180cd08fe 0x12c233dc67b07c9 0x1a0e1b68681885e))) (q (q (w 0x1112342c1050341 0x69c0d044458cd6 0x1a2613c86648d0f 0x75a345c0eb0279) (w 0x3840d2468d82de 0x1a4608c813e8d1f 0x58c21d84ed08a1 0x24405d4163819a)) (q (w 0x1a4e0d9819088a3 0xf6a34ac1e90409 0x78433746978312 0x1a660c081728cdf) (w 0x50234dc67d08d5 0x6234ec42f0896 0x13c234fc5ef0b0a 0x133424246a1886a)))) (q (q (q (w 0x121e25384868d47 0x11b2352c42d08b1 0x824353c4f309ea 0x1aae27e84988d53) (w 0x1182218c43108c9 0x10c425046ad89ea 0x17cc2c480188863 0x166430680188b13)) (q (w 0x140628084188d5f 0x1ac619b83350469 0x1ace19e833f0c41 0x11c235ac42f0895) (w 0x7f420644718d3a 0x36c06e835f06c2 0x86410d83148d3b 0x1ae627e84548d6f))) (q (q (w 0x11aa339c67307c9 0x1af60ca86bb8d72 0x1afe1af83610815 0x11aa248c4e70921) (w 0x1b0e10486c18cf2 0x15d62dd85750031 0x106422584cd0a05 0x113a362c1410897)) (q (w 0x125c0a0844f8866 0x1b2624884828d8f 0x1b2e2df81b30c59 0x13ca366c3330469) (w 0x117c0e746cf89ea 0x82422fc46b086a 0x1236335848c8da3 0x10fc0b2842508a5))))) (q (q (q (q (w 0x18942c280de82cb 0x192c2cc80de884b 0x334214844288a7 0x110e1e383f68853) (w 0x75a2c2c3610765 0x2ea2ccc1d9009e 0x3240d246d3815e 0x29c2c446d5818a)) (q (w 0xbc236bc0af0156 0xeca36cc2170436 0x54c0ec46db878e 0x1b7e27a849a8dbb) (w 0xa641a446e1891e 0xde435882350dc7 0x1b961fb83f907a2 0xfca373c41f0c59))) (q (q (w 0x1a0424946e9878e 0x19a422c46eb86d6 0x193c152863488b3 0x7a40f3856c8cd3) (w 0x1bbe0fa86c28ddb 0x1bc62ef81e70ac9 0x1bce2b481e70bc5 0x1bd62a981f50b69)) (q (w 0x15c62b885a10031 0x1b5636c86d50031 0x16062f585810031 0x1bde1ad83610761) (w 0x1412079c0c501e5 0xd841fa4505894e 0x13f425e46f986ba 0x1bee08c81d0897b)))) (q (q (q (w 0x52c10546fd83de 0x52c238820a8dff 0x139c2694701882e 0x1c0e27e84ce89a7) (w 0x4240a8470588d6 0x1c2635382068e0f 0x3ac380470b8802 0x1c3e27a84568e1b)) (q (w 0x133a388c15303ad 0x10b427b44cf8d42 0x762272c4e50802 0x81a27bc181030e) (w 0x117c10346a188d6 0x77c096811e88bf 0x13b4210471383b2 0x334002843b09db))) (q (q (w 0x1c5e08a811b0e2b 0x138a38cc4f509a1 0x4640a1471b8e06 0x134427a84ac8e3b) (w 0x4fc2228208895b 0x105c0a581e909a3 0x108c21080048e3f 0x108e1dd83aa8843)) (q (w 0x65422a84350d41 0x115627a8446886b 0x6cc2a546a188c2 0x1a6c0e847218362) (w 0x105c0f4869b840e 0x179408c85b28e47 0x1c9e0d9859a8e4b 0x77a394c0af0631)))))) (q (q (q (q (q (w 0x10cc233472b80a6 0x119e1dd84008867 0x116a396c0eb06d9 0x6cc105442f885e) (w 0x105c0f3845e8e5f 0x1cc60f0840e88bf 0x6cc30547338772 0x1b3619886cc8e6b)) (q (w 0x64a39bc2d107ad 0x103a35dc2070d76 0x13342604739830a 0x102a231c4630e77) (w 0x12c239ec4110316 0x62c1eb442f885e 0x73a258c4110816 0x118c0e8473f82be))) (q (q (w 0x12fa231c119070a 0x1d0e22b874189ea 0x7323a2c2cd057d 0x115425f47478866) (w 0x1d2605781de88ab 0x10423a5c0eb0321 0x86c18e474d85a6 0xee41f2474f8432)) (q (w 0x1d4e1b783668ea3 0x1c4a3aac3bb0c3d 0xdb2389c1df018e 0x12fc25783870512) (w 0x111c224842b085a 0xa261a581190286 0x12ba215c2b50639 0x1a14079442d89ce)))) (q (q (q (w 0x12fe196831a895f 0xbc2342c32d0469 0x8d23abc02d0062 0xc41774759859e) (w 0x1d7612a82ea8eb7 0x2ea3afc27b0631 0xbf411a47618152 0xb3c18c476385f2)) (q (w 0xc1411a4765846a 0x1c3e387849a8ecf 0xeaa3b4c0d3038d 0x1c6e1dd83e50e36) (w 0xfcc1fc818907b1 0x1db619586848ed7 0x1dbe1dd82f507c9 0x6523b8c1090389))) (q (q (w 0x712217c36b085e 0x12bc0d247738302 0x14e429780188eeb 0x185419e86328a5f) (w 0x116622c81948eef 0x88c00284ed08f1 0x10240c583da88f3 0x187419e863a89db)) (q (w 0x33e06780188ef3 0x1dee2c4833d0b01 0x1daa3bec29b0469 0x16f23bfc3f306c2) (w 0x14fa3c0c5c1067a 0x6923c1c53b067a 0xcec307478582de 0x1852359c6b30c22))))) (q (q (q (q (w 0x1a7a3c3c625067e 0x77a3c4c581067e 0x5141d1478b82de 0x1e3e168840a8f1b) (w 0x1e462f7833f0bd5 0x1e4e30c833f0c51 0x1e5628c833f0a2d 0x1e5e2d1833f0b49)) (q (w 0x1e6631080a50ab9 0x1e6e3ca814b0f2d 0x1e7628b814b0b45 0x1e7e2d2833b0b4d) (w 0x1e862cd81b10a61 0x6c43d1c0eb0a89 0x1e860c981970f42 0xbaa1a7c35b069d))) (q (q (w 0xb4c1d847a5856a 0x1ea6197840e8f4f 0x1eae1f9810d07ed 0x3323aec75d05e1) (w 0x1d7c18e416582ca 0x1eb60b783b68ebf 0x13fa3d7c3bb0cf5 0x106418587b18dbe)) (q (w 0x99413484788f67 0x9a617f82ea84cb 0xc6418a805104dd 0x10740fa82068f6b) (w 0x6141d783d68f6f 0x107c33982068f73 0xe5e14183968ce7 0x11e23ddc0af03b1)))) (q (q (q (w 0x1d9a3dec2a7053e 0xa643be47678606 0x1304266849e8efb 0x99c1c3830b0983) (w 0xe9c25384d68f7f 0x5bc1d947c18942 0x1f160f081da8f87 0x141620c85050929)) (q (w 0x13fa3e3c4ff0831 0x13ce20c84f309ea 0x100a3e4c2930691 0x140c20c47cb8d4e) (w 0xfca266c4cd0a07 0x129c24a47cd8742 0x1f3e23a87b6892b 0x141c22ec47708b9))) (q (q (w 0x154a3e8c4190326 0xbc17547d383de 0x7bc0e7402f85d2 0xbc12382e88fab) (w 0x1f6617f83488faf 0x6843edc02d01e5 0x3543ed47dd833e 0xd223edc19f0342)) (q (w 0x8d4140c2830502 0xb723efc2af05fe 0xeca3f0c23f0a0a 0x88a3f1c3cb02d2) (w 0x13d43e3447b88f6 0x1f960e8846188c2 0xfca3f3c18b03b1 0xf1c20547e9859a))))))) (q (q (q (q (q (q (w 0x11fe23f82228fd7 0xf6a3f6c1bf0a61 0x1fbe1d883b7030a 0xd9c1b680fb06ed) (w 0x1fce17f87d68fe3 0xc72250c4a70941 0x133424244a78166 0x12663358498890b)) (q (w 0x73a266c3350815 0xcc4205446188c2 0x19ae17c87d68663 0x16d43fac3cd0999) (w 0x1ec418647f78836 0x1ac420547b18832 0x1fee11f828a8ff3 0x19ca3fec09d0f61))) (q (q (w 0x1c9c10347ff837e 0x2942ce86f502de 0x13d4235849b061a 0x106427d84ff09fa) (w 0x126e19b8553063e 0xd3a27ac6f50801 0x3240bb434f8196 0xaf610d82bc82ef)) (q (w 0xf621ebc36107ad 0x85c12443d986c2 0x5d606481748493 0x47a160c21b0581) (w 0x86c15f411f818e 0x91e10b8246857f 0x5ca1eac36107a9 0xd8434b41738192)))) (q (q (q (w 0xf6e1b083da89f7 0x1a22137c21904dd 0xd741be44fd8432 0x13fe064869886fb) (w 0x1cda344c21b0e89 0xd843dc469786c2 0x13b616984ec8d33 0xf0a1bac35506e9)) (q (w 0xd541bb43c386b2 0xf161ac83c486ef 0xaaa1c7c357071d 0x30c1a642ab8426) (w 0x58e0608162869b 0x99238bc0bf0e2d 0x84c3de42658422 0x1b9637c86e48e6f))) (q (q (w 0x12377c41d0ddd 0x10dc0344005884e 0x109e21d80cc80d3 0x33221bc43d0199) (w 0x1104066443b887e 0x88e23e8222819b 0x10e220cc5070831 0x11dc034443989ce)) (q (w 0x10de277843680d3 0x11ea21ec4e1096d 0x132c21d443f89c2 0x88e26582228877) (w 0x11fa002c4a50009 0x31400c4441894a 0x3460688018818b 0x62065c0cb0031))))) (q (q (q (q (w 0x32400c40c7818e 0x11de2c680188193 0x6223dc5930031 0x165c00c447d8aa2) (w 0x12962c7801888ff 0x37a00cc50d0031 0x4406f400b8016 0x5600a80de8023)) (q (w 0xd3206fc57d01bd 0xd3a1a6c353042a 0xb3434c44b7843a 0x13861b084ec8997) (w 0x37a065c21d0195 0x17fc23b40df8bf6 0x11ee303847a88ef 0x11fa23ec55908f9))) (q (q (w 0x180c252447f8c16 0x6628a8018894b 0x1fea273c41d0d29 0x13be2d184ed84ce) (w 0x1e7c283c5030d46 0xa4c2d785a70b4a 0x16cc3eb841b0b5a 0xf2416983490b6a)) (q (w 0xd3c1d882d1079a 0x141c2d7450d8b42 0x16ac11a82af0b4a 0x1fda283c5ad0b42) (w 0xe741f945158732 0x141c28a85b30aa3 0xb343cf83490526 0x143416582af0592)))) (q (q (q (w 0x169c2d085ab046a 0x143636f84808a0f 0x1f52277c29309dd 0xd3c1d84515814a) (w 0xcac3da457d8b42 0x16ac11a85070562 0x2c06445078b42 0x14542a9458d8022)) (q (w 0x117a2c7c7c70d5a 0x126c1a44593814a 0xcf42d1449b8532 0x126e14e849b0b2f) (w 0x1edc10387310b69 0x106423a87270aa6 0x1a560f382068bf7 0x5bc2ce8553037e))) (q (q (w 0x165c20c84750bf6 0xecc24d83430a62 0x169c28385a1069e 0x2942a9449b8afa) (w 0x16ca2fdc31f061a 0x99c3d9449b8936 0xd2418f85a30d33 0x141c14e85970532)) (q (w 0x1dc1d947458b5e 0x1d1417f87b3857a 0x16841a7849b0afa 0x126e2d38507045e) (w 0x15f62da83910ff1 0x1d162d585a10836 0x1fe43dcc41d0b69 0x168403b82bd0fbe)))))) (q (q (q (q (q (w 0x1d142d9822f0b56 0x16841a783b10766 0x1b8a24dc5070936 0x8bc2d587ef066e) (w 0x1d1628385a1069e 0x1ef61d181450411 0x11d427183e106de 0x168c19e84190cf2)) (q (w 0xa641c8841103c2 0xd3c2d587ef066e 0xee4283822f0b42 0x126c3a282f30b66) (w 0xdcc33f47458b4e 0x1fc3d0437186e2 0x166c33c879f05d6 0x10cc28a859d02de))) (q (q (w 0x169c27c84f108ba 0xedc0a983c70b6a 0x126c3a285a1069e 0x14540fa84008a2b) (w 0x16d41dc831f0aa6 0x145624d8745078e 0xcf42d2848509d9 0xd2414985a30fae)) (q (w 0x16bc2d385ad0a2a 0xe341c045158b42 0x110439b80cd04d6 0x6ac0778365047a) (w 0x65c171829f01f2 0x166c04182df0fa2 0x1d0424a845d02de 0x1f1c33b84190b3a)))) (q (q (q (w 0x16943cf85310b1e 0x54c28a82f305fe 0x15bc2cf85a9076e 0x9c42d685a1069e) (w 0x16d42d785a70a0e 0x3be24d8745078e 0x6ae18f87d30801 0x36411ec04f023d)) (q (w 0x13841ed81d903ae 0x1c43ba426b8d62 0x4b40ff45158012 0x3c03a87128b1f) (w 0x16842d5826a8e8b 0x13c42cb867884d7 0x16d4135859d0356 0x8bc2d585a10d62))) (q (q (w 0x1b8c1d783b90b4e 0x9ae283849b01de 0x1b7c200866f0619 0x169c33c87c709e2) (w 0x19be18f85b5053a 0x13e43ce84750411 0x19bc19e86f50802 0x19be18f85b50b4e)) (q (w 0xcf43d0c79d0411 0x13c423a86ab0bf6 0x16740d581ef09f2 0xa742d385530cde) (w 0x9ac1e386e30b6a 0x3bc1d783b90a0e 0xb9c0d041ab8936 0xf9418381a70e4e))))) (q (q (q (q (w 0x16cc179867909c6 0x169c283822f0b2e 0x126c07783af0772 0x14542cd426b8356) (w 0x19dc24a82df0106 0x16943cf82bd0a62 0x6ac179826b05fe 0x8bc077829d075e)) (q (w 0x16ca077c49b0a0e 0xf1c3dc41ab883e 0x126c07781ab04d7 0x7843ff853081df) (w 0x16ac2d987ef0822 0x73a24dc3b10772 0x1ab4057859d03d2 0x1f642da87970f8e))) (q (q (w 0xd24179849b078e 0x2740a9827d04f2 0x1d7c1d883b7062a 0xcb411785a1069e) (w 0x126e136831a839f 0x1b8a2fdc3070691 0x1f842d1466f865a 0x169433782f30f2e)) (q (w 0x16b40e7829d056a 0x6ac077c50701de 0x168420e857c839f 0x3bc0e7826b0b56) (w 0x1b2414840ef8a0e 0x9ae16587a6839f 0x141e1d982cd076d 0xaf22bec6c10415)))) (q (q (q (w 0x1214146466f80e2 0x1b8e14e83b4890b 0x2d2393c09105dd 0x54c34340b58012) (w 0x1e9e11783068d0f 0x10441dc81e10ce5 0x6fc3db85528fa7 0x1f7e081819e8fab)) (q (w 0x120a3f0c2790629 0x9923fbc3a709a6 0x13bc2d742658552 0x16b42d087d70b4a) (w 0x81a3fcc5a3067a 0x100427c84750fda 0x3bc2d883bb0dea 0x16cc18f83350b6a))) (q (q (w 0x13e62d085ab046a 0xd9c18584a10965 0xd2c259c267047e 0x1fb615285af0b46) (w 0xdbc3f687f30b49 0xc7c07785b107e6 0x16b419585a70596 0x16ac11a82d3059e)) (q (w 0x81a3f6c4f90b42 0x1fcc3cf47fb8d82 0xcac16584f90fda 0x13e62d085ab046a) (w 0x10023cfc6a30521 0xeec19281f50d52 0x7d427283e48d53 0x1fea272c3bb064a)))))))) (q (q (q (q (q (q (q (w 0x200620787ed83c2 0xe9a401c4410971 0x20042da48058e32 0x6fc27285529003) (w 0xb72272c53105ea 0x16b411f84ef0d92 0x14c417a83490b5e 0x1eba277c2a50b46)) (q (w 0x16843eb47af837e 0x13e427785a5053a 0x1bd2277c0ef0b62 0xd2c2d7480787f6) (w 0x16d420783b9074e 0x1c6410381e1100e 0x16b433c87c708d6 0x13e42778531037e))) (q (q (w 0x124a277c0ef0b62 0xd2c16e83810e76 0x201e1528267047e 0xe242d785ad0b46) (w 0x13e427285b50816 0xb4417980ef0b62 0x8d427782f90b4a 0x2002272c5a10b56)) (q (w 0x16ca277c1bf0f5e 0xab43eb44e589ca 0x2006057831a8f5f 0x15c2360c6c10fa9) (w 0x144175802f00da 0x14615683150632 0x15c627c85a10f69 0xb3429882f509dd)))) (q (q (q (w 0x16842d582350ae2 0x15c627c80ef0b62 0x8d42b880510b49 0x16cc27c85a10b56) (w 0x1ea22b8c4e50b4e 0x6fc36085b50fda 0x169c2b882d10a62 0x16842d5823509ca)) (q (w 0x165c2d344e58b66 0x15c402887968ae3 0x14417c879680a3 0x16842d5823509ca) (w 0xeec2da405189f2 0x165e0fa87fe89cb 0x169424082a51009 0xee416687f30ff2))) (q (q (w 0xe742d683f30696 0xc0c07785b10692 0x13e42d085ab046a 0x12062d785a700a2) (w 0x1ed4360c39d0fd1 0x13e424083030692 0x16842d5823500a2 0x98c04e831a80a3)) (q (w 0x13e61e8840a8903 0x13d228ac0770a29 0xf5a27ac7c70d9e 0x27436e47d58316) (w 0x1fb6269849c8dbb 0xbc23e0c7c10615 0x1f5420847f98056 0x10a426447d58816))))) (q (q (q (q (w 0x1f54167878e8fff 0x8dc14e82e88f1f 0xba403882c09013 0x74148480b85de) (w 0xec200ec24105c6 0xeca120c3cd055e 0xa741d8480d879e 0xe9c03382aa901f)) (q (w 0x10f426340678752 0x10f621484ba8557 0x20460ef81fb023d 0x1f6e1ed84fb0fb5) (w 0x77c0ed818302e9 0x205612282349027 0x5bc2cd81b50325 0x11ac10541b582a6))) (q (q (w 0xc6c03a82be902f 0x206e11f82dc9033 0x14c40df86f5040d 0x207620c84750b66) (w 0xafc3a2c0770e89 0xa6c14c8050903f 0x94c40548218692 0x8ac19c48238456)) (q (w 0xe443ea48258452 0x209e137831a8fab 0x1ed415f800f00ea 0x6fc1dc867a9053) (w 0x2084179853109de 0x81a277c5b10b66 0xe1c0df81110f8a 0x16b42ce834b0a62)))) (q (q (q (w 0x11d4187809d014a 0x1f1c20c84a10e82 0xc7c2d982670cee 0x13bc19785a70aa6) (w 0x13be2d785b1103a 0x81a3e2c16f033d 0x6fc399c67b0e66 0x20742d9841908ea)) (q (w 0x20ae410853105e6 0x136c34c829f0785 0x5340bf843b0b5e 0xfa4105820701fe) (w 0x143c17a81bf0cf6 0xfec2b785a90a62 0x1404338831f074a 0x13bc2d9841908ea))) (q (q (w 0x2074415832f0b4e 0xedc03f81b4829b 0xd3c34c829d05d6 0x81c0f3859d0b5e) (w 0x16cc2d08531037e 0x169c2a98343063e 0x1a940a685a5065e 0x20ac20c84750a02)) (q (w 0xbba0a6c81d09de 0xe44205417f848a 0x68c0c08176836b 0xbcc1fb429f834a) (w 0xc0417d82348787 0x13be169876a85f7 0x9fe167827f0cc9 0x143e11583790ed5)))))) (q (q (q (q (q (w 0x8222cec8190629 0x7041fa466583d2 0x7e4207481987a6 0x1cc0ba481d87a6) (w 0x1daa415c1d703b6 0x143a3b5c22b04b6 0x208419680510b56 0x2082416c14d0b4e)) (q (w 0x20b62d3882d065e 0x20be28084d3074d 0xe8c11f834b0ea5 0x154c37781450b5a) (w 0x16d42d78501085a 0x20c614e875e8ea7 0x167427e827d0ea5 0x16ac3b3832d0606))) (q (q (w 0xbfc2d285a70b42 0x1d4e2d8814d105a 0x10441f581e10f79 0x167427e827d0816) (w 0xcb433c846b0ea6 0x20b43b3830305fe 0x5342d585a10b4e 0x1d4e0e083f689fb)) (q (w 0xfe23dec18b07b1 0x4ac0a8482d8386 0x8ac11780509067 0x9e413d87d8906b) (w 0x8fc40585a4906f 0xdbc3bf4839846e 0x1404216883906ce 0x16c418485ad0696)))) (q (q (q (w 0x20d40a684fd0b5e 0x1fc4155838e9077 0xe1c1288277024a 0x1d0414583670702) (w 0x14043e38487085a 0x16b41a588390cee 0x99c41a883b07f6 0x5341ee85a90b5e)) (q (w 0xaae2d884fd0612 0x206a132c2a104c9 0x1416282881b854a 0x154c051832108f1) (w 0xb7418880810472 0x1254250801d05be 0x99c34c8677090e 0x169429882a50b5e))) (q (q (w 0xbcc3b382ff04e2 0x16842d884fd0556 0x15bc2cf85a90b56 0xf2c3a9401d829a) (w 0xaae15d83b68473 0x103a15dc6cd0fd5 0x9f418a44fd826a 0xccc3f542838506)) (q (w 0xad414182fa8adf 0x1d4e0b781d88b53 0x15be17d85a90add 0x1a622d4c0af03b5) (w 0xd3e2d7834f101e 0xec2407c3930819 0x11ac3db47b38f66 0x69c2da85530cf2))))) (q (q (q (q (w 0x74077830507ee 0xee427a4553829a 0x1f7227ac5b50aa6 0xc14410455382de) (w 0x7427a831f01de 0x95c39344f5829a 0xd3c2d3472787e6 0x96c2d08349065e)) (q (w 0xc1427a83c707e6 0xc7c0a6801d01de 0xf1c1f9825b0692 0x74077830509ea) (w 0xb3411a401d829a 0x96e1bd80f2829b 0xe9c1d6817b0789 0x1b3427c8234869f))) (q (q (w 0xefc0ab83a889eb 0xdcc0738368877f 0x58e0bc816281cf 0xbaa0bcc27b0eb1) (w 0xacc18c427b8572 0x20860af86ba8567 0x135a41ac2c90581 0x8bc3ea44d7892a)) (q (w 0x20e615282de8fab 0xb9241dc3bb0ce5 0x74241ec30b0dc2 0xcb42ce44318862) (w 0x67a41fc76705fe 0x1ac43ea484182a6 0x211620283f29087 0xfda00ec01d0b45)))) (q (q (q (w 0x9fc1f9484787a6 0x107400e427f8816 0xcd41d0840a9093 0x16ac2d0877d07a2) (w 0x16843be83d107e6 0x2014247484b8b56 0x102c40d834b0772 0xa941c885ad0b5e)) (q (w 0xd0c07785a50b62 0x1684182876705fe 0xbcc42485b50b56 0x20140d5801c900b) (w 0x712402c5a70b46 0xa942d282eb0122 0xd2c08487c1053a 0xf4c20285b10746))) (q (q (w 0xfcc13383b9078e 0x1b941bc85ad0b5e 0x16842d586b1063e 0x21242da88050692) (w 0x740d585a70b46 0x16d41a3884a900b 0x6ac40288499092 0xfac2054805803a)) (q (w 0x8d416487b49097 0x1dc15f484d8722 0x7f4057831903be 0xfac1d18131023e) (w 0x9b4208840b07a6 0xc0c077859d04fa 0x1684182876705fe 0x10742da832f0b56))))))) (q (q (q (q (q (q (w 0x1e3a427c01d100a 0x16ac2d080ef109a 0x213c0d5484d865e 0x9e42ce484f803a) (w 0x21343b382ff0606 0xcbc427825901de 0x16ac2d0841d0b6a 0x1ee22d0c805003a)) (q (w 0x201400e8349065e 0x740d588490b42 0x6ae16883d8803b 0xc322d5c1110705) (w 0x6fc2e647b9814a 0x21260f38208900b 0x173a426c04f018d 0x524213484f83ea))) (q (q (w 0x5240664851828e 0x2bc18e4853828e 0xcdc427855490ab 0xb4416483b0909f) (w 0x215e16482bc85a3 0xc52342c2cf0d09 0x19ba42cc31b00ea 0x73c40d466f8592)) (q (w 0x1b8416e41cf847e 0x4cc208485b8622 0xf2c1d9485d8262 0x1cc0eb485f82d6) (w 0x29437e486183b6 0x2196366831890c7 0xfca433c3890509 0x12b41d344ef89de)))) (q (q (q (w 0x21a6227813e895b 0x1d9238fc1190e3d 0x6c435d47658ebe 0x60c0ff46bb882e) (w 0x1aea436c13110d7 0x1af410546bb83ce 0x21be41a82ee8d7b 0x5ca438c06f0191)) (q (w 0x21ce1db83b1030a 0x91a43ac38d07fd 0x21de17882eb04aa 0xad41db4879856e) (w 0xec40c283b690f7 0x1c8421a487d856a 0x6c435e4435882e 0x21fe35081d08d7b))) (q (q (w 0x14ba1c2c4550709 0x18ba22ac53d0112 0x5dc0d0452f8846 0xa7c07980d5020a) (w 0x3b407287149103 0x220e37c86488e2b 0x4f2442c7190755 0x57c0c84887889e)) (q (w 0x1116222813c9113 0x222e12e825705dd 0xfdc3d581870389 0x1ef620487bc911b) (w 0x223e4408029053d 0xec2332c14b0cc9 0x21c34f4891878e 0x20440ec4893811a))))) (q (q (q (q (w 0xafc165831a9023 0x252253c4a7112b 0x2ea44bc007001e 0x38442048999126) (w 0x113c219813d039a 0x67c04688709083 0x7ac0e6489b8346 0xe54208415582aa)) (q (w 0x18e41dd863c83d7 0x1aee0af86ba872b 0x22761e384cd0f65 0xea244fc34b0c6d) (w 0xf1c3e148a18696 0x229611f828e9147 0x1b12225c44b0285 0x1d2c2d046c581d6))) (q (q (w 0x1eac3b983f68b43 0x1d1c20c474b8766 0x11ea3b9c1e90e8f 0x229e32280110016) (w 0x22a618982cb0581 0x104420682d307ad 0xecc28384fa9157 0x22b60c381d689f7)) (q (w 0xaf2457c1fb1055 0x1d341eb48b18596 0x13f627e840a87af 0xf523a6c1811159) (w 0xc7c1a443d587ae 0x22b6133828a87af 0x22ce3ab803110dd 0x22d618e875f04dd)))) (q (q (q (w 0x127a45bc7ab0389 0x1e7e18582370f3e 0x1d8a45cc0910da9 0xac05d48bb84fa) (w 0x22fe0ba81d8917b 0x22fa45ec08f1179 0x1d5430d48bf89ee 0x14a41dd85248eab)) (q (w 0x230e1dd86389183 0x75a462c3c70819 0xee437148c783f2 0x23261bc83a28dc7) (w 0x121619e82670909 0xd22465c37d0745 0xf4c20548cd8efa 0x2346133830e919f))) (q (q (w 0x91a256c4ad06cd 0x234e160880b0012 0x19f409f803f03a1 0xe0a01fc1190cea) (w 0x13ec0d048d58232 0xdc01a867e91af 0xd2c3418502806b 0x19fe03b8176806f)) (q (w 0x1a0e05480ad0189 0xffa46cc6d50d3d 0x9b418b44cf899e 0x95c3eb48db865a) (w 0x1bc0bb48dd85d2 0xeb246fc1a3033e 0x135e152883909ae 0x114405580a711b1)))))) (q (q (q (q (q (w 0x95c1fc48e18122 0xb5c35948e385d2 0x19be173866e91cb 0x22a23dec2d30f79) (w 0xd7c1cb48a980ea 0x224e0488892872f 0xcc20bcc21902f1 0x542c64331879a)) (q (w 0x119e20d84668b1b 0x13b241cc33b1071 0x96441144ed867a 0x206e19e881a9047) (w 0x2262287c22d0a1d 0xc04471489988a2 0x239e35b87b491c7 0x14123f7c6f70fdd))) (q (q (w 0xcf43df4505867a 0x1aa620d86a88f7f 0x216a385c41d0e15 0xcec41e485b8676) (w 0x1c5605e8714907b 0x20a21b8c35506e1 0xc0c41f48298d6e 0x1d963a78764907f)) (q (w 0x1632259c33f0965 0x1074332458d81be 0x1a6619e86988ccb 0x1dca0e7c33f039d) (w 0xcfc4034773883a 0x141c1ed83b2900f 0x1fe601387f891d3 0x179c475c1f50e15)))) (q (q (q (w 0x23be1a5836891db 0x2ec05ac0070169 0xdae11f836a91e3 0x3ca479c07302ed) (w 0x194a0bbc1770012 0xbba47ac61f047e 0x9c0d148f7848e 0x6840c288f291f3)) (q (w 0x21c06348f38176 0x23f60fe840e91f7 0x2c008801508fd 0x224c36c48ff8c92) (w 0x18ba480c00d0d3e 0xe1a481c62b0776 0x8f40ec490584ce 0x13ee0b784fa847b))) (q (q (w 0x23a2483c3930821 0xe9a484c16f096e 0xf54407490b854a 0x40c3e243d58726) (w 0xeec325490d8aa6 0x32a487c6490c8a 0xd6c0058011002a 0x244e0b3858c9223)) (q (w 0xf6248ac0150189 0x10ec2344917859a 0x172c1dd85cc88d3 0x246e03a83b69233) (w 0xba48ec2b50761 0x1b40ef491f856a 0x1f1401681a080db 0x244c0d0492182de))))) (q (q (q (q (w 0x103a016c02d01e2 0x1d62491c4cb1152 0xbac17886d904aa 0x1d6601488f884ab) (w 0xf660b7816707b1 0x12ca47cc7190751 0x13cc2334925854a 0x1b8c20044f38836)) (q (w 0x19e425084f1061a 0x24c0d146e38cee 0xfd40d583f8924f 0x133e26783a88357) (w 0x1f0a494c1f903b1 0x14c21547e78fce 0x1c84385492b809e 0x1a9c233492d83ea))) (q (q (w 0x7d40a5854b0412 0x95c284853109de 0x8d42958417063e 0x150c19687630656) (w 0x1524197854d0a72 0xcfc29e8783056a 0xeec49646a78a76 0x244299850f0a96)) (q (w 0xad42a486a705de 0x153419582350a56 0x1e0c1968763065e 0xcfc29e85390a86) (w 0x23aa353c31f0a76 0xfcc1fc83b9034e 0x10d40758530925b 0x1514299892d03ea)))) (q (q (q (w 0xbac12b807f0122 0x1d8c2a686a705d2 0xcbc29e852b046a 0x1e0c19f832b065a) (w 0xc7c29c85430a76 0xb5c0478454886b 0x5400580c688ab 0x4400585808d4f)) (q (w 0x16f2496c615002a 0x2492497c61701d6 0xe1434849318696 0xd0420543858232) (w 0xf443be434187e6 0xd061d1834106c2 0x3ac46a87430321 0x200a3a1c15f0696))) (q (q (w 0x3fc1bb8275058e 0xe1c1d683a9049e 0x1d0c09e836906da 0x1a0435a834b0232) (w 0x115c38c845b0e76 0x115e075815f0322 0x10ba3a1c0570c35 0x4400c442f81d6)) (q (w 0x120e35284829007 0x4400a800b08ed 0x5445349338c7e 0x3b40728716914f) (w 0x221e443841881db 0x24d62e680eb0ca1 0xc6204fc09f0e29 0x24de15a875f04aa))))))))) (q (q (q (q (q (q (q (q (w 0x24e612b825d0cc1 0x198612982590cc1 0x10ac49c817911b9 0x10ae15a83190e9e) (w 0x65a102c4450409 0x5f4066419782ba 0xf0a066c35901f2 0xd741f940f98772)) (q (w 0x99c326417d86c2 0xf0e147828d047e 0x1f2e273841d0f95 0x1fba2bec1b30af9) (w 0x89e10e821b044e 0xc3a3b4c0d90ed1 0x38c1ba44318862 0x1c2638483fe86eb))) (q (q (w 0xe1a49cc73b0705 0x19f425e81d10902 0x24ee0d8853c8903 0x24f61db85070579) (w 0xf1249fc3910ecd 0x60c39c42c7858e 0x1ce61e3840e878b 0xdda4a0c15f08c1)) (q (w 0x250e1b4836d049e 0x139a4a2c14b0a31 0xd3446a4947888a 0x1421384a9071a) (w 0x5540af815d0842 0x19f425e803f039a 0x251c23580e901c6 0xfe08c81e909ce)))) (q (q (q (w 0xfa071c93b128d 0x251407180eb1276 0x188c2f686290232 0x18bc2d285bf0b06) (w 0x4643a3403f8bae 0xea416383ac81c7 0x44e089813c81d3 0x8120aac07702e5)) (q (w 0x107c3148119128a 0x79c2ae415d81d6 0x1b2c313815d02e7 0x175c2df85a50c5a) (w 0x81649d85be82bb 0x1b6a163c0eb0c4d 0x6421a6c153096e 0x11ac35c834d058e))) (q (q (w 0x175c0b982050406 0x5744a2803f0b7e 0xb1c444403f8b4a 0x2514101846b0d72) (w 0x24ec0b985bf0b4a 0x16fc2eb803f0c56 0x7040e18424807f 0x81608c81cc82bb)) (q (w 0x7440e6806302c5 0x58e1a583ac80c7 0xe3a163c1691019 0x9d41c7434d8ffe) (w 0x1b2e0b986c28953 0x1d1e21484bb1285 0x60e0c18187033d 0x742155c1710555))))) (q (q (q (q (w 0x1b923ccc1730f32 0xe441c9876702ba 0x22720aec5ef0c4a 0x15c28c47ff896e) (w 0x7a420e84d1113b 0x16943148119128a 0x24ee2eb862f0c1e 0x175c316841f0d95)) (q (w 0x130c21987988d97 0x464315834b070e 0x189c31487ff04ce 0x24ec01f815d0c1e) (w 0x1b2c2d285d70c42 0x1ffe4a285a48f33 0x1ffc36547998f32 0x210426183868d97))) (q (q (w 0x23342ce83ef04c6 0x78431583d10696 0x10443f5840b0232 0x5742d286270c52) (w 0xfc2eb85ef0c4a 0x24ec3cc86cb065e 0x22740b984d08987 0xe741f5834882e7)) (q (w 0x17bc0ae83410816 0xcbc36584c3028a 0x57649d803f0f32 0x183c314811902e5) (w 0x5742eb84170b4a 0x1a420aec15d0f36 0x15b20b9c11910fe 0x4fa1a0c5690776)))) (q (q (q (w 0x52c39744c380ae 0x7642c781de8b3b 0x175e00288528b1f 0x7da0a7c14f0415) (w 0x7d42ad41f788d2 0x10b411f872c88d3 0x3e607c83aa8d97 0x1bfa396c2d307b1)) (q (w 0x1422397c67908d6 0x14ca3ccc5110362 0x1a9a3ffc721100a 0x1eca353c0df0022) (w 0x8f40eb4805878e 0x210632288a6847b 0x52c43fc05709a1 0x229e0fd8906913b))) (q (q (w 0x52c29381b30a21 0x1082483c209040e 0xa1c187830b00ca 0x1182032c05b00b2) (w 0x2942ad428782a6 0xe4442544618c22 0x3840d381a29097 0x24a249dc1410416)) (q (w 0x200a494c0111226 0xfda401c00b002a 0x1c9432b494587a2 0x251e11f836c8e4b) (w 0x2526009801708ed 0x252e2de81b30c39 0x17924a6c0eb11dd 0x191c32b865b08ae)))))) (q (q (q (q (q (w 0x46432b494f8c12 0x62c1d949518bca 0x175434886188317 0x255617982ec92a7) (w 0x54008800b0b11 0x70442340158c66 0x200e28f8802908f 0x255e30880570a35)) (q (w 0x10020c1c18311bd 0x240e317862d1206 0x21da4acc58d0db5 0x256e0d182f10062) (w 0x25762f381190cb1 0x257e2c6800b0ee9 0x4406f800b1229 0x1f740bb88de8023))) (q (q (w 0x2b437b893681bf 0x15c30e4177856a 0x1d0c29248df8a4e 0x10ae1ae842a8e87) (w 0x2402066c0bd0199 0xb5c47049018026 0x229619f88a491c3 0x19b2456c33d1159)) (q (w 0x59c3f3466d80de 0x1dae116876a8fcf 0xd321eac0d907a9 0xcec1e1434d86ae) (w 0x242606a89088787 0x2402032c33d00c9 0xcf44684901802e 0x96612c876a91a3)))) (q (q (q (w 0x16723b5c1e90f95 0xcec26b459d883e 0x135e20f857c8677 0x23ea2bec04d094d) (w 0x8bc41347cb811a 0x209e45a82bf0596 0x2e405788b311c1 0xac43748b38122)) (q (w 0xb3420547f98ff2 0x68433f895a90df 0x15f6007857c8cff 0x1f22470c32f0691) (w 0x86c1d848fb863e 0xcee1a5833a922b 0x18d249bc0a50ad9 0xb8c41c895b847e))) (q (q (w 0x1594052863492c3 0x25960b680c892c7 0x259e31382f50a89 0x100c1ff83250681) (w 0x133a1a0c3ff1186 0x6821ffc3bb0696 0x1f7c3ee44038122 0x1f7e1978314899f)) (q (w 0x23a2231c1e108c5 0x1f9e0b784b70fce 0x12be0b784af0f09 0xc6a461c0ab0fcd) (w 0x14c3e1893d0812 0x25a60ec81df096e 0x25ae0ed81fb1251 0x24a24b4c16f12d1))))) (q (q (q (q (w 0x25a2494c96b023a 0x7842684969801e 0x13460ef81d90222 0x76c0ec816d018d) (w 0x25b6053847c92d7 0x1b52222c4450411 0xed24b7c0a91126 0x8fc30d4971855e)) (q (w 0x8ac16488f692e7 0xa940b148f78582 0xb8c4b9864e92eb 0x23dc43b49739072) (w 0x53e0de814e91ef 0x6f60b88515076d 0x1cce33c846b0e65 0x25ac029800f094d))) (q (q (w 0x2042253c74f0b52 0x244175496b8192 0x2044495896892ef 0x2ea4b4c16f0f16) (w 0x2b44b74979809a 0x1cc48d496f85ae 0x25ee1a589049237 0x1b423f3c9690fcd)) (q (w 0x13f447e46d1882e 0x74408c879291fb 0x1e74424846b0cfa 0xcfc2ad85d503ce) (w 0x27420b879702ba 0x5f44664969815e 0xbfc1758313055a 0x25a600689690126)))) (q (q (q (w 0x1b043ec497d8d66 0x2d43c288a90582 0xbfc17582ef0062 0x244b4897d0126) (w 0x11ac33a895292d3 0x1e5419f814b0dfe 0x1d640ae81a70f2e 0x105c04680bb00aa)) (q (w 0x54c102497d92d2 0x38423581a50cfa 0x46420b84450412 0x24003882692ff) (w 0x2ec01487851303 0x25f44b4808d1307 0x8d441b84be92fb 0xbbc0be82ad048a))) (q (q (w 0x25f404982ff05d6 0x1acc25fc969001a 0xbbc0158898906f 0x239441b809305fe) (w 0x12fe0038969097e 0x1e4c3cb879b12fd 0xcfc2ad85d503ce 0x260a41bc08d02ba)) (q (w 0x20de0468837015e 0x1bb446b81530da1 0xd2c240846a8da3 0x15ac32d81e71092) (w 0x13ec49048d7882e 0x226c3b481fc89f7 0x1a141ed82830822 0x1d5c17c82fd0ec6))))))) (q (q (q (q (q (q (w 0x21f448e87ad0dee 0x3400382b5123e 0x2052141c837097e 0x1d8c01782ef055a) (w 0x7d441d43db801a 0x19fe0e3867e8d0b 0x151c2a686ed07fd 0xffe20b85350a92)) (q (w 0x21f62f1845f0ad1 0x1c6c2f3845f0ad9 0x151222fc41710fa 0xffe22f81bf07fe) (w 0x1c942d9814b11ad 0x149c2f286510cae 0x1d0c38f852488bf 0x15b62f186550cba))) (q (q (w 0x187c29480570511 0x155a144c5e70cb2 0xa2441d81e903ea 0x1bd441d42898ada) (w 0x1c8a2b6c5b10b6a 0x177c32686530232 0x6840d3856d0512 0xe2422f83ff02a6)) (q (w 0x5441ed88cb0faa 0xbf433f80d901ba 0x274189834705e6 0xc4228829d05de) (w 0x223c07080f10eae 0x24c25f8009053e 0xa0e41b84b70506 0x434137827d0745)))) (q (q (q (w 0xd0c1a381c70636 0xbbc3b4870709ee 0x2bc05d88bd0eb2 0x24c25f80070506) (w 0xc4e3598283906e 0xbc17782af1029 0x11421edc00d0ec6 0xffe1898283016a)) (q (w 0x19fe31a833d0c2d 0x2a38dc0090ff1 0x13ec3b480f1079e 0xffc49087850f86) (w 0xf3e1898093097e 0xd8c31b88d50bb1 0x254c0a083e9067a 0x11bc33a84bd0ce2))) (q (q (w 0xd8e20b820b08d6 0x1e741f4c33d0a35 0xd8c27dc14b097b 0x1c1c08683a30712) (w 0x1de411480ef12be 0x1e140d380550cfe 0xbcc3ac876902d2 0xa40d2802b05de)) (q (w 0xf6c14c84b7079e 0xc4c14184bf0126 0x1d5419e839482d3 0x1bfc3828422872b) (w 0x105c28d863d0c72 0x156c3ce86a8879f 0xf3c19e861b0c3e 0x144017829d1246))))) (q (q (q (q (w 0x1de400684170ec6 0x1bfc25e405182a6 0xf9427584750416 0xe4417983950ada) (w 0xa6416083a3005e 0xcc1228051045e 0x1634086810b0212 0x1da40d3816703aa)) (q (w 0xffc459889b034a 0x5a438d877908a2 0x2400384170eee 0x24c14184bf001a) (w 0x1bb4102402f8626 0x14647685568067 0xbd4105848d05c1 0x1c2a085c417037e))) (q (q (w 0x25c2028c0510dda 0x1ac41a44169879a 0x5c415c83b68507 0xae61a382ee82e3) (w 0x982170c8950639 0x9b418a43138072 0x1460df805084db 0xf3e10d821705d1)) (q (w 0x1e22159c0a90565 0xf9642c82e1015a 0x18721ffc33f0a75 0x12363168423867e) (w 0xc6c15b804d0da9 0x2444b788770176 0x1740438760856f 0x1bc441d44bd8f12)))) (q (q (q (w 0x120225fc6530c9e 0x464235844506ca 0x175408581e71092 0x185c30e853b0ab6) (w 0x57405d833f00fe 0x2b418d87e7009a 0xb2428a88290f12 0xbc20b87b5053a)) (q (w 0x1e4c3cd86b30d6e 0x8a43d3410b8f2e 0x2b424d410b8216 0x1adc0858767097a) (w 0x1e1c359802f0686 0x12060fa86728217 0x14ec2ad83bb0b2d 0xcfc30d861f0c3a))) (q (q (w 0x27c222449b82ba 0x4641e0838d0e46 0x6fc02881f50ed6 0x187c30e855b0baa) (w 0xcfc30985e90c2e 0x1e2401e88c302ba 0xc7c01784170556 0xd2421a86b3065e)) (q (w 0x1e4c085879b096e 0xbd4211403d8f2e 0x1872028c49b02ba 0xcfc30d861f08ce) (w 0x82423686cf1206 0x14405784a703c2 0xc7c0178417007a 0xd2421a86b3065e)))))) (q (q (q (q (q (w 0xe201ec10b0f36 0xe61bc8261105a 0x27e00980170f11 0xcac11a80390079) (w 0x1acc0858349065a 0xbc04f87870492 0x57402883fe8073 0x185c0b1861a807b)) (q (w 0x18ac297862c80a3 0x11ac3818051067e 0x77c0f081530412 0xf94029803d094e) (w 0xac405683f30816 0x1ed43c4829d059a 0xe741cc82b30f26 0xd1c14c84170f36))) (q (q (w 0x1e1c01c877d0656 0xe6359802f013e 0x91a028c08b10f1 0xbbc09a83a304ae) (w 0xcbc1a1886b10da 0x223c2d48775056e 0xad422888d90096 0x21dc16b896f00a2)) (q (w 0x14601c802f0122 0x134023886706c5 0xcf42ec404780aa 0x274368809f8baa) (w 0x6d427d804708a2 0x1dec47b87c301de 0x12dc3ba85150996 0x19fc017809110ee)))) (q (q (q (w 0x1ddc3b182fd05e6 0x1e0c0df82d71202 0xe43ec87790692 0xcf430f404780a2) (w 0x164c2ea40ad8c7a 0x21fa085c6110ab6 0x157c08c84fb03ce 0x18dc2ec85a70a36)) (q (w 0x1de40df810b067a 0xbbc123825707e6 0x12bc1d783430f06 0x1dd428a815311ee) (w 0xbc0488877082e 0x11e02380510072 0xa6c12380910571 0xbe0178039008e))) (q (q (w 0x145a01cc26d11cd 0xcf42af404787d2 0x105c41040518ab6 0x58e20b87088217) (w 0x1f6412bc7e10f69 0x8d2136c6b7056a 0xbfc17e86490c16 0xae617f83ce856f)) (q (w 0x19421b1c71f0b6d 0x3ac14443c1897e 0x15b42d94289929e 0x14441b1859a87cb) (w 0x15c01785cf0b92 0xbc2de85110b36 0xf04144856c86c7 0xa2622f83630e42))))) (q (q (q (q (w 0x155429989190b2d 0xd8e01785cf0b9a 0x193c2b286850ca5 0x14a4240850a8783) (w 0xf061e0870d1182 0xf04328870d0a4d 0x1541b1872107ca 0x2bc3af82e70176)) (q (w 0xbcc3b187d50512 0x1b6405b83168513 0x232a18bc21b0432 0x35c06d835f02a2) (w 0x21ca0a8c3170512 0x1d9405780a9096e 0xbc0a882b50dee 0x2b41ca84808153))) (q (q (w 0x4c00b877a82a3 0xe442584289801a 0x1de417c82f302a2 0xbc3c0872100a2) (w 0x2a43bb82890ec6 0x54c075869286c7 0xecc077867f0783 0x11ac1dc86b9096e)) (q (w 0x2b40fa87b70ce6 0xf96028802f0f02 0xf941c887d30369 0x1c84144876306c6) (w 0x2a43c087770ef2 0x158a054c2f3005e 0xd8e325890f0902 0xf9630c833d0c6d)))) (q (q (q (w 0x1ffa054c3430151 0x2a41a443e9805e 0x7d4487870a87ff 0xd843258563123a) (w 0xcb4195823506b6 0xf3c1f483ff063e 0x1afc14144238152 0x2a41e78423065e)) (q (w 0x19fc1e083b28847 0xbc3c084b70ae2 0x11ac1dc83950d72 0x1440fa87b70e16) (w 0x1de401787810366 0x2a41448283015a 0xffc18f84230eee 0x8bc15888e68153))) (q (q (w 0x1e443b685fa8507 0xf0605487870d66 0x239a1ffc33f0c3d 0xd241e0822f0592) (w 0x1e1c35987910eda 0xbd429d40a98152 0x32406888e88783 0xbc3ff87b681a3)) (q (w 0x9ee044827a8847 0xd02068c0cb01a1 0x142a1a0c41703ea 0x1116460852911d6) (w 0x1d0a068c27b01a1 0x3ac386836d0696 0x186c19e863888bf 0x8a404783da867b)))))))) (q (q (q (q (q (q (q (w 0x11840e843db845a 0x7460f38119113a 0x2ec0e880ab013d 0x154235807f0cfa) (w 0x1c3437f814b0d7a 0x105c1f2857101d6 0x1dec028802f0f02 0x1acc17e827b07b6)) (q (w 0x199c22f409f808e 0x105c1f285710dfe 0xf6e023802f0f02 0x19fc04f880b046e) (w 0x1acc17e83e90f06 0x16c204fc0a90456 0x15c38643e989ca 0xffe1ff862e88bf))) (q (q (w 0x12062ae833f0ab5 0x126e315833f0c35 0x12c601f833f0ba9 0x8ac15a84b70fdd) (w 0x156c3aa88ea897b 0xfa422f864e897f 0x117c2b243e98776 0xfa438581f50dea)) (q (w 0x246447543e9888a 0x12fc1f4802f0aaa 0x194a1f4c02f0ffe 0xbc2e785b508be) (w 0x1ffc22283e90c3e 0xd2425e831f005e 0x2a404f82fd11c2 0x194446f870c87d3)))) (q (q (q (w 0x149c01785cd0b66 0xfa601787ff07d2 0xbc2de892f0321 0x16fc3868626888b) (w 0x54c222833f00ae 0xbc25b87970766 0x1c2c22fc3b9088b 0x7d43ca802f0ffe)) (q (w 0xffc211846b0d72 0x117c33944bd8902 0x12f418f834905e6 0x1e54246802f0ffe) (w 0x108c23586b903ea 0x117e1f4848107fe 0x20ec23382f307ad 0x11b4367845f0936))) (q (q (w 0x1ffc1ff81f50846 0xfa4240848d005e 0x19c43a8844487af 0x1bfc235846f0d72) (w 0xbcc41484170f2e 0x1e541eb832f11c2 0x8ac11483e9091a 0xbc05487ff013e)) (q (w 0x60425b83b2813f 0xee41fb87ab038a 0xbfc3ec831f0e16 0x1e0435981f50362) (w 0xbc0288783015a 0x16a443940a9813e 0x33c0ff84b71256 0xfcc1e581c501a6))))) (q (q (q (q (w 0xf3c3f988dd11c6 0xbc15a891f04f6 0xee438540cf8686 0xde41fc83f3034e) (w 0x12041ff823503ea 0xcac0be80cf0f22 0x33e18f8343065a 0x27405786fd0961)) (q (w 0x15c26841ff805e 0xbc20b860f007e 0x1ec01a432d8f2a 0x16f404180990136) (w 0xcb419f85e90afe 0x58c1938357071a 0x11141dc83af0e16 0x1ae43cb8795005e))) (q (q (w 0x824237843908d6 0x105c24081f50f36 0x16fc19f85bc806b 0xcfc29e407b805e) (w 0xd43b240998a76 0xbcc3c3879703fe 0x6c43db846b0cfa 0x1e4c240807b0132)) (q (w 0xffc3b3830504e2 0x1f6435b83490f0e 0xd604f80a9019e 0x37406b81c50df1) (w 0x2a61bc86b08137 0xd0c19783f30512 0x33e1e3802f0136 0xd243f58791127d)))) (q (q (q (w 0x27c04d80cf0fb2 0x202a01ac035005e 0xd2c1b382cb046e 0xa241f2867f0fe6) (w 0x1acc277836f067a 0x1edc23584ab0eee 0x1441a180ad104a 0x10d401787810362)) (q (w 0x8dc1ed867e819f 0x6c406783351016 0xd0c01787810d66 0x143c3b640cf886a) (w 0xcbc04d83cf02c7 0x7fe0178343019e 0xd0c0ff879102c5 0xbc04d80cf065e))) (q (q (w 0x1752067c035013e 0xfc19f80830d76 0xc620b1c07b005e 0x58c0ffc0af103e) (w 0x120404c849b0606 0x33c3ec83490d66 0xd1401ac035013e 0x33e15787d6813f)) (q (w 0x1c0438684b906e9 0xbdc2f889570882 0x1aa41f183570716 0xcf41ca834102a2) (w 0x19c42b8814b019e 0x108c236846f0d9e 0x1d8c3bc8417015a 0xb0c02386b30532)))))) (q (q (q (q (q (w 0xd43bb82890efa 0x1e04390878300a2 0x21bc3eb4047805e 0x1df43b180470732) (w 0x1ddc35980350532 0x11e1f2809f0512 0xd43be86c10fe5 0x11c17f82890eee)) (q (w 0x223439c40478d66 0x1f3420a4051878e 0xbc3be83d1111a 0xa6c02340ad806a) (w 0x7d42954047806a 0x1df41568256819f 0xad401c80d082a3 0xd41a28317068e))) (q (q (w 0xd1c023891f008e 0x1ebc3be4039806a 0xc5c068c3470536 0xa260238035068a) (w 0x122c033834b0c7d 0x11ac17b82230e06 0x108c1b183270652 0x243c2b1854311d6)) (q (w 0x17dc32486410c8a 0x1ffc01c828906a2 0xb5c0238309005e 0x183432580d08073) (w 0xe602380350072 0x542033c25305d1 0xe419786b70d7e 0x96201cc047006a)))) (q (q (q (w 0xd4197876d0cc2 0x34617f83cf02fa 0x54617f83cf0fe5 0xab40be83cf0ef9) (w 0x9b401a825902a2 0xe417f804701a2 0x5f41e780d1015a 0xe6023803905fe)) (q (w 0xb843c4809512f1 0xf405782b31302 0x27c1418039005e 0x1e1c3c8877d008e) (w 0x1e2201ec039006a 0x260417081750e56 0x2640b180af03f2 0xacc34487a90902))) (q (q (w 0xa0c24d803d04ae 0x11c01a802f0efa 0xe43c38791013e 0x1df43b68282807b) (w 0x1e4402380350536 0x126a04fc0390f0e 0x6c40f4809f0216 0x2641ff85d50106)) (q (w 0xe401f833f00f6 0x5c439403f805e 0x25e203dc21d0436 0xc6c13c826f112e) (w 0xe401a802f068a 0xfc04fc047015e 0x58c028849a807f 0xd401783470902))))) (q (q (q (q (w 0x11c01f832f007a 0xbe04f80390132 0x196430f88d10c79 0xe649b863c806b) (w 0x9e015802705dd 0x24422882ef048e 0x2940f78430807b 0x11e133803f805e)) (q (w 0x107401782870dc5 0x18442ad846103de 0x142a028c31f0c3e 0x99c08c803f113a) (w 0x6cc3e7403f83d2 0x126433240998832 0xfc2b385230f72 0x7a444e403f805e))) (q (q (w 0xfc31b851b0232 0x14418f87d7053a 0x10740178825003a 0x99c3768430807f) (w 0x196431e803912ba 0x74028831f007e 0x1a6201fc02f0392 0x99c2184051853a)) (q (w 0x2b602887d6813f 0x34601780eb0895 0xfa085c37b1059 0x15c00c403f8686) (w 0x6fc08c869a82a3 0x156c29d861903ce 0x159a0b1c61d08c2 0x88e01786990f72)))) (q (q (q (w 0x9ec175809110e5 0x1f1c36f8222848f 0x74428d4223805e 0x88c356855f0c6e) (w 0x12dc123829d0f8e 0x72400e8163063e 0x107c30e4163805e 0x2940f3809e83a3)) (q (w 0x107c2b586570e4a 0x18ea04fc02f0392 0xa741234223883e 0x88c18f809e848f) (w 0x19e20b1c16303a2 0x1bc1db4253805e 0x5fa037c2eb10e6 0x6643a540938126))) (q (q (w 0x1ac444584b70766 0xf1c1f9817d0886 0x58e01f816302ff 0x1ac2037c4b700dd) (w 0x96634e825785fa 0xfe01f81630392 0x185437b80510c81 0x58e15c822680a3)) (q (w 0x72401f890100f5 0xbc361403f85ae 0x148c2ce85c88393 0x743d086990cae) (w 0xbc20c8475005e 0x107420f865e844f 0x175405685e084db 0x1f6a056c26d063e))))))) (q (q (q (q (q (q (w 0x89c143c7c302de 0xc7c3eb84b7053a 0xfc41280ad04da 0x3ac34c864c844f) (w 0x1ffc4278191125e 0x2740ec8153063e 0x106436f845d061a 0xbc0f0831f0f8e)) (q (w 0x12dc14e80ef050e 0xfc05682270fae 0x2b619c826d104a 0x209405682cb0fad) (w 0xbc3fd40ad8686 0x89e234861e83b3 0x12ba144c2cb0cd5 0x244159c7850eb6))) (q (q (w 0xa1c04c85c08597 0x9b441284b70512 0x18ec01f85d90c7a 0x26601780ad0abe) (w 0xee41fb81a70f6d 0x1aac23a84f10802 0x10740fa830b0946 0x17842f3855704ce)) (q (w 0x2b601785d90baa 0x1d2c1d787fd0b1d 0x12dc42f829d05fe 0x146a143c7f3005e) (w 0x157c0fa86c30296 0xbc07782870c7a 0x163c05b82b2850f 0x2b442f828702de)))) (q (q (q (w 0xbfc25b87f3053a 0x209404c831f007e 0x99c02b8290850f 0x107430f86590a52) (w 0xbbc24f82370d46 0x163c04e80b7061a 0xa7417f874b075e 0x18f2159c02f10be)) (q (w 0xb2c15942e1883a 0x2b4077828705c2 0xa7425b803f063e 0x26441282ff0fe6) (w 0x148407585108133 0xbbc14e879e815b 0x1782143c02f05d6 0xa42159c5d50d32))) (q (q (w 0xbc13386991012 0x179420f86988597 0x17842ec831f02fe 0x177412b806f053a) (w 0x1be01f80990baa 0xbc00e872f0a2d 0x142174c1d11296 0x1463198649083e)) (q (w 0xbde017872f0a41 0x166218bc02f0a01 0x91434c84a509c2 0xecc1db82ef053a) (w 0x1a4c0ca815300fe 0xbdc07583170d4a 0x9ee13d84b7063e 0x3ac0a584710b39))))) (q (q (q (q (w 0x9ec4ab86350a36 0x9ec397852684f7 0x14412b86b10e42 0xba40178099063e) (w 0x1be017806f003a 0xa1c0a0807f08b1 0x149c46f82670296 0x1c8420f8657126a)) (q (w 0xba4037822304f7 0xc7c0288257003a 0x1442037c02f0132 0x140c35182cb00ae) (w 0x17042e685c9083e 0x74028825700de 0xbc1748099063e 0x1be01784d680a3))) (q (q (w 0x5fa143c02f0f61 0x24444ac417f85fe 0x2640bf80508597 0x179420f82b280a3) (w 0x5fc25b824682ff 0x176404c831f04b2 0x24c426417f807e 0x1ac412b87530d1a)) (q (w 0x5c43e1836109c2 0x5fc0288099096e 0x1d4c027868c82e3 0x96439386b0809f) (w 0x14401f85dd078e 0x228a0bfc09902e2 0x1440b8817f096e 0x1fc4aa40518132)))) (q (q (q (w 0x107c01787d10cf6 0x1eb42ba82170e6a 0x54c0068013002e 0x86c1d883b9076e) (w 0xec41e3860b043a 0x87410d85d302c6 0x234a01fc03f00a2 0x14601f87d70512)) (q (w 0xc3a0b1c02f05b9 0xbc1864171805e 0x85e017830a82ff 0xb92123c02f05c5) (w 0xbc16f4259805e 0xace01783108513 0xa3a146c02f0519 0xbc145428f805e))) (q (q (w 0xa4601782908517 0x1f4216ec02f0ddd 0xbc33d42df805e 0xb96017841885c7) (w 0x19da174c02f0f8d 0xbc28142f7805e 0xc3601787c08617 0x168200ec02f0039)) (q (w 0xbc3b9430f805e 0xc9e01787b88623 0x20ba01bc02f006d 0xbc2794329805e) (w 0x38e01780e2865b 0x1b1219cc02f110d 0xbc3f2433d805e 0xd060178940867f)))))) (q (q (q (q (q (w 0x1cba1a8c02f12c1 0xbc4b94357805e 0xbe017873286c7 0xfdc20781871081) (w 0xe4c11a83d10f56 0xdd630386450722 0x102a028c76d00a1 0x102a1bac3d106ea)) (q (w 0x5ca1c5c3d10f9a 0x15a42f186f3014a 0xa541a68380871b 0xa340f8836501ca) (w 0x1cec10181410522 0x127c23a844f0d46 0x76c04e88d10946 0x4ac2928743071a))) (q (q (w 0x51408488410242 0x6243de84050746 0x1b941f98267034e 0xd141bc86390ad2) (w 0xc7c358832f0686 0x193c32a861b0b22 0x181c20e865d0b62 0x45438a40e58c8a)) (q (w 0x5040db80ec86cb 0x11d42278203027e 0x216c14882a70912 0xd92076c23f04ce) (w 0x80c09f8141036e 0x28c2448475089e 0x99c07682910142 0x7f440f87290c72)))) (q (q (q (w 0x152411f87430ad2 0xc0c31581e10262 0x1f64467841105e6 0x5141cf839b0692) (w 0x195430d86050c86 0x107432e85b10c9e 0x24fc1d140a181ca 0xdd2051c77d119a)) (q (w 0x1d9a076c22b0606 0x3b446680a31096 0x107432e80e50142 0x2452050c6450c0e) (w 0xe4411a80e5843a 0x3b635f87eb078e 0x91a153c1b1085d 0x12dc1d84365892a))) (q (q (w 0xe3620e862e86eb 0x20c0c98483051d 0x18542e28057047e 0x147c31f86250a86) (w 0x20021cac2930efa 0x71408483a304fa 0x13fc1ca809b0ece 0x54c0d383f10302)) (q (w 0x10742e7418185fe 0xe5620e854c84fb 0x58a1cdc41d0ca5 0x107447a439f8dd6) (w 0x9f41cd80eb073e 0x6041fa836f071a 0xca0c0c2ff05e6 0x179c0b184970866))))) (q (q (w 0xe3420e865911ea 0x1dc07781810f86 0x12dc1d987b302a6 0xbcc0728375053a) (w 0x1de18280ed05fe 0x18320c0c41d0c95 0x99c1c24375883a 0x3ac3638246870b)) (q (w 0x1a84102439f8106 0x20c40b142058d22 0x5cc248809d0072 0x179c09f86ed0892) (w 0x1d8c65912ba 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048975366),(5,1026919682631073927),(8,1026919682631073959),(10,981883686357368922),(12,80273610948624),(14,46),(19,118761685377159),(22,68915671629080378624761991),(23,9335043363591919697976),(25,11585690244223527698479),(26,12766281925968196763674),(27,4722884455657577693222),(28,1135026961186775067),(30,972895730435285146),(31,133605495619799),(35,309517351981630540618521722909),(39,1094478076094898315),(40,8412710711890890260674),(49,52174511276858908223245567086349860904),(50,64640729236572871077548868048787881999),(51,972895731106586825),(52,130869245464505973024653331),(54,842270998262898835),(55,8120623152),(59,75264635376614306681094273),(61,133603750527158),(73,972895730502393991),(76,9298253509369731408066),(77,16711983286),(79,9150166075495510827067),(80,136905439060082),(81,626472924070989621641862463664),(84,9335174025712655638722),(86,100058712563728),(90,119859250946183),(98,873790146729820294),(99,873792345753075846),(100,873796743799586950),(101,124804368777350),(102,1819518574713471015),(103,8389107736),(104,4722830383870988599310),(111,8929061902373466046632),(113,4722848401019082522671),(114,16376553667),(115,13208413748962376736809),(116,921139219441970303187357696050),(118,9335174031209676832968),(119,16309092398),(121,11275657350),(124,111834825621627465345155122),(133,136903694672041),(137,11142099159290017587238),(143,11544125578),(166,9039931532844889342146),(167,1441222257623244817),(168,5387070839944347246607),(170,950361788171845811),(174,14362820694),(177,1540279456911474758),(178,2312442300355490579888528234397714),(180,1139544310817661106),(184,1558296054712582170),(185,32340979549718945017839630),(186,1089971177462849682),(187,1094495120403906699),(188,1026942225639629000),(190,16711983320),(191,1558296054712647706),(192,16913309825),(193,8929075414271926919334),(197,1094498966950027442),(203,11437247068317056942099),(213,9298280542513306992820),(218,139104597278925),(222,133605830877331),(228,8590426160),(231,284757342233196325944452268046),(232,16644055118),(236,8590426168),(245,1139531665762648237),(251,2515266397298923014271456770277404),(255,8929215044004330766523),(258,32340979549720044596748302),(267,1558296054712647754),(273,136354072633434),(275,16912072765),(284,1121529912375042229),(286,103366643826860),(288,1139544311555875029),(291,1540279456911376406),(292,14362927238),(297,3383424),(298,8412710711340798935190),(299,9335079443522672844994),(300,1540278906820018198),(301,136904835391622),(306,2332724719933924086383570313297926),(308,136903627784342),(309,133605831188693),(310,16913465473),(311,13691871370),(317,41210449402176008598009927524904525871),(318,138550679969846),(319,626472924513747514806054297794),(320,15906570445),(321,133605428519125),(323,576511335945879578),(324,1540279456911474710),(325,1504246261309063238),(326,1504246261309063182),(327,1504246261309030414),(328,1504245711217672206),(335,8929061901822569136274),(339,31435871654541756350013462),(341,1094498968963309715),(345,1558295504352788506),(347,977399330868134008),(348,16711868611),(349,626472924476854024459007885506),(350,981902380739747986),(351,1089988771796639890),(352,1089990970819895442),(355,1139544311555612853),(357,76473745663674068514472104),(360,133605831155925),(366,8389001245),(367,576491542320398358),(368,138553095888986),(369,576527280542253112),(370,3539072),(372,3408000),(379,3506304),(381,9187505488733838868674),(389,3473536),(390,35063091961364546388115530),(391,11437958663447668777010),(392,68723436568618),(393,70125667467947571359842438),(395,3440768),(403,12765561280206010277917),(404,576524531696156754),(406,563016481593065532),(408,1139544312226996437),(412,576487143736950822),(413,284758551601751309691830812694),(414,4722830383871055749134),(415,576493741612023834),(416,4722884429816101527578),(422,37480722140563735033741346),(423,921139219441970303187357958226),(424,103371200875429273300230166),(427,70372502659089),(433,12618662867560842321942),(434,1932092624492609558),(437,13208337187767973437478),(440,2454431560583041301546289728946210),(442,16913031297),(443,1621361843598065704),(446,136355079848104),(450,267427390608980068933149515790),(453,9335174018565024686289),(454,138552827453526),(455,1639378441399271468),(458,16912490520),(459,138554371711148),(461,16912490598),(463,2089306092919755649107823954173966),(472,41874840221744773150495155978825490446),(479,13651153627726985224245),(480,66526426882126),(481,12322834916638196359182),(482,139102986346675),(487,14497276099),(490,1139547061408465069),(492,9298262511619103187123),(513,118209849516210),(528,14351864145614343323654),(530,963869287847886934),(531,14315123789751604543522),(532,15089887040847405711394),(533,1094502817254269082),(534,3449191),(537,3547451),(539,14499591230488700059682),(541,14794739135668052885538),(542,13318999609771288756258),(543,14647165200672710262850),(544,14942313105852063088706),(545,1139547611231617208),(551,3547439),(552,118209782169742),(553,1135006073687965820),(554,118207634554904),(555,19940752678828459972228400124432670767),(558,3547447),(560,119852002402331),(561,57125729955436995786694682),(568,1445681871819423758),(570,3547457),(571,80273610948710),(572,2028448957264014187361744988487686),(573,1089951383434608754),(574,80273610948636),(575,1116972981198831736),(578,4722848418062922276878),(579,3514703),(584,3449175),(586,3514711),(588,2842945),(592,3514715),(594,80273610948714),(595,599229175598801197092744413318),(596,1639378441399263276),(598,35063091988392191936053318),(599,1094477526070378630),(601,2170475350252355925755882562535503),(603,227),(608,2974043),(609,11142189231282564972561),(614,139104597410005),(615,101167352135857),(617,3449203),(624,136355885326525),(627,1441220604195176496),(630,100949254004974105169363023),(631,76171514204269013838307544),(634,626472924218563573681246240962),(635,102816753819802),(636,1139547610761887957),(638,139104597278893),(642,38689869442725882091987023),(643,133605831123122),(646,2842959),(647,1135044011537137865),(650,14161469587),(680,136905573990609),(681,1094477526137757864),(695,626472924476817990714052501698),(698,819735405792378934),(702,73148092724462484783751307),(704,80273610948686),(706,133606032556210),(708,981864992377716826),(710,1026919683100868776),(711,1135009922515615898),(718,1441218404903411729),(725,1630397080600928354),(747,2028404384168196360188290012364806),(817,196819561537603),(818,1441220604195102737),(820,1089990963436904531),(822,103366643605651),(823,119861331779735),(824,3449209),(832,3481959),(833,986394982230483078),(835,100615380738099),(836,1103514963975757970),(837,11142297321521979711530),(838,1094478076094898346),(839,100617260548135),(840,11142315338119512449038),(841,1396182408629731366),(842,1441222253462618141),(843,1117027414004408500),(844,4722848418613416312911),(846,16980418746),(847,963850593868234838),(849,3481935),(850,3449143),(851,1026919682631098536),(853,3383643),(855,1134987379708313724),(856,1139536064882999490),(858,3481903),(859,14765744323),(860,3383607),(863,16980418780),(864,1121515068766970065),(868,2810191),(869,127243242985119502345625647),(870,9335079443522806939842),(873,120409073827982),(874,7932924192900087103622),(875,102814740168794),(876,14430003350),(877,1139547611231699122),(878,103366642786331),(879,3416411),(880,2842967),(882,1139547609419497656),(883,136353804197974),(884,1139547611231748312),(886,16911933499),(888,12483084349),(892,16711983288),(893,11585037196439035699226),(895,1441222253261217809),(899,12416589996),(903,2842935),(904,103366643761203),(905,102816283836554),(906,2089335797133173826439968242941962),(907,2170465435547780508135207559380998),(908,3416435),(910,11142315338119445266446),(912,16643465271),(918,9298262516566905512115),(920,139104597278781),(922,136352528539703),(923,2028466291749516060052333485178886),(924,1139547611231649980),(925,3481963),(926,139104060407989),(927,11585073225236054728730),(928,3416427),(929,133048557756431),(930,14161502355),(931,59485386955573298366970991795922845730),(932,120409074057386),(933,9187577560622266253494),(934,102816753819818),(935,14698438810),(937,1094478076094898330),(942,118211594494102),(943,120410617782426),(945,1026940026482163906),(947,1121521666105114818),(948,16644513965),(950,1026942225773822146),(951,930969599781064652067789275161),(952,101717040857265),(954,100617260548230),(958,125358554357954),(959,9298280542513307254996),(962,1094477526070509718),(965,1094477526070542490),(966,129757943038001),(967,9335169527061367455961),(972,12214280208),(977,30239724199960),(978,1094495120471548054),(980,139104597270716),(981,136905573990569),(982,1094498968359362743),(985,9003105606939157643476),(986,990912328639283394),(987,175930249510941),(989,120409141239986),(991,32342381650910976496230442),(993,1099011914909311159),(994,1094477526137757862),(996,14765719633),(997,873798944500670602),(998,1121530463540412625),(1002,1139547061408727245),(1003,972895731106513090),(1004,136903963369680),(1006,101167352135848),(1007,139102919475402),(1009,1121529913046130869),(1012,1121523865061335251),(1013,1139547611231781084),(1014,3039579),(1016,891425031574011810672575840326),(1018,139104530301141),(1019,1508769654561849426),(1023,16644489273),(1024,120960977551547),(1025,98967590600720),(1026,76473745663672971553325268),(1027,284758853980834210783664201807),(1029,8929206035155875692742),(1030,1139544311555596466),(1031,139104597016749),(1032,1139513522008572042),(1033,8929066404872709161106),(1035,226507985715248),(1036,1139547610493149365),(1037,103367400792108542938767439),(1038,1139547609687875765),(1039,1089988771796639931),(1041,1089990971021205705),(1042,138553297944777),(1043,8929210537651897254026),(1044,8929215044004330766540),(1045,8929070911221921120426),(1049,11879669928),(1050,1089990971155439762),(1052,12618090910408166268950),(1054,27808651550416138681237526),(1055,75264561522083467676434626),(1057,76473708765682323145949378),(1058,9335174027911947329752),(1059,1139547609419407541),(1064,14315123789751940145186),(1065,14905419600110645796898),(1066,120410617757883),(1067,981904030141407378),(1070,139102986313901),(1072,103366643761299),(1073,94905289007702009469853725),(1074,76472970792326687394119834),(1076,1950085030084952078),(1077,138551150141612),(1080,873796744135131270),(1081,8966135548799832473746),(1082,114852675792886373519163437),(1083,118211594076294),(1085,1094498968963571890),(1088,8929061901821495361670),(1089,15369437304),(1090,1878064824006098994),(1092,11437499272096421175334),(1096,1139547611231699154),(1097,100615448510550),(1099,117659959222411),(1100,824243403734728790),(1102,4722722300228710776849),(1103,981847947598389338),(1104,13651113095330943262770),(1105,9335174031210079281335),(1106,12322888959833724805134),(1107,139102986395821),(1108,133055739748507),(1109,9335169527061367193780),(1110,12322906976431257542726),(1111,76473487157030168680571050),(1112,995415378779332754),(1113,73147945028910507017592978),(1114,120410617364618),(1115,9187577545776107536564),(1116,968374534997622918),(1117,8744783630964809621698),(1119,73146948904731627220058258),(1122,1139547611231781052),(1123,1139513522210095274),(1124,1121526063547621552),(1126,1026941675816779970),(1128,12765628834750780792858),(1133,986403780873633931),(1134,1049457474863251650),(1135,136347495292943),(1137,1121514518809747640),(1139,120960977617100),(1140,9298276039463032750258),(1143,13208386729564038815782),(1144,981886983415644295),(1145,74055635513298410416554126),(1146,138546787311687),(1147,8929206034601757261958),(1148,1878064824006230066),(1149,14496276561),(1150,1139544860908798132),(1151,1116991675178483832),(1154,13355924648408021327914),(1155,11807033199945849471023),(1156,9298276039460415529129),(1157,13651113095330339184727),(1158,1094477526137757873),(1160,124806650757288),(1161,8412557571359201657000),(1163,1135041812513841332),(1165,133605830647955),(1166,1099011914909573335),(1168,1094477526137757831),(1170,2332742055024220950795652145274959),(1171,968375087236694151),(1172,76472970648196653763477643),(1174,98967590600782),(1175,100060793004071),(1176,284758551638698843234070356047),(1177,98967590600806),(1178,1116992771199459367),(1180,1914089222441812010),(1181,792372905794208221731897073678),(1182,8966135553199758000274),(1185,108816532174561988472799270),(1186,1139547609419653304),(1187,13208332681419566997542),(1188,13087326310),(1190,108203104088588605979025455),(1192,1116994970222714923),(1195,119852807610383),(1197,981834202629136455),(1201,119853613015067),(1202,7158178974346951868550),(1203,117655865180249),(1205,76471716269583697118838918),(1206,842258351731556380),(1210,111829881547431942942285874),(1211,118761685926071),(1213,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577036,get4 s2577036 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577036 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248442b86830b1d 0xec43d687c507b2 0x52c1cf85cf037a 0xbcc20e88f50a52) (w 0xf5e1cd838d096e 0x107430f80570a51 0x1d9c1ca83d707b3 0x3b417f80ef06ea)) (q (w 0xfbc1e58361060a 0x3b41ba407780ee 0x1dc0be829b0efa 0x3be20e861e81db) (w 0x1de03b80ed0691 0x154403b83030691 0x28403b83030792 0x20c11f82a680ef))) (q (q (w 0xa9e3b883a281db 0x9f4076836f07f2 0x179a076c39501de 0x128420e80350072) (w 0x196401985e6806b 0x54c01a8465083a 0x6f415e893d0f5a 0xe6c00e831f01da)) (q (w 0x9ac3d983cb071a 0x8d414080a100ee 0x60405084b704d6 0x1962019c07706ea) (w 0x20940194035883a 0x26403b834300ee 0xd14050807706ea 0xe5c1d1403380ee)))) (q (q (q (w 0xc4a01cc0d30212 0x24404680998492 0x1bb40a5817281db 0x5ce2f386590a52) (w 0x6f6015802504c1 0x274057841d02e5 0x2620b9c1bd0176 0x5cc3ba80c902ee)) (q (w 0x71415580ed07b2 0xf2c25b801d0072 0xa6c1bc83f307f2 0x604019876d060a) (w 0xce03b80a106ea 0xcbc0b9c4b70f65 0xfca0bbc3c7066a 0x5dc17f817d0152))) (q (q (w 0xcc0bbc3c701ca 0x239a03bc0a100ee 0xd24117839d0fd2 0x92635b817d119a) (w 0x9f613383c30c51 0xfe41fb83790299 0x2428a8876829b 0x11d4227893a8503)) (q (w 0xbe20f802e8557 0x22ca189c7c90515 0x5b403643959242 0xe5e1cc834880db) (w 0xf2616483c38816 0x23c05383950345 0xf5e1528286872b 0xaca1edc5ab1055))))) (q (q (q (q (w 0x13041c043e5854a 0x57440e842487d3 0x180c1a584b287e3 0x99c1ec81ce87ff) (w 0x74329865905c2 0xe940c08375107e 0xbfc1c682f30066 0xb8220ac0ef04da)) (q (w 0x52c0e783b103fe 0xe9400e852907b2 0x3bc18182f30066 0x194c182817904c6) (w 0xdd43b3841511ea 0x9b417f838d0302 0x3ec21b4179883a 0xdb412887f1096a))) (q (q (w 0xa943fb88ac81f7 0xd241dc82e10526 0x60427783f30492 0x3bc11f8179074a) (w 0xd41cd834b071a 0xb82128c26d0066 0xd2418f876d124a 0xd2c128836f073a)) (q (w 0x3bc287839b006a 0xe940c08375071a 0xd60bc826d0066 0x14446686c10691) (w 0xe9428780ef8fae 0x9b40bc80350066 0x1792019c18106ea 0x107c32d4035883e)))) (q (q (q (w 0x60620f865682f3 0x11fa128c41f11fd 0x107c2b5426d883e 0x128446842e1814a) (w 0x180c3b3818086eb 0x17ac3b381d0871b 0x28605081788737 0x107c32885ff0ecd)) (q (w 0x4c00b826c8763 0x12dc168426d801a 0x152c04185cc85a3 0x201c1d843d9883e) (w 0xe6c179878f0712 0x1b9c16880a1071a 0x8cc473822305f2 0xcc167822f0592))) (q (q (w 0xcbc414422f8606 0x1e3c18f8216859f 0xa9424783890dbe 0x88c133881b100e) (w 0x1d8c1d886e7059e 0x9b40e882f30066 0x36c12842d18302 0x1f5220ac0dd01ae)) (q (w 0x107c2e64417866e 0x105420b82d08833 0xb46050822f0066 0x741b6813b1209) (w 0xd2c24986810e76 0x99c40d81cf047e 0x342f785f31292 0xbcc1cd8767071a)))))) (q (q (q (q (q (w 0x4ee16882ff0142 0x18fc10b86e11035 0x18cc18f8267054a 0x185435f86250c82) (w 0xbcc01982cf0276 0xb4417f80a1045e 0x73e0d882028277 0x17221c6c5450b8e)) (q (w 0xe341a58547039e 0xe9c1d58153099e 0x125c24784750e32 0x68c2de41cf828a) (w 0x24b429d81030106 0x68c2e3438d80fe 0x24cc2a281030106 0xd8c03f838d1036))) (q (q (w 0x80a0e7c2a5039e 0xd8e0d880eb08e2 0xe040db81250699 0x113c39d8203027e) (w 0xea426c84d508ea 0xd8c2df84cf02a6 0x99c07a834b00ae 0x189c28c86290b06)) (q (w 0x73c30783f10a7a 0x51400e803307f6 0xd2c47c848e836f 0x1844310863706a2) (w 0x207c0ea807f0ebe 0x163408181830346 0x4c411884cf02a6 0x255c1cf85c08307)))) (q (q (q (w 0x7fc0fe41cf8a7e 0x51400e81cf071b 0x78409881b70306 0x8941f580a304e2) (w 0x6d41dc83ef0462 0xe4419b873d0822 0xb4417f813b0066 0x8fc179822f0142)) (q (w 0x7fc22b85d4839f 0x186429d85bd0362 0x7430985e90c22 0x5740ff86208737) (w 0x60c0e7839a83ff 0x4c40db81ff07ba 0x9c41dc83ef03c2 0xfac05182f30142))) (q (q (w 0xe4439e8411036a 0x4ec19b8231044a 0x8bc16882ff0066 0x60c1c686348307) (w 0x7840518131036e 0x10441dc83eb07de 0xcdc1c881b50e7a 0x4ec118822504e2)) (q (w 0x28411782f30066 0x1732050c2d105fe 0x19c435283e7061e 0x52c29340a385e6) (w 0x60e1f382030277 0x11bc18786b909c6 0x102c1dc82f30146 0x74019841103c2))))) (q (q (q (q (w 0xe9403b84190ffe 0x14c14240a38142 0x27438981df0092 0x54c1db829d0566) (w 0x8d41b784a10146 0x1f140e88267096e 0x8bc0fe8107021a 0xdf4069841504da)) (q (w 0x1dc0c0873d04ba 0x2842088347074a 0x13a40c140498066 0x1f143ff804908e6) (w 0xee439e82f303fa 0xdbc20881e10816 0xdf4083810d01a6 0xe9403b825d003a))) (q (q (w 0x7f2024c0330142 0x88c43d842b03aa 0x1cf411783070092 0x34c25b80330822) (w 0x2841d2807706fa 0x107c328404984ba 0xe9403b80490147 0x81401a40498142)) (q (w 0x514267890d02a6 0xd8c2a54107803a 0x107c46f81070832 0x28c00e82510212) (w 0x1241d181450262 0xcc39e841103c2 0xe9403b8181068e 0x8fc1cf40498142)))) (q (q (q (w 0x10640e882f30762 0x9b420a87630dce 0x4ec05083a500ee 0xe9403b88df0a96) (w 0x1dc09d41078142 0x88a0c1c0a1074a 0xd413182671002 0x113c35186910522)) (q (w 0x6de0e884970926 0x1ed401a83850445 0x6dc0b1829d0f5a 0x60c25b80a3047e) (w 0x74417988df020e 0x1d8c37383890302 0x105401980490722 0x2841d2807704da))) (q (q (w 0x1261a1841f003a 0x1fda050c6c904b1 0x41e15284ed0696 0xa94145850d042d) (w 0xd2c1864183847e 0x101415341b784ce 0x1b941f983d3039f 0x124019831f013e)) (q (w 0x1f5c41188dd0692 0x5c20eac3090092 0x99c18f81950e1e 0x177c46681b101d6) (w 0x7542db85350bc2 0x1a7400e87d70456 0x124175807f0066 0x5740eac2eb0122))))))) (q (q (q (q (q (q (w 0x22fa0ffc3a50092 0x81647183f30812 0xc7c102827b0831 0x8ac11688cd016e) (w 0x1f5c46e80910112 0x741d2804905d6 0x23ec14642058066 0x113436f848711a2)) (q (w 0x2342117c267088e 0x7ec3558411063e 0x80c212846b0726 0x1c542df81f10216) (w 0x46c08a80eb0e9a 0x8bc09f81410222 0x14640d3814b00ae 0x188c31486270dca))) (q (q (w 0xcc0ff82050dce 0xa94109829d0092 0x7520ffc01d0552 0x7fc2ae82050092) (w 0x75615283a5053a 0x7540ffc3cf0bdd 0xfca0eac2a50092 0x9b4102422f91ba)) (q (w 0x81637382e1006a 0x1df446683ed039d 0xf4c024817d0dca 0x22dc0e7c03307a2) (w 0x97602480330dca 0x1ac41a283ed04c1 0x104420680250056 0x22641c981fb00ba)))) (q (q (q (w 0x9740858929084a 0x17bc0ae86e509ee 0x9601980490c4a 0x2441e781cf045d) (w 0x9412ec04905d6 0xa940ea809d040a 0x107c46f4025853a 0x64c22d86a30522)) (q (w 0x1eb420c87ff07b2 0x99c0a9809f006a 0x7425b8181076e 0x1b9c051823f063e) (w 0xcc3fa88cd007e 0xc2413684150092 0xa74012807702f2 0x1ac1e2807c8327))) (q (q (w 0xcd41e682d5076a 0xb5c184817280d7 0x5e403588cd080a 0x105401981930092) (w 0xa74012807704da 0x1b9c01f839680d7 0x1dc0bc819300d6 0x960248309004a)) (q (w 0xc541a4827911cd 0x1240198223065e 0x1f6197824880d7 0x5f4466838b0691) (w 0xd9c0f880fa82e7 0x1a8c3408203114a 0xea426c84d508ea 0x2ec05a81d702a6))))) (q (q (q (q (w 0x4844ab823f0696 0x18d40768145037a 0x5400e88330c42 0x42c12e83a30132) (w 0xf4c0e78409080a 0xde41f986370772 0x157c0b986b1068a 0x69c03e85870c62)) (q (w 0x1241ee817d0dca 0x9403580770066 0x1f7c2f94015853a 0xa7401980150432) (w 0xfa410b4015804a 0x17cc4a482670696 0x1ac4197800d0c06 0xde41d08349063e))) (q (q (w 0xe5a012c38906be 0x5403b8025108a 0x1332012c0330092 0x41c30140b587a2) (w 0x17fc0ff807d0be6 0x102c1dc8361119a 0x2d403b83490526 0x3ee133830c80fb)) (q (w 0x17fc2f981b70c05 0x1a40408620820f 0xb040a9809d04ba 0x21840eb81db00f2) (w 0x7c408d85d90e2a 0x80c09f86910282 0x157c31889570a7e 0x11d422780fb0be2)))) (q (q (q (w 0x541a583a709b2 0xcbc18f8077074a 0x1a601984090772 0x80c1d587110de1) (w 0x128c24e847509a6 0x1a431a8267042e 0xcbc18f8077002a 0x1a601984090772)) (q (w 0x2741d587ed02fd 0x1e60eb81db02a6 0x79c19384990405 0x159c31b80790bc2) (w 0x1c1c419812100d2 0x1df41d181450212 0xfe40d3801d020e 0xc7c05a8077002a))) (q (q (w 0x10241b083b9065e 0xcc024802500fa 0x180a034c04907e6 0x7fc11f84ad0696) (w 0xee41f686e50bfe 0xffc0ff407d86de 0xcbc35885f30bfe 0xde403e840b063e)) (q (w 0x94034836f06ba 0x54024803300ee 0xd3413b8182804b 0x94412a80f50dce) (w 0x7ec0fc88a9016e 0x54c0bd840d03be 0x2fc08881150712 0xe9c3df8381075a)))))) (q (q (q (q (q (w 0x27c00e834b006a 0x105c20a83fb0146 0x127c39d8033074a 0x99c10b849d09a6) (w 0xc7c00a80250302 0x102a034c0250446 0x1a41e1407d8732 0x1b9a034c0330092)) (q (w 0xa6c16684ed0fae 0xd2446686a30526 0xc341d3831f09aa 0x28c0c082670696) (w 0x12411180690772 0x9420a826d002a 0x2334166807c80d3 0xc24197806b0692))) (q (q (w 0x9420a826d00d2 0x118a034c0330092 0xe2420782e104ce 0xa0c3fa83cd0446) (w 0x1a40bc8033066a 0x88a035c0250302 0x233418f832f013e 0x1054136801d00d6)) (q (w 0xd40198049004a 0x8fc0504035804a 0x1f0c37384ed07b2 0xa0c1e682410446) (w 0x541a488cd0526 0xcc024841504da 0x604051806902f2 0x1ae01a84b7004a)))) (q (q (q (w 0xf643d687450579 0x99c373823f107a 0xcbc19a8223007e 0x12dc01a806b063e) (w 0x5e401980150302 0x5601280a300d2 0x2332012c8450745 0x1cc05d403589f2)) (q (w 0x3c004805d0eea 0x17ac01a4069810e 0x74402480330c2a 0x23341e887cd002a) (w 0x17ac30a81d10692 0xd60198049002a 0x24b42ea812b115d 0x69c08483d308ae))) (q (q (w 0x16f400e86e507e6 0x9420f85e90c26 0x18643588379068a 0x74403b83a5006a) (w 0xcc30a80490bd6 0x23c2035c0150c2e 0x26415281bd00f2 0x1a4160825d0c1e)) (q (w 0xee4204812b01da 0x42c40c83f3125a 0xc7c03b83a500d6 0x941978611066a) (w 0x17ac3588379068a 0x540e880350c2a 0x205a00ac0330092 0x2ac494403384a6))))) (q (q (q (q (w 0x126152817e806b 0x2012035c2a504b1 0xaec01f84b704d6 0xde449683930fd6) (w 0x18542f586e90472 0x29437d40738216 0x7840fd855b0baa 0xa944bb860e80ef)) (q (w 0x1dc4964079853a 0xee41fb840d0382 0xb9421980790652 0x102c1bc86cc80ef) (w 0xd5c28b407987e6 0xea40a987dd034e 0x1dc30880790772 0x168c1a5831709a6))) (q (q (w 0x185c30a85eb0c32 0xe4c039861b0216 0x540858847125a 0xb6c176860e80e7) (w 0xd9c16f823700fe 0xfcc1fb836f034e 0xee414e8317085a 0x185c0af83a9075a)) (q (w 0x1cc2de831709a6 0x101c1ed4077802a 0x1e340e440798712 0xc54473837b04f2) (w 0x10440f081fb125a 0x1754174874100f2 0xca414e83d300ee 0x186c03980150772)))) (q (q (q (w 0x8dc497803680f3 0x186c30b880b0b46 0x1e430882a50c1e 0x541dc832907a2) (w 0x175a03cc0730c36 0x4f401b80210086 0x44449780d1070e 0x1e4204882b0b46)) (q (w 0xf4c1d4816102ae 0x15fc2f486130772 0x1d0418b84d30c2e 0x5418586b505d2) (w 0x1dc2ea80730b7a 0x24bc2d140778c36 0x1dc1f9836f06d2 0x1cc18b842d0c2e))) (q (q (w 0xf1c3a54077802a 0xd2c03b407380e6 0x185c25b80730c36 0x6fc29d40738c32) (w 0x1e622e82e480ef 0xa3203ec1fb03d5 0x2214174408184fa 0x27e00a81c88133)) (q (w 0xc2a050c6a30615 0x1e40c840a38e76 0x1840b2407981d6 0x2d60c7894280c3) (w 0x146402b814b0281 0x183c07582e5089e 0x542d285bf0c4e 0x12dc0c5823c81db)))))))) (q (q (q (q (q (q (q (w 0xaca07ac16b01b2 0x16f42e482a504ce 0x95c3c740fb8b82 0x42605084ec820f) (w 0xbda095c1e7013d 0x58a0b2c23f06ca 0xbfc028416b8e6e 0xc942b341738fb2)) (q (w 0x28c1c341798cb2 0x5ee0d985e48147 0x14920bfc01505d1 0x1d1445a41818296) (w 0x20e2058c00f0162 0x1d3c2c482a501f2 0xba418b87190922 0x3240cc807f02a6))) (q (q (w 0x224c0b7816d08f6 0xb9207cc0b7002a 0x25d4307418390d2 0x184430d86190c2e) (w 0xafc16483f68317 0x8fc0354193922e 0x1f619b807c80d7 0xea07cc08d01f1)) (q (w 0x18da01dc10f04be 0x159a087c6391142 0xcec2d341b79142 0x16c42d285af0b5a) (w 0x14840b28518837b 0x5943348288839f 0x15740a582dc82cb 0x62c0e781650c5e)))) (q (q (q (w 0x6f418b849109a6 0x54009823511b6 0x1fc0a9830305e6 0xde40b681930156) (w 0x1be40d580f90122 0x5960b7819902ce 0xfdc396839d0691 0x59c0b781ab02ca)) (q (w 0x78404f41658332 0x15c0e7416783b6 0x134c227813f0316 0x129c0de831705ca) (w 0x5140b3811103a6 0x42c00a82f30076 0x2ac0b2803506f6 0x5bc0a986f90122))) (q (q (w 0x1c0cd819900fe 0x5417b403b81f2 0xeac152810e81f3 0x5961a88610821f) (w 0x25120b3c2cd0581 0x7d4285416d8606 0x41427b86a68327 0xee01d81a28333)) (q (w 0x19b20cdc0150065 0x16120dec06d025a 0x1e2c09681991222 0x4b60c3810502de) (w 0x31c065821b0f59 0x1b40de811e8197 0x4b43a9406d801e 0x4b60b781a1034a))))) (q (q (q (q (w 0x1b6004806d095d 0x1f520ccc0d9115d 0x1d8c46641bd8666 0xec0cf41cf865e) (w 0x7460a585228077 0x74e07881c30075 0x25b20eac2f9056d 0xc9402341d78156)) (q (w 0x7ae20d876e808f 0x1f5a0a7c41f029d 0x5f427741f9879e 0xe608680388407) (w 0x142086c21b0299 0x541044051879e 0x2ce059857c829b 0xda2045c08b0501))) (q (q (w 0x7b443a420586aa 0x41c45d831a83db 0xab40e74107865e 0x88e15681f8839f) (w 0x8de19183210881 0x204147895b0c41 0x8e6070803a8103 0x26438c810f0cd1)) (q (w 0x14d40df85e4821f 0x5ee0bd85b684a3 0x1e62a280790a65 0x4d639c81350fd5) (w 0x1bb42ab81f50bcd 0x23340da876284ab 0x1d9c1fc42578d7e 0x97e0d3840284bb)))) (q (q (q (w 0x1a62130c921095d 0x24c40394263802a 0x181c30181ff0bfe 0xf5a039c36f0be6) (w 0x54185426d802a 0x231403980a884f3 0xc7c19781310266 0x9e2039c0db10ba)) (q (w 0x69c0cd40a98d02 0x1ce039814507f2 0xa32099c1450335 0x1564358414584ce) (w 0xf1c3d5427b8ac6 0xa060f3855a84fb 0x4aa141c1190c31 0x6c429f42858296))) (q (q (w 0x34079803a8513 0x36c069876707de 0xf5c36e809881a7 0x1df44644099854a) (w 0x17ba145c3350d62 0x17cc1e786070132 0xee406980730516 0xcbc1ea8393101e)) (q (w 0x5406d88a7063e 0x2482039c1fb00fa 0x4bc06588c50ed2 0x1cc346804f00da) (w 0x6fc295404f83f6 0x2661d2850e80e7 0x6bc4288113084d 0x16406840cb8352)))))) (q (q (q (q (q (w 0x2140cb4059822e 0x9cc13b8380810b 0x5f40c382ca81a7 0x44e39c844304fa) (w 0x4d439c88a303f9 0xd2c2ef4117858e 0x464345412f8bc2 0xc5c1bf86ca82fb)) (q (w 0x8fc050829101a2 0x44e09a8112830f 0x2414022824308f1 0x34c12682a90542) (w 0x1a641a588d10522 0x1cec3518267028a 0x11617b84a10616 0x18c4321890b0c45))) (q (q (w 0xba20cbc35906a6 0x25d4291410f821e 0x4b20fec51b0a42 0x1eb449e807500e2) (w 0x7ac295407182de 0x19c0fc407380e6 0x1d63a1818280cf 0x4f20c1c20100c5)) (q (w 0x79409185e30472 0x16c40a381c90b62 0x4f600a830b0d6a 0xce0a481bb0065) (w 0x1d20ddc01506ad 0x190c2f181190306 0x5401982e50866 0x196c0d885cb027a)))) (q (q (q (w 0x69c2d88655037e 0x1d0c0a040338a92 0x16c400a82e5089e 0x69c019803b01c2) (w 0x6fc32d81b10b96 0xce2d881810a92 0x11d401986ff0a49 0xce00a85b105ca)) (q (w 0x1d60df82f5005d 0xeb209ec32f0635 0x108421f815b0546 0xe3c1a684c5098e) (w 0x8409480ff02b7 0x50c19c824f0086 0x1a04172844f11de 0x9d417487190616))) (q (q (w 0x14aa021c34b0146 0x151c29d8119008e 0x7a41628400808f 0x7b41d4815906e2) (w 0x138c27884d307c2 0xeec12983170652 0xd2c421854d0836 0x150c29b852d0066)) (q (w 0x152c2a282710a72 0x18c08c801c8253 0x106c0f681b303d2 0x150417183e10202) (w 0x14e43b18129074a 0x10cc17982fd0a86 0x94c27884e305ca 0x152c2a385350836))))) (q (q (q (q (w 0x11c00e414385fe 0x50c1dc891d0a7e 0x14d409484b70a9a 0x150c29c87630a8e) (w 0x11e17982ff05fa 0xedc17381a10ffd 0x38c1718153034e 0xee400a81e105e6)) (q (w 0xe4412b84110a62 0x14d409480470d62 0x151c3b182fd05e6 0xbe417f854b096e) (w 0x982023c5430a72 0x1ffc0d387ad05ce 0x95c1dc801505c6 0xbf417986b11086))) (q (q (w 0xbfc2a584b70ec6 0x11c2a1853905f2 0x50e48485528253 0xd2c1d4815304bd) (w 0x134c0d381430066 0x151c2a2831705c6 0x50e2a5854d0836 0x106c0a187ff05c5)) (q (w 0x11c179854b0a9a 0x1e20a1c2ff0252 0xecc0a985310ffe 0xee41dd80330f86) (w 0x4a42a6841b0286 0xbfc2a584b7008e 0x1e60a58508808f 0x94c23580cf0412)))) (q (q (q (w 0x15342a5841b0a62 0x23341578066819f 0xa6c07740678692 0x11c29c85430fb2) (w 0xe40e24129819e 0xfc1e587a50122 0x143c14d83f304ba 0x4a4028822906f2)) (q (w 0x33c02385390a86 0x14605088ac8073 0xe4033832f007d 0x28602385390a86) (w 0x142400a80570089 0x14c42a085370a5a 0x14fc18f85450066 0xcbc05085470a76))) (q (q (w 0x14e42a18047119a 0x8ac11140cf8072 0x7e2094c047019e 0x50e02380cf0456) (w 0x53c1c0812502b5 0x8ec12183230082 0x121423a84d30e76 0xc5c18580510d32)) (q (w 0x99c1a580a305ca 0x8dc26e834e8083 0x1a6402084d30476 0x50c14e831700a2) (w 0x4a429f85470696 0xa4c284852b002a 0xb0c19a83490a76 0x14dc2968545019e))))))) (q (q (q (q (q (q (w 0x11c01c83fb0a82 0x17201cc0a10066 0x4dc0e64027804e 0xca020c15f1112) (w 0xbd431d404790f6 0x91c12c82a50a7e 0x33e19783188143 0x1ada092c3a51155)) (q (w 0x23a40194129865e 0x50e00a82e4826f 0xe0434c83fd0651 0x54133830b0e76) (w 0x5460a88580829f 0x82a0acc2b50065 0xe940ba415b802a 0x6061d282c082eb))) (q (q (w 0xf8a0c1c3c70065 0xac401941c5802a 0x7ae1d282be8393 0xca0f6c3af0065) (w 0x54103416f82de 0x8261d28688840f 0x1dfa105c3a50d2d 0x1eb40194223874a)) (q (w 0x8e600a82de846f 0xca11dc7850065 0x5412942418482 0x94e00a82e2849b) (w 0xca12bc015062d 0x141c019425984d6 0x97e198803284bb 0xca135c3a51051)))) (q (q (q (w 0xe9441142718ade 0x9d600a850484e7 0xa7a13bc3a51101 0x228c019427d874a) (w 0x80e1d282028517 0xca201bc015006d 0x1b6c019428d802a 0xa6e1d283d4851f)) (q (w 0xca14ec7c30065 0xe94479429f918a 0xa8e40680328543 0x38a153c8730065) (w 0x1f8c01940e3802a 0xabe00a83388553 0xcf2158c0150dfd 0x5419f42b3802a))) (q (q (w 0xade00a889c856b 0x37a15dc0150681 0xe9405940df874a 0xaf625780328167) (w 0x6f20b4c1690065 0xe9447b41bd874a 0xb0648d8032857f 0x34201fc03f0065)) (q (w 0x5414340d1802a 0x1ee03d8032850f 0x209a161c3a5082d 0xe9416742c5874a) (w 0xaae00a82aa858f 0xca164c8050065 0x39401942cb9122 0x5de0bb803281cb))))) (q (q (q (q (w 0x241a167c0150d29 0x5405142d1802a 0x3d607a80328147 0x6aa084c0150211) (w 0xe940c541ab874a 0x41e1d281068317 0x204a096c12d0065 0xe9441a42d5874a)) (q (w 0x1b6036803285b7 0x6620b3c3a502cd 0x4d40194199874a 0x76600a81d8826b) (w 0x162130c2610065 0x540224059802a 0x61e00a8186808b 0x43e1d28015021d))) (q (q (w 0xca0cbc3a5032d 0x45c01941138226 0x1c60388032822f 0xca021c0150085) (w 0x54028403380ce 0x1460f381d8802b 0x19e192837501f1 0x15d216fc1b103b1)) (q (w 0x7840ec42e19172 0x9e41a5893885c7 0xaa625b82a885cb 0x95a174c4db01d1) (w 0xc62176c8390922 0x94a153c2a70582 0x16c21042c18366 0x16404282070196)))) (q (q (q (w 0x194449a85e50e3a 0x191c2ca86570c3a 0x113c23a818d0c12 0x233202cc14308ba) (w 0x3b402c82c105e6 0x5640c6801d01b6 0x78412f84b7054e 0x229c03d84fd0772)) (q (w 0xe4c1978411031a 0xde413f83a280b3 0xccc072813109ea 0x16409a8183053e) (w 0xaca02cc39301b6 0x38c0e8405b80ae 0x27a03dc15f029a 0x1ec042c5130296))) (q (q (w 0x7840a18475003a 0xe4c1978411114e 0x7ec092405980b2 0x9ec209407b81b2) (w 0x156c02885d48197 0x12ec05a80e8824b 0x6bc21d842909b6 0x4e402240b58352)) (q (w 0xc7c2ea801d120a 0x66c0ec81e10822 0x15dc2f085d9016a 0x4841fd85db0ba2) (w 0x95c269842d0726 0x11602c82790e76 0x3ac098c1490e8d 0x66c00e80eb040a)))))) (q (q (q (q (q (w 0x97e12b842d0242 0x97c05a818f0409 0xee41d480c102ae 0xfec02281fb081a) (w 0x134c21683930242 0x744157404584ae 0x7407581990222 0x634022834b025e)) (q (w 0x5ec171404587ba 0x1ee1c9829b00f6 0x1512060c1bb0a41 0x11400e80c10362) (w 0xaea022c18d00f6 0x1ee4b1856503ce 0x2fc318889f0169 0x1cfc0e681b3014a))) (q (q (w 0x4841fd81e7059e 0x50c219847502be 0x1ec12b84d3085a 0x159a052c059008a) (w 0xee40db40bf8696 0x2d2060c393081a 0x7840ec81b3017e 0x2942a785610182)) (q (w 0x95c21684d300f6 0x4841fd804502be 0x5dc09a404580b2 0x1ec39081d880f7) (w 0xb640ca407b808a 0x74076845d01d6 0x98c01f814304a6 0x182c39a85eb08ee)))) (q (q (q (w 0x4c00b85f30c06 0xa7c02c818d001a 0xee4208831f008a 0xe4c03d81e1081a) (w 0x2960dd852680b3 0x7141b781330745 0xee412b8671014a 0xb4c02c877d003a)) (q (w 0xa7c06d8411081a 0x1141c9807b03c2 0x784022829f0e42 0x82a022c39300f6) (w 0x134c12b405987de 0x29603f824680f7 0x1afa05fc1bf0375 0x53c30a40c1865e))) (q (q (w 0xa9422989330696 0x37406d84250c66 0xd6c1b0829d01ae 0x75411141218c82) (w 0xd7411982310c92 0x158c19281f5065a 0x37406b84530242 0xd8414e863301b6)) (q (w 0x6fc441412186b6 0x4ce2a181d9034e 0xd84090840d03c2 0x32c325412186be) (w 0x8b40f081e903ce 0x200a065c35f06c2 0x36c06b80dd0296 0x17740658132826b))))) (q (q (q (q (w 0x4d403740cb8242 0x26c32485c5003a 0x4d416e409b8196 0x36c06b80c108a6) (w 0x7404d856301ba 0x3060d3819e8137 0x8d2065c181007d 0x26c35840d78136)) (q (w 0x37604d876281b7 0x1d9a090c09b0ef9 0x26c00541338136 0x4d604d82fa8017) (w 0x21920a7c09b04e1 0x26c466417b8136 0x63e04d89128303 0x3ba016c09b0059))) (q (q (w 0x26c01a40ef8136 0x43604d810c806b 0x420b9c09b02e5 0x26c08340118136) (w 0x66604d81ce820f 0xea019c09b0065 0x26e06c81c1005a 0x84400e81190145)) (q (w 0xdb20cfc5d1042a 0x85410780eb0152 0xeb20dbc59f0bfa 0x1a8c13c407b80f6) (w 0x28c08887488383 0x854108819f02de 0x71630081b70b72 0xbcc18f83130bd1)))) (q (q (q (w 0x1254250816b042e 0x84410780f9090e 0x42bc85f50442 0x17b410f82130006) (w 0x1802000c1c50be2 0x6d409a4003833e 0x98209ac1830226 0x19bc179802f034e)) (q (w 0xa3c11b83490c12 0x5a425b8121007e 0x410681c502de 0xbe00181b70b72) (w 0xfc09b81210fb1 0x5bc25b80f504ba 0x834000802f0006 0x60e281b70b72))) (q (q (w 0x4109821500f5 0xbe0e082908007 0x10b41b680910d1d 0x83c001825702a6) (w 0x6dc2dc85fd042a 0xdbc1f986088007 0x58c33182f307be 0x95c24a83b9085a)) (q (w 0x85410780f9051a 0x17b42fe80010426 0xfc09a40018006 0x1ee0e9800a8007) (w 0x1ea09ac3c502e9 0x17c0ad407b8136 0x1a8c13380150522 0x560a1847504f2))))))))) (q (q (q (q (q (q (q (w 0x2f406189470b15 0x2c0c788c680bf 0x2f60d882b08017 0x30e14782a3038d) (w 0x120adc0010e2d 0x422040058002 0x196000806482c7 0x11aa000c0010085)) (q (w 0x62402c4043849a 0x32e06588b080b3 0x6620b4c2b902e5 0x4a4083416b8252) (w 0x5ce0a584c2820f 0x197a054c0a911dd 0xb920c4c54d037e 0x7bc23e40018002))) (q (q (w 0xba0ccc09d056a 0x12dc09b402f847e 0xb5c0ea81fe826f 0xb6c178419f844a) (w 0x1d7406b41b785de 0x6c40ca40d78db2 0xda0e0c07f08aa 0xb7a00fc01f0042)) (q (w 0xbb40b2402183d2 0x7160df82ce82cb 0x15aa028c0510aa9 0x12a4051412b8256) (w 0x137c07481cb0706 0x78c0f284290992 0x2a2051c25709a6 0x66c05180ff01ee)))) (q (q (q (w 0x18ea051c34b03b2 0xba074c65100d6 0xc0404c40f784ce 0x60c0a7822e838f) (w 0xc44329414f82b2 0x73e1e0861c8397 0x177c2ec806b0ba9 0x6660cc831c83a3)) (q (w 0x55614781550595 0x14d2039c0730ad5 0x10427341d38362 0x7a423a845d0866) (w 0x10ec0b082e88083 0x80444441d582b6 0x57c07180eb02fa 0x57c08c81cb01c7))) (q (q (w 0x6f40b588e682bf 0xb3c285416b865e 0x11ac0d981bb0a26 0xb420e5c01d049a) (w 0x934235856b03ce 0x63400e81cb0bca 0x78e0ab81f68397 0x78a0f2c43d06ed)) (q (w 0x66c0c881270292 0x49e0a1845d03b2 0x78e08a81470d15 0x66c09381f10261) (w 0xfec09780b503b2 0x3ac2ed857707ba 0x78c12b84d3085a 0x177c0e58143089e))))) (q (q (q (q (w 0x53c00140b58bc2 0x113c07185468007 0x38e0d8814308ba 0x148205ac0b50039) (w 0x222400e82b101d6 0x50c22e824d08d6 0xbfc3724127816a 0x740718544829f)) (q (w 0x2d605a81270362 0x5dc14783c502a9 0x72c0c684b7016a 0x66c0f98130816b) (w 0x10b4126846b040e 0x6bc3a3412784ae 0x3ac0f181270352 0x178409785df0bce))) (q (q (w 0x50c22785770bb6 0x49e05a8257085a 0x10632680e30081 0x11ac093859d0a25) (w 0x1962071c01d049a 0x113c071815f0082 0x7405a814308ba 0x7cc0a480608083)) (q (w 0x81c0cd8191032a 0x50c22e824d08d6 0x7407581e303a6 0x176c2f085df0bce) (w 0x50c22780410aee 0x52c2944041816a 0x113c32c865302fa 0x7402080b50286)))) (q (q (q (w 0x84332850880c3 0x11ac020801d00c2 0x1ffc0284021849a 0x142a020c0210b6e) (w 0x11ac0df81c50376 0x52c09f4051849a 0x1752030c9510a4e 0x73c41c40b58506)) (q (w 0x259c1a840e38c22 0x284071823f01d2 0x38e19781168143 0x9f2061c1050185) (w 0x22c0db82bf0062 0xdac2ef40318122 0xde4101408b8baa 0x4840c08169065e))) (q (q (w 0x151a074c2ff055a 0x4162f08567038a 0x45e29182850acd 0x49e28b82850ab5) (w 0x79c16786870399 0x46409381730a16 0x113c126846b022e 0x182097c1430866)) (q (w 0x2fc28b406191be 0xa0415a41318a76 0x239a05ac0b508c2 0x46415b413f837a) (w 0x1ea429a850903c2 0x9ac0ae82cd00ea 0xcbc09f810502d6 0x11ac00e8131037a)))))) (q (q (q (q (q (w 0x6fc03c4131849a 0x4c412a81d9013e 0x52c0954079803a 0x1794293801d0257) (w 0x1dc092407980f2 0x144c12882b080ef 0x178402b80f6824b 0x175428985d90bbe)) (q (w 0x4640b9850881ef 0x49c08b805180a2 0x74018815d01ee 0x1e40a1844f0082) (w 0x179409585268083 0x592020c01d0082 0x5203cc0f9092a 0x178413a823f012e))) (q (q (w 0x17642ef81d10a6a 0x5607c84950a26 0x144204bc0a30acd 0x15540f3809f0296) (w 0x28e00e80210b6e 0xfdc3ee818501bd 0x16415040df8216 0x158404b856480b3)) (q (w 0x1cec126846b059e 0x1fc03c409784f2 0x3de06f81a305e6 0x10404880e904d1) (w 0x2e402c40e98146 0x7ac0bd81b5016e 0x92418183050266 0x29202cc041065e)))) (q (q (q (w 0x37c11f812f05e6 0x69c29085170a26 0x95404f81d90296 0x1a4074815d00b2) (w 0x10407c84950146 0x2d42ea4059803a 0x1fc097801480d3 0xc40ae82f300f2)) (q (w 0x7402c80690146 0x69c04b8014814b 0x1a402f80a501be 0x9e434083dd07f6) (w 0x164051803102ba 0x22a00ac041003a 0xee41fa836f025e 0x1fc0d08153021e))) (q (q (w 0x3dc17980e100f2 0x9540ec81a701be 0x164018815d002a 0x10400e82790d02) (w 0x14408240158146 0x113c030812500ee 0x74126814308d6 0x12dc12c82c88063)) (q (w 0xaa4001818311fa 0xe0518031002a 0x10612a80850039 0x5405184b701c6) (w 0x147403140518062 0x51c0a584330232 0x27c0a1811701fa 0x954028805983b2))))) (q (q (q (q (w 0x7401084b701c6 0x14600a80310146 0x16402880030081 0x95400a801d0042) (w 0x662001c0510006 0x4a430686030232 0x5c2e982190436 0x740018013001a)) (q (w 0x1ac03f8276802b 0x842dd88b902ba 0x3400b80f9092a 0x17cc2f585ff0026) (w 0x1562010c003002a 0xb2c301860d10c6 0x7400a85f30042 0x87401881430866))) (q (q (w 0xe00185d30436 0x2ac0014015815e 0xc605380028043 0xa020c1db0005) (w 0x77c001405183ba 0x17e0b7800280b3 0xa030c11d0005 0x8dc00140638dae)) (q (w 0x1ae11d800280d3 0xa03bc28b0005 0x63c00140799022 0xb60168002810b) (w 0xa045c29d0005 0xaf400140978166 0x2964b580028147 0xa053c1d70005)))) (q (q (q (w 0x1c4c00140ab8b1e 0x2ce1ca8002815f 0xa01ac0350005 0x2c400140b5847a) (w 0x2de07a80028163 0xa03ec07d0005 0xec00140b990aa 0x37e09680028077)) (q (w 0xa071c2d50005 0x1b400140e98f76 0x13e027800280db 0xa038c0710005) (w 0x26c00140f58e92 0x3de4b280028137 0xa03dc07b0005 0x2c00140fd8da6))) (q (q (w 0x17044bd85bc8007 0x19c2c0400b8b8e 0x8404e80a700c6 0x72418c40638062) (w 0xb742e740678656 0x173c0fa814c814f 0x2c2e441058aaa 0x10e02181048017)) (q (w 0x41611382df0a75 0x9b41f2826702f1 0x157c14487b68217 0x1284082810b0c7a) (w 0x4160a1847501f2 0x92c307858304c9 0x36c0248171050e 0x12607c84a1063e))))))) (q (q (q (q (q (q (w 0x45e0ab81a90321 0x4660ab81ad0321 0x34407f811503c9 0x5840ad40ff8566) (w 0x3fc1dd80e70752 0x95c26983bf01a2 0x25340758037049e 0xda073c2790d02)) (q (w 0x4040ea40018002 0x7c09c806f0336 0x95c216894d09a6 0x3ac08b8001022a) (w 0x1200fc14308ba 0x1a4c0ca81610046 0x50442980ff0366 0x11742278117003e))) (q (q (w 0x93c000811b0286 0xdc12b842d129a 0xb40d1400181d6 0x6e40f88206800b) (w 0x8e1c883a2803f 0x59c06d8731040d 0x141758093034e 0x1602780dd057e)) (q (w 0x96c07980d50355 0x21c405d402d8076 0x36408f403780ba 0x1be05780e302ea) (w 0x70201bc037015d 0xafc0a180eb08ba 0xafa049c2e108ee 0x47c02040af8122)))) (q (q (q (w 0x3660a581fc81ab 0x1514296834b0001 0xb12000c5410a8e 0x38a04bc0b1012e) (w 0x61c23b40b18096 0x36e2c0857502a2 0x2ea058c0b100dd 0x3c043805d80ba)) (q (w 0x1c1c0128180810f 0x53c115827306f2 0x652012c2ff01de 0x2c05e80ad815a) (w 0x5fc23a845d0e82 0x4f401287ff0286 0x444030805300fe 0x29405880e30176))) (q (q (w 0x14a2005c039003a 0x960dd81d90326 0xa640868061834e 0xbfc04c816903f2) (w 0x9204cc00b003a 0x7404c80a58ffe 0x2c405d400b8016 0x172005c00b012a)) (q (w 0xda02ec00f0112 0x2ba005c00b001e 0x24436a804d027a 0xf2007c45100ba) (w 0x4ea01bc2ff038e 0x50c01282ab037e 0x114402a800f006e 0x142007c0390122))))) (q (q (q (q (w 0x31c06280c105c6 0x4ca01bc00b01ee 0xdec08181210046 0x70c01d816d0dca) (w 0xb1c10483c88047 0x14f201ec0cf065e 0x1463168519017e 0x54c02ac0d9013d)) (q (w 0x12c020805903c2 0x144050807f0176 0x125426982c3007a 0xd401180f904ae) (w 0x1840164035803a 0x6fc293402d803a 0x9416e814b0a12 0x62412684e300e6))) (q (q (w 0x144025c025007b 0x3c01b8035005a 0x2c043801d0016 0x24003806e8017) (w 0x13c030400f8016 0x2ec014807b0076 0x21ac06a402d811a 0x249c0d281070ed2)) (q (w 0x240038027036e 0x23405d80290056 0x1040f080548013 0x13c03c811f02a6) (w 0x144025825709a6 0x2ec0168009012e 0x2c003800f011a 0x36c34f4007803a)))) (q (q (q (w 0x3ba004c4a50126 0x23c17f82ef048a 0x6c404180ac8017 0x3b407d8001017a) (w 0x11d41fd80090016 0x3e4250814308ba 0x27401080150062 0x3b2000c01d000e)) (q (w 0x10c08280bd0072 0x401287990296 0x5404e814308ea 0x6ea000c007003a) (w 0x2606280190182 0x8c027808500f6 0x7400380310042 0x18c357400b8002))) (q (q (w 0x2c0188021094a 0x2a4313400f800e 0x2a431a40198c52 0x62c00c810b0c6e) (w 0x6ac070815306de 0x69c01d80b30342 0x95c01284a109a6 0x27404d808d01f2)) (q (w 0x4005800f002a 0x4d2000c01d000e 0x234402280b5063e 0x145c28d851103c2) (w 0x12840dd81d90a46 0xc404e87ff01f2 0x1c000801d002a 0x7406480088017)))))) (q (q (q (q (q (w 0x2600380310042 0x149c28d804900e9 0x134c0cb809d0a12 0x3e003801504ae) (w 0x1240b183bd0c75 0x103c0668297052a 0xee40a080810246 0x62c087805702e6)) (q (w 0x69c0f0819d02a6 0x3c0a581bb029a 0x134c0028051032e 0x95c2438475089e) (w 0x3c416180f90286 0x2400d808d0006 0x274005804f023e 0x7400a80310042))) (q (q (w 0x142001c0070002 0x940d380b3007a 0xc0528009014a 0x6003801d0002) (w 0xe29d81b10b79 0x1ac05180f10021 0x374173813700fa 0x32c09080330fb2)) (q (w 0x2dc034804704ba 0x402f806d096e 0x6d40998112800b 0x1e000818302ee) (w 0x2600a8159019d 0x5407a87cb01bd 0x2aa005c00100be 0x12dc05b8071002a)))) (q (q (q (w 0x8e403f80d6801f 0x2d41c8815303da 0x1141208411081e 0x52c02d40118002) (w 0xc0d887990a8a 0xe00e8007004a 0x14440a58007014d 0xe00e80030aaa)) (q (w 0x9bc44b804d01f9 0x4f40c083070452 0x540338009065e 0xc3ff80250002) (w 0x7840084007803a 0xfc0dd81d90a22 0xc3ff8007003a 0x1e8a004c001096e))) (q (q (w 0x54c11c81910106 0x117400e8045016a 0x19442840118286 0x7c0178109063e) (w 0x17042e3826700ea 0x172429985cd0aaa 0x442b985c30b7a 0x76423584a103c2)) (q (w 0x3b412680f90336 0x1ffc003801d0012 0x1ffc00e80250006 0x12dc06140038006) (w 0x17c048806b0342 0xc6a003c0010006 0x3d4074805309c2 0x1c403b80150016))))) (q (q (q (w 0x17c00384b70116 0x1400780010006 0x6000800300be 0x86c0004003801a) (w 0x1e0098000800b 0x2004c0170001 0x15ec000400b8432 0x3e2fc8000801b)) (q (w 0x39c1c080d30699 0x23bc1a5811906e6 0x95c216814308ba 0x67c0a2817f0e82) (w 0x17cc13382910486 0x17ac07c84870172 0x17fc068811501d6 0x3c006860305c2))) (q (q (w 0xc00480070002 0x94a006c00b000a 0xd241dc82f30ffe 0xf74006803f01ca) (w 0x514149819f1172 0x3e424380b90be6 0x1c00086030bd6 0x2c00280090006)) (q (w 0x17bc01785fe801b 0x2e42f98267001a 0x1400085eb0c06 0xc00381510016) (w 0x1d0012 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h79 h80 h95 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2577036 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1617 32),(R Z3200 u61 61),(R Z4093 u117 117)⟩,⟨Z516,(R u98 Z1943 98),Z3682,Z516⟩,⟨(R u18 Z985 18),Z2257,Z3883,(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),(R (R Z2721 u55 55) u61 61),(R Z3994 u103 103),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z101 1),(R u34 Z1715 34),Z3317,Z4114⟩,⟨Z625,Z2070,Z3739,Z625⟩,⟨Z1076,Z2336,(R (R Z3912 u72 72) u115 115),Z1076⟩,⟨(R (R Z1390 u95 95) u123 123),(R u120 Z2897 120),(R Z4021 u87 87),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z206 1),Z1764,Z3495,(R Z4144 u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2115,Z3806,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2472 112),(R Z3932 u76 76),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1424,Z2978,Z4040,Z1424⟩⟩,⟨⟨(R u1 Z420 1),Z1850,Z3591,(R u1 Z420 1)⟩,⟨Z917,(R Z2194 u59 59),Z3854,Z917⟩,⟨Z1251,(R u98 (R u82 Z2587 82) 98),(R Z3953 u78 78),Z1251⟩,⟨Z1500,(R Z3092 u59 59),(R Z4060 u117 117),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 (R (R Z1630 u16 16) u31 31) 32),Z3222,Z4099⟩,⟨(R u79 Z551 79),Z1969,Z3688,(R u79 Z551 79)⟩,⟨(R u82 Z1007 82),Z2276,(R (R Z3895 u72 72) u76 76),(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),Z2753,Z3998,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1735 98),Z3328,(R Z4119 u117 117)⟩,⟨(R u79 Z657 79),Z2083,Z3773,(R u79 Z657 79)⟩,⟨(R u18 Z1089 18),Z2349,(R Z3917 u72 72),(R u18 Z1089 18)⟩,⟨(R u32 Z1395 32),(R (R Z2934 u59 59) u61 61),(R Z4026 u87 87),(R u32 Z1395 32)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1798 u103 103) u115 115),Z3539,Z4150⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2145 98),Z3817,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u32 Z1187 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z3937 u76 76),(R u32 Z1187 32)⟩,⟨Z1447,Z2994,(R Z4045 u117 117),Z1447⟩⟩,⟨⟨Z429,Z1867,Z3602,Z429⟩,⟨Z934,(R (R Z2217 u111 111) u123 123),Z3863,Z934⟩,⟨Z1265,(R (R Z2616 u55 55) u59 59),(R Z3958 u78 78),Z1265⟩,⟨(R u32 Z1504 32),(R Z3096 u59 59),(R Z4079 u103 103),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1666 1) 34),(R (R Z3227 u125 125) u128 128),(R Z4104 u103 103)⟩,⟨(R u79 Z557 79),(R Z1984 u55 55),Z3719,(R u79 Z557 79)⟩,⟨Z1023,(R Z2302 u61 61),(R Z3901 u72 72),Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),(R u120 Z2793 120),Z4011,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1740 98),Z3337,Z4125⟩,⟨Z663,Z2096,Z3789,Z663⟩,⟨(R u82 Z1113 82),Z2361,(R (R Z3922 u76 76) u87 87),(R u82 Z1113 82)⟩,⟨(R u32 Z1400 32),(R (R Z2959 u123 123) u125 125),(R Z4031 u87 87),(R u32 Z1400 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1811 34),Z3553,(R Z4156 u115 115)⟩,⟨(R u82 Z903 82),(R u98 Z2157 98),Z3835,(R u82 Z903 82)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z2541,(R Z3942 u78 78),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3003,Z4051,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z447 65),Z1905,Z3617,(R u65 Z447 65)⟩,⟨Z951,(R (R Z2222 u111 111) u123 123),Z3873,Z951⟩,⟨Z1277,Z2655,(R Z3982 u87 87),Z1277⟩,⟨(R u32 Z1512 32),Z3117,Z4083,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 (R u65 Z1692 65) 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z4109 u103 103) u117 117)⟩,⟨(R Z588 u16 16),(R u120 (R u112 Z2051 112) 120),Z3733,(R Z588 u16 16)⟩,⟨Z1038,(R (R Z2325 u111 111) u125 125),(R Z3907 u72 72),Z1038⟩,⟨Z1370,(R u120 (R u119 Z2888 119) 120),Z4016,Z1370⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1751,Z3434,Z4130⟩,⟨(R u80 (R u79 Z752 79) 80),Z2106,Z3799,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1132,(R Z2380 u78 78),(R Z3927 u76 76),Z1132⟩,⟨(R u32 Z1407 32),Z2965,Z4036,(R u32 Z1407 32)⟩⟩,⟨⟨Z316,(R u98 Z1836 98),Z3575,(R Z4161 u117 117)⟩,⟨(R u82 Z910 82),Z2174,Z3841,(R u82 Z910 82)⟩,⟨Z1242,(R u34 (R u18 Z2561 18) 34),(R Z3948 u78 78),Z1242⟩,⟨(R (R Z1496 u95 95) u125 125),Z3016,Z4055,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z460,(R u98 Z1932 98),Z3632,Z460⟩,⟨(R u18 Z972 18),(R u112 Z2250 112),Z3879,(R u18 Z972 18)⟩,⟨(R u18 Z1290 18),(R u120 Z2690 120),Z3989,(R u18 Z1290 18)⟩,⟨Z1533,(R (R Z3122 u123 123) u128 128),Z4089,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z3201 u61 61),(R Z4094 u117 117)⟩,⟨Z522,(R u98 Z1948 98),Z3683,Z522⟩,⟨(R u82 Z997 82),(R u112 Z2261 112),Z3884,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R (R Z2722 u55 55) u61 61),Z3995,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z103 1),(R u34 (R Z1729 u2 2) 34),Z3318,Z4116⟩,⟨Z627,Z2074,Z3741,Z627⟩,⟨(R u18 Z1081 18),Z2338,(R (R Z3913 u72 72) u117 117),(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R u120 Z2911 120) u128 128),(R (R Z4022 u87 87) u103 103),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z207 1),Z1765,Z3496,Z4147⟩,⟨(R u18 (R u1 Z840 1) 18),Z2117,Z3809,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 (R u80 Z2474 80) 112),(R Z3933 u76 76),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1429,Z2990,Z4042,Z1429⟩⟩,⟨⟨(R u1 Z423 1),Z1852,Z3594,(R u1 Z423 1)⟩,⟨Z922,(R Z2195 u59 59),Z3858,Z922⟩,⟨Z1259,Z2598,(R Z3954 u78 78),Z1259⟩,⟨(R u32 Z1501 32),(R Z3093 u59 59),Z4062,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z3224 u125 125) u128 128),Z4100⟩,⟨Z554,(R Z1979 u55 55),Z3703,Z554⟩,⟨(R u82 Z1010 82),(R Z2297 u61 61),(R (R Z3896 u72 72) u78 78),(R u82 Z1010 82)⟩,⟨(R u82 Z1332 82),Z2761,(R Z4005 u115 115),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1736 98),Z3331,Z4121⟩,⟨(R u79 Z658 79),Z2086,Z3784,(R u79 Z658 79)⟩,⟨(R u82 Z1103 82),(R u112 Z2356 112),(R (R Z3918 u76 76) u78 78),(R u82 Z1103 82)⟩,⟨Z1397,(R (R Z2935 u59 59) u61 61),(R Z4027 u87 87),Z1397⟩⟩,⟨⟨(R u65 Z232 65),Z1799,Z3540,Z4152⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2148 98),Z3823,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 Z1190 32),Z2499,(R Z3938 u76 76),(R u32 Z1190 32)⟩,⟨Z1452,Z2995,Z4047,Z1452⟩⟩,⟨⟨(R u65 Z440 65),Z1872,Z3614,(R u65 Z440 65)⟩,⟨Z935,(R (R Z2219 u111 111) u123 123),Z3864,Z935⟩,⟨Z1268,(R (R Z2619 u55 55) u59 59),(R Z3959 u78 78),Z1268⟩,⟨Z1507,Z3111,(R Z4080 u103 103),Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u34 (R u1 Z1668 1) 34),(R Z3228 u125 125),(R Z4106 u103 103)⟩,⟨Z558,Z2011,Z3721,Z558⟩,⟨Z1025,Z2309,(R Z3902 u72 72),Z1025⟩,⟨(R (R Z1364 u31 31) u59 59),(R u120 Z2794 120),Z4012,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z139,(R u98 Z1742 98),Z3339,Z4126⟩,⟨Z664,Z2097,Z3791,Z664⟩,⟨(R u82 Z1115 82),Z2363,(R Z3923 u76 76),(R u82 Z1115 82)⟩,⟨(R u32 Z1401 32),(R (R Z2960 u123 123) u125 125),(R Z4032 u87 87),(R u32 Z1401 32)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1826 98),Z3559,(R Z4157 u115 115)⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3837,(R u82 Z906 82)⟩,⟨Z1235,(R u34 (R u18 Z2551 18) 34),(R (R Z3943 u78 78) u87 87),Z1235⟩,⟨Z1478,Z3004,Z4052,Z1478⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1906 34),Z3618,(R u65 Z449 65)⟩,⟨(R (R Z966 u87 87) u115 115),Z2223,Z3874,(R (R Z966 u87 87) u115 115)⟩,⟨Z1282,Z2656,Z3983,Z1282⟩,⟨(R u32 Z1513 32),(R (R Z3118 u123 123) u128 128),Z4084,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨Z88,(R u98 (R u65 Z1694 65) 98),(R u63 Z3265 63),(R Z4111 u103 103)⟩,⟨(R Z590 u16 16),(R u120 (R u112 Z2054 112) 120),Z3735,(R Z590 u16 16)⟩,⟨Z1039,(R (R Z2326 u111 111) u125 125),(R Z3908 u72 72),Z1039⟩,⟨Z1381,(R u120 (R u119 Z2889 119) 120),(R Z4017 u87 87),Z1381⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z1752,Z3488,Z4131⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2109,Z3800,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1141,(R u63 Z2394 63),(R (R Z3928 u76 76) u103 103),Z1141⟩,⟨(R u32 Z1411 32),Z2966,Z4037,(R u32 Z1411 32)⟩⟩,⟨⟨Z319,(R u98 Z1837 98),Z3577,Z4165⟩,⟨(R u82 Z912 82),Z2185,Z3847,(R u82 Z912 82)⟩,⟨Z1245,(R u98 (R u82 Z2577 82) 98),(R (R Z3949 u78 78) u103 103),Z1245⟩,⟨(R (R Z1497 u95 95) u125 125),Z3017,Z4057,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z471,(R u98 Z1936 98),Z3635,Z471⟩,⟨(R u18 Z974 18),Z2252,Z3880,(R u18 Z974 18)⟩,⟨(R u18 Z1297 18),(R u120 Z2691 120),Z3990,(R u18 Z1297 18)⟩,⟨Z1535,Z3177,Z4090,Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 (R Z1628 u31 31) 32),Z3220,Z4097⟩,⟨Z528,Z1955,Z3684,Z528⟩,⟨(R u82 Z998 82),(R u112 Z2266 112),Z3885,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R (R Z2724 u55 55) u61 61),Z3996,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z115 65),(R u98 Z1731 98),Z3324,Z4117⟩,⟨Z628,Z2076,Z3756,Z628⟩,⟨(R u18 Z1083 18),Z2339,(R Z3915 u72 72),(R u18 Z1083 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2912,(R Z4023 u87 87),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z211 1),Z1781,Z3536,Z4148⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2122 34),Z3810,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,(R u112 (R u80 Z2476 80) 112),(R (R Z3934 u76 76) u115 115),Z1182⟩,⟨(R (R Z1441 u76 76) u96 96),Z2991,Z4043,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z424 1),Z1854,Z3595,(R u1 Z424 1)⟩,⟨Z924,(R Z2196 u59 59),Z3860,Z924⟩,⟨Z1260,Z2610,(R (R Z3955 u78 78) u115 115),Z1260⟩,⟨(R u32 Z1502 32),(R Z3094 u59 59),Z4063,(R u32 Z1502 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1659,(R (R Z3225 u125 125) u128 128),Z4102⟩,⟨(R u79 Z555 79),(R Z1982 u55 55),Z3716,(R u79 Z555 79)⟩,⟨(R u82 Z1011 82),(R Z2299 u61 61),(R Z3899 u72 72),(R u82 Z1011 82)⟩,⟨Z1341,Z2762,(R Z4006 u115 115),Z1341⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1737 98),Z3333,Z4122⟩,⟨(R u79 Z659 79),Z2091,Z3786,(R u79 Z659 79)⟩,⟨(R u82 Z1107 82),(R u112 Z2357 112),(R Z3920 u76 76),(R u82 Z1107 82)⟩,⟨Z1398,(R (R Z2938 u59 59) u61 61),(R (R Z4028 u87 87) u115 115),Z1398⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1800 34),Z3542,(R (R Z4153 u115 115) u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2151 98),Z3830,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1196 32),Z2512,(R Z3939 u76 76),(R u32 Z1196 32)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2997,Z4048,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z443 65),Z1887,Z3615,(R u65 Z443 65)⟩,⟨Z936,(R Z2220 u123 123),Z3866,Z936⟩,⟨Z1273,(R (R Z2620 u55 55) u59 59),(R Z3960 u78 78),Z1273⟩,⟨Z1509,Z3112,Z4081,Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1669 1) 34),(R Z3229 u128 128),(R Z4107 u103 103)⟩,⟨(R Z562 u76 76),Z2015,Z3722,(R Z562 u76 76)⟩,⟨Z1027,(R (R Z2323 u111 111) u125 125),(R Z3905 u72 72),Z1027⟩,⟨(R (R Z1366 u31 31) u59 59),Z2799,Z4013,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z158,(R u98 (R Z1745 u66 66) 98),Z3341,(R Z4127 u115 115)⟩,⟨(R Z669 u78 78),Z2102,Z3794,(R Z669 u78 78)⟩,⟨(R u82 Z1120 82),(R u112 Z2367 112),(R Z3924 u76 76),(R u82 Z1120 82)⟩,⟨Z1404,(R (R Z2961 u123 123) u125 125),(R Z4033 u87 87),Z1404⟩⟩,⟨⟨Z300,(R u98 Z1827 98),Z3572,(R Z4159 u117 117)⟩,⟨(R u82 Z907 82),Z2166,Z3839,(R u82 Z907 82)⟩,⟨Z1236,(R u34 (R u18 Z2557 18) 34),(R Z3944 u78 78),Z1236⟩,⟨Z1479,Z3013,(R Z4053 u103 103),Z1479⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1911 34),Z3619,(R u65 Z450 65)⟩,⟨Z970,Z2233,Z3875,Z970⟩,⟨Z1285,(R Z2670 u56 56),Z3984,Z1285⟩,⟨(R u32 Z1516 32),(R (R Z3119 u123 123) u128 128),Z4087,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 (R u65 Z1695 65) 98),(R u63 (R u32 Z3268 32) 63),(R Z4112 u103 103)⟩,⟨Z618,Z2064,Z3737,Z618⟩,⟨Z1057,(R (R Z2328 u111 111) u125 125),(R Z3910 u72 72),Z1057⟩,⟨(R Z1388 u95 95),(R u120 (R u119 Z2891 119) 120),(R Z4018 u87 87),(R Z1388 u95 95)⟩⟩,⟨⟨Z194,Z1754,Z3489,Z4132⟩,⟨(R u18 (R u1 Z833 1) 18),Z2112,Z3801,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2396 63),(R Z3929 u76 76),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1412 32),Z2968,(R Z4038 u103 103),(R u32 Z1412 32)⟩⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),(R u98 Z1839 98),Z3579,Z4166⟩,⟨(R u82 Z914 82),(R Z2191 u59 59),Z3848,(R u82 Z914 82)⟩,⟨Z1247,(R u98 (R u82 Z2583 82) 98),(R Z3950 u78 78),Z1247⟩,⟨(R Z1498 u125 125),Z3071,Z4058,(R Z1498 u125 125)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u98 Z1937 98),Z3637,(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u18 Z981 18),(R u112 Z2254 112),Z3881,(R u18 Z981 18)⟩,⟨(R u18 Z1303 18),(R Z2697 u115 115),Z3992,(R u18 Z1303 18)⟩,⟨(R (R Z1547 u78 78) u96 96),Z3194,(R Z4091 u115 115),(R (R Z1547 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z3221,Z4098⟩,⟨(R u79 Z550 79),Z1962,Z3686,(R u79 Z550 79)⟩,⟨(R u82 Z1000 82),(R Z2273 u76 76),Z3886,(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),(R (R Z2726 u55 55) u61 61),Z3997,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u98 Z1732 98),Z3325,(R Z4118 u115 115)⟩,⟨(R u79 Z656 79),Z2077,Z3763,(R u79 Z656 79)⟩,⟨(R u18 Z1087 18),Z2348,(R Z3916 u72 72),(R u18 Z1087 18)⟩,⟨Z1394,(R (R Z2933 u59 59) u61 61),(R Z4024 u87 87),Z1394⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1795 u103 103) u115 115),Z3538,Z4149⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2125 34),Z3813,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u32 Z1184 32),(R u112 (R u80 Z2479 80) 112),(R (R Z3935 u76 76) u117 117),(R u32 Z1184 32)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2992,(R Z4044 u115 115),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z426 1),Z1866,Z3596,(R u1 Z426 1)⟩,⟨Z926,Z2200,Z3861,Z926⟩,⟨Z1262,(R (R Z2615 u55 55) u59 59),(R (R Z3956 u78 78) u117 117),Z1262⟩,⟨(R u32 Z1503 32),(R Z3095 u59 59),Z4064,(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1663 1) 34),(R (R Z3226 u125 125) u128 128),(R Z4103 u103 103)⟩,⟨(R u79 Z556 79),(R Z1983 u55 55),Z3718,(R u79 Z556 79)⟩,⟨Z1021,(R Z2300 u61 61),(R (R Z3900 u72 72) u87 87),Z1021⟩,⟨Z1343,(R Z2779 u56 56),(R Z4008 u117 117),Z1343⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1739 98),Z3335,Z4123⟩,⟨(R u79 Z660 79),Z2093,Z3787,(R u79 Z660 79)⟩,⟨(R u82 Z1109 82),(R u112 Z2358 112),(R Z3921 u76 76),(R u82 Z1109 82)⟩,⟨(R u32 Z1399 32),Z2948,(R (R Z4029 u87 87) u117 117),(R u32 Z1399 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1802 34),Z3543,(R Z4155 u115 115)⟩,⟨(R u82 Z901 82),(R u98 Z2154 98),Z3833,(R u82 Z901 82)⟩,⟨(R u32 Z1199 32),(R (R Z2537 u115 115) u117 117),(R Z3941 u78 78),(R u32 Z1199 32)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2998,Z4049,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1901 u103 103) u117 117),Z3616,(R u65 Z446 65)⟩,⟨Z937,(R (R Z2221 u111 111) u123 123),Z3868,Z937⟩,⟨Z1274,Z2647,(R Z3981 u87 87),Z1274⟩,⟨Z1510,Z3113,Z4082,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 (R u65 Z1689 65) 98),(R u63 Z3235 63),(R (R Z4108 u103 103) u115 115)⟩,⟨Z575,Z2018,Z3724,Z575⟩,⟨Z1037,(R Z2324 u111 111),(R (R Z3906 u72 72) u103 103),Z1037⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2804 u117 117),Z4014,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z159,Z1746,Z3410,(R Z4128 u117 117)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2103,Z3795,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1130,(R u112 Z2369 112),(R Z3926 u76 76),Z1130⟩,⟨(R u32 Z1406 32),(R (R Z2964 u123 123) u125 125),Z4034,(R u32 Z1406 32)⟩⟩,⟨⟨Z310,(R u98 Z1828 98),Z3574,(R Z4160 u117 117)⟩,⟨(R u82 Z909 82),Z2170,Z3840,(R u82 Z909 82)⟩,⟨Z1239,(R u34 (R u18 Z2560 18) 34),(R Z3945 u78 78),Z1239⟩,⟨(R (R Z1495 u95 95) u125 125),Z3015,Z4054,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1917 34),Z3620,(R u65 Z452 65)⟩,⟨(R u18 Z971 18),Z2243,Z3876,(R u18 Z971 18)⟩,⟨Z1286,(R Z2673 u56 56),Z3985,Z1286⟩,⟨Z1525,(R (R Z3120 u123 123) u128 128),Z4088,Z1525⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 Z1714 34),(R u63 (R u32 Z3271 32) 63),(R Z4113 u103 103)⟩,⟨Z624,Z2065,Z3738,Z624⟩,⟨(R (R Z1072 u87 87) u117 117),Z2329,(R Z3911 u72 72),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u120 (R u119 Z2895 119) 120),(R Z4020 u87 87),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z205 1),Z1763,Z3493,(R Z4142 u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2114,Z3803,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z2399 63),(R Z3930 u76 76),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u32 Z1413 32),Z2972,Z4039,(R u32 Z1413 32)⟩⟩,⟨⟨Z363,(R u98 Z1840 98),Z3589,Z4167⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2193 u59 59),Z3849,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1248,(R u98 (R u82 Z2586 82) 98),(R Z3951 u78 78),Z1248⟩,⟨(R (R Z1499 u95 95) u125 125),Z3085,(R Z4059 u115 115),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z512,(R u98 Z1942 98),Z3639,Z512⟩,⟨(R u18 Z983 18),(R u112 Z2255 112),Z3882,(R u18 Z983 18)⟩,⟨(R u18 Z1306 18),Z2719,(R Z3993 u103 103),(R u18 Z1306 18)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z3199 u61 61),(R Z4092 u115 115),(R (R Z1552 u78 78) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
