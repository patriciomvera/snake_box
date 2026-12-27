import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (lf 155655) (lf 16309248211) (lf 13825064995) (lf 155655)) (node (lf 10268893331) (lf 62129454243881) (lf 136355146301546) (lf 10268893331)) (node (lf 4094042157) (lf 3178789) (lf 4094042157) (lf 4094042157)) (node (lf 15503777927) (lf 3449251) (lf 15503777927) (lf 15503777927))) (node (node (lf 1138699) (lf 1794139) (lf 15435874358) (lf 1138699)) (node (lf 85772310036618) (lf 1925293) (lf 85772310036618) (lf 85772310036618)) (node (lf 63225878454323) (lf 3506487) (lf 63225878454323) (lf 63225878454323)) (node (lf 120410416455883) (lf 9664151568) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 43432789811215) (lf 6510338127) (lf 15435874371) (lf 43432789811215)) (node (lf 1843353) (lf 2039989) (lf 1843353) (lf 1843353)) (node (lf 1396146674501828646) (lf 3342663) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 1679501) (lf 128653061865496) (lf 1679501) (lf 1679501))) (node (node (lf 3422773267) (lf 133056343859362) (lf 133055537627226) (lf 3422773267)) (node (lf 88859811120682653817520134) (lf 3449251) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1423171021246464044) (lf 3342691) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 62128917192777) (lf 442398) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 1204363) (lf 6241820755) (lf 15704342563) (lf 1204363)) (node (lf 1269787) (lf 128108608430249) (lf 1269787) (lf 1269787)) (node (lf 166029477363750) (lf 3211559) (lf 166029477363750) (lf 166029477363750)) (node (lf 14027399367) (lf 3416479) (lf 14027399367) (lf 14027399367))) (node (node (lf 5033385995) (lf 14698561738) (lf 16643981366) (lf 5033385995)) (node (lf 17044242358287) (lf 1974385) (lf 17044242358287) (lf 17044242358287)) (node (lf 92487031301390908245950482) (lf 3522875) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 129207314800843) (lf 126453501706256) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 2080497671) (lf 6375989279) (lf 119860592590926) (lf 2080497671)) (node (lf 417827) (lf 2040041) (lf 417827) (lf 417827)) (node (lf 31339772813337) (lf 3490127) (lf 31339772813337) (lf 31339772813337)) (node (lf 12322848423038629232654) (lf 10469228572) (lf 12322848423038629232654) (lf 12322848423038629232654))) (node (node (lf 12013723795) (lf 1892455) (lf 131956428636256) (lf 12013723795)) (node (lf 3825606697) (lf 3383707) (lf 3825606697) (lf 3825606697)) (node (lf 680003) (lf 3391851) (lf 680003) (lf 680003)) (node (lf 123709085573325) (lf 14630469662) (lf 123709085573325) (lf 123709085573325)))) (node (node (node (lf 1543626759) (lf 1843401) (lf 16241279011) (lf 1543626759)) (node (lf 50031738724379) (lf 199018786078794) (lf 50031738724379) (lf 50031738724379)) (node (lf 7583703085) (lf 3506479) (lf 7583703085) (lf 7583703085)) (node (lf 1908937) (lf 3441023) (lf 1908937) (lf 1908937))) (node (node (lf 11476787339) (lf 120410617757850) (lf 15033172026) (lf 11476787339)) (node (lf 1288081172555055118) (lf 1990771) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1482805) (lf 3350935) (lf 1482805) (lf 1482805)) (node (lf 1053962173263995018) (lf 136349106503696) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 113809185431687) (lf 1585337444088922192) (lf 131955220676686) (lf 113809185431687)) (node (lf 1466531) (lf 8658034785) (lf 1466531) (lf 1466531)) (node (lf 33539064487963) (lf 3490139) (lf 33539064487963) (lf 33539064487963)) (node (lf 113813011087502) (lf 119857237147676) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 15944596496403) (lf 1612345298024710182) (lf 16107044965) (lf 15944596496403)) (node (lf 1400875) (lf 3244315) (lf 1400875) (lf 1400875)) (node (lf 1671368) (lf 3375473) (lf 1671368) (lf 1671368)) (node (lf 132505178595529) (lf 15704342558) (lf 132505178595529) (lf 132505178595529)))) (node (node (node (lf 7305658333200028598407) (lf 1646745) (lf 13825065014) (lf 7305658333200028598407)) (node (lf 50029859659787) (lf 15772442827) (lf 50029859659787) (lf 50029859659787)) (node (lf 11216124826914660876304) (lf 3309875) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 58829979639883) (lf 83572547584016) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 42333143965709) (lf 53332555767837) (lf 16107044922) (lf 42333143965709)) (node (lf 15100780689) (lf 1666395090623021106) (lf 15100780689) (lf 15100780689)) (node (lf 1482931) (lf 3260741) (lf 1482931) (lf 1482931)) (node (lf 6241787981) (lf 113259898847256) (lf 6241787981) (lf 6241787981))) (node (node (lf 10035389090457605750792) (lf 106994141352965631956762658) (lf 14630559834) (lf 10035389090457605750792)) (node (lf 1368103) (lf 3195139) (lf 1368103) (lf 1368103)) (node (lf 1414163272302936090) (lf 3490145) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 62128917192783) (lf 131951865233436) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 17044108140551) (lf 127008761233574) (lf 133056342933606) (lf 17044108140551)) (node (lf 7181131819) (lf 3440927) (lf 7181131819) (lf 7181131819)) (node (lf 13893181639) (lf 3391859) (lf 13893181639) (lf 13893181639)) (node (lf 132506252353737) (lf 442403) (lf 132506252353737) (lf 132506252353737))))) (node (node (node (node (lf 9518817198302440800262) (lf 14698569875) (lf 14630469667) (lf 9518817198302440800262)) (node (lf 1253401) (lf 132506789404873) (lf 133057014022256) (lf 1253401)) (node (lf 1417387) (lf 3195173) (lf 1417387) (lf 1417387)) (node (lf 1035941177416278150) (lf 3539321) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 1812062219) (lf 12765570287955625000986) (lf 15704342582) (lf 1812062219)) (node (lf 1286173) (lf 1974477) (lf 1286173) (lf 1286173)) (node (lf 32439284424723) (lf 3522871) (lf 32439284424723) (lf 32439284424723)) (node (lf 129206509478091) (lf 113259361976336) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 5301739535) (lf 6510338079) (lf 15704342595) (lf 5301739535)) (node (lf 1843345) (lf 206716776947816) (lf 1843345) (lf 1843345)) (node (lf 1396146674501828630) (lf 3162443) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1695823) (lf 131951596797976) (lf 1695823) (lf 1695823))) (node (node (lf 5570453523) (lf 133056612294818) (lf 136354072559706) (lf 5570453523)) (node (lf 92370185240710) (lf 3482023) (lf 92370185240710) (lf 92370185240710)) (node (lf 1423171020843745308) (lf 3359079) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 53331750363153) (lf 475166) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 1335435) (lf 1728711) (lf 15704809578) (lf 1335435)) (node (lf 17044376608787) (lf 132506789159081) (lf 17044376608787) (lf 17044376608787)) (node (lf 166029477363726) (lf 3408175) (lf 166029477363726) (lf 166029477363726)) (node (lf 1646791) (lf 3359103) (lf 1646791) (lf 1646791))) (node (node (lf 5033517067) (lf 120410617757850) (lf 548922) (lf 5033517067)) (node (lf 1288046537603203086) (lf 1657395039200477232) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 92487031319405306755432466) (lf 3178813) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410416439435) (lf 128652524994576) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 43432789794823) (lf 1843297) (lf 123159127523406) (lf 43432789794823)) (node (lf 811043) (lf 1056863) (lf 811043) (lf 811043)) (node (lf 66524279136309) (lf 3539279) (lf 66524279136309) (lf 66524279136309)) (node (lf 114363102478534) (lf 10469425180) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 12013756563) (lf 1612345848116297798) (lf 133055940280416) (lf 12013756563)) (node (lf 7046832169) (lf 3457297) (lf 7046832169) (lf 7046832169)) (node (lf 811075) (lf 3441003) (lf 811075) (lf 811075)) (node (lf 132505178595533) (lf 15033171998) (lf 132505178595533) (lf 132505178595533)))) (node (node (node (lf 10134610055) (lf 2040033) (lf 16644333688) (lf 10134610055)) (node (lf 32437673615379) (lf 199018786078762) (lf 32437673615379) (lf 32437673615379)) (node (lf 3288670225) (lf 3522863) (lf 3288670225) (lf 3288670225)) (node (lf 1646729) (lf 3473791) (lf 1646729) (lf 1646729))) (node (node (lf 13624270987) (lf 53332555817045) (lf 827450) (lf 13624270987)) (node (lf 1288081172555022350) (lf 203417369460818) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 3825639475) (lf 3547567) (lf 3825639475) (lf 3825639475)) (node (lf 1679437) (lf 10200793112) (lf 1679437) (lf 1679437))) (node (node (lf 79174434898054) (lf 1859683) (lf 133054732320846) (lf 79174434898054)) (node (lf 1859747) (lf 8657969249) (lf 1859747) (lf 1859747)) (node (lf 32439015923739) (lf 3244381) (lf 32439015923739) (lf 32439015923739)) (node (lf 1712209) (lf 123155772080156) (lf 1712209) (lf 1712209))) (node (node (lf 46731190542357) (lf 127558852821190) (lf 16241279077) (lf 46731190542357)) (node (lf 3959791659) (lf 3391773) (lf 3959791659) (lf 3959791659)) (node (lf 1630279) (lf 3482023) (lf 1630279) (lf 1630279)) (node (lf 114912858284177) (lf 16107044894) (lf 114912858284177) (lf 114912858284177)))) (node (node (node (lf 13745036271623) (lf 2039961) (lf 14630469686) (lf 13745036271623)) (node (lf 50031738740763) (lf 129207784521898) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466419) (lf 3359031) (lf 1466419) (lf 1466419)) (node (lf 58829174300683) (lf 85771570872336) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 918828892453707914) (lf 53332555702301) (lf 16241279034) (lf 918828892453707914)) (node (lf 1843357) (lf 133605831098546) (lf 1843357) (lf 1843357)) (node (lf 31339772796967) (lf 3293509) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432139) (lf 119856968712216) (lf 14027432139) (lf 14027432139))) (node (node (lf 936828446616682632) (lf 106994141370980030466244642) (lf 126458467762266) (lf 936828446616682632)) (node (lf 3691323431) (lf 3227907) (lf 3691323431) (lf 3691323431)) (node (lf 1414162721943142426) (lf 3514795) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53331750412305) (lf 133051376877596) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 30238650343447) (lf 1908841) (lf 136354877866086) (lf 30238650343447)) (node (lf 7181000715) (lf 3473695) (lf 7181000715) (lf 7181000715)) (node (lf 15503794375) (lf 3424627) (lf 15503794375) (lf 15503794375)) (node (lf 1728595) (lf 1335350) (lf 1728595) (lf 1728595))))) (node (node (node (node (lf 1204359) (lf 16309182611) (lf 14631067738) (lf 1204359)) (node (lf 1261038683667218452) (lf 132506789404841) (lf 136355548954736) (lf 1261038683667218452)) (node (lf 1417357) (lf 3260709) (lf 1417357) (lf 1417357)) (node (lf 1646665) (lf 3187075) (lf 1646665) (lf 1646665))) (node (node (lf 2885804043) (lf 12765570287955624935450) (lf 16107044918) (lf 2885804043)) (node (lf 10478020865789331144716) (lf 1974445) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 63225878470707) (lf 3391803) (lf 63225878470707) (lf 63225878470707)) (node (lf 113813212455051) (lf 119856431841296) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 2080497675) (lf 6376087631) (lf 16107044931) (lf 2080497675)) (node (lf 319523) (lf 206716776947768) (lf 319523) (lf 319523)) (node (lf 1396146674501730326) (lf 3342667) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 12322848423588720623630) (lf 133051108442136) (lf 12322848423588720623630) (lf 12322848423588720623630))) (node (node (lf 82814444134824463330082835) (lf 827491) (lf 126458870415456) (lf 82814444134824463330082835)) (node (lf 1384489) (lf 3514795) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 3424615) (lf 581699) (lf 581699)) (node (lf 62127843385361) (lf 548894) (lf 62127843385361) (lf 62127843385361)))) (node (node (node (lf 1335443) (lf 1728663) (lf 16107044899) (lf 1335443)) (node (lf 32437673631771) (lf 1117024664621220008) (lf 32437673631771) (lf 32437673631771)) (node (lf 166029477330958) (lf 3440943) (lf 166029477330958) (lf 166029477330958)) (node (lf 15638012103) (lf 3383707) (lf 15638012103) (lf 15638012103))) (node (node (lf 13624254603) (lf 14698561690) (lf 13825065018) (lf 13624254603)) (node (lf 10551960965571011592206) (lf 13577380161131920359472) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98968060313746) (lf 3277117) (lf 98968060313746) (lf 98968060313746)) (node (lf 129206509461643) (lf 131951059927056) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 5301854223) (lf 1585337444088922204) (lf 126457662455886) (lf 5301854223)) (node (lf 1368227) (lf 25636634718) (lf 1368227) (lf 1368227)) (node (lf 66524279136297) (lf 3277139) (lf 66524279136297) (lf 66524279136297)) (node (lf 114363102478478) (lf 10469457948) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 14161240211) (lf 1612345848116297766) (lf 136354475212896) (lf 14161240211)) (node (lf 15637749927) (lf 3424531) (lf 15637749927) (lf 15637749927)) (node (lf 11953940565911115726914) (lf 3457387) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 114912858316945) (lf 827422) (lf 114912858316945) (lf 114912858316945)))) (node (node (node (lf 11208351879) (lf 1843353) (lf 475190) (lf 11208351879)) (node (lf 50029859659795) (lf 199018785882154) (lf 50029859659795) (lf 50029859659795)) (node (lf 7583703081) (lf 3178801) (lf 7583703081) (lf 7583703081)) (node (lf 15638012041) (lf 3506559) (lf 15638012041) (lf 15638012041))) (node (node (lf 11476885643) (lf 53332555817037) (lf 15435874362) (lf 11476885643)) (node (lf 1286297) (lf 203417369460786) (lf 1286297) (lf 1286297)) (node (lf 4094074931) (lf 3178821) (lf 4094074931) (lf 4094074931)) (node (lf 5436448843) (lf 10200989720) (lf 5436448843) (lf 5436448843))) (node (node (lf 1187857) (lf 63229100089443) (lf 136353267253326) (lf 1187857)) (node (lf 10773348927599370633250) (lf 3162371) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1414163272303001642) (lf 3318163) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 53331750412365) (lf 126454307012636) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 1237015) (lf 127558852821158) (lf 128658296356966) (lf 1237015)) (node (lf 7181017131) (lf 3359007) (lf 7181017131) (lf 7181017131)) (node (lf 12027628456416746422278) (lf 3539313) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 132505178595473) (lf 16241279006) (lf 132505178595473) (lf 132505178595473)))) (node (node (node (lf 40133852274697) (lf 16711950537) (lf 15033172022) (lf 40133852274697)) (node (lf 85232590957988797898440714) (lf 1974507) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 32439284441139) (lf 3424567) (lf 32439284441139) (lf 32439284441139)) (node (lf 99740291179273090748661770) (lf 9663922192) (lf 99740291179273090748661770) (lf 99740291179273090748661770))) (node (node (lf 1171471) (lf 12839352759550854397980) (lf 16643981370) (lf 1171471)) (node (lf 1253521) (lf 2040051) (lf 1253521) (lf 1253521)) (node (lf 31339772796951) (lf 3342661) (lf 31339772796951) (lf 31339772796951)) (node (lf 1679563) (lf 123155503644696) (lf 1679563) (lf 1679563))) (node (node (lf 1204243) (lf 133606435250403) (lf 128657491050586) (lf 1204243)) (node (lf 3691307015) (lf 3293443) (lf 3691307015) (lf 3691307015)) (node (lf 33539064504349) (lf 3162467) (lf 33539064504349) (lf 33539064504349)) (node (lf 62127843434513) (lf 136349911810076) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 30238650327059) (lf 66528037642343) (lf 131957099724906) (lf 30238650327059)) (node (lf 94569476931722) (lf 3490079) (lf 94569476931722) (lf 94569476931722)) (node (lf 15503843527) (lf 3252619) (lf 15503843527) (lf 15503843527)) (node (lf 63228026200147) (lf 475171) (lf 63228026200147) (lf 63228026200147))))) (node (node (node (node (lf 1335431) (lf 133055538421906) (lf 15033720928) (lf 1335431)) (node (lf 1261038683667218440) (lf 136904835915945) (lf 136355683172466) (lf 1261038683667218440)) (node (lf 2886000655) (lf 3309861) (lf 2886000655) (lf 2886000655)) (node (lf 7047028807) (lf 3219847) (lf 7047028807) (lf 7047028807))) (node (node (lf 2885902347) (lf 120410684874907) (lf 16241279030) (lf 2885902347)) (node (lf 10478164998020038606868) (lf 1679533) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 63225610002451) (lf 3506491) (lf 63225610002451) (lf 63225610002451)) (node (lf 129207314784459) (lf 123154966773776) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 43432789794827) (lf 6376087583) (lf 16241279043) (lf 43432789794827)) (node (lf 352291) (lf 1693423836756508728) (lf 352291) (lf 352291)) (node (lf 1396146124410372118) (lf 3457359) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 12322848423588720590862) (lf 136349643374616) (lf 12322848423588720590862) (lf 12322848423588720590862))) (node (node (lf 10403111059) (lf 860261) (lf 128657893703776) (lf 10403111059)) (node (lf 3288670247) (lf 3547567) (lf 3288670247) (lf 3288670247)) (node (lf 614467) (lf 3457383) (lf 614467) (lf 614467)) (node (lf 62128917192721) (lf 13825064990) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 89070240874630) (lf 14094483606) (lf 16107462768) (lf 89070240874630)) (node (lf 50029859676187) (lf 1925227) (lf 50029859676187) (lf 50029859676187)) (node (lf 166029074677774) (lf 3457327) (lf 166029074677774) (lf 166029074677774)) (node (lf 1712329) (lf 3408255) (lf 1712329) (lf 1712329))) (node (node (lf 10403045515) (lf 14698496154) (lf 14630469690) (lf 10403045515)) (node (lf 1288081172555055126) (lf 16175136976) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 133052988022946) (lf 3309885) (lf 133052988022946) (lf 133052988022946)) (node (lf 1053955576194228362) (lf 133050571571216) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 113809185431691) (lf 12987084341976450695248) (lf 128656685744206) (lf 113809185431691)) (node (lf 1400995) (lf 8658034801) (lf 1400995) (lf 1400995)) (node (lf 66524279136281) (lf 3391835) (lf 66524279136281) (lf 66524279136281)) (node (lf 114363102445710) (lf 113260167282716) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 14161436819) (lf 1612345848116068390) (lf 15704342629) (lf 14161436819)) (node (lf 15637749897) (lf 3424537) (lf 15637749897) (lf 15637749897)) (node (lf 1679561) (lf 3285391) (lf 1679561) (lf 1679561)) (node (lf 123709085573321) (lf 15435874334) (lf 123709085573321) (lf 123709085573321)))) (node (node (node (lf 13355835527) (lf 2040009) (lf 548918) (lf 13355835527)) (node (lf 32437673615371) (lf 1630361895557480490) (lf 32437673615371) (lf 32437673615371)) (node (lf 7583703057) (lf 3162419) (lf 7583703057) (lf 7583703057)) (node (lf 1663051) (lf 3539327) (lf 1663051) (lf 1663051))) (node (node (lf 13624369291) (lf 53332555816989) (lf 15704342586) (lf 13624369291)) (node (lf 1286289) (lf 203417369329714) (lf 1286289) (lf 1286289)) (node (lf 4094107701) (lf 3227973) (lf 4094107701) (lf 4094107701)) (node (lf 6241755211) (lf 10201022488) (lf 6241755211) (lf 6241755211))) (node (node (lf 44533509398537) (lf 106993846205060452603936802) (lf 123159932829786) (lf 44533509398537)) (node (lf 98967590600866) (lf 3187075) (lf 98967590600866) (lf 98967590600866)) (node (lf 1414163272303001626) (lf 3375457) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 53331750412361) (lf 128653330300956) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 17044108140563) (lf 127558852591782) (lf 131956831289446) (lf 17044108140563)) (node (lf 3959775243) (lf 3408159) (lf 3959775243) (lf 3959775243)) (node (lf 12027736542807803314182) (lf 3359091) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506252353741) (lf 16643981342) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 900812294652502150) (lf 136354475868312) (lf 827446) (lf 900812294652502150)) (node (lf 120407060603027) (lf 1925325) (lf 120407060603027) (lf 120407060603027)) (node (lf 63225610018867) (lf 3473719) (lf 63225610018867) (lf 63225610018867)) (node (lf 99740291233316286277107722) (lf 9664118800) (lf 99740291233316286277107722) (lf 99740291233316286277107722))) (node (node (lf 2080514063) (lf 6510338139) (lf 13825065027) (lf 2080514063)) (node (lf 15100747921) (lf 1990837) (lf 15100747921) (lf 15100747921)) (node (lf 30239992635415) (lf 3211591) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712333) (lf 126454038577176) (lf 1712333) (lf 1712333))) (node (node (lf 3422740499) (lf 128658297348258) (lf 131956025983066) (lf 3422740499)) (node (lf 6912663591) (lf 3326211) (lf 6912663591) (lf 6912663591)) (node (lf 33539064438813) (lf 3309923) (lf 33539064438813) (lf 33539064438813)) (node (lf 62127843418129) (lf 1335326) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 30238650327047) (lf 62129454243913) (lf 133056611369066) (lf 30238650327047)) (node (lf 1417261) (lf 3522847) (lf 1417261) (lf 1417261)) (node (lf 13893165191) (lf 3375481) (lf 13893165191) (lf 13893165191)) (node (lf 12470404363979179180050) (lf 1335354) (lf 12470404363979179180050) (lf 12470404363979179180050))))))
set_option maxRecDepth 65536 in
private def p2261233 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c2244c117074d 0xfc085448b831e 0xd8e1c68362891b 0xc3217ac38d05e9) (w 0x9f4236448f8702 0x26c057449188ca 0x12560f681cc8927 0x9ca24bc09b0861)) (q (w 0x8640b8449984ba 0xb0e13e82c28433 0x126e22d809b0869 0xb941cac3950599) (w 0x127e059849d85fa 0xba6174838b0599 0xe341bf44a186fe 0xd5c1c6838a8947))) (q (q (w 0x1296128838b859a 0x129e1f981e70739 0xd9a254c4a10589 0x12b613884ab85c6) (w 0xc6a161c4a10585 0x6a4114431b8946 0x12be076828c8947 0x122a258c2010451)) (q (w 0x12ce0e7848b8376 0x7ce0f681f302e1 0x42217fc2e705fd 0xdcc17d44b581be) (w 0x79c12844b7861e 0x12ee04d80b08973 0xfa225ec4b303a1 0xfaa25fc23f0486)))) (q (q (q (w 0x12fe25f8457048e 0xc5a260c0f90215 0x3540948301070a 0x130e0f58170862f) (w 0x2c20c1c1890306 0xc3c0864189896e 0x131605982fb05c6 0xd1a1acc35b06b1)) (q (w 0xd6c1a4434786e6 0xc72188c3110693 0x131e0a282e185c2 0xbdc264c3890649) (w 0x1016202800e8997 0x3a266c407001d 0x5f40e543ff87fe 0xe461c882cc899f))) (q (q (w 0x5c2268c2e3061d 0xc6c0a244d383d2 0x51417283208637 0xb8417c432185fa) (w 0xab4173837489ab 0xdd61fd800e855b 0xb3418783730725 0xc4a1fdc10d061f)) (q (w 0xb9417e44d785ce 0xbf619a816c85cb 0x93a26cc1ab045d 0xe241a744db8716) (w 0x2ae26a80aa869f 0xfda26ec34705f5 0x11b226fc3eb05a2 0x10a2270c2cf05a6))))) (q (q (q (q (w 0xc72271c41d05a2 0x91c231431d891e 0x9f4137448f87ee 0xfdc124845489cb) (w 0x119412183ee89cf 0x13ae12a83f089d3 0x95423344ed87ea 0x13b6276824308d6)) (q (w 0xf7e203824307bd 0x101e23282d108f5 0x12120c1c183055d 0x1386270846905a2) (w 0xdda277c38106f5 0x37c22d4377871a 0x74c0e7438d8836 0xc7618e810e89e3))) (q (q (w 0xc04279c38505a9 0x3ec27ac0d50006 0xe241bc44f781ea 0x13e607c810e86f3) (w 0xb5616b82d50005 0xc2a16bc14f098d 0x3e421e430b8712 0x13ee0f88170898f)) (q (w 0xb12173c2e70651 0x34c1304329829e 0xb8e171831e84c3 0xf9a27ec27d058d) (w 0xfaa27fc2410486 0x13fe27f844b0492 0xef2280c4bf0352 0xf82281c3b30486)))) (q (q (q (w 0xae2282c41d0486 0xf7c0074507824a 0x1ec055814287bf 0x90c1f840ab829e) (w 0xdcc1b6450988ce 0x504171836686db 0xe241b442e384e2 0xdec1c0836a86cf)) (q (w 0x556173815486f7 0x42c185c30b06d1 0xe141a14369852e 0x13f616584fc8687) (w 0xd92118c2010461 0x5f40e843658702 0x14360bc81ca8a17 0x83a287c21102e1))) (q (q (w 0x8740b8451182fe 0x144e0c58170843b 0x8a228ac1a10a1d 0x7bc269451780da) (w 0xab6156831283df 0x5b400184f30669 0x1cc038801d0036 0x13d200dc085010e)) (q (w 0x5c2039c11d0246 0x6a40e5408583f2 0x7e60c5820e8247 0x932189c03f073d) (w 0x132c0ac43358716 0x8a401b81ae8717 0x135405941af845a 0xe4c16644d38286)))))) (q (q (q (q (q (w 0x13ce13d82ae8727 0x2ba042c1f70109 0x5f410741f7811a 0x127624e80ae8a33) (w 0x94226ac4d50285 0x26c24e451b83ae 0xe3e1c782cc8a3b 0xe5a19ec33d02d9)) (q (w 0x147e166815b05ce 0xc8a290c389071d 0x50c1cb83238666 0x4c0e84333859a) (w 0x51a291c51102fe 0xa7c0b845258646 0x9ae13e826a8a4f 0x9e219bc33702d9))) (q (q (w 0xc92257c273095e 0x14860ac83258a42 0x56a0d3c1a70451 0xcec0b645298136) (w 0x128625082c68677 0x55a1a8c35b06a1 0x1040584325864a 0x97e069825e86b7)) (q (w 0x98a071c0cd01c5 0x33c07e426381a6 0x3f6068812e819f 0x5da096c0d10259) (w 0x59c0cf412f82ca 0x6760b3819c82ef 0x4a2095c0c90255 0x5a40ff41298192)))) (q (q (q (w 0x38606280e0833f 0x9620bac16502e9 0x32c12b41ff8196 0x966065825a84af) (w 0x124a12dc2d10651 0xb4c25c4329848e 0xc5e06483168927 0xa25cc0c709ed)) (q (w 0xb7c00142dd85ba 0xb6616c800285bf 0x192001c2db0005 0xc0406a406585da) (w 0xbb618180d485b7 0x352180c30501a9 0xce40b640d5860e 0xb361cb82cc82db))) (q (q (w 0xbba179c38905e5 0xe0403242ef8702 0xbae1b982ea80cb 0xb62181c38506b9) (w 0xe1c17642d9870e 0xe1be800285db 0xc02182c37d066d 0xdbc0b6430186de)) (q (w 0xb761aa82dc82db 0xb7a183c3550675 0x33400742df8662 0x34e069800e819b) (w 0x3a068c0d1001d 0x104c0074331881e 0x3e205800e866f 0x35a003c00701ad))))) (q (q (q (q (w 0x3406b400b8016 0x35e0b581fe801b 0x9620ffc16b04ad 0x99406b425782d6) (w 0x7fe13281fe81af 0x72a12bc26504ad 0x1c068425982e6 0xb7418c43398016)) (q (w 0xd5619181428677 0xd760e484dd0161 0x72c0d8c0330361 0xcfc097436f839e) (w 0xdce0ec84a4825f 0x5ee0bd828304e5 0x8f618283530479 0xad41598063033d))) (q (q (w 0x9e40c6827480c7 0x67e05b803a831b 0x5c2182c48b045d 0x13bc1594217842e) (w 0x9ba1bec39106a7 0x1ec057438184f6 0xe1e0de8228870b 0x9621c4c201042e)) (q (w 0x5f41394259832e 0x33e08180ce872f 0x40e17e83430339 0x6b414d80310399) (w 0x6760cb81cc8063 0x12520d6c1ad0399 0x6f426743438346 0x7ae0f584fa8817)))) (q (q (q (w 0x73a0f8c1f10a19 0x6c60be84cf0362 0x1462207c17906dd 0x12ba209c06d00ce) (w 0x5c2245c2730322 0xa8c0b84495837e 0x134e03d84d289ef 0x12f2111c0910445)) (q (w 0x25c16f44fb82fe 0x145c117450d8126 0x14402783748a2f 0x5cc06f82e28a57) (w 0x28c0508067041e 0x12fc11384ff0356 0x494280850904aa 0xc7c1b682908143))) (q (q (w 0x144403a814305c7 0x2841e4809f07be 0x89c0d58197024a 0x140c10b83f7029e) (w 0x12fc27f81a10432 0x140428482550486 0x28606f8144813f 0x27e121809f07c5)) (q (w 0x14441c1807506a9 0x46c03583df04b6 0x97c04f83f50576 0x89c0d5850104d2) (w 0x140c10b83f7029e 0x12fc27f81a10432 0x4c25e409f8486 0x1464209817d07be))))))) (q (q (q (q (q (q (w 0x6ac113809f07de 0x27e12184bf09fe 0x133c12dc18f0929 0x96c091431f89fe) (w 0x27e04f850486ab 0xe0e115806707bd 0xa4c1a9c35306d5 0x12560fd83e301f2)) (q (w 0x14b60bf8051039d 0x14be0e7817902e1 0xdae1b5836504d9 0x12fc27f85230705) (w 0x744017822a8707 0x6fc018422b8356 0x5fc0bc83df02e2 0x804130835509fe))) (q (q (w 0x12fc27f84a30406 0xfd424a85088063 0x9a4018820109da 0x27c1164031897e) (w 0x27e25f83eb0452 0x5ec24540318062 0x684131821702e2 0xc41f7817d0a02)) (q (w 0xc7c25f820109fe 0xc604f803107de 0x53c16280d90635 0x85c0c8846d04ee) (w 0xb2c11881a102e2 0x140c209850500ea 0x12f400983df0102 0xc4121817d0456)))) (q (q (q (w 0x20627f8519097e 0x6440b881a10705 0x8ac040826304e6 0x13fc0be85190946) (w 0xe0c1074081897e 0x27e27f84bf0456 0x13a427682e30141 0x1d425185090102)) (q (w 0x85c236814f032e 0x864281820f0a0a 0x12fc27f809f0342 0x34204fc0310486) (w 0xaec25e80690026 0x83c12f822b013e 0x20425f84ff0946 0x5c40d082288027))) (q (q (w 0x13fc25f801302f2 0x89c12d81ca8027 0x4c10584bf09fe 0x12fc280822e8103) (w 0xb2c156810c813f 0x72c0f681d30912 0x9ec06c82170342 0xf413982790916)) (q (w 0xc412184ff097a 0xaa4009820b097e 0x12fc26c84fe8143 0xc1425f40d18102) (w 0x3e421841ed8102 0x7b40e5819706d2 0x13b4284820b09fe 0x80413180a109d2))))) (q (q (q (q (w 0x20404f84bf0026 0x14401882430912 0x80c27f80d107be 0x14601e84bf0026) (w 0x6414880d906d5 0x85c1ef81930922 0x65c0d081ab02e2 0x13a42768051045e)) (q (w 0x27c28482630142 0xc412184ff0102 0x82c25f82010406 0xd4a00cc013041a) (w 0x13a4276846b03f6 0x13fc0d0817102f6 0x90c131801908d2 0x12fc00982010062))) (q (q (w 0x13a427682910a02 0x1424131817102f6 0x8040cb85010342 0x13fc25f801908d2) (w 0x14600980310486 0x2060e581f10985 0x82c00c846900a2 0x4c018824309fe)) (q (w 0x6610082ba8027 0xc610081390575 0x804018812d0575 0x9e407680e28063) (w 0x3e4233405184e6 0x94c14b409f8862 0x33e067829a8143 0x9c2068c17d04f1)))) (q (q (q (w 0x5f402840e382e6 0x3b612a82b280a3 0x8620c9c1170741 0xada0f6c22f0342) (w 0x135c08441f186f2 0x89e09281408213 0x8ae0be84b30a15 0x8c60b5826509e9)) (q (w 0x9e212dc21b0771 0x103a00ac015002e 0x119200bc16f031e 0x74c279427381be) (w 0x10c026839c84f3 0xf9c01f83a28523 0xc3c08742918522 0xb16026849e855b))) (q (q (w 0x1072165c0df07f5 0x2341e7427384e6 0xf62171c42d07ce 0xc1621c83f3011a) (w 0xb32187c1d90389 0x1c1ff415582aa 0xaba18dc00d0016 0x6f42874085810a)) (q (w 0xd4e12a8420863f 0x13da1b4c2370669 0xb24157836b831e 0xe0e07c82928593) (w 0xf7e0c8818b0931 0xfee12a84ad0725 0xb7a207c04d0831 0x3419c4413808a)))))) (q (q (q (q (q (w 0xd6e124835a8673 0x8c2248c2470975 0x59c08142318196 0xb0e16782c28207) (w 0x9b2187c241061d 0x6a4117449584aa 0x9d40c6828c8933 0x2c0068336851b)) (q (w 0x65400f4337800e 0xee0e0803a803f 0xe720cac07905bd 0x1c00741c1822e) (w 0x1062007c00d0016 0xf42256c44d01be 0x2c424884b3811a 0xe0c1bd82b48977))) (q (q (w 0xbe21bdc12504aa 0x26c25944bf89de 0x105407c84228967 0x3400384cc8987) (w 0xb4425244cd8016 0x24404d83c889d3 0x91412383e689db 0x13ce04783cc848b)) (q (w 0xf0227ac0c1076d 0xc440e244ff8182 0x65c14a43118216 0x42608482cc8a03) (w 0xaba281c03f0921 0x804116450583ea 0xd76124835c8a13 0x2ca291c08d0709)))) (q (q (q (w 0xfc0584531809a 0xd7c06b45338136 0x67601e819c8a6b 0xb5229bc36d0525) (w 0x1fc16a4539812e 0x88e11b82228a77 0x136a192c1250649 0x36c0a0453d846e)) (q (w 0x2a40a3414d829a 0x24c29c453f821e 0x14ee03e853a8a73 0x3dc06e80db00e5) (w 0x3e40aa40f781e6 0x15060ff82b482ab 0x15022a1c2db0606 0x11416e435f86be))) (q (q (w 0x12dc08545418092 0xa6c01a822e8a8b 0x151e0268490806b 0x5c200ec01d00b1) (w 0x67414a40598516 0x4ae19d812a833b 0x272145c2850a09 0x43a001c00305e2)) (q (w 0x4aa04ec0b3096e 0xe6a030c0c900c2 0x103c1f0412b807e 0x8ec11c833c85e3) (w 0xb14171849c8677 0xd3c0da8224881f 0x6d611a838f09b6 0x105219cc1390671))))) (q (q (q (q (w 0x131c240434f8136 0xc7618e8146898f 0x2c003800d0661 0x2e07c8528800f) (w 0xf5a006c0df0929 0xb242404331816a 0x14cc1d5452988fa 0xfca299c43707e2)) (q (w 0x3e423e41c18382 0x1341f145498872 0x64c21c454b885a 0xd6e046835a8327) (w 0x45c1d0808d0735 0x14cc22e439b860a 0x118c04d843c8a67 0x153e01f83a08a9b))) (q (q (w 0xa422a8c0b70749 0x6a40674553816e 0x155605b83a8819f 0xfc1d2809b0741) (w 0x122a2abc0b3015e 0x9f4250448b82fa 0xf34047842e8ab3 0x7dc19483d0811f)) (q (w 0x6260c4810a87a3 0xea00fc0ef003d 0x8fc111403b820a 0x90e12181f68447) (w 0x3da120c2410a35 0xe6c0e040f78192 0x1ce06480728737 0xda2162c2490589)))) (q (q (q (w 0xb44120423f847e 0x152408b83aa8483 0x794183436981f2 0xd061a0817483cb) (w 0x3820efc1df03c9 0xbb418b83090002 0x9941c140018192 0x40409a80e70002)) (q (w 0x13040058159021e 0x13241b384d101f2 0x604d82f705f6 0x2e27684b307d1) (w 0x386216851d0891 0x72a027c04f0359 0xaea073c36f037a 0x6a035c06b00da))) (q (q (w 0x924224401b8366 0x4a036c24507d2 0x92422641ad8a1e 0x92422841e587de) (w 0x9241dc424587e6 0x69c0d642ed8766 0x91c1f743098402 0x81c288431788b6)) (q (w 0x91c1f94005800a 0x91c1d944b388be 0x82c0e545118776 0x117412383f08a37) (w 0x8341c3850e8ab7 0x924229420d8026 0xfc4124844e8abb 0x15762ae83f48abf)))))))) (q (q (q (q (q (q (q (w 0x1586230824707e9 0x4c2b1c21109ed 0x82c13184ae8acb 0x6fc287420b8402) (w 0xf841248418837f 0x159410583868493 0x4c109850f0422 0x82e00982110a4e)) (q (w 0x83410781fb01d9 0xd8c1bb826b02e6 0x159412284fd06fe 0x53c2ae855f04aa) (w 0x84c273821505da 0x82c0f282490026 0x3b600982110a4e 0x4c28a851b0451))) (q (q (w 0x3b600981bf01da 0x6c626781bd0361 0x6fe1f082470835 0x4c0a780c10a21) (w 0x5cc07341e5837e 0x13f41bf836304d6 0xc5c12a85650966 0x1b42b081e50362)) (q (w 0x84c076848f0ab6 0x4c03681ef0026 0x84429340ed81da 0x3b607680130363) (w 0x3b41008387035d 0x3b410082290a2a 0xc2407641af8026 0x102c03640ed835e)))) (q (q (q (w 0x6be07680130a1e 0x72c0b980df09c9 0x13f41bf836300da 0x123c10a8511029e) (w 0x3b40df80130426 0xc5c259850f037a 0x3b40098565035e 0x6bc0f481ac835f)) (q (w 0x4e00980ed00da 0x147424f80410749 0x1b600980e10026 0xcd2070c0130729) (w 0x37c15640ed8026 0x4c26d41ad8026 0x115c2a383ea835f 0x72e00982e8837f))) (q (q (w 0x7960098321015d 0x11420f4c4cb02b5 0x11f2105c455059e 0x1152106c481059e) (w 0xcda108c44b05a2 0xfca122c4cd05a2 0x119a123c3f7059e 0x92607c84c705a2)) (q (w 0x9ae23182d108ad 0xab623d82cf08ed 0xba616781dd0761 0x932050c0f90141) (w 0x37c1cf424d8026 0x37c21242ed8752 0x4c1c8430988ee 0x2be00980ae862f))))) (q (q (q (q (w 0x942059c0130165 0x4c05842518026 0x2b600980ac8163 0x892190c0130925) (w 0x4c12742258026 0x71600981c4849f 0x7220e3c013038d 0x4c24f41c98026)) (q (w 0xd8e00984c4866b 0xcca0fbc01303ed 0x4c25443338026 0xb3600982cc86ef) (w 0xe4a1c7c013071d 0x4c28f43918026 0xe56009849c8727 0xfea23bc0130949))) (q (q (w 0x4c1be43fb8026 0xb0e00982c286fb 0xc421c2c0130709 0x4c25d43118026) (w 0x123e009852288f7 0x552249c01309d1 0x4c29e41558026 0x4260098108893b)) (q (w 0x6d2165c0130595 0x4c29041b58026 0x129600984d2893f 0x14ca192c0130649) (w 0x4c0c444a98026 0x12be00985588313 0xf4204ec0130139 0x4c2ab43d18026)))) (q (q (q (w 0x128600984a08967 0xdca207c013081d 0x4c28e43738026 0x4e00985308977) (w 0x131616982c90905 0x13ca265c0bb07b5 0x2ca057c0af0652 0x3e418844d38082)) (q (w 0x6f40b843118332 0x12440448461045e 0x8d412744db8162 0x13740e3424f83aa) (w 0x137604680b0838f 0x1462273c5450165 0xbfc16642038406 0x512279c0ad09d3))) (q (q (w 0x3dc08644fd81ee 0x144607c8392821b 0x85a28ac2d3047d 0x62c091451b853e) (w 0x45c246418f831e 0xb442628486891b 0x147616483f6898b 0xd2e1a582ff0161)) (q (w 0x71e02081c709a5 0x73402d802d0075 0xee0928146805b 0x65c044834b0389) (w 0x2c21a5c229045a 0x2bc21744d3807e 0xb9405840af87a2 0x147e02683d181c2)))))) (q (q (q (q (q (w 0xe420f8c1f1071d 0xa141574347868e 0x14861b68390850b 0xdda112c2370449) (w 0xd6c1e54377829e 0x30c05d83e1073e 0x246048822486b7 0xfcc061803f0759)) (q (w 0xbbc02b8086844b 0x7dc07b82f909ce 0x53c03d80ab03ca 0x11142128439060a) (w 0x12141ec83f308e2 0x30c1d680bb044a 0x15e23480c10786 0x10e2043c521052d))) (q (q (w 0xb32112c45f0136 0x4941c942978a4a 0x16c05e801e8727 0x6940b8401f8a0a) (w 0x16e0e78179039a 0x7c0de8105033d 0x16c0e7817f039a 0xf6c28a846a803f)) (q (w 0x68423080b70186 0xd942728487042e 0x109c06f8173062e 0x11e40e6801f0906) (w 0x11aa02dc1cf02fa 0xb3c16984870426 0x7d400f848300b6 0x16e2748490803f)))) (q (q (q (w 0x43c06c818d09b5 0x6b426b82ff08f2 0x3e41fa804d059a 0xa52082c28f04c6) (w 0x36c06e80730336 0x5640ad810f02be 0xbec264836709a2 0xf6c04680b105ee)) (q (w 0x13423984470176 0x131423580f907ea 0x121a082c427020a 0xa7424182cf0426) (w 0x23405882e501c2 0xfd402680bb07b6 0xf6a082c10508fe 0xf14058808d016a))) (q (q (w 0xb14166807b05fe 0x109c082846b098a 0xeba082c3f5009a 0x2c41e2803f017e) (w 0x10ec1fa808d091e 0x132c16682ff084e 0xa741c1847e817f 0x57c16d830301ae)) (q (w 0x37c06d80f702b2 0x53c0a18145023a 0x11cc22382c9090e 0x1324046807b0822) (w 0xbe417082f706ce 0xfd406083c5091e 0x56605d83db084e 0x11fc0bfc29f0439))))) (q (q (q (q (w 0xebc01f81170982 0x123c17d84d10186 0x109c1fa80c1078a 0xb3c24380bb07b6) (w 0x10ec05f81590906 0x1fc20980b0817f 0x90c046833b00fa 0x56405b83da82b3)) (q (w 0x11dc07683af03c2 0x104423984470642 0x72c1ab842707ea 0x10ec26282cd05fe) (w 0x56605f846b0906 0xf401f801f075d 0x10ec082845307ea 0x7b41e2401f82b2))) (q (q (w 0x26c230833500f6 0x7c1e883f50112 0x114c05f846b098a 0x10ec1fa8427020a) (w 0xd60d48034803f 0x62205fc07b0975 0x1340e44105807e 0x62601f836282b3)) (q (w 0x66e1f982d307d5 0x67e1d384890311 0x131c12482d10861 0x7b61648210834b) (w 0x604d80010161 0x6ee0e881bb039d 0x74600382cf066d 0x8461d382d10761)))) (q (q (q (w 0x212124c08d0209 0xb3c257405980b2 0xcde1698372810b 0x8aa1b9c1f30a59) (w 0x8ba028c051002a 0xc2c087431f863e 0x2341c54295852a 0xba402b438b89ba)) (q (w 0xf74046843c80af 0xeb2174c305059e 0xf62182c3b1059e 0x10f21d7c3dd059e) (w 0x106a1d8c439059e 0x4a1e2c3bb00f6 0x26c21643d180f6 0x2c21edc3e70892))) (q (q (w 0xe52047c47b011e 0xfd620e83bd00f6 0xe92208c1db035d 0x3e424f4413817a) (w 0xd3e1a7841a884f 0x10d221dc1170909 0x108a222c43704aa 0x3e425a435386a6)) (q (w 0x63e0c78170888f 0x11da1efc3df02e1 0xfc1f9445383b6 0x7ac07343ad875a) (w 0x117e168852881cf 0x1ec1c2814f09a9 0x62603d8188870b 0xbec268810d0491))))))) (q (q (q (q (q (q (w 0xd4067410d89ba 0xcd41b6819c819f 0x75c19e419d8722 0x93c07684770466) (w 0xf0a127c0e106b2 0x84c1e385630586 0x7bc287840b077e 0x6f425841ef8772)) (q (w 0xed407c8393003e 0xf04287831f0112 0xf0a161c1b1076e 0x143c16182cf0546) (w 0xc42161c213078e 0xa8c1e181dd022e 0x6c41e081ef0086 0xe6416183bb076e))) (q (q (w 0xbf2021c50f0186 0x7a0d8c233046a 0xb241e141dd857a 0x7be16882d3078e) (w 0x1061cf80410831 0x8ce1fb849307d5 0xb4c139819f07d5 0x1094184831c833f)) (q (w 0x10720cfc19f075a 0xef211ac42505a6 0x3e412441ef83de 0x9ce1cf8423082a) (w 0xe5419a808d0a9d 0x27a095c3350256 0x694164854905a6 0xfc06183aa813f)))) (q (q (q (w 0x53c27e8384834b 0x150c0ee42c3811a 0x2b417b837901be 0x36c16d8539020e) (w 0x3dc06e80c701e6 0x130c07c844308de 0x3de169845e815b 0xb0a17ec2c908f9)) (q (w 0x123c03d82f905c2 0x108c05d83d707e2 0x3dc233844308de 0x10dc17e84c709fe) (w 0x2b2161c0f708ce 0x4341b184a50292 0xda41f881a500f6 0x30c1e083d70756))) (q (q (w 0x11bc21180c10176 0xaa410684370886 0x2b607b84670586 0x374093811f0971) (w 0x4360a2814301b6 0x50e21282cf0851 0x8240ef801d060d 0x58405280a70072)) (q (w 0xcb4038808b00ca 0x52406a83010972 0x3d407c80c7094a 0xd8c06e80db05f2) (w 0xbec17582f705e6 0x7601f807b0166 0x7409d801b0439 0x2cc1b182f905de))))) (q (q (q (q (w 0x64c1f1807b007e 0x30c1db83cd0742 0x15241d880c10176 0x130c219842b013e) (w 0x2b407d80f9018e 0xa8c02c831a8037 0x43400f82bf054a 0x53c05982f905c2)) (q (w 0xedc1d084c7007e 0x27c06080c30592 0x2b407c84330856 0x13d404f401b8036) (w 0x3e420a801b00f6 0x3e41f1401b815a 0x119a00dc01b015a 0x1ec021401d81ee))) (q (q (w 0xebc12483048073 0x1212032c0bb0186 0x45c01f83c30156 0x30c03282e9060a) (w 0x91c0a180c10176 0x16419c40718762 0x46c03882a50546 0xaf407e40598036)) (q (w 0x16602c808b8582 0x5c2045c08b09c1 0x4b4037806903f2 0x16404582a30272) (w 0x10c4168843c80b3 0x1be01f838a80d3 0xaba045c2bb003d 0x29627b809f8506)))) (q (q (q (w 0x9ec13782590529 0x43c1868365055e 0x6c052840701be 0x7b416484e3003a) (w 0x84401f81eb0ac6 0x158c0f682c909be 0xdec0528406814f 0x138c00e82bf003e)) (q (w 0x158c0f6806903ea 0xb2034c0a70592 0x7bc03d809d007a 0x101c06f80bd016e) (w 0x1a4122828b01de 0x29c28281f5054a 0xb24271801b09be 0x137a016c56303da))) (q (q (w 0x641354069809a 0xc2c14940198332 0x29e06f8255021e 0x29c14a8019003d) (w 0x6c12f840701be 0x138c00e802d00b2 0xdac04f40198592 0xb403484f70032)) (q (w 0x66151850f0592 0x7606f80d70705 0xb621c82d30861 0x1661ec82d307a5) (w 0x1e00382d30999 0x42c17681170611 0x1a600c801b021e 0x30c182806f048d)))))) (q (q (q (q (q (w 0x1be00c84e10036 0xb4c1d6409f875e 0x29e0cd803f074e 0xa1c0b882a7000d) (w 0x27406c8275031a 0x6c05b80a7033e 0x1e00c819b0582 0x164247808d03d1)) (q (w 0x66c00d807b000e 0xb400f812504c6 0x7a426e40078032 0x2f402c80a7011a) (w 0x6c00381ef016a 0xb400f81250336 0x1e10982bd0032 0x10941cf811704e5))) (q (q (w 0x2ec1e5402d8032 0x6411a80c3005a 0x1e00383e1000e 0x91c1d8801b00c9) (w 0xb6003801909c2 0xfc03484b709a5 0x1c40a880c3060a 0x91c1d8801b04d2)) (q (w 0x166003801909c2 0xd9c18180d70525 0x103423882f705b6 0xebc08b84d302ba) (w 0x30c05d83050736 0x3941d8820d0036 0x1c00c84e1048e 0x27a02cc0590202)))) (q (q (q (w 0x138401680590176 0xb600380190762 0xb6c08783030039 0x1034238836709a2) (w 0x44c08b82f705f6 0xfc08284d302ba 0xebc123806f05d2 0x3fc06180bb060a)) (q (w 0x50c270801b03a2 0xafc00383b1041a 0x760168019003e 0x134c016c0c30609) (w 0xba40ad832705ca 0xec409284e10036 0x640038143003a 0x2ec00c8007048e))) (q (q (w 0x1e00c800709c2 0xfb415a84bf091d 0x1a00cc12504ca 0x4840ab401b82fe) (w 0x53c21d401d82ba 0xc1403d81e50312 0x2ec14e814305d2 0x91a02cc0070186)) (q (w 0xb3c1e14065853a 0x1be1e3829d00d3 0x6c003806500b2 0x1c00d806e80e3) (w 0x27614e800680df 0x56c07980190a85 0x7dc17b84c906f2 0x49405d83af05d2))))) (q (q (q (q (w 0x91c12e807b003e 0x37c15683b1051a 0x2740a1806f01b6 0x4c403880d9018a) (w 0x66003801b051e 0x1c00c82a103a1 0x149a00cc09d0036 0x162037c2770512)) (q (w 0x1c00d806501b2 0x82c02b81c680b3 0x1bc02a817302fa 0x64032829d0496) (w 0x1ec02c80070036 0x66003801b00ca 0xb202bc069078d 0xa740a180570032))) (q (q (w 0x121200cc01b000e 0x2cc08b82f905ae 0x91c01f818900f6 0xab406f80c3060a) (w 0x15c00c801b0286 0x304003801b053a 0x6e28d80068033 0x6400d829d09c1)) (q (w 0x662748007800e 0xcd200dc0070599 0x1c28f402d800e 0x494083829680af) (w 0xdda02cc0070726 0x80400f4065800e 0x1be12e801e80d3 0x942038c2b104c5)))) (q (q (q (w 0x1c126409d800e 0x29e00382c6813f 0xaaa055c205003d 0xac413040ad800e) (w 0x35e00380ec81ab 0x72a06cc0070665 0x1c18b40dd800e 0x3b6003838e81cb)) (q (w 0xe42070c00701c1 0x1c1ca40ef800e 0x3ee1c4801e81ef 0x11da018c031003d) (w 0x1c1fd40fd800e 0x416003837c81ff 0x7a085c007035d 0x1c0aa410d8a12))) (q (q (w 0x486003849c8227 0xb2a084c0070211 0x1c162412d800e 0x4e600381b48263) (w 0x128209dc0070649 0x1c2074143800e 0x54600384ba8293 0x7a002c2b10009)) (q (w 0x1c0d6406b80d6 0x55e258801e82ab 0xe4a036c00700d9 0x1c05f415b800e) (w 0x21e0038086817f 0x13ca0aec007047d 0xac41034161800e 0x62600381f082ff))))))))) (q (q (q (q (q (q (q (q (w 0x14420c6c2bf003d 0x1c02d4193800e 0x66600383f480b7 0x7a0cdc007084d) (w 0x1c208401f87be 0x696003824e833f 0x6720d6c00708a5 0x1c1a3419d800e)) (q (w 0x1e003812a835f 0x4ae07782550a6d 0x6d621b80ff0869 0xfcc1f584a70159) (w 0xfc42758382838f 0x88c1ee41cb87de 0x30401c41d188da 0x77e13e84948073))) (q (q (w 0x10520f2c03d09e1 0x3621b8435001a 0x10b20f4c0b70795 0x7b621c8431066e) (w 0x7be21283370831 0x73a0f8c1250325 0x10641cf817d0a56 0x79e0e9833703ce)) (q (w 0x13720fbc2a30849 0x30c1f081f98626 0x10541e580e105ca 0x5be0b7821e8403) (w 0x394277835300c5 0x105c20f816d069a 0x5ec0f74063851e 0xa3c0388063072e)))) (q (q (q (w 0x7ba0b6c191030a 0x5b4211829d0246 0x106c07e81d30316 0x8ec11c816f02e2) (w 0x107404180d7046e 0xaca041c3cb0402 0x8a414f835303f6 0xcdc20c81a1099e)) (q (w 0x74c164841b084a 0x35c07e84ef046e 0xf2c100841d01ca 0x18a041c083042e) (w 0x145c07e81e703c2 0x109414f81bd0846 0x8dc11c841b0546 0x6cc06e8357013e))) (q (q (w 0x107404183b50432 0x3da031c3cb0402 0x2ec03140838112 0x3be25580ee813f) (w 0x118a091c03f0259 0x16c1f0416d83a2 0x5820b7c4150836 0x1ac086405980b2)) (q (w 0xa6412f40318062 0xc4034820f0302 0x3dc1f0406b82ae 0x8b4044806b00ea) (w 0xbc41ae406b80d2 0x62c0b881a10832 0x19c1f0820f02e6 0x22401b806b06ea))))) (q (q (q (q (w 0x1a40ab822d032e 0x10740e980fc806f 0x14420c4067813e 0x5860ec81f680d7) (w 0x107407e807100d6 0x1c4028406b813e 0x6c2028c419053a 0x106c03c809905aa)) (q (w 0xf840c7802d0162 0xed4038805d007a 0x86424581e7039e 0x85c17281e102fa) (w 0x35c07080fd00ce 0x107420b83f9083e 0x1442128419013e 0xe7c281841480a3))) (q (q (w 0x3841728063016e 0x41202ec3e10836 0x63c1a9823d0412 0x76c0f1841900a2) (w 0x105c20f80b7073e 0x17411080630146 0x107406b80fd0372 0x58420e4051813e)) (q (w 0x21a02ec051013e 0x108c261806b06a6 0x18e02881970346 0xa7c21184c30255) (w 0x106403184cf0842 0x3f402881d300ba 0x392028c09f083a 0x45c091405d89de)))) (q (q (q (w 0x6600c84b280c7 0x10f2033c1c1038d 0x37c01d406b82da 0x641f783e107c6) (w 0x10f200cc0e505c2 0x2340cc403b89ca 0x1e605b80bd07a6 0x21a04fc1af02b1)) (q (w 0x10ac0b5816701f2 0x5a40b58506820b 0x59404f405d80ba 0xa74221409f82ce) (w 0x1742154117820a 0x37c077827080bb 0x3be220816b02ca 0x77204fc09f07c9))) (q (q (w 0x1bc245412380ba 0x174221812301de 0x27c21f8117020a 0x264058405d882e) (w 0x1dc0ca4047808e 0x1ec07b406f80ba 0xe8c05e83b880ef 0x7e14f801e813f)) (q (w 0x17402b80270a75 0x11c29d81b081df 0x3f406b82e503ae 0x4ba082c05d01c2) (w 0x7140e482d903ae 0x384016834900fe 0x7cc027411780ba 0x48e10d83c2809f)))))) (q (q (q (q (q (w 0xb72097c05d0971 0x17416f415980ba 0x59602e82d482c3 0x14320b3c05d05b1) (w 0x1742a0416980ba 0x5b602e853a82d7 0x14e2039c05d00e5 0x17419d417b80ba)) (q (w 0xe02e80028303 0x692030c05d00c1 0x1740d8418580ba 0x20e041810c80bb) (w 0x5fc28c418b80ea 0xd406a815682ff 0x7ac0e640358356 0x55e26c802f0356))) (q (q (w 0xc4c1d581f10741 0x38417280b109a6 0x13640448031031f 0xc20c8c03504be) (w 0x66601a819584be 0xd4c21183830829 0x68e01a80ed06ce 0x58413f834101fd)) (q (w 0x10d41fe800d01be 0xf0207fc1f10872 0x1f403d80ff017a 0xd9405880110346) (w 0x38407280f705ca 0x840e181910332 0x136401a81570112 0xf8c0f880308023)))) (q (q (q (w 0x4412f83e107e2 0x142c26c8089006a 0x460d584d9005e 0xee2010c0b90521) (w 0xd2a017c455029e 0x2d41e7403583b2 0x12c04a81608173 0x614037802d01ee)) (q (w 0xb9402383f9083e 0x6dc085406f81c2 0x3841a481d5038a 0x9ec28283f281ff) (w 0xef2042c143010a 0x49415a40438086 0x59c19f410b8462 0x1a41c3821882af))) (q (q (w 0xedc0f883c082cf 0xfc403d80588323 0xf8a02cc19103e2 0x1660c8805900ee) (w 0x57c0b6814d05b5 0x56c09d801d004a 0x49412184dd011a 0x11bc20484370662)) (q (w 0xc8c17f83f10846 0x86c240801b05ce 0x1de0fd8188803b 0xb9401880bd0951) (w 0x57e12f801d01c2 0xf40d0849108b9 0x113c11584cf0432 0xfc407e833703a6))))) (q (q (q (q (w 0x384172843702be 0xa940c6800e8313 0x7407e81d3050a 0x3e0c4847d02be) (w 0x102a00ec2790285 0xbd41ab809d03a6 0xf41f8807b0166 0x108c0be82170376)) (q (w 0xfc204ec00f0782 0x3c1e08437017e 0x51a05fc45d0846 0xc41f8812500f6) (w 0x2fc00d8323086e 0x27412f847501be 0x27600783c10846 0x38417283d107e1))) (q (q (w 0x113c00783c10846 0x194240409d813a 0x3c1e08423013a 0x25604a80f6801f) (w 0x9e0138029010d 0x43a014c49708ad 0x23a043c0c7018a 0x5841b0409d807a)) (q (w 0x41420a40bf84ae 0x43e21880c58866 0x4a6094816b0631 0x4a2066c0cd01a1) (w 0x15a068c13500be 0x22408641438136 0x1a40c5851882bf 0x62e03f80b28313)))) (q (q (q (w 0xb9405980210291 0x116416d402181c2 0x612059c09b02f6 0x7cc297414982c2) (w 0x39c0bc84f6830b 0x5e61a1818481cf 0xd423641858752 0x57c02b4035890a)) (q (w 0x12e025818a831b 0x820c5c21b076d 0xb941ad40218072 0x8420c841501c2) (w 0xca42a880ae8043 0x384172806d00aa 0x1b4098842c80db 0x151c2a8808e8323))) (q (q (w 0xb940df81ad009a 0x5ac29a419981c2 0x1004227805b0706 0x8413481990892) (w 0x3b41b3807d003e 0x43c21641998322 0x6440cc83fd085e 0x2f402041998042)) (q (w 0x1054037805b076a 0x10620e841b0832 0xf12037c0210332 0x2e20a1c1430436) (w 0x112422583b902ba 0x84036807b0286 0x2e605e83b680db 0xff421980950291))))))) (q (q (q (q (q (q (w 0x41407082e5008e 0x10c4217842d0096 0x84036843307fa 0xd7a036c0e105ca) (w 0x31c012815903e2 0x9a404d805b02b6 0x1f409280e509de 0x6b4209402580fe)) (q (w 0x9422b8449078a 0x9603780210322 0x2540b2805d01ad 0x9040258047021e) (w 0x10f4218842f085a 0x1b4012843307fa 0x374070835705ca 0x9601080410042))) (q (q (w 0x22411681fb056d 0x13bc218812500ae 0x106012802101ca 0x36c08083370231) (w 0x5dc08984f90982 0x25c1a28315022e 0x15c07f816902f6 0x6b426b804d010e)) (q (w 0x88413481250036 0x7b2023c07f00fa 0xedc01082190546 0x1ec0128041008e) (w 0x5ac1af40418262 0x38417280b103e2 0x11e09280e509de 0xee402380b505c5)))) (q (q (q (w 0x10b4134807d00f6 0xba023c0410802 0x3dc06c82e3016a 0x1042168125008e) (w 0xbc0c68024805f 0x11c0b383b8808f 0x20c012802f00f6 0x96a017c025005e)) (q (w 0x154c171404780f6 0x104023802d01ee 0x3ec0124041805e 0x7a2012c041005e) (w 0x6b41cf82f109ba 0x105407082e50832 0x860128021083a 0xb9404780b700a5))) (q (q (w 0x5fc00280e10012 0x8403a822b007a 0x2606980cc800b 0x2400a835500e1) (w 0x8ac00280110406 0x16010807502fa 0x26016803d0455 0x3f2002c0050042)) (q (w 0x460be802d03ca 0x106c211803d0001 0x9a401b801f0456 0x620a80050042) (w 0x9601080050311 0x16c20280a10029 0xf405581970066 0x8ac28c800f099e))))) (q (q (q (q (w 0xd9c03a801f03a6 0x14076801101fa 0x115a008c021004a 0x10c01e821500b6) (w 0x44004807b0456 0x601080250002 0x74c26781bd06dd 0x140be80fd003e)) (q (w 0x272002c0250042 0x14218822b0176 0x9400080e105ca 0x3c23340018042) (w 0x3e40958420800b 0x3e00280010013 0x37c1ea848d0aa9 0x7c429f808d0612))) (q (q (w 0x1407c800f024a 0x6c26b80e505c2 0x1404117400f8002 0x45408880728023) (w 0x97c0078030802b 0x3440cd401f8002 0xfe40b781510326 0x3c002834f0836)) (q (w 0x12400a4021803e 0x37c0aa84590a7e 0x26c04b8225088e 0x39417080f90936) (w 0x1ca012c01b09ae 0x1ac053826701d6 0x7ec08081630146 0x7740458109065e)))) (q (q (q (w 0x4fc09e804502d6 0x1fc064811b023a 0x64c0cd80b100fa 0xb941a8802501ee) (w 0x8406e80e106fe 0x1407c800104be 0x48a007c01f001e 0x5a41a28177061e)) (q (w 0x1ec023808701fe 0x3841a480a900fe 0x7e04b801b09ae 0x8609884ad028d) (w 0x52c22a80770069 0x89c07980e90462 0x7fc06f8155025a 0x5a400f8361056a))) (q (q (w 0x25c04980a9010e 0x6c26b84ef051e 0x33c010807f0442 0xb84092800f01aa) (w 0x27a00fc00101ca 0x1ec00f805709a6 0xb9400780cf0042 0x35407282e101c2)) (q (w 0xf1200fc1250002 0x18c0a383a5017a 0x26c24d8225071a 0x49400080e505c2) (w 0xa7c28984bc8043 0x58a012c00f008e 0xce231802f82ba 0x94019814d0215)))))) (q (q (q (q (q (w 0x594113832b026e 0x11406380f3020e 0x56c03e807f007a 0x15c07b80b10276) (w 0xb94092801f0042 0x39427782e101c2 0x54c00a84b4803f 0x69c10c83b8802b)) (q (w 0x3dc03d80690946 0x1532010c15f00ae 0x504059814b0436 0x4b40a980f3022a) (w 0x2a403f83c502aa 0xe3424d80e505c2 0x9604d84030002 0xb40a380490029))) (q (q (w 0x8941c68459004a 0xb8404d80970936 0x400d84d701ca 0x9606580be802b) (w 0x96c136827d08a9 0xd942268451095a 0x38a019c05701ca 0xcc0c284bd01be)) (q (w 0x1ec01e8045004a 0x3dc058807d00fe 0x7c010801509a6 0x384172800f051e) (w 0x5600080e506ca 0x18c00fc079074d 0x54000846508d2 0x8601b834e802b)))) (q (q (q (w 0x106401e81790625 0xdc20d805700b6 0x5400780510042 0x14fc008838c801f) (w 0x7c409280890136 0x135c07282e101f2 0x407683670036 0x4340aa845a802b)) (q (w 0x12ca00dc0890152 0x22404d801b0022 0xd9c07082e501f2 0x8600a800101da) (w 0x13ec0b983810305 0xea41d1803d097a 0x134c07b80b1027e 0xb94010819300ae))) (q (q (w 0x4072836501c2 0x4c01883da8043 0x26c00d80e105ca 0x4e00080f9002a) (w 0x6c00981f50339 0x5400080f90136 0x9bc0b984bc8027 0x3ac017845b0892)) (q (w 0xc5419581010232 0x1140b681090062 0x32408e813f007a 0x15c0cd80f70162) (w 0x8402a80130326 0x3941728365002a 0x412f82a901c2 0x441a7401381f2))))) (q (q (q (q (w 0x3b41b380f90112 0x400980088037 0x6e009801a8013 0x17c09a81290161) (w 0x64c0cd80f705ca 0xfe4004801b01c2 0x2600780050026 0x26004829d001d)) (q (w 0xa7420e80150009 0xa2007c00f0012 0x24044800f021a 0xb94269801e801f) (w 0x26007800901c2 0x10bc1fe80c50859 0x1f40ab8174801f 0x47c097401380fe))) (q (q (w 0xb40a38049024e 0x62a00ac0e505c2 0x10f4095801500f6 0x10cc00681df0502) (w 0x37c0728365086e 0x560008435082a 0x18c1d0807b0171 0x10e420a8001086a)) (q (w 0x4cc030401b8012 0x5140248045003f 0x8607b802d028e 0x10d406f80150036) (w 0x407282e1082a 0x20200ac0090872 0x9ec0de826f02e6 0x7ac00b82af02e2)))) (q (q (q (w 0x97c018800e802f 0x940188016804b 0x3941b2825f0862 0x421a841501be) (w 0x37c0108009002a 0x3941708415086a 0x51200bc0010012 0x2640c7401f803e)) (q (w 0xff40e185050026 0x4142164021882a 0x10c41fe84330042 0x6d40c3827b002a) (w 0x3421a841501be 0x400b80e506ca 0x9c0c740218012 0xff40e185050026))) (q (q (w 0x61c13d8445086e 0x10d420a80df036a 0x40728365001a 0x4640c0819e8027) (w 0x3ac0018161062a 0x4b401380f501de 0x10b42a5805702aa 0x6d40c380210026)) (q (w 0xff421980df001a 0xd9421b8431086a 0x111400a82a901ca 0x1f403f8001002e) (w 0xe82001c009082a 0x152c01f827b0a0a 0xc0168001001a 0x240728365002e)))))))) (q (q (q (q (q (w 0x86c01d4003802a 0xffa006c20f02e6 0x2ac007804f06e6 0x18c1d0800d00d2) (w 0xd9421c843501be 0x105403d83b701ca 0x24001843100ea 0x7c0a3400d8002)) (q (w 0xb401180df0092 0x394170800d01ee 0x2420a8001086a 0x3e14e8002801b) (w 0x2dc00c400d801a 0x340018499015e 0x3dc04480e105ca 0xb42a580010036))) (q (q (w 0x600780090036 0x2620a80038072 0x1a006c0bb0001 0x1e00680010186) (w 0x2400181f90795 0xb9406180bb000e 0x42000c00101c2 0x3e404480ed06ce)) (q (w 0xae40fd84a28007 0x56c078829b04a6 0xf8c07284ef024a 0x70405640078352) (w 0x3741b884a707e6 0x41f5829d0013 0x3b41b381ca801b 0x40738008801f)))) (q (q (q (w 0xf9c19b83f28013 0x4e00083ea8023 0x41178089000d 0x7f408140078352) (w 0x56c09c81e10056 0x13b409080910446 0x3841a883ed0792 0x5405b800c802b)) (q (w 0xfac1f1828f0386 0x1c00083e907e6 0x36190839c800f 0x41f1800303e1) (w 0x162001c007000a 0xf8c05e80b70016 0xfcc001800d0002 0x41f580e106b2))) (q (q (w 0x40084003800e 0xe001800107d6 0x19a002c14f0109 0xdc403283b3017a) (w 0x77400083f701ba 0x1e14e80038006 0x2e000800f07c5 0x1c00581950011)) (q (w 0x2f400283b28013 0xfbc001851d0012 0x2c01840058002 0xf240ed812107d2) (w 0x97c05e80b5073a 0x400283e7000e 0x53c00e8232800b 0xb2428e80050766))))) (q (w 0x292002c0010006 0x4164823303a6 0xe0098003000a 0x3041d9806507ed) (w 0xf82002c0010006 0x1410980030002 0x107c2 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2261233 : (runProg 5 (evenMask 217) (s2261233,get4 s2261233 0) p2261233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h23 h55 h59 h61 h80 h95 h96 h97 h107 h108 h110 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u96 (R u95 (R u80 Z1635 80) 95) 96)
  have u88 := (R u96 (R u95 (R u80 Z1640 80) 95) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u122 := (R (R u126 (R (R (R Z3226 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3227 u94 94) u110 110) u125 125) 126) u128 128)
  have u106 := (R u122 (R u108 (R u98 Z2157 98) 108) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u107 Z2102 107),Z3993,(R u1 Z9 1)⟩,⟨(R u107 Z542 107),Z2654,Z4160,(R u107 Z542 107)⟩,⟨(R u18 Z1087 18),Z3488,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u107 Z1792 107),Z3861,(R u107 Z1792 107),(R u107 Z1792 107)⟩⟩,⟨⟨Z194,Z2276,(R Z4044 u91 91),Z194⟩,⟨(R (R Z665 u79 79) u93 93),(R u126 (R u118 Z2788 118) 126),(R (R Z665 u79 79) u93 93),(R (R Z665 u79 79) u93 93)⟩,⟨Z1242,Z3578,Z1242,Z1242⟩,⟨Z1880,(R Z3902 u93 93),Z1880,Z1880⟩⟩,⟨⟨Z309,(R u63 Z2390 63),Z4091,Z309⟩,⟨(R u96 (R u80 Z822 80) 96),(R u126 (R u122 Z3004 122) 126),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3651,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u118 (R u98 Z1950 98) 118),Z3935,(R u118 (R u98 Z1950 98) 118),(R u118 (R u98 Z1950 98) 118)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z2538 u97 97) u114 114),Z4130,(R u1 Z423 1)⟩,⟨Z941,Z3333,Z941,Z941⟩,⟨(R (R Z1522 u32 32) u62 62),Z3774,(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨Z2028,(R (R Z3964 u79 79) u91 91),Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z2122 34),Z4007,(R u65 Z28 65)⟩,⟨Z618,Z2683,Z618,Z618⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z3500,(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R u98 Z1826 98),Z3875,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z2323 u110 110) u111 111) u125 125),(R Z4048 u91 91),(R u1 Z212 1)⟩,⟨Z735,Z2859,Z735,Z735⟩,⟨Z1259,Z3596,Z1259,Z1259⟩,⟨Z1892,Z3912,Z1892,Z1892⟩⟩,⟨⟨(R u23 Z317 23),(R u63 Z2402 63),Z4104,(R u23 Z317 23)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u122 (R u108 Z3111 108) 122),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1397,Z3686,Z1397,Z1397⟩,⟨(R Z1984 u55 55),(R Z3940 u79 79),(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩,⟨⟨(R u65 Z446 65),Z2594,Z4137,(R u65 Z446 65)⟩,⟨(R u18 Z981 18),Z3341,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3803,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨Z2039,(R Z3971 u79 79),Z2039,Z2039⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u108 (R u107 Z2254 107) 108),Z4011,(R u1 Z99 1)⟩,⟨Z628,(R (R (R Z2721 u54 54) u55 55) u61 61),Z628,Z628⟩,⟨(R u23 Z1186 23),Z3542,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u108 (R u98 Z1839 98) 108),Z3883,(R u108 (R u98 Z1839 98) 108),(R u108 (R u98 Z1839 98) 108)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2328 u111 111) u125 125),(R Z4056 u93 93),(R u65 Z232 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z2912,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1288,Z3613,Z1288,Z1288⟩,⟨(R Z1903 u97 97),Z3916,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨Z333,(R (R Z2460 u16 16) u44 44),Z4110,Z333⟩,⟨(R u82 (R u65 Z864 65) 82),(R u63 Z3270 63),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1453,Z3739,Z1453,Z1453⟩,⟨(R (R Z2010 u111 111) u119 119),Z3951,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z460,(R (R Z2620 u55 55) u59 59),Z4145,Z460⟩,⟨Z1023,Z3445,Z1023,Z1023⟩,⟨(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114),Z3826,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114)⟩,⟨Z2043,(R Z3976 u79 79),Z2043,Z2043⟩⟩⟩,⟨⟨⟨Z139,(R u108 (R u107 Z2258 107) 108),(R Z4038 u91 91),Z139⟩,⟨Z633,(R u118 Z2732 118),Z633,Z633⟩,⟨(R Z1208 u32 32),Z3560,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1866,Z3895,Z1866,Z1866⟩⟩,⟨⟨Z262,Z2342,(R Z4061 u93 93),Z262⟩,⟨(R u80 Z818 80),(R (R Z2938 u59 59) u61 61),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u122 (R u82 Z1323 82) 122),Z3637,(R u122 (R u82 Z1323 82) 122),(R u122 (R u82 Z1323 82) 122)⟩,⟨(R u34 Z1916 34),Z3928,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R Z378 u16 16),Z2512,Z4125,(R Z378 u16 16)⟩,⟨Z917,Z3319,Z917,Z917⟩,⟨(R (R Z1471 u31 31) u61 61),Z3762,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2019,Z3957,Z2019,Z2019⟩⟩,⟨⟨Z517,(R (R Z2646 u119 119) u123 123),Z4155,Z517⟩,⟨(R u23 Z1038 23),Z3463,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u107 Z1777 107),Z3835,(R u107 Z1777 107),(R u107 Z1777 107)⟩,⟨Z2054,(R Z3983 u91 91),Z2054,Z2054⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u107 Z2103 107),Z3997,(R (R u1 Z18 1) u2 2)⟩,⟨Z565,Z2679,Z4162,Z565⟩,⟨(R u118 (R u82 Z1109 82) 118),Z3489,(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,⟨(R Z1795 u97 97),Z3864,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R u1 Z205 1),(R Z2299 u61 61),(R Z4045 u91 91),(R u1 Z205 1)⟩,⟨Z671,(R u126 (R u118 Z2793 118) 126),Z671,Z671⟩,⟨Z1247,Z3579,Z1247,Z1247⟩,⟨Z1881,Z3906,Z1881,Z1881⟩⟩,⟨⟨(R u23 Z310 23),(R u63 Z2392 63),Z4093,(R u23 Z310 23)⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R (R Z3092 u44 44) u58 58) u59 59),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3661,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1958,Z3936,Z1958,Z1958⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z2539 u97 97) u114 114),Z4131,(R u1 Z426 1)⟩,⟨(R (R Z964 u87 87) u91 91),Z3335,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R Z1526 u32 32) u62 62),Z3784,(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩,⟨Z2029,(R (R Z3965 u79 79) u93 93),Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u108 (R u107 Z2198 107) 108),Z4008,(R u65 Z29 65)⟩,⟨Z619,Z2692,Z619,Z619⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z3538,(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R u108 (R u98 Z1827 98) 108),Z3880,(R u108 (R u98 Z1827 98) 108),(R u108 (R u98 Z1827 98) 108)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z2324 u110 110) u111 111),(R Z4051 u93 93),(R u1 Z213 1)⟩,⟨(R (R Z745 u16 16) u31 31),(R (R Z2883 u54 54) u55 55),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨Z1260,Z3598,Z1260,Z1260⟩,⟨Z1893,Z3913,Z1893,Z1893⟩⟩,⟨⟨Z318,Z2435,Z4105,Z318⟩,⟨(R u18 (R u1 Z840 1) 18),(R u63 Z3235 63),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1398,Z3688,Z1398,Z1398⟩,⟨(R (R Z2005 u111 111) u119 119),(R Z3944 u91 91),(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2615 u55 55) u59 59),Z4138,(R u65 Z449 65)⟩,⟨(R u18 Z983 18),Z3395,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3805,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨Z2040,(R Z3972 u79 79),Z2040,Z2040⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u108 (R u107 Z2255 107) 108),Z4014,(R u65 Z125 65)⟩,⟨Z630,(R (R (R Z2722 u54 54) u55 55) u61 61),Z630,Z630⟩,⟨(R u23 Z1188 23),Z3543,(R u23 Z1188 23),(R u23 Z1188 23)⟩,⟨(R u108 (R u98 Z1840 98) 108),Z3884,(R u108 (R u98 Z1840 98) 108),(R u108 (R u98 Z1840 98) 108)⟩⟩,⟨⟨(R u65 Z233 65),Z2330,(R Z4057 u93 93),(R u65 Z233 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R (R Z2933 u58 58) u59 59) u61 61),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u18 Z1290 18),Z3620,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1905,(R Z3919 u79 79),Z1905,Z1905⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z2488,Z4111,(R (R Z347 u79 79) u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u63 Z3272 63),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1464,Z3745,Z1464,Z1464⟩,⟨Z2011,Z3952,Z2011,Z2011⟩⟩,⟨⟨Z472,(R (R Z2641 u119 119) u123 123),Z4147,Z472⟩,⟨(R u23 Z1025 23),Z3452,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z1746,Z3830,Z1746,Z1746⟩,⟨Z2044,(R Z3977 u79 79),Z2044,Z2044⟩⟩⟩,⟨⟨⟨Z146,(R u108 (R u107 Z2259 107) 108),(R Z4040 u91 91),Z146⟩,⟨Z634,(R (R Z2752 u119 119) u125 125),Z634,Z634⟩,⟨Z1235,Z3572,Z1235,Z1235⟩,⟨Z1868,Z3896,Z1868,Z1868⟩⟩,⟨⟨(R Z298 u66 66),Z2344,(R Z4062 u93 93),(R Z298 u66 66)⟩,⟨(R u96 (R u80 Z819 80) 96),(R (R Z2964 u123 123) u125 125),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1343,Z3639,Z1343,Z1343⟩,⟨(R u98 Z1932 98),Z3930,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R Z402 u88 88),Z2513,Z4127,(R Z402 u88 88)⟩,⟨(R u23 Z922 23),Z3321,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3763,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2020,Z3958,Z2020,Z2020⟩⟩,⟨⟨Z518,Z2647,Z4156,Z518⟩,⟨(R u23 Z1039 23),Z3464,(R u23 Z1039 23),(R u23 Z1039 23)⟩,⟨(R u107 Z1780 107),Z3837,(R u107 Z1780 107),(R u107 Z1780 107)⟩,⟨Z2064,(R Z3984 u91 91),Z2064,Z2064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u107 Z2106 107),Z3998,(R u65 Z25 65)⟩,⟨(R (R Z588 u16 16) u44 44),Z2680,Z4163,(R (R Z588 u16 16) u44 44)⟩,⟨(R u118 (R u82 Z1121 82) 118),Z3493,(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩,⟨Z1799,Z3866,Z1799,Z1799⟩⟩,⟨⟨(R u1 Z206 1),(R Z2300 u61 61),(R Z4046 u91 91),(R u1 Z206 1)⟩,⟨(R Z692 u16 16),(R u126 (R u118 Z2794 118) 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1248,Z3591,Z1248,Z1248⟩,⟨Z1882,Z3908,Z1882,Z1882⟩⟩,⟨⟨(R u23 Z314 23),(R u63 Z2396 63),Z4095,(R u23 Z314 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z3094 u44 44) u58 58) u59 59),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3670,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R Z1982 u55 55),Z3937,(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩,⟨⟨Z429,(R u34 (R u18 Z2551 18) 34),Z4135,Z429⟩,⟨Z970,Z3337,Z970,Z970⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3787,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z2030,(R Z3967 u79 79),Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u108 (R u107 Z2200 107) 108),Z4009,(R u65 Z31 65)⟩,⟨Z621,(R Z2699 u114 114),Z621,Z621⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z3539,(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨(R u98 Z1828 98),Z3881,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z2325 u110 110) u111 111) u125 125),(R Z4053 u93 93),(R u65 Z227 65)⟩,⟨(R Z746 u16 16),(R Z2884 u55 55),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1282 u91 91) u93 93),Z3602,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z1894,Z3914,Z1894,Z1894⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z2458 u16 16) u44 44),Z4108,(R u23 Z320 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1403,Z3703,Z1403,Z1403⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z3945 u93 93),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2616 u55 55) u59 59),Z4139,(R u65 Z450 65)⟩,⟨(R u82 Z1000 82),Z3405,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3806,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨Z2041,(R Z3973 u79 79),Z2041,Z2041⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u108 (R u107 Z2256 107) 108),(R (R Z4034 u91 91) u93 93),(R u65 Z126 65)⟩,⟨Z631,(R (R (R Z2724 u54 54) u55 55) u61 61),Z631,Z631⟩,⟨(R u23 Z1189 23),Z3545,(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R u98 Z1841 98),Z3885,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u65 Z237 65),Z2331,(R Z4059 u93 93),(R u65 Z237 65)⟩,⟨(R u96 (R u80 Z815 80) 96),(R (R (R Z2934 u58 58) u59 59) u61 61),(R u96 (R u80 Z815 80) 96),(R u96 (R u80 Z815 80) 96)⟩,⟨(R u18 Z1293 18),Z3632,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u34 Z1906 34),(R Z3923 u91 91),(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨Z353,Z2499,Z4112,Z353⟩,⟨(R u18 (R Z900 u2 2) 18),Z3317,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3756,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2013,Z3955,Z2013,Z2013⟩⟩,⟨⟨Z512,(R (R Z2642 u119 119) u123 123),Z4153,Z512⟩,⟨(R u23 Z1027 23),Z3460,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R Z1768 u43 43),Z3832,(R Z1768 u43 43),(R Z1768 u43 43)⟩,⟨Z2047,(R Z3978 u79 79),Z2047,Z2047⟩⟩⟩,⟨⟨⟨Z159,(R u108 Z2266 108),(R Z4041 u91 91),Z159⟩,⟨Z643,(R u126 (R u118 Z2781 118) 126),Z643,Z643⟩,⟨Z1236,Z3575,Z1236,Z1236⟩,⟨Z1875,(R Z3897 u79 79),Z1875,Z1875⟩⟩,⟨⟨Z300,(R Z2354 u62 62),(R Z4063 u93 93),Z300⟩,⟨(R u96 (R u80 Z820 80) 96),(R u126 (R u122 Z2992 122) 126),(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨Z1344,Z3641,Z1344,Z1344⟩,⟨(R u118 (R u98 Z1937 98) 118),Z3931,(R u118 (R u98 Z1937 98) 118),(R u118 (R u98 Z1937 98) 118)⟩⟩,⟨⟨Z406,Z2525,Z4128,Z406⟩,⟨(R u23 Z934 23),Z3325,(R u23 Z934 23),(R u23 Z934 23)⟩,⟨Z1506,Z3765,Z1506,Z1506⟩,⟨Z2021,Z3959,Z2021,Z2021⟩⟩,⟨⟨Z524,Z2652,Z4158,Z524⟩,⟨(R (R Z1070 u87 87) u93 93),Z3465,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u107 Z1789 107),Z3854,(R u107 Z1789 107),(R u107 Z1789 107)⟩,⟨Z2070,(R Z3985 u93 93),Z2070,Z2070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2115 u97 97) u106 106),Z4000,(R u65 Z26 65)⟩,⟨(R (R Z590 u16 16) u44 44),Z2682,Z4165,(R (R Z590 u16 16) u44 44)⟩,⟨(R u23 Z1141 23),Z3495,(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R u34 Z1802 34),Z3868,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R u1 Z211 1),Z2320,(R Z4047 u91 91),(R u1 Z211 1)⟩,⟨(R Z694 u16 16),(R u126 (R u118 Z2799 118) 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1251,Z3595,Z1251,Z1251⟩,⟨Z1886,Z3909,Z1886,Z1886⟩⟩,⟨⟨Z315,(R u63 Z2398 63),Z4097,Z315⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z3096 u44 44) u59 59),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3684,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R Z1983 u55 55),Z3938,(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 (R u18 Z2557 18) 34),Z4136,(R u65 Z443 65)⟩,⟨(R u18 Z971 18),Z3339,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3789,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2031,(R Z3969 u79 79),Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u107 Z2222 107) u111 111) u123 123),Z4010,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z622,Z2700,Z622,Z622⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z3540,(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R u108 (R u98 Z1836 98) 108),Z3882,(R u108 (R u98 Z1836 98) 108),(R u108 (R u98 Z1836 98) 108)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z2326 u110 110) u111 111) u125 125),(R Z4055 u93 93),(R u65 Z231 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R (R (R Z2910 u88 88) u119 119) u128 128),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1283 u91 91) u93 93),Z3603,(R (R Z1283 u91 91) u93 93),(R (R Z1283 u91 91) u93 93)⟩,⟨(R Z1901 u97 97),Z3915,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨Z330,(R Z2459 u16 16),Z4109,Z330⟩,⟨(R u82 (R u65 Z862 65) 82),(R u63 Z3269 63),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1404,Z3735,Z1404,Z1404⟩,⟨(R (R Z2009 u111 111) u119 119),Z3949,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2619 u55 55) u59 59),Z4143,(R u65 Z452 65)⟩,⟨(R u82 Z1012 82),Z3434,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u98 Z1735 98),Z3823,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2042,(R Z3975 u79 79),Z2042,Z2042⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u108 (R u107 Z2257 107) 108),(R Z4036 u91 91),(R u65 Z127 65)⟩,⟨Z632,(R (R Z2726 u55 55) u61 61),Z632,Z632⟩,⟨(R u23 Z1192 23),Z3553,(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z1852,Z3886,Z1852,Z1852⟩⟩,⟨⟨(R u65 Z238 65),Z2333,(R Z4060 u93 93),(R u65 Z238 65)⟩,⟨(R u96 (R u80 Z817 80) 96),(R (R (R Z2935 u58 58) u59 59) u61 61),(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨(R u18 Z1299 18),Z3635,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u34 Z1910 34),(R Z3924 u93 93),(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z372,Z2511,Z4124,Z372⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z3318,(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3758,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2016,Z3956,Z2016,Z2016⟩⟩,⟨⟨Z513,(R (R Z2645 u119 119) u123 123),Z4154,Z513⟩,⟨(R u23 Z1037 23),Z3462,(R u23 Z1037 23),(R u23 Z1037 23)⟩,⟨(R Z1770 u43 43),Z3833,(R Z1770 u43 43),(R Z1770 u43 43)⟩,⟨Z2051,(R Z3979 u79 79),Z2051,Z2051⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u108 (R Z2275 u106 106) 108),(R Z4042 u91 91),(R Z191 u66 66)⟩,⟨Z651,(R u126 (R u118 Z2787 118) 126),Z651,Z651⟩,⟨Z1239,Z3577,Z1239,Z1239⟩,⟨Z1877,(R Z3901 u91 91),Z1877,Z1877⟩⟩,⟨⟨(R u23 Z308 23),(R u63 Z2385 63),Z4079,(R u23 Z308 23)⟩,⟨(R u80 Z821 80),(R u126 (R u122 Z2998 122) 126),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1355,Z3644,Z1355,Z1355⟩,⟨(R u118 (R u98 Z1943 98) 118),Z3934,(R u118 (R u98 Z1943 98) 118),(R u118 (R u98 Z1943 98) 118)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z2537 u97 97) u114 114),Z4129,(R u1 Z420 1)⟩,⟨(R u23 Z935 23),Z3327,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1508,Z3773,Z1508,Z1508⟩,⟨Z2027,(R Z3962 u79 79),Z2027,Z2027⟩⟩,⟨⟨Z529,Z2653,Z4159,Z529⟩,⟨Z1076,Z3467,Z1076,Z1076⟩,⟨(R u107 Z1790 107),Z3858,(R u107 Z1790 107),(R u107 Z1790 107)⟩,⟨(R Z2086 u43 43),(R Z3986 u93 93),(R Z2086 u43 43),(R Z2086 u43 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2261233 ok2261233)
