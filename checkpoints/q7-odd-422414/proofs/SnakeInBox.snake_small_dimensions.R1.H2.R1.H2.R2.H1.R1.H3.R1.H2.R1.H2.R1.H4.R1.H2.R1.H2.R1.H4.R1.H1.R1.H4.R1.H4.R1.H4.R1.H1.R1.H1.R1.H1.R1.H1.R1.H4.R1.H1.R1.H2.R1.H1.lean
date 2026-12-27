import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3288702989) (lf 63228026200147) (lf 139104060407996)) (node (lf 96217938911371) (lf 133603213598867) (lf 51133398212635) (lf 3375425)) (node (lf 50029859659787) (lf 103366643761306) (lf 12987084341976450662480) (lf 3424627)) (node (lf 12081004712) (lf 14564270217) (lf 1135039063399170220) (lf 128653464518686))) (node (node (lf 13355835527) (lf 1360113478899417102) (lf 1089990970819895442) (lf 3326211)) (node (lf 10403094675) (lf 12416622741) (lf 53332555817045) (lf 3440975)) (node (lf 120407194820755) (lf 103916399665309) (lf 1612345848116297766) (lf 3408255)) (node (lf 127005875364007) (lf 5436448843) (lf 1085497268139327664) (lf 117660227125306))) (node (node (lf 11476770955) (lf 3288702993) (lf 9003002018649834406036) (lf 3522847)) (node (lf 47832447000599) (lf 100617327796375) (lf 123709890977997) (lf 3342685)) (node (lf 14832345243) (lf 178126521466952) (lf 1925227) (lf 131951059927056)) (node (lf 15637881001) (lf 5436432399) (lf 16309182643) (lf 128657491050586))) (node (node (lf 1140973575) (lf 32439284441139) (lf 53332287348761) (lf 3277107)) (node (lf 118208171532435) (lf 1531963) (lf 9298154428528259072156) (lf 3309929)) (node (lf 15100797085) (lf 117661167575174) (lf 62129722712109) (lf 100066027552796)) (node (lf 102815948431499) (lf 6510223377) (lf 1990839) (lf 133056611369066)))) (node (node (node (lf 9799024774) (lf 12684992683) (lf 63227757748243) (lf 8658067569)) (node (lf 1187857) (lf 3825639475) (lf 12765570287955624935450) (lf 3522881)) (node (lf 85231410240267290920763402) (lf 4094124077) (lf 123709823844560) (lf 3277173)) (node (lf 56628540153895) (lf 7181279307) (lf 62129454063665) (lf 138549069316126))) (node (node (lf 92918464454791) (lf 97318524510351) (lf 6241853525) (lf 3514795)) (node (lf 14161207443) (lf 16443154581) (lf 68725718605909) (lf 3342675)) (node (lf 120409073868947) (lf 139100906021021) (lf 15638257831) (lf 3539327)) (node (lf 1384489) (lf 7315529805) (lf 63228563054643) (lf 128655343566906))) (node (node (lf 13624270987) (lf 7583703057) (lf 48934106488855) (lf 3260709)) (node (lf 30238650327047) (lf 828762948696850582) (lf 121510733455517) (lf 3514795)) (node (lf 1302559) (lf 14228750536) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 58827026571307) (lf 1504246260973486094) (lf 68727329415253) (lf 138553095848026))) (node (node (lf 25840603750411) (lf 32439284424723) (lf 12691792317210304249880) (lf 3473719)) (node (lf 118209782145159) (lf 32439015923739) (lf 794719) (lf 3457387)) (node (lf 10537345169) (lf 5973286983) (lf 13429788191944845393964) (lf 123155772080156)) (node (lf 129204361715851) (lf 62128917192721) (lf 133056343752886) (lf 1966192)))) (node (node (node (lf 4764852231) (lf 15906349229) (lf 120410953392339) (lf 1056881)) (node (lf 11879456905) (lf 3825639445) (lf 121510733373595) (lf 3227973)) (node (lf 102815008792731) (lf 68723570860085) (lf 194621209395299) (lf 3449251)) (node (lf 56628540137479) (lf 58829979607051) (lf 13577380161131920359472) (lf 117659958689846))) (node (node (lf 900812294652559497) (lf 96768768688270) (lf 14564368595) (lf 3457297)) (node (lf 810733705035423890) (lf 31339772796951) (lf 68725718605853) (lf 3490135)) (node (lf 8043618172539944263826) (lf 1135011022027194524) (lf 62129454243913) (lf 95667175669776)) (node (lf 3825606697) (lf 14832738507) (lf 1666395090623021106) (lf 119861129461846))) (node (node (lf 9887797121271134789642) (lf 97318524493969) (lf 12617996332616565440534) (lf 3162411)) (node (lf 87421443301523) (lf 3825655833) (lf 139103322218709) (lf 3359079)) (node (lf 1288081172555055118) (lf 56630687899719) (lf 129207851638955) (lf 117657945423896)) (node (lf 58827026554891) (lf 1712209) (lf 139104664576213) (lf 1835104))) (node (node (lf 2080497671) (lf 11289668611578937106450) (lf 123709622509721) (lf 3326265)) (node (lf 7969822186296669536392) (lf 1414162721943142426) (lf 6376087583) (lf 3309933)) (node (lf 86871888822416) (lf 7047159881) (lf 132507057873069) (lf 1277980)) (node (lf 1053937981860438154) (lf 132505178546321) (lf 14020102025498824769596) (lf 1053937981860438154)))) (node (node (node (lf 11208302727) (lf 26941189349391) (lf 133605361377491) (lf 3195139)) (node (lf 3422740499) (lf 12685058227) (lf 120960977551514) (lf 3244363)) (node (lf 102814874558603) (lf 8389107765) (lf 16242262243) (lf 3391869)) (node (lf 127005338443943) (lf 119860459298954) (lf 132506990739664) (lf 128655075131446))) (node (node (lf 5033287691) (lf 3288719405) (lf 14832836821) (lf 3408159)) (node (lf 30238247673875) (lf 1396146674501730326) (lf 53332555702301) (lf 3440987)) (node (lf 1286173) (lf 175930450870328) (lf 132506789404873) (lf 119856431841296)) (node (lf 12416524455) (lf 15906513101) (lf 134706483716275) (lf 1753174))) (node (node (lf 1171471) (lf 132503030800529) (lf 972895731106496662) (lf 3457327)) (node (lf 100615985504407) (lf 101717107974297) (lf 139103322218653) (lf 3506535)) (node (lf 10671546511) (lf 56630687883271) (lf 129758144315562) (lf 131951596797976)) (node (lf 10994736881380184383498) (lf 6510223433) (lf 134706416484532) (lf 133056342933606))) (node (node (lf 96216999387275) (lf 102816485367955) (lf 1008925627905638600) (lf 3506491)) (node (lf 50031738724379) (lf 102816351084699) (lf 1843297) (lf 3457393)) (node (lf 160532187676712) (lf 13490512009) (lf 139104396091565) (lf 117658348077086)) (node (lf 4094009387) (lf 1080978823225868432) (lf 139104127525053) (lf 4094009387))))) (node (node (node (node (lf 1138823) (lf 7315267629) (lf 63227623530515) (lf 1139544861982818492)) (node (lf 96217938911367) (lf 1089971177462849682) (lf 50033349713947) (lf 3408193)) (node (lf 50031738740763) (lf 102816283967642) (lf 15101305049) (lf 3473779)) (node (lf 1368103) (lf 15638012041) (lf 1974385) (lf 131951999451166))) (node (node (lf 11208417415) (lf 1360113478899384334) (lf 1744981) (lf 3350935)) (node (lf 12013707411) (lf 16443187381) (lf 53332555817037) (lf 3457359)) (node (lf 102815008776331) (lf 139100906021045) (lf 1612345848116068390) (lf 3441023)) (node (lf 127005338427527) (lf 6241755211) (lf 1990771) (lf 119859250413626))) (node (node (lf 13624254603) (lf 7583703085) (lf 1761367) (lf 3178789)) (node (lf 30238650327059) (lf 12282388647) (lf 139103322218715) (lf 3318163)) (node (lf 14832607389) (lf 1679561) (lf 59930564976683) (lf 133050571571216)) (node (lf 8560118009301034123400) (lf 5436399631) (lf 133605898215603) (lf 131956025983066))) (node (node (lf 25840603766799) (lf 63225610018867) (lf 53332287332377) (lf 3309875)) (node (lf 100615985488007) (lf 33539064487979) (lf 9298167940976408625308) (lf 3342697)) (node (lf 10671562897) (lf 126457260597382) (lf 68726792478797) (lf 102265050841116)) (node (lf 129205167038635) (lf 7583965201) (lf 1892567) (lf 1917034)))) (node (node (node (lf 1105927) (lf 15906218155) (lf 63228026183699) (lf 8658067553)) (node (lf 10035389090457605750796) (lf 4094074931) (lf 12765570287405265141786) (lf 3547567)) (node (lf 85232590957988797898440714) (lf 4094124061) (lf 1859683) (lf 3309941)) (node (lf 30239724199943) (lf 7181393995) (lf 13577380161132188991568) (lf 131953073193006))) (node (node (lf 110510650499207) (lf 96218744414351) (lf 7852466261) (lf 3547567)) (node (lf 12013756563) (lf 9002857885867424759956) (lf 51133398294557) (lf 3408215)) (node (lf 120409073868939) (lf 139100905971869) (lf 15504007335) (lf 83572547584016)) (node (lf 3288670247) (lf 5436448781) (lf 1666395641519816786) (lf 131953878499386))) (node (node (lf 11476885643) (lf 91882494582086001678942224) (lf 12617996333166656897094) (lf 3309861)) (node (lf 47830836371463) (lf 1515577) (lf 139103053766861) (lf 3539297)) (node (lf 17044242358287) (lf 1630279) (lf 1630362445917274154) (lf 86871619387416)) (node (lf 58827831877675) (lf 1504253957957566478) (lf 68727329415221) (lf 126458870415456))) (node (node (lf 2080497675) (lf 63225878470707) (lf 123709622509781) (lf 3506487)) (node (lf 7896026202252887867526) (lf 1414163272303001642) (lf 6510338079) (lf 3506539)) (node (lf 15100780697) (lf 7047028807) (lf 13429788193594314162220) (lf 126454307012636)) (node (lf 129205167022219) (lf 132506252353741) (lf 2072701) (lf 138554572243056)))) (node (node (node (lf 2617434119) (lf 15906218125) (lf 118211795902611) (lf 1056865)) (node (lf 7674638247921714299016) (lf 7852204085) (lf 120410684874907) (lf 3293509)) (node (lf 120407194837147) (lf 68723570860077) (lf 133606435250403) (lf 3187075)) (node (lf 10847144907794660253702) (lf 12175328519691929477130) (lf 132507057856721) (lf 119858981978166))) (node (node (lf 1138699) (lf 96768768655502) (lf 14832804051) (lf 3244315)) (node (lf 954862087519248530) (lf 31339772698647) (lf 68725987057749) (lf 3539287)) (node (lf 8043618172539944263818) (lf 4094107697) (lf 62129454243881) (lf 100065222246416)) (node (lf 7046832169) (lf 15906480331) (lf 16443662563) (lf 123159664394326))) (node (node (lf 774704907479523466) (lf 132503030849705) (lf 14564384979) (lf 3244331)) (node (lf 100615582834835) (lf 3825639449) (lf 123709890928797) (lf 3408231)) (node (lf 1288081172555022350) (lf 6912925767) (lf 129758144512202) (lf 119856968712216)) (node (lf 58827831861259) (lf 6510223437) (lf 139104664576181) (lf 138553498501216))) (node (node (lf 3154239495) (lf 11289920813158069854226) (lf 119311441666201) (lf 3359035)) (node (lf 1269787) (lf 103916399648939) (lf 778327) (lf 3342701)) (node (lf 123155906789528) (lf 14027399367) (lf 139104127639757) (lf 138548935098396)) (node (lf 1053944578930204810) (lf 132506252353681) (lf 14020102025498287898684) (lf 1053944578930204810)))) (node (node (node (lf 13355786375) (lf 26941189316623) (lf 120410953375891) (lf 3227907)) (node (lf 5570224147) (lf 12148170901) (lf 990912328639266970) (lf 3342667)) (node (lf 120407060603019) (lf 8389107757) (lf 1892455) (lf 3416479)) (node (lf 100616656707719) (lf 128656552321162) (lf 132506990739632) (lf 131953610063926))) (node (node (lf 2885902347) (lf 3288719401) (lf 16443449557) (lf 3440927)) (node (lf 17044108140551) (lf 1396146124410372118) (lf 68725987057693) (lf 3473755)) (node (lf 10478164998020038606868) (lf 175930450870320) (lf 132506789404841) (lf 123154966773776)) (node (lf 15637749927) (lf 15906611405) (lf 134706483585203) (lf 138552827412566))) (node (node (lf 17043571204107) (lf 797232803100295312) (lf 1777753) (lf 3522863)) (node (lf 118208171548823) (lf 101717107875993) (lf 139103053717661) (lf 3539303)) (node (lf 87421510402190) (lf 118210990497927) (lf 129207784521898) (lf 1245208)) (node (lf 102816082665643) (lf 7583965257) (lf 138554908508340) (lf 1884262))) (node (node (lf 87420906365063) (lf 133603213615283) (lf 977398781112287384) (lf 3522875)) (node (lf 32437673615379) (lf 846779546229620890) (lf 53332555800657) (lf 3482023)) (node (lf 1417385) (lf 14564335817) (lf 139104127393965) (lf 119857371365406)) (node (lf 3020251149) (lf 1728595) (lf 139104597410012) (lf 3020251149))))) (node (node (node (node (lf 1204359) (lf 7315365933) (lf 63228026216531) (lf 1056863)) (node (lf 711647915559436422) (lf 1089973376486105234) (lf 12765570287955625001034) (lf 3473729)) (node (lf 50031738707987) (lf 1548349) (lf 15101305041) (lf 3506547)) (node (lf 30239724216359) (lf 1663051) (lf 62129722695729) (lf 133051511095326))) (node (node (lf 13356032135) (lf 1360112928808026126) (lf 5973385299) (lf 3449251)) (node (lf 10403111059) (lf 12685058197) (lf 68725987057755) (lf 3490127)) (node (lf 120407194820747) (lf 103916399599773) (lf 1612345298024710182) (lf 3473791)) (node (lf 1035923583082487942) (lf 7315497035) (lf 64329148555315) (lf 123157785346106))) (node (node (lf 10403045515) (lf 3288670225) (lf 48934106587207) (lf 3195173)) (node (lf 47830836371475) (lf 12282388631) (lf 123709890977949) (lf 3375457)) (node (lf 121508719730837) (lf 1745097) (lf 58830516477995) (lf 1179664)) (node (lf 1400875) (lf 5033746447) (lf 1099011914909499570) (lf 133055537627226))) (node (node (lf 2080514063) (lf 63225878454323) (lf 53332287234073) (lf 3359031)) (node (lf 118208171532423) (lf 33539064487963) (lf 6510338139) (lf 3391851)) (node (lf 15100797081) (lf 1646665) (lf 68726792478765) (lf 117658213859356)) (node (lf 102816082649227) (lf 62128917192781) (lf 1892535) (lf 138554169589866)))) (node (node (node (lf 1543626759) (lf 12685025453) (lf 12470404365078758055954) (lf 1056893)) (node (lf 11879456911) (lf 7852171315) (lf 121510733439179) (lf 3178821)) (node (lf 87421711769747) (lf 8389107771) (lf 63229100089443) (lf 3342709)) (node (lf 56628540203047) (lf 6107521035) (lf 13577380161132188991536) (lf 1425454))) (node (node (lf 110511187370119) (lf 792729753094504590) (lf 5973385237) (lf 3383707)) (node (lf 14161240211) (lf 1499191) (lf 68725718605901) (lf 3424599)) (node (lf 6862900449933387776138) (lf 139100905906333) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 3825541159) (lf 7315628109) (lf 1666395641519816754) (lf 1523770))) (node (node (lf 13624369291) (lf 97318524526737) (lf 12617996333166656897046) (lf 3326245)) (node (lf 47832447049751) (lf 3825655861) (lf 121510733389981) (lf 3162467)) (node (lf 10551960965571011592206) (lf 5839069255) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 32438747488267) (lf 1504253957957533710) (lf 1675403390463148084) (lf 128657893703776))) (node (node (lf 3154239499) (lf 63225610002451) (lf 119311441764505) (lf 3522871)) (node (lf 1253401) (lf 1414163272303001626) (lf 6376087639) (lf 3178861)) (node (lf 15100780689) (lf 5973352521) (lf 139104396091627) (lf 128653330300956)) (node (lf 837765199746654346) (lf 132505178579089) (lf 68727329366109) (lf 1982578)))) (node (node (node (lf 4764917767) (lf 1433647) (lf 133605361361107) (lf 3162371)) (node (lf 1204243) (lf 7852236853) (lf 120960977617098) (lf 3342661)) (node (lf 102814874558611) (lf 68723570860061) (lf 15705358563) (lf 3219847)) (node (lf 100617059377319) (lf 129207314784459) (lf 132507057660081) (lf 123157516910646))) (node (node (lf 1812062219) (lf 96218677297294) (lf 16443416787) (lf 3490077)) (node (lf 1237015) (lf 1396146674501828646) (lf 53332555767837) (lf 3211609)) (node (lf 8043618171440365453450) (lf 175925887434800) (lf 1621353597059530792) (lf 102264245534736)) (node (lf 7046897705) (lf 13758980237) (lf 16443662547) (lf 128657222615126))) (node (node (lf 918828891648401546) (lf 132503030849681) (lf 14430134471) (lf 3309867)) (node (lf 118207768879251) (lf 3825541145) (lf 139103322218701) (lf 3424615)) (node (lf 10671579287) (lf 5839052807) (lf 129758144512170) (lf 126454038577176)) (node (lf 10994520702001000833034) (lf 7583965261) (lf 139104664330421) (lf 128658296356966))) (node (node (lf 3154370575) (lf 11289920815357093109778) (lf 123709622493337) (lf 3391803)) (node (lf 32437673631771) (lf 103916399648923) (lf 6376054815) (lf 3285391)) (node (lf 123155906789520) (lf 14564270279) (lf 139104127639725) (lf 100066161770526)) (node (lf 1417261) (lf 1080987069898653896) (lf 139104664527069) (lf 1417261)))) (node (node (node (lf 10134610055) (lf 25841409253391) (lf 133605361344659) (lf 3285391)) (node (lf 3422773267) (lf 16443154611) (lf 120410617757850) (lf 3359055)) (node (lf 120409073885339) (lf 8389107741) (lf 56631493189671) (lf 3359103)) (node (lf 127004935774343) (lf 128657491845258) (lf 132506990543024) (lf 1490998))) (node (node (lf 5033385995) (lf 3288719377) (lf 16443482325) (lf 3473695)) (node (lf 30238650343447) (lf 12416639155) (lf 105181121517887267174711324) (lf 3490139)) (node (lf 10478164998020038606860) (lf 175930450837552) (lf 132506789159081) (lf 126453501706256)) (node (lf 12416589993) (lf 15906480269) (lf 16309313747) (lf 123159932829786))) (node (node (lf 1140973579) (lf 1080961228892078224) (lf 53332287348821) (lf 3211569)) (node (lf 100615582834823) (lf 101717040857240) (lf 139103053652125) (lf 3178857)) (node (lf 10671595673) (lf 127007083520135) (lf 1941613) (lf 138548666662936)) (node (lf 96218878664843) (lf 5436416017) (lf 1990887) (lf 138553901154406))) (node (node (lf 96216999387271) (lf 102816619585683) (lf 1794139) (lf 3277117)) (node (lf 50029859659795) (lf 103366643826858) (lf 12987084341976450695256) (lf 3539313)) (node (lf 1482921) (lf 15638077641) (lf 1080994218401956012) (lf 123155906297886)) (node (lf 7315234859) (lf 50033618231379) (lf 139104597409980) (lf 7315234859))))) (node (node (node (node (lf 1204363) (lf 11879686315) (lf 50033618214931) (lf 25636634718)) (node (lf 783705509597364358) (lf 1482805) (lf 12765570287955625000986) (lf 3506497)) (node (lf 50031738707979) (lf 4094124085) (lf 15101272273) (lf 3539315)) (node (lf 56628003282983) (lf 6107537483) (lf 62129722499121) (lf 1294366))) (node (node (lf 7305658333200028598407) (lf 97318524510375) (lf 7852433491) (lf 3482023)) (node (lf 12013723795) (lf 16443220149) (lf 53332555816989) (lf 3539279)) (node (lf 120409073901723) (lf 139100906021037) (lf 15638257891) (lf 3506559)) (node (lf 1035927981128999046) (lf 6241787981) (lf 64329148424243) (lf 126456320278586))) (node (node (lf 11476787339) (lf 7583703081) (lf 48934106587159) (lf 3227941)) (node (lf 47832446984211) (lf 12282290327) (lf 139103053766869) (lf 3490145)) (node (lf 8117414155484147122316) (lf 1745101) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 32438747504683) (lf 1504253957957566534) (lf 2007157) (lf 1785946))) (node (node (lf 3154255887) (lf 63225475784723) (lf 12691760790363645214744) (lf 3424567)) (node (lf 118209782210711) (lf 33539064422427) (lf 6510338135) (lf 3441003)) (node (lf 15100797073) (lf 5436416071) (lf 13429734148749316948012) (lf 119857237147676)) (node (lf 129205167055019) (lf 62128917192777) (lf 1761463) (lf 133057014022256)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 12470512453668838203410) (lf 8657969249)) (node (lf 14026940559) (lf 4094107701) (lf 121510733439131) (lf 3195205)) (node (lf 87421711769739) (lf 33539064504349) (lf 194620672491619) (lf 3252619)) (node (lf 56628003266567) (lf 7181262859) (lf 13577380161132188794928) (lf 102266795671606))) (node (node (lf 900812294115631238) (lf 96768768688294) (lf 7852499029) (lf 3178765)) (node (lf 14161436819) (lf 31339772796967) (lf 51133398229021) (lf 3473751)) (node (lf 8043492070650799079562) (lf 851282596235411612) (lf 1908841) (lf 86871082516496)) (node (lf 7046766631) (lf 14027432139) (lf 1666395641519685682) (lf 138550948364346))) (node (node (lf 13624500363) (lf 132503030849709) (lf 12617996333166656798742) (lf 3162407)) (node (lf 47832446984199) (lf 3825655849) (lf 139103053766813) (lf 3342691)) (node (lf 1288081172555055126) (lf 6912811079) (lf 130307900137643) (lf 102264782405656)) (node (lf 58827831894059) (lf 1504253957554880526) (lf 1675407238955171892) (lf 131956428636256))) (node (node (lf 25840603750407) (lf 63225878437907) (lf 123709622509769) (lf 3211577)) (node (lf 48932092846103) (lf 1414163272302936090) (lf 778331) (lf 3244397)) (node (lf 15100747921) (lf 7047094345) (lf 132507057873101) (lf 131951865233436)) (node (lf 1053944579064430763) (lf 132506252353737) (lf 14020102025498824900668) (lf 2064508)))) (node (node (node (lf 9597689991) (lf 26941189349415) (lf 120410819158163) (lf 3187075)) (node (lf 1812127763) (lf 12416622771) (lf 120960977617050) (lf 3162443)) (node (lf 120407060603027) (lf 4094074909) (lf 16242229475) (lf 3375485)) (node (lf 96218610196615) (lf 129207314768011) (lf 132506789224625) (lf 126456051843126))) (node (node (lf 2885804043) (lf 1450033) (lf 14295916693) (lf 3359007)) (node (lf 17044108140563) (lf 1396146674501828630) (lf 68725987057741) (lf 3391835)) (node (lf 8043618172539877081226) (lf 1441222253529727024) (lf 1621357445551554600) (lf 117657408552976)) (node (lf 11879653543) (lf 14832771277) (lf 16443662515) (lf 131955757547606))) (node (node (lf 918828892453707914) (lf 132503030833297) (lf 14430134423) (lf 3359023)) (node (lf 87421443301511) (lf 11511025036863824265240) (lf 123709890863261) (lf 3457383)) (node (lf 10671579279) (lf 6912794631) (lf 1062978719843958954) (lf 128653061865496)) (node (lf 10994736874783114616842) (lf 5436448785) (lf 138554908754100) (lf 131956831289446))) (node (node (lf 87420906365067) (lf 102816619602099) (lf 123709622395033) (lf 3440955)) (node (lf 50029859676187) (lf 103916399583387) (lf 778271) (lf 3375473)) (node (lf 123155772539024) (lf 15638012103) (lf 139104396091597) (lf 102265185058846)) (node (lf 3288703019) (lf 1008921229187940496) (lf 139104664395965) (lf 3288703019)))) (node (node (node (lf 11208351879) (lf 1360113478899417126) (lf 1089988771796639890) (lf 3293443)) (node (lf 5570256915) (lf 12685090997) (lf 1810525) (lf 3408207)) (node (lf 102815008776339) (lf 95509714816837451367415836) (lf 1612345848116297798) (lf 3383707)) (node (lf 100617059360903) (lf 1679437) (lf 132506722107568) (lf 138550679928886))) (node (node (lf 10403029131) (lf 7583703087) (lf 14832803989) (lf 3490079)) (node (lf 47830836387863) (lf 12416639143) (lf 123709890978005) (lf 3539291)) (node (lf 12684861595) (lf 630857) (lf 128108541313192) (lf 128652524994576)) (node (lf 15637815465) (lf 5436432455) (lf 16309313715) (lf 126458467762266))) (node (node (lf 17043571204103) (lf 1466419) (lf 53332287348809) (lf 3162419)) (node (lf 100615985488019) (lf 101717040758936) (lf 8265136760400524181660) (lf 3211625)) (node (lf 10671595665) (lf 126458200129735) (lf 68727060930667) (lf 86871887822876)) (node (lf 129204361732267) (lf 7584096337) (lf 1990871) (lf 131957099724906))) (node (node (lf 96217938927759) (lf 133603213631667) (lf 51133398278219) (lf 3350935)) (node (lf 32437673615371) (lf 103366643826842) (lf 12987084341976450695248) (lf 3391859)) (node (lf 1482925) (lf 15638143177) (lf 1135037413930401964) (lf 126454441230366)) (node (lf 4094042157) (lf 63227757764691) (lf 139104597278908) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cc6124823f0e61 0x1fc61ef84e9078d 0x18da368c71f0da1 0x1fce34086378e3e) (w 0xcea3fac71f0d01 0x40c0a747f78fe6 0x1e1c3d684e50ff3 0x18ac34447fb8f8e)) (q (w 0x1ff6124833c8d13 0xd223ffc1030f49 0x1c7c32b447388e6 0x200627585008caf) (w 0x18b6316871d0c0d 0x200e362871f0e39 0x201e28088058c0e 0x1b5a339c71f0ce5))) (q (q (w 0x202e29288098c4e 0x203638e871f0ded 0x1bba320c62b0c81 0xd042b486910e1e) (w 0x20460f38234901f 0xcf2409c18d043d 0x1c9c3034815847e 0x206631f8629102f)) (q (w 0x206e303862b0e51 0x207632c86fb0c79 0x54240fc3e90a01 0x73c11048218206) (w 0x209614080089047 0x9cc32187130cbd 0x39c0ad465f82f2 0x209e186833681cf)))) (q (q (q (w 0x15c411880490ab1 0x1a02414c1df049e 0xce4175882b8ce6 0x1662416c60b061a) (w 0x15b42a9482f8ada 0x1b1e36486c69063 0x1a92419c6fb0d45 0x189433346a58d92)) (q (w 0x1c6438d86828c4b 0x20d638d86748ccf 0x188c34a48378c72 0x181a41cc64d0682) (w 0x206c33647238e46 0x135426883489037 0x11b623684729077 0x88c239c6270cb1))) (q (q (w 0x1c098483d8d0a 0x1c7c33241318266 0x19aa332c6810267 0x1c44356483f8c52) (w 0x18fc41f82ba8d5b 0x196437d8724907f 0x210611186598c0e 0x88c32dc62b0cb5)) (q (w 0x1ab435048438d66 0x211e2658348908b 0x18fa38cc71b0e31 0x1c5432246298c52) (w 0x198231fc1790cde 0x187632482750c3a 0x1932330c68d0681 0x1a54311c1790c46))))) (q (q (q (q (w 0x56a148c3410522 0x47c004464d824e 0x2040ad466f8246 0x1562425c1231093) (w 0x20f419d484d83ce 0x21460908008909f 0x1ada34ec71f0d39 0x214e355871f8e36)) (q (w 0xf3442ac8330c79 0x216630987d090af 0xa9421f81450165 0x10fe0d08234828b) (w 0x216e3ec84050f7d 0x2176186830b0ee5 0x181c19d87f50e39 0x1daa3fac31d0e3b))) (q (q (w 0x1f9242fc7a70616 0x1e1a430c76d063a 0x18fc16b486389ee 0x219628687808c7f) (w 0x14343e648678f0a 0x21ae0f2823090d3 0x16742cd837d0a7d 0x1dfc07a876a90db)) (q (w 0x1b24393486f8f4e 0x21c640c81528e4f 0x21ce1bd837f0b3d 0x1ef243ac6270df1) (w 0x21de3b487d30962 0xb7616f817d05b9 0xcf216fc23d0679 0x20f6302823d107a)))) (q (q (q (w 0x19dc43cc7110e01 0x166c1dc857e90f7 0x7060e0887d8b3e 0xce243fc1bd04b5) (w 0x6343df46678cce 0x63441e48818f26 0xa5c14f82fe907b 0xce441582ec9107)) (q (w 0x221e3898614910b 0x22260bc80010c86 0x1bfa445c1c903a2 0x73c112488d8e36) (w 0x1bfc38d86d2911f 0x1bfe2f187b88da7 0x177c3dc48918fb6 0x1f4244ac7ed1127))) (q (q (w 0x1854000489789d2 0x81c0f946158c2e 0x1d6a30bc2350466 0x20ac177489985a2) (w 0x20ae302830d0672 0x226e3d681cf0f19 0x127244ec127092d 0x9ac178489f809e)) (q (w 0x18ae315867a9143 0x19a233dc18d0a49 0x1342ad48a38c4e 0x15742aa48a58096) (w 0xdf41fb48a7838a 0x156a454c59b0b3a 0x1552455c0470092 0x189c34248ad8ada)))))) (q (q (q (q (q (w 0x22be2e385fa8c4f 0x2216302830b1109 0x1be2458c1e70461 0x15b42fd46278c4e) (w 0x221613588848df3 0x1784459c5e50a2d 0x211e2638846916b 0x22de247845702b5)) (q (w 0x116245cc43b0bb1 0x22ba06ac46d01aa 0x17fa236c5ab0aba 0x4a424b48af8b8e) (w 0x1ba637d86e89177 0x22f630082a70bf5 0x22fe105820f0461 0x2306104820d0461))) (q (q (w 0x69a461c1b70461 0x8c411a81b70046 0x1b5e45186d6918b 0x1b92451c26b05d9) (w 0x115c24e46e58e36 0x10d420f48c782b6 0x224428688949193 0x1c0438886e69197)) (q (w 0xbaa380c5ab0a8e 0x14e42cc48cd8c56 0x23460c1852c919f 0x1802469c1270605) (w 0x14bc28f48d5887a 0x1a5e389869691af 0x1ff2428c8510f8d 0x8f43a047fd8c0a)))) (q (q (q (w 0x85411f88d98f16 0x1cc639888d891b7 0x163a46cc55f0be5 0x1c4436a48dd8abe) (w 0x1c4626083488dab 0x97246fc12102b5 0x6fc29f425d82fe 0xd22470c5990b3a)) (q (w 0x239623588e388de 0x1c42473c20d065d 0x11b42a34711897e 0x148c36b82b888db) (w 0x23a61cb849c8daf 0x882475c6e90a95 0x221c34648ed88e6 0x2222346c3410002))) (q (q (w 0x176a443c26104d2 0x1f1a2edc5f7054e 0xfbc1a445f789de 0x23c613f830291df) (w 0x17ea41cc83902f1 0x6343aa48f38876 0x132c1ca849891eb 0x23e626185fe91ef)) (q (w 0x125a30ec61d02f1 0x53a47dc49d0762 0x18e247ec4f5017e 0x20dc0a848ff8e36) (w 0x13f2480c30d05da 0x1c7c3904903900a 0x241e3038485120b 0x24262ef85e30a2d))))) (q (q (q (q (w 0xe361c3838d0d19 0x125c24a804d0735 0x183418e83389217 0xa742dd85d8921b) (w 0x14240b683f88b77 0x15fa487c347068a 0x49c17f49118776 0x153417485b09227)) (q (w 0x245e2af8546922b 0x1fe435bc8ff0d6d 0x1a3247fc1030912 0xd221fec40707fa) (w 0x23ba48cc47708ea 0x3dc24448ef87d6 0x83c488491b8716 0xbf248ec59f0b32))) (q (q (w 0x53a48fc29d054e 0x230c11a492181ea 0x16ac36487049187 0x15cc2a949238d7a) (w 0x14c41f3858a924b 0x24a61ef84fe924f 0x181a40dc81b056d 0x1a8c37d87258e4a)) (q (w 0x53a495c3cf0d47 0x194438492d9032 0x24c61ef858a925f 0x1c9e30387270d61) (w 0x240a390c7210c0d 0x129448149338976 0x1a5634a8340926b 0x1ac249bc7170bdd)))) (q (q (q (w 0x18ac39446b18d92 0x19b249cc60705e2 0xc54176466d8d16 0x1c6e38d87208d17) (w 0x53a49dc3530895 0xee4284493d819a 0x2034303493f8776 0x1a463488340901b)) (q (w 0xbbc33ac71b0ce9 0xe5426084948e37 0x250608184888983 0x181a349c6930681) (w 0x6bc29b494389e2 0x1af20d7c51f0a4a 0x4ac24e46bd8d92 0x251e06682b6928b))) (q (q (w 0xe62263c4c70bf5 0x25262aa8553009e 0x17ea33ac67505d9 0x13fa4a5c5d109a2) (w 0x200e25289431006 0x121a4a1c80509fd 0xf1a482c607120a 0xd4c3f8494d86a6)) (q (w 0x25460328150929f 0x5424a9c2d10679 0x176a42bc06510ae 0x184c40045db887a) (w 0x1fe627887f89003 0x243a40fc60f103d 0x139449a44d389a6 0x215e27b8856921f))))))) (q (q (q (q (q (q (w 0x200a3fac60d0fe9 0x187c000480389d6 0x188631080008c3f 0x230cc6190001) (w 0x190c0bc40018c36 0x190e32281788c37 0x5e2322c64702f1 0x192c0bc46478c92)) (q (w 0xd06347834082f3 0x18c2303c7290c0d 0x1b2431a46318df6 0x192638986cc8c6b) (w 0x1942325c7130c9d 0x1c5430c464f8e26 0x190e38a86428c33 0x21a0c7150681))) (q (q (w 0x1c3c32240018e1e 0x194638786908c8b 0x187a323c6f50c8d 0x1b0c349461f8d86) (w 0x19c633f86708d1f 0x16ea310c67f0c41 0x183441345bb886a 0x1a4627a893c8cff)) (q (w 0x243a349c4f111fd 0x182c40146c38c16 0x11440a583ce8d93 0x1c7c35688330916) (w 0x1b3639087230e4a 0x167a37ac38b1299 0x15fc107817b0a7e 0x1a2e07c868a8df7)))) (q (q (q (w 0xce2387c38b0915 0x1c7c39047138616 0x1ca61c589068e2b 0x7c2349c38b0d25) (w 0x8240f848038096 0x2b4413c30305fe 0x18b434048ff800e 0x243e406858e920f)) (q (w 0x1a4249ac61f0cc5 0x15dc470493d81ee 0x167c107857e929b 0x8442be49558b32) (w 0x31431049578bfe 0x188a4acc1530196 0x20342c5495b8636 0x2576258891a901b))) (q (q (w 0xf2a4afc6210d9d 0x241c19e46a38d46 0x258e31086a892c3 0x4d24b2c3e30b1d) (w 0x72c41c4135800a 0x25a6372854692cf 0x125a487c55f121d 0x11344b5c0f307f6)) (q (w 0x25be1d7849492db 0x25c603083570799 0xce24b9c40b0719 0x25a434f49758d12) (w 0x121435e86d892d3 0x25de1c583530a3e 0x1672483c9070671 0x169c24349798aba))))) (q (q (q (q (w 0x17c2345c5f10d16 0x7c004497b8b4e 0x25fe34786e092fb 0xe324c0c88d0b55) (w 0x1ba43574983818a 0xd4c286844b0a8e 0x14224c2c4050716 0x49c24c498787f2)) (q (w 0x206640c89509313 0x158e2b185651071 0x17ea4c5c55f0b15 0x3cc24c495792ae) (w 0x3e4345498d870a 0xd4c28f468b8962 0x26461538600931f 0x12124c9c2a70bb1))) (q (q (w 0x264c30049239246 0xec42a949938bf6 0x265e2868546932b 0x137626d84dd0691) (w 0x188c37949998c02 0x23ce21c88f29337 0x1bbc2b3499d9326 0x267e2f188e08acf)) (q (w 0xdde1bb83730b31 0xdf62ce837d0b35 0x154a4d0c31b02f1 0xe8c1e349a38a26) (w 0x3431049a5874e 0x269e1e683c70072 0x9c24d4c3b30735 0xf7c40342718562)))) (q (q (q (w 0x15bc1ca85529357 0xf1c01c8392935b 0xf7c28049af879a 0xeb41d185469363) (w 0x26d631186e29367 0x7c24dbc3970931 0x16624dcc303064e 0xec44a449bb87a2)) (q (w 0xa0a289c5131346 0x26f618089a38532 0xdfc41749bf8606 0x97c15b437b86f6) (w 0xdfc2cc49c18cda 0x271608c83009387 0x1a0419e49c783d6 0x1264056841e9393))) (q (q (w 0x2736186871c9397 0x23fa4e7c0cb0719 0xd4c22748ff815e 0xd0c29c895493a3) (w 0x274e2bb899292ab 0x2b44eac39b0931 0x275e485841f000e 0x20bc4a485390a2d)) (q (w 0x188c38649d98ada 0x1334264834893b7 0x191432981d68993 0x26bc34b8660899b) (w 0x1a5e4bf85348ca7 0x12641fd838508d9 0xfec24a446d892e 0x1024062845093bb)))))) (q (q (q (q (q (w 0x27862b7859893bf 0xce24e5c9cb0929 0xc3419d49e3861a 0x24961ca892493cb) (w 0x279e2ba83270c01 0xbf418080ab0505 0x1c4310869a93d3 0x277c1e689af00d6)) (q (w 0x21e42d5469b86a6 0x81c12d49af8e46 0x27b6477882e93d7 0x24ea4b9c40112e5) (w 0x23bc4f0493b880a 0x27be393893a93c3 0x1682333c6670be1 0x8442ff45a184ae))) (q (q (w 0x27ce05e814e93e3 0x27d61dd83b30929 0x17f24c5c3df1315 0xc5434549f78af2) (w 0x92c321865c8d17 0x16c414685ce8497 0x914311465d8b56 0x1326264849893f3)) (q (w 0x15b41bd88f308f1 0x27ee1a284de88f3 0x27f612182470c45 0x197a4ffc0cd02a5) (w 0x1c2c2e6465f8512 0x23cc1a4470b8d1e 0x1bea479c56d06f6 0xc0a37dc8e10766)))) (q (q (q (w 0xbd424b4a018502 0x274e1a389d29407 0x1132502c3470af9 0x10142254a07880a) (w 0x282e41282fe9413 0x214e242885308a1 0x17f24c0c9810d55 0xed402a4a0d841e)) (q (w 0xed607c848680ab 0xa42507c1e50601 0x6c410083ab085a 0x21a09dc13d0276) (w 0x79c181413d842a 0xa461c584888403 0xc0a1d5c3e109fd 0x189c46e442d83d6))) (q (q (w 0x3ec07f86208c4f 0xce414985f09423 0x8ec30d4a138632 0x40430f4a158472) (w 0xb4c19c4a1781fa 0x8ec0bc4a19860e 0x49c24e4a1b8472 0xc0414c8302943b)) (q (w 0x28862688600943f 0x27e2511c11d0601 0x14a411749f98482 0x289e03e8232944b) (w 0xc02514c2550461 0x93c1184a2b83ce 0x28be14c85fe945b 0x28c624c80ad0929))))) (q (q (q (q (w 0x8ca519c1f3045d 0xe2c2a64a3584aa 0x14542e285e8946f 0x15541d983989473) (w 0xa0417f4a3b8ab6 0x28fe3098816947b 0x2906106820f0c01 0xbf2521c199045d)) (q (w 0x1672522c3010156 0x13c40a84a47841a 0x211c24b4a4981ee 0x1b4e36985aa9497) (w 0x21b2526c29d0505 0x882527c17b049e 0x245c3e94a518cb6 0x237e07088de94a7))) (q (q (w 0x2252ac2990661 0x15942f74a57814e 0x296e0fc888894b3 0x279252ec1e5137d) (w 0x185a313c2490c4e 0x257c2884a5f833e 0x734006809904d6 0xae415a8525039e)) (q (w 0x4cc368821f0446 0x181419e86810cae 0xc2c19d4133831a 0xb4411e81328caf) (w 0x257e1dd85808267 0x61e0c781871111 0x16ba530c50d0b55 0x9ac2d74a6390f6)))) (q (q (q (w 0x299e44685ae94cb 0xad2534c65b043d 0x8fc4a94a6b84d6 0x29b6108858092a7) (w 0x56a537c23d13c9 0xbfa538c1210152 0x10cc24c49b99372 0x3aa539c945083e)) (q (w 0x107a53ac003000e 0x10545254a778866 0xc441754a798692 0x15ec300426184c2) (w 0x29ee28685ac8623 0x29f62aa83b30ab5 0x29fe03380750e5d 0x9a540c3530799))) (q (q (w 0xf8c2c84a8386be 0x196632c8224950b 0x2102543c07510e1 0xf8c39d4841831a) (w 0x2a2e066844c9513 0x26c2546c31d0ed1 0x15c42aa49b18c1e 0x14240a084e0951f)) (q (w 0x13861ef83ca8283 0xc02498c60f1261 0x29b653e855514da 0xc34466c8cd0c0d) (w 0x2a4e30f86549523 0x1144be41d583aa 0xc024bec231045e 0x29144be4a958246)))))))) (q (q (q (q (q (q (q (w 0xd4c3bf4a978602 0x123c21984209533 0x17f421e85d8891f 0x20c4604a9b8c02) (w 0x34408f815a953b 0x2040418008953f 0x2a8e13e82fe9543 0x28ea552c0af0939)) (q (w 0xa7c17e4aa7916a 0x6f40dc822e9553 0x2aae19389e88373 0x23ee24e88fb0735) (w 0x17ea46ac8d50bb1 0x77c30b49f193e2 0x21c0ad4aad846a 0x293e2bc8a4e810f))) (q (q (w 0x2abe0ef85750aa9 0xc02558c08302b5 0x2aa2460c1db1182 0x23542eb4297852e) (w 0x129425387728baf 0x2356477859e8ee7 0x166a554c69d0795 0xe2c1e34ab38ada)) (q (w 0x2ade0728ab0956b 0x2455cc41b11f5 0x79c0f28127156e 0x2af609383009577) (w 0x2afe072802102b5 0x1dcc3b384bb0f91 0x2b061f087448ee7 0x15f2561c50d0f2d)))) (q (q (q (w 0xc8c17e4ac58776 0x28ee0f38a3a958f 0x28e2564c1e70ab5 0x1dcc43b4a398bba) (w 0x2b2e2af878090ef 0x2b162fe8ac50bfd 0x65c5134acd8546 0x65c03e822c944f)) (q (w 0x8c1194acf84a2 0x211c26f4ad1803a 0x10f426e83b71076 0x2a3e0ef8a8e95a7) (w 0x9c2511c3291445 0x2552138c2890132 0x1be24aac34511de 0x18024c8c56d1322))) (q (q (w 0x1a8a569c5fd15a6 0x8c2351c4ef0716 0x184c4814ad580b2 0x2b6627c889715af) (w 0x142256dc32902e1 0x15b42fe4add91de 0x1c8438f829095bf 0x2b8e1c5877a95c3)) (q (w 0x125a572c3f10691 0x1b4c28f4ae7823a 0x18242af880c8da7 0x184c1688960901b) (w 0x1434405872492c3 0x2ba6108886c9017 0x2bae3ad84610fa1 0xfe2576c3530a45))))) (q (q (q (q (w 0x1424577c345068e 0x484092800895e3 0x2bd61a2836295e7 0x8ba575caeb0f71) (w 0x56a57bc233008e 0x8ac1814af981c2 0x2bee06f827d02b6 0x1a5a57ec08110d5)) (q (w 0x1d40a94697869a 0x2c062ea834895ff 0x123a581c0d70011 0x10c02a40ad815a) (w 0x1562e884c68087 0x2502247c60d13c9 0x182446e44c789e2 0x236630488d891bb))) (q (q (w 0x281a4a0c4f51515 0x77c51649e589da 0x246e277891a940f 0x254237ac4ef0de9) (w 0x13bc4ae495189ee 0x2086278882092bb 0x277a49dc4ef1275 0x13d44ff49df89ea)) (q (w 0x28fe2758a3e93ff 0xce2494c60f1251 0x183c4c54a8b8c26 0x27be27789ee9317) (w 0x1a5a313c6110c4d 0x1834333469786a6 0x214e27688528ccf 0x2562509c60d1425)))) (q (q (q (w 0x13cc4bb44f589ea 0x1b3627b86cc92b3 0x1a6a4bbc4e91361 0x183c493469b89ee) (w 0x26c62768a08924f 0x24a2270c4e909c1 0x183453744e989d2 0x28260038a5c9253)) (q (w 0x1ca24a9c61112a5 0xd0c4ec472989de 0x273630689cc93b3 0x261252ec60d1521) (w 0xc2c38e498589e6 0xf8403383cc94df 0x145a548c4e706a6 0x4b22dfc52b0b7e))) (q (q (w 0x125a096c003000a 0x14342904b05893e 0x4d60018134960f 0x1cb2584c3e10e8d) (w 0x82c0f94b0b87c2 0x15fa586c54f009e 0xb1c0ad457f8686 0x1640c18232858f)) (q (w 0x2c461d78398961f 0x692589c3530fb9 0x21b20d2c17d0bca 0x14fa58ac1a1032a) (w 0x12c4be453f8afe 0x15fe25387388097 0xd141a38433130d 0x154c02781ec930f)))))) (q (q (q (q (q (w 0x26d429a41ed8aaa 0x37c0718008962f 0x2c6e2f387789633 0x2c762aa8a7d0b01) (w 0x2c7e0cf80e30591 0x15a37dc3af0df5 0x29417f4b21877a 0x2c8e2bc8600814b)) (q (w 0x27da592c4050b55 0x18024fbc5790bae 0x79c2aa4b278986 0x2cae13b81809653) (w 0x2cb63b884b10f8d 0xe6a33ec6470cf9 0xaaa597c509075e 0x4ba598c437086a))) (q (q (w 0x1365228301009a 0x2a960948aa505fd 0x15742af884d0f31 0x2cd60f38a969667) (w 0x2caa59bc3971289 0x2ce61818301064a 0x1a5259dc07d0469 0x5fc5664b3d93fa)) (q (w 0x16ec05685fe959b 0x2a6c50285d8967f 0x12440264a05958a 0x2d064558810809b) (w 0x15525a1c88d0b59 0x21f25a2cb1d041e 0xfec582453f8a7e 0x1c9e39389e4960b)))) (q (q (q (w 0x14925a3c12912f9 0x9ac15b4b4986a6 0x2d3619182fe9697 0xbc25a7c505112d) (w 0x125407983fb14c6 0x76c52242f18932 0x2d4607a876694c7 0x14da5a9c1511042)) (q (w 0x14343df497f92fe 0x2d5e1c587bc96ab 0x1d425a8c10316a1 0x1b5a3a8c0cd017a) (w 0xedc1fb46d7831a 0x3e4081875e96b3 0x2ad62778ab496b7 0x1d8a387c4ef0e1d))) (q (q (w 0x2fc3d04b5d81ee 0x1e423d0c74f0eee 0x1d363a8874d017e 0x1d460c680bd0ea9) (w 0x1f6a3c8ca690c0d 0x1c92534c79d031a 0x1d41e74b5f8c12 0x33415c4b6186a6)) (q (w 0x15a62b4858c96c7 0x16025b2c23f0675 0x101453243bd877a 0xd4c1c587d494cb) (w 0x1fa25b3c3cd0796 0x1fc5144b698c22 0x2db60cb823296d7 0x2a5a4adc31912b5))))) (q (q (q (q (w 0xf7c46e4b6f8422 0x1a525b8c62d0dee 0x156a259c4b70966 0x4c0c94b73872e) (w 0x203e1d6880e8327 0x21aa5bac1e90461 0x1ba42a4486b80f2 0x2de60cf823296ef)) (q (w 0x10742e285510939 0x2df607f861496f7 0x241a2b3c6450acd 0x150c24444eb89d6) (w 0x60c11645438be6 0x1852322c2bb00b2 0x14ec55949078192 0x2e0635b891a96ff))) (q (q (w 0xed25c1c37d108d 0x109c2e74b85894e 0x192e325861a970f 0x8c25c4c26b0ce9) (w 0x250a5c5c1c500fe 0x8fc4e64b8d894e 0x2e461ec8536971f 0x1484292836b0a6d)) (q (w 0x8940a582ba9727 0x62c0c28888972b 0x2df607d8b7c972f 0x62c0c28b998c36) (w 0xbac1308b950626 0x18ac336865b1272 0x30c48341858c0e 0x2e6e25285f0920f)))) (q (q (q (w 0x16c2466c1cf1199 0x143c5c3c5ad170e 0x188c324850f8e1a 0x1a430f4b9d8c36) (w 0x71c10f4b9f80de 0x2e8e2e885fe9743 0x1672287c6cf0a1d 0x1d343bc46cf8ada)) (q (w 0x13ae30984ea974b 0x119e1a086b508cd 0x83e103820f0ab1 0xbaa1f6c3ed15c9) (w 0x12942744ae5839e 0x2ea628685b0974f 0x654519caf71465 0x2eb603383ca9757))) (q (q (w 0x15aa5d7c3f1119d 0xe942b5499b9336 0x14e41f8859e9763 0x2ed624f84e89767) (w 0x2df24cccbaf1331 0x8940a888710026 0x11cc40b862900ea 0x1b8c5c94bb78e4a)) (q (w 0x20825ddc6231773 0x2e7c50d4bbd80ea 0x2f0629e8348977f 0x1e4a5e1c0670441) (w 0x24d413a4bc58d86 0x1fbc25287c684eb 0x2f1e0ed887c926b 0x2ce24e2c1e51389))))))) (q (q (q (q (q (q (w 0x8241984bc98232 0x1fa25e5c2ff0606 0x18cc085497992f2 0x202c3f1410b8002) (w 0x18a451f4bcd86a6 0x2f46119878c979f 0x8dc02c81830436 0x9d604e82748437)) (q (w 0xcf2528ca510c0d 0xc7a5e9c2cf048a 0x1014482431f8cfa 0x2f561a9867a8cfb) (w 0x42a5ebc2cd0c35 0x2cea5ecc06b00e2 0xeac3a24b3b83ce 0x1dc425d87ee8757))) (q (q (w 0x1d025eec3ab17b7 0xf325efc3e107be 0x201c43886a50892 0x1a0416f4be1902e) (w 0x1d43ba4be38c5a 0x2f9e44c879c97cb 0x1d2a5e2cbc50f3d 0x2fa6221874d0182)) (q (w 0x8ca5f5c0bf15fd 0x1c725f6c251032a 0x111c2434bef847e 0x15dc3004bf18d7a) (w 0x16ba5f9c4dd0692 0x24b2457c49f115e 0x2fc6481881717e2 0x2c8a5fac3e50d19)))) (q (q (q (w 0x8f43a24bf7864e 0x26a25fdc33b17f3 0x15624d4c04f0a9e 0x2f343ed4bfd872e) (w 0x129439c4bcd8fda 0xf843644bff8e8e 0x12e425a86948d93 0x300e18b86229803)) (q (w 0x24b2602c10317e1 0x21ec5324c078206 0xcb4591487b9146 0x5441738a5094cb) (w 0x3f43464a51979e 0x2f3e3148a489647 0x2fc44a180fd17e9 0x12225fac45d08be))) (q (q (w 0x1c844a1871f0742 0x140974c098946 0x2cac5a64c0b8006 0xa740c04c0d8302) (w 0xc0028136981f 0x3046081878e826f 0x20e2609c49f1321 0x226c3f14c158946)) (q (w 0x29463098a50982f 0x18fa60cc30b0e59 0xb9c5db4c1b8512 0x29443148a1502a2) (w 0xc1c03a8613147e 0x2ede1b7870a94a3 0x4225f7c61117dd 0x1f6a084c0010c66))))) (q (q (q (q (w 0x129c33e46339522 0x19f63dc87710fda 0x1802548c18d15d9 0xf644034aed899e) (w 0x184c5374c1d88be 0x166c108887c94df 0x414083861e983f 0x41e24f849a820b)) (q (w 0x2fd4481449b870a 0x30861ff868c97eb 0x122a611c4a71235 0x6021c8c1010722) (w 0x309e0df8c25840e 0x1f8a614c18d160d 0x1f7a615c7ad039e 0x1e22616c7ab039e))) (q (q (w 0x22617c7af1042 0x2fc3ad4c31872e 0xf842bf8b0a9867 0xeac25287ee8aff) (w 0x1d7423087ba986b 0x13fc1ef87e88f77 0x1d1431987b8986f 0x54435b82908c67)) (q (w 0x24b4356896c8d6f 0x240c24f80bf0e46 0x15b40f6496d88c2 0x30d661a87c683db) (w 0x1f22617cc2f0f91 0x1ee261cc7af0206 0xf845544c3b8bce 0x7ac2ad4aa98d8a)))) (q (q (q (w 0x28365068ac4987b 0x17642bd84351215 0xa122bdc5ff0c02 0x14ec43e4c3f853a) (w 0x1d8c07b87a29883 0x31161f488dc9887 0x311e49087f90ecd 0x312658484bb1615)) (q (w 0x312e3a484610ec9 0x2c82626c0670e89 0x84c1de4b218426 0xef61568be88427) (w 0x2b32540c4f31501 0x13945c24acd853e 0xe46278839089cb 0x2d82052c0a70149))) (q (q (w 0x184440a40a789e6 0x20560bf89f689e3 0x2bea4c3c431130d 0x13cc5f549f7823e) (w 0x13b62768b6695f7 0xc02543c4f7150d 0x13bc495404d809a 0x13de27b88189257)) (q (w 0x2e6a273c4e717b9 0x13bc14848198c16 0x13be304890e8523 0x29ca487c3e10795) (w 0xd1c4ea4b618092 0x10ce47d841f0866 0x274c58049d596c2 0xb225b3c8470bfe)))))) (q (q (q (q (q (w 0x157c3e64b858306 0x2d860038b609737 0x17625eec4c30a11 0x130c47c88b915e2) (w 0x2fa61cc855895e3 0x69614c81a50591 0x31345f5c3e31501 0x2c72627c7450fb6)) (q (w 0x313c3f44b1d8422 0x314613e8008989f 0x24b2629c0f511f9 0x1e1c3b880bf01ea) (w 0x31563dc875b0f5a 0x21b25e6cbcd0f71 0x2ba6574853f8a7e 0x315e29985311071))) (q (q (w 0xc5462cc0f505d9 0x317625387c698b7 0x2dd262fc19515ed 0x8fc10f4b7580f2) (w 0x37c4fb82c898c3 0xc9c60649f784fa 0x7846064c638602 0x314417f41e198c6)) (q (w 0x318e25384e8981b 0xc0a5b9c1e916e5 0x125a632c1e704fa 0xca46064c67899e) (w 0x271c5b887e298d3 0x2fbc3fa83050ee2 0x2dc63f4823f0fde 0x15245c3856113b5)))) (q (q (q (w 0x7ac3f687e30a1a 0xa3c12f827f038a 0xc1427882ff0602 0x2fbc34086e5111a) (w 0x7840d4862d0e42 0x1e343ed8b710bd6 0xc1460641a98fd2 0x1fa43c681a917de)) (q (w 0x15865c787ee8353 0x10a429985311829 0xfa440f85911286 0x207e31686f70d8a) (w 0x1eb43c68bbd0f0d 0x207c3a2815f0f8e 0xc2440b86290f8e 0x29bc3b88bef060e))) (q (q (w 0x1e343f4823f0f5a 0x153428e879093b7 0xe5c3f18c170fe2 0x276c2678499070a) (w 0x29bc35286e50ee2 0x1e3411f88170e42 0x1f6c2b087ad0fd2 0x6a43d687e90f1a)) (q (w 0x14cc44d85688a3b 0x61c3788179043e 0x20846048069173e 0x1d140af87870206) (w 0x1bdc5c78095103e 0x196c40b86290c5a 0x2fbc18383090c0e 0x8fc3d68a6f0ee2))))) (q (q (q (q (w 0x253c3dc421f8f1a 0x28c424b83850836 0x1fbc10f87c7099e 0x29bc5c786a50ee2) (w 0x1eb43c6823f102e 0x1fa40d4851d0012 0x17843f641a98fb6 0x78459c8bda843f)) (q (w 0x1e4274822d032a 0x1b1411b82490e8a 0xc04182862d0e3a 0x8b60d481e50fd2) (w 0x147631686c518c5 0x1dc46348ba70fdd 0x18b436287e90a3a 0xb240ca81808a3b))) (q (q (w 0x1d6c31f80d3050e 0x179c3c387b912da 0x90c12382cb13ee 0xc140ed871d0672) (w 0x14743e38c0d0606 0x1fa4156862d0d02 0x6a4116800904fa 0x10941448b3c81a7)) (q (w 0x240c604867507ce 0x3e45c684e50672 0x1a0418584a714de 0x6a640b86bd0c5a) (w 0x164425184a118ad 0xc2418383df09d2 0x18b437b86c50e3a 0x34c3d687e90fb6)))) (q (q (q (w 0x260c4a7422d8f8e 0x128440b86a5183a 0x30ec31686c509d2 0x1e1c3fd8821001a) (w 0x8b4124874502be 0x18a43e381a90ee2 0x1f6c06987ad102e 0x253c61d40d38fd2)) (q (w 0x13a424f8499070a 0x205c36286a501a6 0x34e3f487db0c5a 0x1dc2116c08101cd) (w 0x32c5fa44e5899e 0x129c2f387b9125a 0x4ac3c387710f8e 0x3cc3f481230232))) (q (q (w 0x201a28ec0d30066 0x1a321f3c3e708be 0x301406580c50942 0x1dc408787870ff6) (w 0x3cc3e381a91812 0xf9c40b86290066 0x91c60d45618f5a 0x19d427585698486)) (q (w 0x1dc447e830b14de 0x1584092811b0f0e 0x3cc3dc88170c52 0x34c28e85e70f5a) (w 0x1ee208dc2ad0fd2 0x129c2f3851d97e2 0x4a43c387710f8e 0x24079811f022a))))))))) (q (q (q (q (q (q (q (q (w 0x9ca2b0c0d30236 0x1c6c49c8405060e 0x188401c80370916 0x128434786950cc6) (w 0x1fec28e88210196 0x1af43b8810d0f0e 0x6a460483e70c52 0x25407987b9102e)) (q (w 0xab42f387c70f5a 0x34c08d80090fd2 0x3b42b441a98ac2 0x315453784eb0cea) (w 0x1eb43b8830b0f0e 0x6a409081170bce 0xab408d80090ac2 0x34e06980f30fd2))) (q (q (w 0x69208dc0791451 0x10145d441a59106 0x9ce63280088353 0x317a1f3c94d0691) (w 0x82440a451d84a6 0xe622b0c1ed115a 0x65411743b18762 0x8240f6456984a6)) (q (w 0x1c53946f1915a 0x207e55e8c0d009e 0x2e0a44dca0f1819 0xa74517494d8bf2) (w 0xdd41bc80f0853b 0x25b628e81e086f3 0x18ca4c1c50d146d 0x1e3439288330bce)))) (q (q (q (w 0x2bac2538ad68c67 0x57c0b180e70ee2 0x1f1c27c863300ee 0x1c9c10f46338012) (w 0x1ee405a80d915d6 0x24319822d1092 0x2e12319c7c709f2 0x71419c82250596)) (q (w 0x9f46068303060a 0x158460b4727800e 0x8f449482210fde 0x19f24edc7ad0f1a) (w 0x57c3b880f90bce 0x1c9c3d689db0e8a 0x18b430386810cb6 0x1643e380d30a2e))) (q (q (w 0x1e3431980df02b6 0xda41c6467d8bc2 0x12844878971079a 0x205c4a188070d4a) (w 0x1d141f087db012a 0x56c02c867d00fe 0x18ce3e3863301be 0x207c55e804701cd)) (q (w 0x2d44e887b88cfb 0x58c0ad80e715d6 0x1ac411e874500ee 0x19f418288170e3a) (w 0x276a33ec78d0012 0x207e3c68745189a 0x28541ac84090c29 0x29bc50c844f089a))))) (q (q (q (q (w 0x1d6c57580b50f72 0x58c0ad80e70ee2 0x196c40f807702be 0x205c30386810d62) (w 0x1fb433e87ad0c5a 0x18cc06984f90a2e 0x1f6c3c680090066 0x102461040e78bc2)) (q (w 0x11341ac83510813 0x240c35883a7089e 0x1f6c3f68817100e 0x2bac05a87b90066) (w 0x8b427c884901b2 0x39e00480e70bc2 0x181c340865b0e4d 0x37c0ad80590c5a))) (q (q (w 0x300448143518f1a 0x13e43dc8aeb183a 0x8e411d86230bce 0x1dc43ad8a6f1432) (w 0x276c3a2815f02c6 0x18b430386810cb6 0x34c28b83510f5a 0x39c06f815b00b2)) (q (w 0x30ea1a8c5e10f1a 0x16440b86a51502 0x1fc3a283e10fb6 0x39c1a880df02b6) (w 0xe1c22e866081cf 0x185405389ef183a 0x1ee454380c50196 0x205c35287ed0066)))) (q (q (q (w 0x1e1c3e385e70fb6 0xd463c680e70012 0x1ee45398385014d 0x205c35280090bce) (w 0x16ba1acc7db0f1a 0x1a54149826507fe 0x307427a863f0742 0x1a9405f80a717c2)) (q (w 0x2bfc03a872310f2 0x8e461d88170c52 0x2944275871d0362 0x1e1c15683590f5a) (w 0x1e34004803301ce 0x17841a887ed0fb6 0x1fbc3648744814f 0x1f1c0f2896d0236))) (q (q (w 0x7144c187e286a3 0x1d1412a811b16ea 0x1c8431486e512a2 0xd443d68103102e) (w 0x39c3c387db0f8e 0x1fb406980a70012 0x185400784f486a3 0x6bc4ef86dd0dc6)) (q (w 0x1ee45e68c1d06a6 0x205c35886290a1a 0x1f8c3ed87230daa 0xd445b985e70fda) (w 0x39c3c385830a2e 0x34c05380090066 0x273c22840a78bc2 0x30741a9845d0d9a)))))) (q (q (q (q (q (w 0x205c358840513de 0x1e1c3ed87ed1876 0x1f1c053809501ce 0x13cc3dc40a78bc2) (w 0xd4614f82c881cf 0x1cd21acc5e701cd 0xe1e19c87fd1832 0xffe003812b14e5)) (q (w 0x15f40bf82110af5 0x130c48584111326 0xecc4e544f3912e 0x18141c344f5868e) (w 0x15ee0f3825a870f 0x22ea162c2c50605 0xee44ce46338836 0x25bc485467d91ca))) (q (q (w 0x264c49f84f28d93 0x114c4fa44f3912e 0x1b7644b88e5133a 0x2e92279c8ef09e5) (w 0x29a442743bd877a 0x1fbc3b8878d063a 0x189a393c3590c0a 0x1e64399878f07c6)) (q (w 0x1eb2313c79b0f3e 0x22643f68771110a 0xd6407981270c4e 0x225c431816702c2) (w 0x21261ac879c903f 0x1f9c3b788850f55 0x213e44b886302c2 0x1f643b588850f4d)))) (q (q (q (w 0x1f6644b886302c2 0x207a01fc03f00a5 0x242c4fa86dd133e 0x125c44b85df08e2) (w 0x1304471405388a6 0x225c229846b00a6 0x14e44b85030bee 0xc0a238c16517cd)) (q (w 0x142444b44c19576 0x14e44b871100a6 0x17da281cbdd112d 0x1054485405380a6) (w 0x14c07346dd868e 0x5945f3890c80a7 0x207e4318359112e 0x1e2a442ca7502b5))) (q (q (w 0x1e2e1ac879b107a 0x218a41ec4431121 0x6242b148e39542 0x1b4438c85210be6) (w 0x1a0434185c90b96 0x232c18e881f0cce 0x1fbc3f187ed0ee2 0x14bc2ef883d0f3a)) (q (w 0x58422183650c0a 0x225c431816517ce 0x222b1c49f06b2 0x5540ac88c5113e) (w 0xd6407080e508ae 0xd6c004415990c6 0x22dc0ad8459024a 0x225c237886311be))))) (q (q (q (q (w 0x20455c88e28ccf 0x218c0ac866702ae 0x1e34626872682b3 0x158c48e81590e62) (w 0x218c0b381610a06 0x225c23785090bc6 0x220acc0530bee 0x39422b815511d2)) (q (w 0x1fa22b1c86301c2 0xddc02c83c907c6 0x124422c815b0696 0x15742a98385091a) (w 0x1a0c34e87190be6 0x1dc418e881f0d02 0x24242b187ef0e8a 0x1814284849f02b2))) (q (q (w 0x14c23785f70a06 0x225c431816702c2 0x56609289b680a7 0x2802029c05301cd) (w 0x9244b243c996f6 0x140e18e88d8891b 0x15ea2b1c55f0a95 0x15542cc81bf040e)) (q (w 0x2d3c029457b8b3a 0xb4418e87488ccf 0x1bf434487fd0676 0x14c1e8860511ba) (w 0x23bc3f446838492 0x225c28286c90822 0x1d1234ec5f700a6 0xd6431387e30d06)))) (q (q (q (w 0x218c0b3816502c2 0xc0a313c583112e 0x1bf655e86839346 0xebc20d839b009e) (w 0x189c0938499092e 0x218c1ac88970a0a 0x177c34e85f700a6 0x19f427946278fde)) (q (w 0x130c36484190822 0x17dc02988970c4e 0x177c07344f381ce 0x163c45382ea8c4f) (w 0x1fb43f4824904d6 0x14c1e888490e8a 0x225c431816709e6 0x1a1443a86810ce6))) (q (q (w 0x2f9c302830d0672 0x189c073890906b2 0x1f6409987428d3b 0x8d43c6879d1146) (w 0x7141a58363004a 0x55c0aa882b08b2 0x23bc208849701e6 0x19cc2f1869d07de)) (q (w 0x181418683390d02 0x189c07386670bee 0x218c0b3835917ce 0x1eb444b80530a0e) (w 0x1c9a099c75b0fde 0x19340f380590e62 0x178c484845714da 0x218c093805311de))))))) (q (q (q (q (q (q (w 0x59c20884f3112e 0x125c44b886302c2 0x199c0738863024e 0x218c0b281330bee) (w 0x15b44a44133912e 0x55422b849682af 0x4cc44b84c310c6 0x175c527832e8ccf)) (q (w 0x1be44c8856d0ac2 0x1cd234ec4f30266 0x71412487ed1142 0x19cc43a855b0b1e) (w 0xe1c34086850926 0xf4430280f3109e 0x1a740b384f300a6 0x225c261886302c2))) (q (q (w 0x1e2c3eb43878266 0x1a1443a858f0e82 0x1645508731067a 0x11641c3841b02b6) (w 0xfe44c983730aba 0x181434e8aef1092 0x584029867d07a2 0x242449285e302ce)) (q (w 0x199c1ac886317ce 0x225c09984f30986 0x1bf2029c5f70c4e 0x104420d89930a9e) (w 0x14c0938499092e 0x130c279886306b2 0x189c09988970bee 0x225c431816501ce)))) (q (q (q (w 0x1f22073c62d00a7 0x1fa2099c7e50522 0x1ca43c043598c12 0x40c24343878ef6) (w 0x14c4e643f980a6 0x13ce02987148927 0xf840338aa909fd 0x2eb43a345f780a6)) (q (w 0x1962302c0531612 0x1f32313c053031a 0x1e0a316c05315c2 0x14c4a146599596) (w 0x19f65cd87ce8ccf 0x245a34ec3df0f85 0xa443f146c98716 0x9545d946fd8f8e))) (q (q (w 0x1c9e2b6837c8e2b 0xbb23a1c34313f5 0x11bc41d478b96b6 0x1f66029890288df) (w 0x13f23fecbe70679 0x1c72309c0530c26 0x18343f7471d80a6 0x1e7407b89f2903f)) (q (w 0x14c3ad87710f0e 0x1cf40c687329057 0x9ec0ed8180907b 0x213e0bd8c409093) (w 0xbfa431c9c51415 0x1ada424c3011092 0x94c5b646b780a6 0x218c08a8008912f))))) (q (q (q (q (w 0x19f43e94863938a 0x227e0888ab68cfb 0x2a5a450c1e50011 0x229e19c8237060a) (w 0x1d460c687510efd 0x22de3eb818d0f35 0xcf2391c0530e45 0x201461b48a7914e)) (q (w 0x14c482480580a6 0x238e571878091bf 0x23a62b68ad311c1 0x54a0a7c053029d) (w 0x14c225415380a6 0x140602985008897 0x54227ec05309f9 0x14c0a6415180a6))) (q (q (w 0x12260298488829b 0x1212243c053090d 0x14c27f448580a6 0x113e029844e89ff) (w 0x1132228c05308a1 0x14c245444d80a6 0xf2e02983ca8917 0xf1a1e6c0530799)) (q (w 0x14c1e743c780a6 0x21c60298870879f 0x24023fac0530fe9 0x14c490490180a6) (w 0x206e029881a9207 0x1c82303c0530c0d 0x14c40b472180a6 0x1c960298724902f)))) (q (q (q (w 0x269a482c0531245 0x14c49c492180a6 0x24b6029892c9247 0x25c2345c0530d15) (w 0x14c4d2493980a6 0x194e0298652927f 0x2972403c053100d 0x14c1da494380a6)) (q (w 0x2036029880c876b 0x26ba405c0531015 0x14c4b0496580a6 0x25b60298b5292c3) (w 0x2d7a33ac0530ce9 0x14c2a1496f80a6 0x233602988cc8a87 0x2e3a277c05309dd))) (q (q (w 0x14c0c2497180a6 0x267e0298b8c830b 0x30123c8c0530f21 0x14c42049a580a6) (w 0x269e0298c089083 0x24ba38dc0530e35 0x14c1d5492f80a6 0x26be0298a6e8757)) (q (w 0x2e224dbc05317dd 0x14c48749c580a6 0x27360298c46921f 0x24ca4e7c0531869) (w 0x14c5f1493380a6 0x34e02980d293a3 0x301a4d5c0531355 0x14c05349db80a6)))))) (q (q (q (q (q (w 0x29e5e7881680a7 0x13ce30684f312b9 0xf5c02e806107f9 0xd4c1c586f5079e) (w 0xff6118878c80c3 0x113a4aec05900ce 0xef43ba49df8d62 0x210c22743bd8e9a)) (q (w 0x2a023a6c0c1031a 0x60c5e848438436 0x27ee1a9845093e7 0x8c6118801f034d) (w 0x13b61c584ed0f69 0x282e3df8a810f61 0x283e0a787f916b9 0x1a52517c06502a5))) (q (q (w 0x542231c46308ca 0x119607a86570fe6 0x1bdc27f83ad0b1d 0x13fa1f2c3e50d8a) (w 0xf3232bc3d30946 0x3d40a847f390aa 0x294608e8b389463 0xec00981ad14b5)) (q (w 0x5441118221012e 0xa3c320865b02a6 0x291e2bc8a468027 0xcea52dc1b5162d) (w 0x4e344833d0026 0x28b252ec6410c0d 0x48c2164a2d8102 0x17cc0738716885b)))) (q (q (q (w 0xee61dc855894df 0x230a025c0070095 0x8dc38e4a7383ce 0x2aa60e789229543) (w 0x2aee22c85e306c5 0x23ea565c04d0ab1 0x60256bc1290152 0x7944608ae19186)) (q (w 0x15542b88a6c95c7 0x2bfe20288de94db 0xfac4f0853b07cd 0x27b24f0c343068e) (w 0x10142454b399782 0x2d3e14f85fe967b 0x5424acc50d12b1 0x6025a9c6a70c82))) (q (q (w 0x61c0ea4a07940e 0x1943f98a2e96bb 0x1fb44cb87da8fe7 0x17143f649978fc6) (w 0x2dc61fd840516bf 0x8ba5bdc29713d1 0x8d43c642318462 0x2e160b087709707)) (q (w 0x2e2607c81030f0e 0x207c2ff85e50d05 0x2e36376856a8d07 0xffe0f8804f07fd) (w 0x28e25c7c5dd0fd9 0x216251cc5c5116a 0x3043ce45078a0e 0x2f9c15b4b9b8eb6))))) (q (q (q (q (w 0x1acc3368b9f8f3a 0x1f6c1a98b9b089e 0x28e412f85dd0bc2 0x11d4218843b08b6) (w 0x1ee440f834711e6 0xd825d2c85908d6 0x6dc341852d000a 0x1f6c0e2853b0b3e)) (q (w 0xc8c4c2854b0302 0x26742ff855d0af2 0x122c0798b890f5a 0x1abc35586e90e3e) (w 0x141c21d834508b6 0x101428c87e30716 0x11ac3dc8ba50fda 0x10c4479890b0f8e))) (q (q (w 0x216440f8439068e 0x27942f28b9a8877 0x10ec49d87db08ea 0x1fb422d846b0f72) (w 0x23cc48587c7174a 0x216440f84390862 0x130c4eb443b868e 0x267424f848488d7)) (q (w 0x1014355855d0e3e 0x1f1c1c5893b130a 0x23943ed87b908d6 0x1f8c42c845b103e) (w 0x1a0e26a89d288eb 0x1acc33682b90f39 0x60c5f38b9b13ca 0x11ac29687c70bca)))) (q (q (q (w 0x14641bf83750f72 0x11d41a488e51232 0x116c40f868311e6 0x11ae42c87ed0876) (w 0x10ec40f851b07cd 0x60223ac37f0a0e 0x11d43ed853b148e 0x207c30088bd0a0e)) (q (w 0x1d3223ac5070b32 0x17743ed46ab86a6 0x1e7422d86ab0e9b 0x216423588e50f72) (w 0x1d40b387868d57 0x8dc439493b989a 0x1d6c21d83490d56 0x178442c893b1232))) (q (q (w 0x11ac40f84750aee 0x1a2419a46ab8f1a 0x2f9c22586b31277 0x17743ed85e106a6) (w 0x17fc51c830507f6 0x94c0c085d3053a 0x1ee43558873046e 0x15dc47289190692)) (q (w 0x10ec22d84750af2 0x11d642c846b103e 0x14ec300820d0301 0x15b441786cf1322) (w 0x141c23a837b07ce 0x11aa1f3c81f0876 0x27045b8443b8bba 0x2e6c22788530d66)))))))) (q (q (q (q (q (q (q (w 0x1f1c2f0879d17ce 0x17d42cc44758f72 0x14543ed835308ea 0x1f8c3dc838b0876) (w 0x11dc1bd837f0f8e 0x127c41d84c308de 0x207c283846b07ce 0xdfe5b4885908b6)) (q (w 0x11421f3c9810895 0x20443c6443b908a 0x11be257868c88d7 0xf2c1a7805d0d19) (w 0x14241e88939078e 0x1af4148849f095e 0xae202ec38b0d4a 0x9ac131803316ba))) (q (q (w 0x36c5cf800917ce 0x116405a80e101ca 0xfec1bf834b06ae 0x20ec45e44778f3a) (w 0x293c12983ef0302 0x14bc3c6859b0b32 0x11dc292851f14d2 0x15342a3855d03fa)) (q (w 0x174375866b0db2 0xe2c46587710e8a 0x5840b381570fc6 0x242442c86830fb6) (w 0xdfc40f85e70bc6 0x10142d1847d16d2 0x15ea02ec40b0802 0x15b42a98157075e)))) (q (q (q (w 0x1743dc4477903e 0x7144df405d880a 0xae433486e90a9a 0x24504878d031a) (w 0x1e7405a80e101ca 0xf3c2ae89688a0f 0x2afc1b1805906ee 0x141c22c815b0696)) (q (w 0x1f6c23b87e30a1a 0x179c2f1890917ce 0x59c5c487ad02ca 0x2da41bf88590f72) (w 0xdde07985a308fa 0xfec202805d0906 0x147c49d86da80bb 0xc1414c8b710a16))) (q (q (w 0x293c0c085d30bfa 0x14f411b86d70f1a 0x1e745f38b9b0a5e 0xd4c2f085990b3a) (w 0x177c46787b90fb6 0x252c4778add1076 0x207c1bf81650fda 0x11de5b4805d10b2)) (q (w 0x28e4051829d0161 0x28e26885d10882 0x19a43a2883300c1 0x1e742238be7056e) (w 0x146c28a84750bc2 0x127c3f1838b08fa 0x21645b4837f15ba 0xfec2218a3904be))))) (q (q (q (q (w 0x2b742fa81670e9a 0x110c051834906ca 0x1fb40b081650ada 0x11dc2bb837f10b2) (w 0x2da41fd805d103e 0x1841a9874c80c3 0x1fb4449805d0fda 0x149c436405d80ba)) (q (w 0x5ec52088ad1566 0x2644510832f0412 0x14241d7890b0ada 0x130c24a889d15ba) (w 0x207c42c87c702c2 0x15b4485406186fe 0x17403040a38aee 0x241202ecb6907f6))) (q (q (w 0x9ac3ce40b18716 0x1ee419185e70f5a 0x14bc29e89590302 0x15742fe8599148e) (w 0x2da428685470b62 0x21e435d86e9103e 0x1741c584850d72 0xae41a588d088eb)) (q (w 0x1e745f38b9b08a2 0x178c3dc85e508ef 0x1ab423a87db0a72 0x121435f86b90cda) (w 0x27643f185190716 0x17424f883b0a0a 0x216440f8b6902ca 0x11da23ac7c70b46)))) (q (q (q (w 0x1d1223bc6250d5a 0x152c1e581c512ba 0x179423b86e70d42 0x21640b2816700ba) (w 0x14e61c586ff0a0f 0xd45c4846f0211 0x121404e8357069e 0x16c41e383cb0916)) (q (w 0x1bac43c86a50d7a 0x1f6c28685470dce 0x14642ae838b0a72 0x164c2ca84230fc6) (w 0x2b7437c85fb07a2 0x1740a484750a12 0x207c1bf8b6910b2 0x122a04ec7c70b46))) (q (q (w 0x10d41e886f506ee 0x264c28488330d7a 0x157424f87030e0a 0x143438080b10b56) (w 0x145c0ab87e30716 0x1a0c02e837f0a36 0x207c5b488590b46 0x2c604e85c70f8e)) (q (w 0x1d143c680670795 0x166c23b82530d42 0x179419381810a76 0x1741bb8b890f5a) (w 0x207c5b4816502ce 0xe2c2d1851910b2 0x11dc3dc41098fc6 0xc9c0c085e30a76)))))) (q (q (q (q (q (w 0x1ae43d6881f0bca 0xc14084848b10f6 0x171c0b2805d15a6 0x2c43ed85e50f3a) (w 0x1f8c1c585a30a32 0x10d41f783d10f8e 0x21645b488ef0baa 0x141a084c81f013a)) (q (w 0x4242ae85930b2a 0x168c28c80b10fb6 0xf443e387e30716 0x2c43ed86ff16d2) (w 0x17d4467883a8213 0x2f0c3a243778a12 0x213411b81c50f1a 0x6041cc8b7f0ab2))) (q (q (w 0x1eb412f89e7085a 0x1ee45cd8b4b056e 0x1c1c32d866d0bc6 0x15b40ab850b0b56) (w 0x141447781090baa 0x17943ce8be706ee 0x59c02e80b10fb6 0x168c341837f02ca)) (q (w 0x171c40f8b6910b2 0x1b7c0d7409d813a 0xe2438183411012 0xf9c38085ab06e2) (w 0x2c628683530da6 0x60c0e2821d1705 0x2a04292854900b2 0xd4c41988090dd2)))) (q (q (q (w 0x1c344fc83348213 0x1d6c3a2865d01de 0x114422585b1051a 0x42434286af0e06) (w 0x17ac1a9850d0162 0x5940b3805d0b06 0x2c642c881f16d2 0x262407988a30f59)) (q (w 0x11dc1c286770932 0x1f6c2f285070f3a 0x15742c985950162 0x1ee418287e30a32) (w 0x104447c86f90bf6 0x2b741e88423086a 0x11f426180610a12 0x59402e85a3013a))) (q (q (w 0x216440f837f16d2 0x10ea04ecb8f00c3 0x1ee437a8b9b06a6 0x1b742ef87c70bc2) (w 0x1742848add07a2 0x21641bf8b6902ca 0x1f8c3ed80610fda 0x17845cd40b1813a)) (q (w 0x1ee41a9885301df 0x130c3e385df0716 0x1743f180b1093e 0x1fb442c881f02ca) (w 0x2c604e87db00c2 0x1b6435880ef08a1 0x142c3dc83530a3e 0x135429781570bbe))))) (q (q (q (q (w 0x252c56e89ed0986 0x2743ed80b10ada 0x59402e80610fda 0x216440f837f16d2) (w 0x1861c587c680bb 0x14b4372890b132e 0x18e421a855d0b26 0x28bc2ff86010696)) (q (w 0x5c43a283290fe6 0x142456e83d107e6 0x1a0c1bf805d0f0e 0x1f8c40f8b6910b2) (w 0x2e04415409d8a32 0x130c26c87c70ee2 0x207c3f1809d093e 0x2d2c3d682b90306))) (q (q (w 0x2f45f388590fda 0x1743c3879d0eb6 0x20ec28289d8813b 0xfcc56d40b18986) (w 0x15b405885090c02 0x1fb45a587ad013a 0x2f440f837f10b2 0x2f9c02e87870eb6)) (q (w 0x2762ef8b690f3a 0x142441584c30f8d 0x28bc3a283f302da 0x207c1bf8b6910b2) (w 0x1e1c3ce875b017a 0x274335862900ba 0x1f8c4848156813b 0x18f441983cb0716)))) (q (q (q (w 0x19440f87c71492 0xfac1e8805d0f0e 0x21645b4837f0a12 0xf2c42a895081df) (w 0x1254525838501e6 0xf441f780ef0822 0x5ac3b8850915ba 0x2da40b7874500ca)) (q (w 0x1e1c42c881f06fe 0x1adc3f140ef80ba 0x1f1c2ef89d901ee 0x127c261883b0a0a) (w 0x1d143b8806501de 0x1743c3816b02de 0x3be40f8b6910b2 0x27607785e70139))) (q (q (w 0xe140798b530795 0x1ad2077c4951496 0xaec234826d0c32 0x60c3ce80cd1282) (w 0xf2c296838f0bca 0x189435688330fb6 0xd4c1aa834d01da 0x5c431d863d0696)) (q (w 0x3cc09f815110ae 0x1d1404e87b909f2 0x17fc1fd842307e6 0x1f8c20a85190fda) (w 0x10d42fd85930df2 0x1e1c1e883ef01de 0x216428288ef00ba 0x1f6a084cb69103e))))))) (q (q (q (q (q (q (w 0x11b43ce850d0bca 0x1904372888d13fe 0xe141e586a70d3e 0x1fb43f181090932) (w 0x3bc21a84150df2 0x2743dc805d0f0e 0x207c28283ef07a2 0x3be42c8b6911de)) (q (w 0x4263ad816b0ee1 0x21640a98a49017e 0x142c59287ec827f 0x1be40ab894b0b8e) (w 0xf2c1c587e30ada 0x18e431e888d1066 0x23bc07787c7027e 0x1e1c1e883eb0a0a))) (q (q (w 0x207c5b4885900ba 0x1f6a077c09d0f72 0x144c297850b131e 0x15b405889ed02ae) (w 0x18ec36a84d509a2 0x142426187c7027e 0x216404e87b901de 0x1e1c40f837f16d2)) (q (w 0x246c3b8417180ba 0x18e438f81710fc6 0x130c26c87c7027e 0x1e1c0778509093e) (w 0x207c1bf885900ba 0x2a5a077c09d0f72 0x24c3d68b210082 0x17e43f187c70d26)))) (q (q (q (w 0x130c41d80bf0706 0x167c2ce86cf093e 0x5bc12a85090eb6 0x1e343a283f302da) (w 0x3bc02c807500ca 0x21643c3809d0f72 0x1745b4837f103e 0x1761ff81ee8083)) (q (w 0x224204ec385079d 0xf441e540ef880a 0x5c607389c8827f 0x5420f7c12303c1) (w 0x1014243421d80c6 0xcd62028450851b 0xa9400484170881 0x273450787a2854b))) (q (q (w 0xdde2b68ad28683 0xdfe2a983af1291 0x1c921f3c1e7114d 0x1ac422843eb90ea) (w 0xffe11f817087e7 0x101444688af070d 0x1043bc87850e42 0x105627683ca870f)) (q (w 0x1014211ca670e41 0x122c1c88b228877 0xd3438f84ad0952 0x1b34390872906aa) (w 0x11421a6c4050716 0x536245814d078a 0x1c921aac0410e39 0x25d430344419066))))) (q (q (q (q (w 0x11b6475872488d3 0x167a237c4a509f9 0x841b044758a76 0xd8603a81508043) (w 0x24da23bc6e90e49 0x12162af860901ce 0xffa243c0af0505 0x26430e43ff8c22)) (q (w 0x12b6145861c8953 0x122a276c04101cd 0x13e61c58a370b52 0xd52283c2491889) (w 0x247c2fe4513860a 0x79c45645398646 0x14b41b980208a97 0x14ec0cc84750466))) (q (q (w 0x166c5b7887c8043 0xabe1578b9286e7 0xbf2236c38b08d9 0x199a29dc2ff1006) (w 0x104303457b894a 0xdce5e383728b3f 0xc9619283210301 0x1e642d4c4050e1d)) (q (w 0x16a43c245ab8f26 0x1a322e8c77b0f02 0x131c04d84250072 0x3435e89a7076a) (w 0x24b440b862902a2 0x199c3ec836d01ea 0x340e58888876b 0x24b40a882ef006e)))) (q (q (q (w 0x1c8441a88170c52 0x117422f8694898f 0xe6c1d989928c13 0x130c47d84990822) (w 0x186622086f48767 0xf561ed83d50d29 0x79450485dd1189 0x182c25d866687b7)) (q (w 0x8d446181a68bbb 0x18ee18583548c3b 0xd4c31ec9df102d 0x19a62d185e88cbb) (w 0x1434335ca370f25 0x16fe2df822e8cef 0x124a349c41d11f5 0xc34537469f8492))) (q (q (w 0x1a9e2b6884c8d43 0x602355c50d12c9 0x1ace19186af864e 0x5c235ac2c30605) (w 0xe944cd46b7846e 0x1aee02084688d73 0x2b3450246bf860a 0x1b5e020892c8da7)) (q (w 0x1c8236cc04110e1 0x12c43b646db8082 0x11dc2a646dd8fca 0x1b9e020817088ef) (w 0x1bae3e181030f55 0x1bd621681eb1379 0x125a380c6910ef9 0x16dc2da82ff0bb6)))))) (q (q (q (q (q (w 0x176e127878c8b6f 0x1c0e0bd857910d9 0x14b2382c26b1245 0x20dc62d435d86ba) (w 0x1c1e1298a428a5b 0x19965a5866513c5 0x113c2288425081d 0x17bc21785cc8e1f)) (q (w 0x39c38b830d0d42 0xc245cc81508e9b 0x190406482cd059e 0x181c43881710e3a) (w 0xc1c30d47f38082 0x200e0a5890705da 0x24b440d8b7d17ad 0x181c31588871006))) (q (q (w 0x1ac03888038082 0x1fcc18482cf103f 0x39c340833b067a 0x23fc47d47f38082) (w 0x3c2415c0070252 0x134c1fa402d805a 0x1b3c0df882e87eb 0x134e11b8b7e837f)) (q (w 0xf3a422c1eb1529 0x93c0c0484d80ea 0x9dc2b4822f10a7 0x215e43487ca90ab) (w 0x113242cc4610e55 0x1c8c35687d9160a 0x21ee11f88dc90d3 0xc42443c3530669)))) (q (q (q (w 0xee2188c4d5064e 0xfac2c843b9875e 0x13560f2885487d7 0x1f163e28a7b0f81) (w 0x1f12449c041102d 0x2b2a2d7c5af080a 0x8fc3f547c583d6 0x230e03a877e915f)) (q (w 0x23165ef8a890f9d 0x1dfc4338b430db5 0xc7439648678f0a 0x234652e88208e5b) (w 0x162a46ec36f14b5 0x113a2c5c36706d6 0x602475c4610182 0x14b448148ff9756))) (q (q (w 0x241617b8b468a5b 0x1302010c2530041 0x5fc55544c1824e 0x23565e088d49233) (w 0x247e1a4887315b9 0x24de1a284111495 0x49c04180e302b5 0x2566052815a9277)) (q (w 0x30b24b4c0650e89 0x132c4e94975847e 0x260630689e28997 0x28b2308c61116c9) (w 0x182c23741dd83ba 0xeee1dd84f488df 0x2b5a1f2c60f07c9 0x1c34944f5800e))))) (q (q (q (q (w 0x199630686648d27 0xa92499c60b1265 0x48c57142a5854e 0xfd61a283f4854f) (w 0x1f1237ac0070de9 0x10419d47c5938e 0x54c31b8681130b 0x183630686a09313)) (q (w 0x26aa350c12b16c1 0x204153460f8c1e 0xd1e1a383f4854f 0x1f121fac1e714d9) (w 0x1fdc0a847c5908a 0x17162db85c48fef 0x6024c7c0d71561 0x3344fd49978646))) (q (q (w 0xc4e1898a589357 0x15f42f085e70775 0x12bc255868e8777 0x105620a8a0a8957) (w 0x312a257c59506fd 0x15f640387bb0bba 0x2722cac4410829 0x31243ec409d86a6)) (q (w 0x16bc42d47bb900e 0x29ca2d7c423111a 0xa740c0485b9156 0x216e42d8a3a937b) (w 0x93c2ce8b110ab1 0x15c62b881df1052 0x16622c0c5811291 0x15bc1bf859d184e)))) (q (q (q (w 0xca4431437f94fa 0x25b462181508adf 0x1400380848b33 0x218e1f086669053) (w 0xed213ac28904e9 0xdfc0ab43b5894e 0x1f4430787e886ff 0x205c31483609293)) (q (w 0x1e0c124872e86c3 0x25b603a87828e5f 0x21743b1831d0f5d 0x214e129885290bb) (w 0xf2609482810791 0x12724e0c3530895 0x22ca4e3c49914ee 0x3343bf48b38b46))) (q (q (w 0x3043aa49c98f2e 0x27364e0844d0f2e 0x194a4ecc3df0f55 0x194e1e383a38746) (w 0x27224efc0cd1205 0x112e226844b06a6 0x12ca226c7310e39 0x13f627e850107b2)) (q (w 0x17cc50982030c35 0x1cc619d83390362 0xbac01d81f70999 0xc2c3c544cd85da) (w 0xdb409d478b8ebe 0x27260d182348277 0x30624f1c0b51035 0xe2c1e549ed80ca)))))))))) (q (q (q (q (q (w 0x3dc5ad876293f3 0x1d223b1cb510f46 0x1d4524876515f6 0x27ee0e7871a8e93) (w 0x252e2b6894b1671 0x1e4a505c2d10ea5 0x2a6419a4a219822 0x2dfa19ac77b0f0a)) (q (w 0x10ec3f0478584a6 0x1fa221dc46d0f6a 0xc4448547e18c22 0x82c17e85bb13ce) (w 0x16ee4f883270c02 0x302a516c23f0b1d 0xd1e1a38aef02ce 0x5bc3e38749070d))) (q (q (w 0x205c314878d15de 0x75421d47498082 0x1c421187c70816 0x10fc43381510fda) (w 0x205c3148749042a 0xcc0f78bc9008a 0x7d40bd83470012 0x15742e382e10082)) (q (w 0x3cc17e825f148a 0x15e44f3820b0602 0x14242ec83270c02 0x16ec0bf89f11172) (w 0x1f145f443478bce 0xc9c188857503c6 0x2a6a188c3470986 0x1d1221dc32702fe)))) (q (q (q (w 0x1043928875091a 0x2bfc3e1443f82ce 0x179c21f87b70fce 0x291424f8041025e) (w 0x1db2097c30101e6 0xe1c14880751492 0x205c31486db0e3e 0x22fc3c687c70082)) (q (w 0xbf412f849f0bce 0x7bc180804501e6 0x10ec2ae820b025e 0xd1c26c84c30622) (w 0xc9c40a817b064e 0xa8c5a7412f8bc2 0x200422f8c0083df 0xc2c38d420b89fe))) (q (q (w 0x15fc403431181f2 0x57c3a243478fb2 0x186a21dc771070f 0xb341678a151742) (w 0xe841d48546887f 0x6d40d685208aff 0x16ee44c8a8a835b 0x1e9a26dc4db1745)) (q (w 0x1e622ecc7a90a1a 0x73c40947499586 0x1f1626588f28f6f 0x11023f3c6e30a6d) (w 0x6fc12d48018082 0x19540ec48678d9e 0x22fe31488928cab 0x55a4f3c8250401))))) (q (q (q (w 0x1a320abc56d132a 0x100451b803b06ae 0xf3c2bf83670816 0x27e4394850d0522) (w 0x1c9437488330716 0x8ca346c8170d7a 0x157c3ee4995962a 0x8f4031801293e3)) (q (w 0x1f3442b8a5293f3 0xc743b54a398f9e 0x1fd43b3476b8fba 0x1c82520cb3d0f92) (w 0x6a439f45af8b5e 0xb22529c7390e7a 0xb666128b2b05b2 0x10e02182130aa5))) (q (q (w 0x1f4a109c9f90c0d 0x1e963d287cf12e2 0x1e0c37588fd0eb1 0x1e2461c88fc8dd7) (w 0x178414248fd8eba 0x93c11742858592 0x18324fcc19f03b6 0x161e24986670b0e)) (q (w 0x28aa52cc0e30259 0x97252ec20114aa 0x2c742aa425d82fa 0x394070800894cf) (w 0x43c086800894db 0x29be124873e821f 0x15ea458c0591161 0x57b8c16))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(9,15975456854976208560142),(16,8892371099301103132841),(22,65289410679054060817121415),(31,774704908217745549),(32,129),(33,76171182131347187381174413),(37,96768768565387),(38,66800641758581733673123996),(41,69521278232500718107885665),(42,1139544312226996437),(46,73148646149317538956542123),(48,14630608971),(67,52594139911488624389079174),(78,1504313882884890638),(81,9335137999114123043026),(82,103366643605651),(83,576510782163099662),(86,133055739748507),(88,9335142504913780351197),(105,8855473083909187567713),(106,7933045819780329840787),(115,3383424),(119,63228764446803),(130,1824007880823758854),(131,986403780672307293),(132,15099723800),(133,27202970889757340920266758),(135,87421711769734),(141,1085463728873414795),(150,837756402579759239),(151,1139534413333717165),(152,981886983952629915),(153,104581381609640741120475162),(154,981886983818403975),(155,981886983952621703),(157,5760432135305891039584357900853274),(158,648596970684858415),(159,183632468197390),(160,623989789920938291659305222299),(162,121508719665298),(166,7018560560291902968519430714376214),(167,157232243359766),(168,157232243359758),(169,157232243326990),(171,9335137998015014084826),(172,1058466873409265803),(184,8590393392),(188,222104838832168),(194,316950431165883833704062992415),(195,31131758528153741401669642),(201,10847144907794660253719),(210,467997858884264306003884032134),(212,111829881547431942942285874),(214,1612345298024603689),(215,108816532138533191454097478),(220,101716571013289),(223,1139543212648169641),(224,76171219020309195453202601),(234,17531121683048928624328710),(238,1085463729074856075),(240,9334894775043940892811),(246,76473450479738993033724076),(247,139102986379445),(256,1058448728716075162),(261,1010265462251799771552684433437),(263,129206173704365),(265,70371898548241),(269,3288653839),(270,1288055334031802385),(271,1499250),(278,7932924206644854997131),(280,8486322025807343861928),(293,33851841631294956146851856),(302,131953543487632),(304,11585118260682304167978),(312,1378133375638200343),(313,71031291808897980798419078),(314,34456525938062699905761286),(322,56221839838157080735432850),(326,12765664863547799822362),(328,1558304301117038618),(331,102816753819818),(334,139102986346675),(338,544759813944144032382082695302),(339,842272098110136459),(343,7302553856236453104770742550421544),(354,842273747041992855),(355,824250551701291150),(364,3793263735438554786575352534868118),(366,12416630936),(367,1441222253261217809),(376,544759813427198308464242081834),(392,576510784042254365),(393,114852675792886373519155245),(399,37478951172067865624117276),(402,103916399558813),(410,846824135369770938588488515606),(416,10552519497145680912406),(419,8043483056852662231128),(422,38690238431659348105814047),(424,6973693518111768363158),(426,491568),(428,16107184253),(430,8560329705973458714759),(432,70371898548250),(441,76171219020335034714685615),(443,9335137998013873062076),(444,7416487435122425118868),(445,1139543212648243401),(446,132506990485680),(447,9335137998015014060212),(451,10671595536),(454,3357685765020355543046),(456,12765628834200420605963),(465,6774587279018832520536410773061702),(469,1585346242262343772),(472,121510666264714),(473,626470808524578760987208007818),(474,4722803382065238892573),(476,129206643695786),(477,8855504637149830373548),(478,963870386419859479),(483,183623811153990),(484,9003105611887026856083),(485,183623811153934),(486,183623811121166),(487,183623408467982),(490,224307956056145),(493,56523997470041351514079371),(498,1855545175393804336),(499,11806974655902627397688),(501,576522881690370096),(502,132505379938449),(505,1932092074401251350),(506,76170997623352613364146330),(508,12765561280206010277919),(510,96768432914478),(511,7583760431),(516,34759827421229969580310534),(522,100953940049995807582715918),(529,576524531696025650),(534,1058448728715944075),(537,73148646149317537614151818),(541,10670538768),(543,117276946601783268303298598),(544,2744448),(549,103371643899066700337438802),(550,1080959577745260604),(551,1540279456911376406),(552,1540278906820018198),(561,1837521980254421017),(562,4722632221638019751950),(563,3283907800872843280408),(564,8590426168),(565,1058448727910498350),(566,576520133112717354),(567,1585335794821455960),(568,123707273240633),(569,3481903),(570,1085494517749383337),(571,576519582752784426),(572,9335137998014879834326),(578,563013732679901244),(579,1089987120515678387),(580,1558296054712582170),(581,1558295504352788506),(582,1657395039200706577),(583,175930249535536),(585,8389091376),(589,986403777450582091),(596,34456525915544702910005271),(597,1824008982483238941),(598,34456636623030742931537938),(599,8892389113699881328817),(601,1837537373954220104),(608,8080642281020952273055),(611,2596413366571885129873384861286418),(612,986399382491603098),(613,1139543762806726861),(614,6368939076971017257972522568499240),(617,9335137998015349202993),(618,72844680538322124993249419),(621,1139544310683238557),(622,139103053611165),(624,1504264404458881038),(626,139103053766684),(627,106394769987741232285884503),(628,193521630584924),(629,53330340937759),(630,413),(631,563012083009585200),(632,175929444204591),(633,563008783400558621),(634,1053962721878532243),(635,70370824765457),(636,896373164769245056595105497114),(638,15054128501592962113624),(639,1585337444088905808),(640,1585337444088873040),(641,14020088508102268911645),(643,13577366650333239713809),(647,1010270902270495160034423898162),(649,1548336),(654,1085468127255666827),(662,4611951758295274070038),(668,1139540460647653546),(669,8633923006042299809964),(671,76171219020333934464827560),(673,63145347830456800377835441619514777626),(677,9335137998015013806255),(688,76473487400253688703828142),(689,13356005721448724906026),(691,33853944816841031007174696),(692,1085468127255675049),(695,9335146978822566682758),(696,1085496717443719341),(701,68725987041360),(702,76170222544830299038818384),(703,1630361895557537869),(704,76171182131347190468673708),(707,4722929494951983808571),(709,13577380161132188737607),(714,70730646931632088215584782),(716,10552519497145680912398),(719,432),(720,8892393620597372199057),(724,12765664871794137030682),(725,856725237389530740534217719834),(727,4908922549543367785345734207529010),(731,1103515514066919578),(733,1441235450152321079),(735,1022415533516382378),(738,73450582456313818746601626),(744,856727655831627933377357922330),(747,1103514965451964596),(748,8634112156672665083962),(749,132503030833198),(750,68725986951197),(763,4722803382616001470481),(770,100954603745421208274419759),(771,3539072),(772,1837521980254511180),(774,68726725247035),(775,7584096344),(776,175929444237359),(777,193520556802136),(778,213856219643910),(779,8633913992245169733770),(780,4722848424660730306640),(781,213308745809960),(782,8486322025257252274310),(783,222652312666118),(784,224851335921670),(785,224853617901608),(786,3449143),(787,4722830383870988599310),(788,3514655),(789,3547451),(790,70730425165314363635752986),(792,3481873),(793,990912328974688403),(794,3514653),(795,3383583),(797,3959816221),(798,576509136654090262),(799,2103172047373022330904),(800,3547423),(801,216057524879400),(802,767576023550124882096065527823),(803,220455571390504),(804,3187043),(805,162181455118376),(806,986391133402873998),(807,3186987),(808,218258695880776),(809,826975986208353579167042306118),(810,14905446625006609326090),(811,1585337444088897613),(812,8855491084563197567006),(813,3547439),(814,576517383058546710),(815,34456489031063754745643026),(816,213310893555784),(818,4612203964823887077398),(819,70375254491216),(820,126458199982195),(821,109415830275254040306040874),(822,3547447),(823,102815008776326),(824,3350841),(825,3383611),(826,576493741612089370),(827,896334481614917131935196561450),(829,13208332681418425950255),(830,9298240005718076661856),(831,1441220604195176496),(833,1139543762806776013),(836,3547457),(837,7708172398800220013494626989596701),(838,38689869460746877939703822),(839,222656742391880),(840,1288077325875011610),(841,1094503367009583251),(842,224306009833544),(843,3874208114831176294440),(845,56831271429371022594851252093598662687),(846,1080983763846643793),(847,68727060520977),(848,8929210537654111821963),(849,576519582283071502),(850,3514703),(851,9335137998013403193519),(853,4722888963655520280658),(854,3449175),(855,1139514622124392616),(856,3514711),(857,139100906021032),(858,842273747042099354),(859,11879317560),(860,37480832969659609914900520),(861,491576),(862,3514715),(863,1548344),(865,68725987041368),(867,3514721),(868,13356005721448725102683),(870,38688983926947801253593119),(871,1139543212648169648),(872,3383655),(873,76473487395749536770498732),(874,3449191),(875,2080587798),(876,2080555022),(877,416),(878,9298212941231439978587),(882,3416427),(883,458800),(884,3481963),(885,708174246064032567532456902743),(888,76473450479738993235148974),(890,73148682898672905106964619),(892,1139544862318485724),(893,76171219020333936411238600),(894,1558374128561127450),(895,1892438),(896,86446460955412531392208922),(897,1139543212312363181),(898,4722884429266077171738),(899,1085494515534741673),(901,4317051569790144544820),(903,846853145309220564801958363154),(904,123709890977992),(905,1441222253462618141),(906,1085494517279613073),(908,3416445),(909,576493741612023834),(910,8590426160),(911,3416411),(912,3408000),(913,3440768),(914,3473536),(915,1139543212648112304),(916,576519582350270546),(918,702640715096104976),(919,1080950781651591198),(920,117279825469337307097825340),(929,1008927827197239452),(932,8634112154473641828406),(934,112434824153656015725223988),(936,69519064483545852848431127),(945,8043618172539943247899),(949,1135033560404377661),(953,1135026963334570077),(962,9335137998015349252265),(965,94906506713487256041439262),(968,576487143736950822),(976,7896044219949998620695),(978,9298240000217968279599),(987,91277847448039477437923375),(989,9297861653864911741016),(994,9335142504913780302041),(1004,70375254491224),(1008,175937967063087),(1011,1837530227665338408),(1016,1504264404458881094),(1017,32439284400159),(1018,8389001245),(1019,4722636725237647097870),(1020,1288079525166702614),(1021,10552519497145815670806),(1022,1441251946518282288),(1023,8264979067335235330075),(1024,335),(1025,146093548989188213104221175814),(1026,131949986062428),(1027,70375254458448),(1028,3481959),(1029,4722884455657577693222),(1030,563012083009781840),(1031,37480722275694266527842348),(1032,1058448728514674830),(1033,11142297321521979711530),(1034,1139543762806472877),(1035,3506304),(1036,14020088509750865256508),(1037,576491542320398358),(1038,2482463),(1039,2176963522869172887567),(1040,1288079525166702606),(1041,11142315338119512449038),(1042,1094477525801844870),(1043,8633918497494601515146),(1044,86871284777103),(1045,1053962721878720659),(1046,4612122900030594367530),(1047,1139543212648366288),(1048,1139543212648317130),(1049,3481935),(1050,3416379),(1051,2580767),(1052,3099395317540793450536),(1053,139103322218696),(1054,8486322008206566809616),(1055,1292563332980850710),(1056,4722830383871055749134),(1057,12322888959833724559399),(1058,1058449279075737739),(1059,139103053766856),(1060,8965964399368870363290),(1061,842269348257251467),(1062,1504242962169978911),(1063,9298244509318174343337),(1064,716157562165182554),(1065,132503232192687),(1066,72844680538322124993282214),(1067,8634112177563386011744),(1068,5608458770086332391440),(1069,8670987648018593210537),(1070,138550948626493),(1071,1035930179346415677),(1072,1135035759427665981),(1073,70375254491153),(1074,8633787858466026315806),(1075,76473450479729096623751312),(1076,66194370797589734380724246),(1077,842269899086766219),(1078,1085497268004847784),(1079,8486340030308973068315),(1080,70370824732686),(1081,132505715417264),(1082,3481969),(1083,1135030266030686301),(1084,3449203),(1085,13577366650333239574575),(1086,9298244509318241452204),(1087,833263249520951440),(1088,8486484158686758821927),(1089,102816753819802),(1090,64684246680382504472526987),(1091,12618090917005437362198),(1092,1918659564040838266886),(1093,32340684347767820887670790),(1094,3416435),(1095,11142315338119445266446),(1096,835670),(1097,428),(1098,933974),(1099,1085463728806281351),(1100,10201014327),(1101,6936818045462168944774),(1102,990912328639144095),(1103,7932942221043364503687),(1104,842269349062525062),(1105,11585073225236054728730),(1106,129207784136843),(1107,11806758476523108302904),(1108,8892393616199057277072),(1109,129207784038539),(1110,1139543212648317098),(1111,1135039055814598703),(1112,1058448728581857295),(1113,15235211379),(1114,1859767),(1115,8855473083357954695207),(1116,134706416525492),(1117,990912328639144083),(1118,139104060407989),(1119,287),(1120,842269349196808334),(1121,1035914782559297551),(1122,131956428898385),(1123,8080642289266014240910),(1124,1103514963975757970),(1125,7181459542),(1126,4722848401019082522671),(1127,1085497268072218825),(1128,576510784042164238),(1129,986391134678106271),(1130,8892344070006086434985),(1131,1612416766616289350),(1132,14020088508102268911676),(1133,131951059410991),(1134,3874275667175044186156),(1135,576511335945879578),(1136,1085497268005109960),(1137,1053962170175938590),(1138,123709622509772),(1139,851282596235452572),(1140,9335137998015282348220),(1141,12618009843414642122777),(1142,1914056233065988110),(1143,132506252378321),(1144,1094477526070542490),(1145,1139543212648243404),(1146,8486186851289478258712),(1147,1139539913039519898),(1148,1139544861244612796),(1149,1053962723422060682),(1150,708177872841491411419981119575),(1151,70729023460508926341406892),(1152,4611951758295274045454),(1153,1288061931101593622),(1154,8080525187430506422427),(1155,1751930493697449994),(1156,1859799),(1157,1053963273782313164),(1158,175930249510941),(1159,1504255606821888014),(1160,1135037413930541228),(1161,986391685037965471),(1162,7505387856700126030729720984199195),(1163,13356005721448725102666),(1164,9335142475223409205418),(1165,12765628834750780399645),(1166,9298244509318241820880),(1167,8892344074404670046384),(1168,15090940898555117887506),(1169,576493191252230170),(1170,1139539913509396685),(1171,13577312604388663763017),(1172,1441220604195102737),(1173,576510785049116686),(1174,70370824765462),(1175,70370824732689),(1176,1657386792527921249),(1177,68725987016733),(1178,138553095626845),(1179,1139531116678127770),(1180,1504258905759424519),(1181,8080516178032161185927),(1182,10551947485560401289245),(1183,183624683593798),(1184,12617969311018801094687),(1185,68723436568618),(1186,986403780672577675),(1187,11437373169657520209951),(1188,16107962456),(1189,76473524293741836055969961),(1190,9335137990317962666160),(1191,12322934004627232448586),(1192,157232243359761),(1193,1441214006856900633),(1194,9298244509318174744777),(1195,9335151511563212128460),(1196,6936818032266620067982),(1197,224858516987944),(1198,96768431890447),(1199,1135039063399309484),(1200,53330005327897),(1201,186368428949510),(1202,576524531696156754),(1203,264944558653512676857186967592),(1204,9663930383),(1205,120960976576539),(1206,1080950779504091151),(1207,28455182449),(1208,68727060521007),(1209,4243161010154053894150),(1210,8855491099951259574315),(1211,193521630584920),(1212,114361021366381),(1213,940873120095320660024565923891),(1214,792729753094414482),(1215,4132543596656402694184),(1216,175930249535544),(1217,13355960682153648021546),(1218,21475328048),(1219,1080987619922960528),(1220,270242368001851406),(1221,13577366650333239771233),(1222,120960976511003),(1223,788217356300263559),(1224,1139543212648267957),(1225,1139543762471190740),(1226,8892393593657189851278),(1227,1139514622124327080),(1228,76473450484245341574242449),(1229,37480832969660159670714408),(1230,1139543762471190745),(1231,576514084724932637),(1232,1819522973028483112),(1233,1089975025887764626),(1234,38689205310399632579715103),(1235,576514084724908058),(1236,15906463915),(1237,12618036865013211652127),(1238,1085496717980950733),(1239,53330273763357),(1240,12618090910408166268998),(1241,1630361895557636173),(1242,198465338834984),(1243,7583793199),(1244,76473192009122789901680778),(1245,132506990739537),(1246,1139531664017686696),(1247,8929066404872709161106),(1248,1540287703315832914),(1249,1085497267132694729),(1250,4722884429816101527578),(1251,8929210537655118545042),(1252,1040427732599685255),(1253,8929215044004330766538),(1254,103371643899063401802555474),(1255,12987642854854053855329),(1256,70372502659089),(1257,1139543762806735053),(1258,599233709255209286277610487951),(1259,73148646153823890047664332),(1260,1080966171660525626),(1261,576510784042164246),(1262,120960977551443),(1263,10551929455768729018397),(1264,9335137998014946844841),(1265,680113916235669554),(1266,12618090910408166268950),(1267,73450914353572713774268550),(1268,8929070911221921120426),(1269,797232803033186448),(1270,5756032702882785779727),(1271,4722884453457749278807),(1272,9298194903193631940710),(1273,96766553079847),(1274,130306826453197),(1275,6899911046515867771027),(1276,8892172917275381571719),(1277,4722848401019082498074),(1278,224857711607857),(1279,1288077325875011598),(1280,1094477525197996179),(1281,8117553796212002873523),(1282,76473487395749536770457772),(1283,8892389088408227872910),(1284,8929066404873044705419),(1285,981868287690743863),(1286,9335151511563211866289),(1287,10552375365460568563734),(1288,1842004685268148230),(1289,1711543788650594357),(1290,213308745850927),(1291,1824007878944710662),(1292,1441222253462593561),(1293,222104838873135),(1294,986403780672577695),(1295,102816485294234),(1296,8043618185727237677083),(1297,1139531114798727325),(1298,1049465718582927530),(1299,792729753027223687),(1300,1085463728873414798),(1301,1058449279075868826),(1302,13577380161132188794927),(1303,157232243326993),(1304,1288061931101593614),(1305,8633913992795529773222),(1306,1085463728604979342),(1307,1630361895557619754),(1308,7342856270845887814182767992504394),(1309,8670987648018593210506),(1310,1094478076094660755),(1311,28723388447),(1312,7018337710535490869454376375025690),(1313,1040428282691272873),(1314,103366643761299),(1315,1139543210836074669),(1316,1288079523287638030),(1317,1139531116342476954),(1318,1103514961828012178),(1319,1139543212312354989),(1320,8080516178031825715357),(1321,7505070978810781671668024774901776),(1322,1135011021960085660),(1323,98416425255046),(1324,6863013039924072079495),(1325,3874275662227241861164),(1326,76170997447705630625464474),(1327,70729023460506175280332935),(1328,13651113095330943262802),(1329,846779546028318867),(1330,1139543211641249949),(1331,9298240006267967348906),(1332,126456051392551),(1333,11437499272096421175334),(1334,118208171532426),(1335,1053921485226065969),(1336,986404327542382734),(1337,1058448728514699406),(1338,963870386017198219),(1340,9335146996416699236506),(1342,129207784546474),(1343,86871082655759),(1344,1504258906229702670),(1345,569517102982069618609310728327),(1346,13577380161131920097297),(1347,70371898548246),(1350,1008892086827352125),(1351,1085496717980590253),(1352,13208337187767973240879),(1353,164378196393990),(1355,846779546095444138),(1356,1035914781552861214),(1357,1139543762470928564),(1358,851276548451590279),(1359,842260551761551502),(1360,11879317564),(1361,846779546565034131),(1362,986399381686542483),(1363,1058465771481809034),(1364,4722848400468722704410),(1366,6862977020473640075402),(1367,1139539913509036205),(1370,1504261105521393734),(1371,968370137823658119),(1372,8634062633022300250250),(1373,7969961829224554872966),(1374,986391685037899935),(1376,9664471121),(1378,9335151511563211866284),(1379,1139513522210095274),(1380,1058470170803527855),(1383,788223404620783751),(1384,96768768532615),(1385,1139540462124204220),(1386,96768768688143),(1388,6510313560),(1390,1085491220020134100),(1391,1139544862318485692),(1392,810744151738237070),(1394,11585037196439035723823),(1395,990912328639144093),(1396,76171219020333935337275560),(1397,123159664853081),(1398,1139540462795194525),(1400,626470808745939689869910900880),(1401,120407194820742),(1402,126458133012614),(1403,96768768655499),(1404,968361341395034254),(1406,842269899086880907),(1407,4722884447410435317786),(1408,1139545409590984885),(1409,716156463526068362),(1410,120406858768467),(1411,13208386729564038815782),(1412,1134986279256858705),(1413,702640713217220636),(1414,130305752514731),(1415,96768767614991),(1416,119860794843274),(1417,1135033558256771143),(1419,3874275662226906251304),(1420,100615985488010),(1421,100615917846558),(1423,6789226075725204021383),(1425,225330477396380492665574211590),(1427,1139540463198101692),(1428,1062978719843836079),(1429,842273747646120104),(1430,119857237434461),(1431,8634089657373004750986),(1432,7859263338288086687922),(1433,500184299868763656465291255862),(1434,1058449279075877039),(1435,1058466323049701515),(1437,8670811983992216232071),(1438,12765664862997775466522),(1439,9335142488417951441051),(1440,8670987630975357599883),(1442,9298240006267967250602),(1443,8080516174183870578843),(1444,1612345298024849446),(1445,11437499272096421175318),(1446,1139513522210095258),(1450,8486484121854260568154),(1451,1008926170479853643),(1452,1008927826593251472),(1455,1099002567986659442),(1457,11437373169657520111647),(1459,76473487400244890865991861),(1461,1085463728873529489),(1462,792729753027199111),(1465,1058470171944280203),(1466,1058442681200550027),(1467,1914089222441812010),(1468,824255500577259655),(1469,8929070911222122463402),(1470,1751932692720738310),(1471,9335137998015349260457),(1473,93469629595694),(1474,15100796956),(1475,112443752373284640605503538),(1477,792729752356134955),(1478,14315231909132372639788),(1479,1892466),(1480,13282160193960013340712),(1481,108816532138533191453835302),(1482,6288294709540321106910483858055195),(1483,16624648692778191305195530),(1484,17833574498879822037737478),(1485,100065759387671),(1486,7504798597241389314228625806295080),(1495,1085497268072161425),(1496,13429788193594314154028),(1498,193528878473313),(1499,35365286554300854936633396),(1500,123323641973908741550309414),(1501,886398921851752146982570098726),(1503,1918682085888138297359),(1505,1360113478899417105),(1506,9298140897930449190966),(1509,9298001285247925452954),(1512,96768164479022),(1513,1441222253194059793),(1514,13208332681419566800943),(1516,27202970903268690162237455),(1517,138548934877277),(1522,819741997224288271),(1523,12215058489),(1525,12322934004626560786446),(1526,824254950418817166),(1529,9335137985368885264541),(1531,1139543211641364653),(1532,9664077871),(1533,1441231054186184751),(1534,1062978719373934731),(1535,9298140877039728304144),(1537,1842005785652297757),(1542,6936818045460759527558),(1543,134702188298408),(1545,1139543212647948381),(1547,128655344123947),(1551,9298244509318241558704),(1553,12765628837499559469085),(1554,98967926169768),(1556,108203104088588605979025455),(1557,128655343083563),(1558,8855491099955487432747),(1559,86447494243346119557873678),(1560,1058466322579603590),(1561,83568722436119),(1565,1499222),(1566,1058470170803527819),(1567,1103514962096447634),(1574,9664061455),(1575,12323506031602050981935),(1576,842273747645841542),(1577,10551929455767118389273),(1580,11584825526706189361181),(1581,11585118260681968443421),(1582,119853277749277),(1584,1360149213027319846),(1587,1139531116342124698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1694305c70d0e99 0x9842a4894313fa 0x18ac4b786e90abe 0x1d3618684850c0e) (w 0x2602305c9fd0c15 0x2edc2c64a77859a 0x15244a1874d0b4a 0x25bc374887504c2)) (q (w 0x121421786070c56 0x157c30683a7061a 0x9841b7896684c3 0x13bc2c682cf074e) (w 0x1a244b788750cfe 0xc34242842f0c0e 0xf1a130c55f0c1a 0x113a1b7c6a50a8a))) (q (q (w 0x103430f83cd001a 0x16c448b847f013e 0x1a541b5837106de 0x1ba440b86b10d4a) (w 0xd64390888d12de 0xc34242842f0b06 0x1eb40e9855f0c1a 0x143458b436f8d52)) (q (w 0x16241b7833f1366 0x27f4306896f0dd2 0x160c1ac855f0c16 0x91c12181790f5a) (w 0xcfc1ea880c867f 0x27f4305826b1146 0x181c31582610e9a 0x1214217858306b2)))) (q (q (q (w 0x1f8c2af860d061a 0x181c3448a770f5a 0x9863d6858306b2 0x179c40583530f71) (w 0x6843ed85e10fda 0x1f8c020822f0306 0x68660b81c5046e 0xf341f081650fa1)) (q (w 0xb340bc861f002a 0x6c404b879d17ce 0x25740c182b50576 0x19b43ce8237045e) (w 0xcfe39288330c0e 0x1d145508b8b0f0d 0x10460b87ad05ce 0x1c740d0833e86b3))) (q (q (w 0x7143c3804106b2 0x1f8c0e58c1703a6 0x6863d682e705d2 0x54c0a7805f16f9) (w 0xba650c8b9880bf 0x79c5338b451669 0x12841ec8694867f 0x195c23187d9100e)) (q (w 0x5c21acc8170d8e 0x122a0b8c23b05aa 0x1af407e892d0136 0x291c40a436f902e) (w 0x18d409d43a790ce 0x24cc2ee846907ab 0x25fa206c4bb102e 0x2042227c1b506e2))))) (q (q (q (q (w 0x2a3a011c023003a 0x20dc518447f8a56 0xf7c2ee448b98b6 0x13de07984f689df) (w 0x190411b88b102a1 0x1be2295c6070e3a 0x124445e4545929a 0xdde39383768b13)) (q (w 0xdf42eecad30b39 0x1d360c18a328c17 0x53620380c50299 0x256c242829308d1) (w 0xddc367440793fa 0x11fe23f822e86ef 0x11fa406c1a31675 0x126223fc1df049e))) (q (q (w 0x100c2d848378986 0x1bbc30a865104ce 0x16142b5899b0dda 0xe400882030366) (w 0x2c1c112879106d6 0x1c9440486070cb6 0x11dc1d28721111a 0x177c3f642678a1a)) (q (w 0x11062208ab48807 0x11a22b5c0410e51 0x1b222c2c04117ce 0x128c33046518a1a) (w 0x73c0c244a18942 0x1c144b58422830b 0x3043cd44a384d6 0x10143e346c98eb2)))) (q (q (q (w 0x2f43ad445188a2 0xde400d802e8ddb 0x177200dc45901e2 0x125a017c3430aee) (w 0x1d2433543798986 0x207410e45dd8f32 0x153435c8548843b 0x1ae643c8b9c8cd7)) (q (w 0xc3e187826505d9 0x1fb2377ca910f71 0x1945f545b38b66 0x1d6607a87708e43) (w 0xe3c2a6481d8342 0x10432e41d383a6 0x219e550822e8cbb 0x22c60208301060a))) (q (q (w 0x225241fc83f145d 0x1d1441f895b819a 0x60c0d381b710d6 0x168c15387871162) (w 0x97c478879d143e 0x1f1a0d3c0030606 0x1a8e02087e30d46 0x181c336864510e1)) (q (w 0x1c7411b895b0082 0x1e1c18280410b46 0xc04181825f0f3a 0x2a74570460791e2) (w 0x69c41286070106 0x69e1818a1f0602 0xc144d1819f10cd 0xc040208005034e)))))) (q (q (q (q (q (w 0x181c52280088c0f 0x1a344298ad48c8b 0x16b432885ed0fd2 0x151c12f872310f2) (w 0x1c94374850d0716 0x2a7c5f346518082 0x1a34234878700b2 0x17ec3b8849f1236)) (q (w 0x157432887ef0652 0x9e413e838b0a8e 0x191418286070012 0x1c9437488170d7a) (w 0x1f6c28685ad0b8e 0x1c8c43c81a70fda 0x1f1a41fc04104be 0x2bc3f1883f11f6))) (q (q (w 0x1fba41fc6070012 0x18cc24f85f90be6 0x1641e783530f72 0x1574108818114e6) (w 0x2b2451d8b29070a 0x39c3528717107e 0x69c28b87db102e 0xc14303800904f2)) (q (w 0xcfa303c0410c8a 0x1f8c455885b140e 0x19163e387ef0ca2 0x7543c38071014d) (w 0x1ee40fe840b045a 0x6a451b85b10a8e 0x2d043f1850d0716 0xca40f08771032a)))) (q (q (q (w 0x1c9443c86e90c8a 0x85417087c70e46 0xc0450f80330a2e 0x1f6c3f6825f1412) (w 0x19160208607034e 0x7840ca8aa115ed 0x7860208301060a 0x126e46c849b122d)) (q (w 0x5404d81b31111 0x202c58381f50e3a 0x60c0c08787125e 0x135428e82a70e8a) (w 0x172c24d87e90236 0x16b41fd81e10fde 0x21e438b86e90b62 0x1c8c07387250daa))) (q (q (w 0x19145b987e30a1a 0x287c1808a09060a 0x1f6c12f86070066 0x1040d385170fda) (w 0x1ca42f689648237 0xe2c39286e90a8e 0x46c18141a78082 0x287c35783008237)) (q (w 0x146c07787c683c3 0x8dc5a340ef8236 0x13cc18e87c70e3a 0x2832153c0410fde) (w 0x2a5c1268251181e 0x1dc42a082a705fa 0x143a153c5830f0e 0x1c444680c30c42))))) (q (q (q (q (w 0x1f1c05386db125a 0x203400480330256 0x1342ad85170a36 0x1fb43fa87ef137a) (w 0x2cac143827b0f3a 0x934128825f0302 0x2cd417e8a45046e 0x3cc3b882a70fc6)) (q (w 0x14aa019c0410f0e 0x3cc0f38033060a 0x6fa019c0410f0e 0x13635386b31622) (w 0xa1c2f982030495 0x1343f783310962 0x1a04453833b0362 0xc1431c86370e32))) (q (q (w 0x2cd40a887c70ae2 0x28a412a8059168e 0x22410a80330fd2 0x3cc3c3877103ce) (w 0x2a8452140338082 0x13618083050236 0x16fa153c04103ce 0xc0c1808181041a)) (q (w 0xa9e15381e7143e 0xfd219dc07f02b5 0x287c0f08181054e 0x1040f3804d03ce) (w 0x1d143c384f7009b 0x24041807d0082 0x2ae02680450156 0x20a44be82370fed)))) (q (q (q (w 0x13407980590f0e 0x79c05582fd060a 0x20c33740ab8082 0x2408a8032854f) (w 0xa9c02280ab00fa 0xc145514033809a 0xa9c4fb82cb08d2 0x10404080830012)) (q (w 0xf441f18978808b 0x1363e386a308da 0x2ae02087e31226 0x136020804d0fc5) (w 0x71405580af11f6 0x1f4419184e68157 0x840b2815d0302 0x17a4234851917ce))) (q (q (w 0x23ec260841d0f72 0x1b1412487e9009a 0xc1417980e70e3a 0x7140ed82290156) (w 0x2401982a700b2 0x1fc3a280810106 0x234a022c041008a 0x2cb2026c8fb015e)) (q (w 0x1c1c0f087ef02c2 0xf8c1f087e90fa2 0x1f1c07786a30e52 0x46c50087ed009a) (w 0xa9c3f18059008a 0x20404180090066 0x116020807f0e8a 0x27fc16582c90f39))))))) (q (q (q (q (q (q (w 0x1a0431480410672 0x39c40b83050456 0x2bc3dc82ff0606 0x4a447d84f50836) (w 0x1143c38059000e 0x22026c0410066 0x254203cc07d00f2 0x20cc314890f131a)) (q (w 0x199c3928817093e 0x1cc2055c04107c2 0x42c30a849f063a 0xe141c787ef0932) (w 0x2423b83b30016 0x46c28681c503ca 0x3cc04b85e30fb6 0x1c5c31487d112a2))) (q (q (w 0x205c49780ab0d02 0xb842ef87ed01ce 0xcc3c387e300b2 0x13403c874508fa) (w 0x2752055c041008a 0x205c314895101e6 0x1e43a280330f0e 0x1040558045009a)) (q (w 0x3342f0879c81df 0x2ac3dc80ef125e 0x1e1c02680790e8a 0x1bb2026c041008a) (w 0x10bc35540ab82d6 0x10042f287290fb6 0x2ac3ce85e10fda 0x1dc408086150cc2)))) (q (q (q (w 0xf3c5248951002a 0xf5c41986290fa2 0x24bc1b783dd07c2 0xe2c3518725102e) (w 0x16402087e30f8e 0x13401980450f0e 0x3be50087ec8157 0x198439484250fb1)) (q (w 0x5408086150942 0x20cc31483cf02a2 0x205c43883d907a6 0x1e1c02c86a30e4a) (w 0x1343e3838b008a 0x1e404a80330fc6 0x1e602080ab0e8a 0x2924085c16d0ee1))) (q (q (w 0x1d143e388170c52 0x2ac03c80410fa2 0x1143c38059009a 0x1e639786e6809b) (w 0x19d446f871712f5 0xd82055c04101ce 0x19fc3bb40e78082 0x1041f541e18f12)) (q (w 0xd861018566854f 0x5321c7c041125d 0xb34266414d81fa 0x278a1d9c1b104d6) (w 0x10643f643eb8082 0x9ee13d87ec8803 0x1fb220cc5d30fd9 0x168c28c4469904a))))) (q (q (q (q (w 0x13062dc87ec8937 0x1fb226ac5c30fd9 0x10419e44f38b7a 0xcde0208336867b) (w 0x1082141c5a30505 0x10428044218b46 0x107e2d1841e89ef 0x1fb220ec41d0fd9)) (q (w 0x1042c745018b82 0x146602085f28a1f 0x17ba28ec0410b19 0x10427f452b8082) (w 0x159e02085f089ff 0x1fb22b8c5b50fd9 0xa043f6427f84fe 0xce602083388503))) (q (q (w 0x23222c6c0410b21 0x168c28b458f8b46 0x16462d188b88a2f 0x264a2dac0411035) (w 0x10436645b98b46 0x16fe02087228b7b 0x248a2e0c0410e49 0x1543f645c38082)) (q (w 0x174e020868a80ab 0x272a2efc5a313ad 0x1044f745e18b46 0x17b62d1899c8bd3) (w 0x28622f7c5a313a5 0x10440345f18082 0x181e53c87ec8be7 0x175a31bc5a31411)))) (q (q (q (w 0x168c05645d78b46 0x18e6020880a815b 0x2592322ca3d0fd9 0x10454246518082) (w 0x199e02086668cc3 0x2a6a33fc5a31029 0x168c502468b8b46 0x1aae2d18b3e8d4f)) (q (w 0x24aa33ac0410ce9 0x1042a146af8082 0x1b3602088cc8a87 0x1e4238ec041133d) (w 0x1044d247238082 0xb7e02082de8e4b 0x2a1a394c0411081 0x1044d347318082))) (q (q (w 0x1c6e020871a8f23 0x139a3ecc04117a5 0x1041d544e78082 0x1fde02089c48757) (w 0x2d9a403c5a315e1 0x1044e7480b8b46 0x1a862d186a0901b 0x34a40ac04113a1)) (q (w 0x168c2b040d38082 0x205e02089da8ac3 0x14a265c5a30995 0x1042fb40538082) (w 0x189e02086268bef 0x229a3fec0410ff9 0x21243f6481b8082 0x20a62d189a2904b)))))) (q (q (q (q (q (w 0x1a0a41fc04111bd 0x10432b46838b46 0x4e02080128caf 0x1fb2420c04115fd) (w 0x168c02e484991e2 0x10ce2d1843280bb 0x27a242dc5a316f5 0x168c05848678b46)) (q (w 0x21c62d18a4c8163 0x1192389c0410e25 0x10438244658082 0x131e02084c68e0b) (w 0x1fb2453c04117f5 0x1a4c3f645b78b6e 0xd36020834c8d27 0x11da053c041014d))) (q (q (w 0x10423644778082 0xf9e02083e688db 0xed22e8c5a30ba1 0x168c37a43b58082) (w 0x186602086188deb 0x18f2434c04110d1 0x1042c5463d8082 0x15f6020857c8b17)) (q (w 0x1eea458c5a3137d 0x10421147bb8082 0x17162e287ec8847 0x2462189c0410625) (w 0x168c4e348b98b46 0x165602085949193 0x20121a3c041068d 0x15bc3f648058082)))) (q (q (q (w 0x23364a587ec8adf 0xc42226c0410899 0x10424643118082 0x237e0208aa8891b) (w 0x13f2468c04111a1 0x10410544fd8082 0xf261e487ec8417 0x1ada19ac5a30669)) (q (w 0x136c3f646b78082 0x5c6020817089b7 0x27ea109c0410425 0x10431648f18082) (w 0x1a36020868c8c5b 0x218a2c3c0410b0d 0x168c1d348638082 0x168c02085ae874f))) (q (q (w 0xd6602083588b5f 0x28b23f6c9e70fd9 0x10417449198082 0x246e2d18c3e85d3) (w 0x1032243c5a3090d 0x168c3e2440d8082 0xdbe020836e8f8b 0x99a203c041080d)) (q (w 0x10422042678082 0x61602081848883 0x1b4a020c0410945 0x18ec3b844a38b46) (w 0x14d40fe88128b47 0xdc434786e102f2 0x11cc48c858d075a 0x16fa1d6c23f10ea))))) (q (q (q (q (w 0xe2c36e45358c4a 0x1b4e62e87d08d1f 0x3cc44986bd0df9 0x1dc40b286d28dbb) (w 0x13b434086dd0ffa 0x227c1198811046e 0x2adc09385e70106 0x1f1c4658a368dbb)) (q (w 0x924122866a8dc3 0x1efc39c831d0a1a 0x1af427c81ff0ece 0x13e62e086e91126) (w 0x239422c8b310841 0x21840c087df005e 0x89c17b84f914de 0x1b9c35d81c503b6))) (q (q (w 0x1a042f180f31036 0x98c12f840309da 0x59c16e8be7056a 0x39444f800502ca) (w 0x1b740cb80250306 0x179c3ce85bf0c4a 0xbe55b81270806 0x116407884370841)) (q (w 0x1f440b1834708b6 0x1b8216ec2cb17ce 0x1a04221881b038a 0xb742e086e909da) (w 0x227c0128019005e 0x2adc093800501ca 0x1f8c20185e70dba 0x49c00189091476)))) (q (q (q (w 0x5ec0e04025956e 0x19144508300805f 0xb765ab8a388383 0x19ba210c4ed0e2d) (w 0x940044437804a 0x384022815a804b 0x1aea012c437004a 0x2041ed404585a2)) (q (w 0x10dc012822d1096 0xc542a182ee804b 0x1872116c0f90962 0xbbe001808103d2) (w 0x1b9a18ac5350571 0x9ac2da43db97ce 0x17fc2bb8b00886f 0x14345bb44438c02))) (q (q (w 0x2d542a444b18b82 0x13e62e086e908da 0x108a29ac46d0f31 0x18ac1328ae5052a) (w 0x237428e45438b3e 0x30a43c745778a1e 0x2e1a30ec7a90f4e 0x9ac46f46458e12)) (q (w 0x116405684028cd7 0x125421885e0815b 0x125635685be8863 0xc3435d45e193ca) (w 0xef620183bc8dbb 0x300a0d0c1a105d5 0x1d1430489850fb2 0x13b456c86810ee2)))))))) (q (q (q (q (q (q (q (w 0x2af410987868dc3 0x1dc43a2863b0f5a 0x93c612820d0f1a 0x5ec0bf823704ae) (w 0x20242e046fd899e 0x15e437e837c9037 0x2e3c38146fd908e 0x1bf4300820d10c3)) (q (w 0xfc42d046fd8af2 0x9ac60b82ea87e3 0x15842cf862b0f5a 0xc9c1828517149e) (w 0xbaa2d0c6fd0cfe 0x167c3fb862b103a 0x19fc1968327060a 0x1e3244fc6fd04d6))) (q (q (w 0x227c3d648cb944a 0x227e37e867f064e 0x166c44f85270aa9 0x19fc10682090b42) (w 0x19fa2aac5790dfa 0xc9c345459b865a 0x1edc3ed45a182fe 0x14bc37746fd8f5a)) (q (w 0xc7a1f8c3f10806 0x8f43ec82cd0f6e 0xfc4453874505be 0x16fc344865b0daa) (w 0x1f8c3ed8bf30b3e 0x7d42f58a4f0f1a 0x15e42cd84db0272 0x166c5c744db865a)))) (q (q (q (w 0x17dc3a244db89b6 0x93c1c2878d0fa2 0x136c1bb820f04ae 0xcb430084d9093e) (w 0x33436b44db8af2 0x166e36987708a5f 0xabc5c345f78cce 0x191c31187090dc6)) (q (w 0x2eea157c2cd059e 0x76c11846d38476 0x199c3e8417b82f6 0xd242fd84d1093e) (w 0x126c2d683b90b8e 0xf442df88790a16 0x8c4456881c8463 0x291c45182eb06fa))) (q (q (w 0x19fc182820d0412 0x136c2bc82e104d6 0x1f1a118c59f0c56 0x8c43d643b981f2) (w 0x1dc2118c5790b42 0x8c443043b98772 0x100c37087b88b43 0x1bbe11b83548dc3)) (q (w 0x20543a245a18b42 0x16fc36a87db07e2 0x20ec4678a4f0f1a 0x18042fe843d11de) (w 0x8c42bc85a1060a 0x88c07b821c87e3 0xccc3b887c714d2 0x1d143c38063055a))))) (q (q (q (q (w 0xfc444c816f02ca 0x23bc4678a4f0f1a 0x10f426d85551076 0x168418286010bfa) (w 0x7d437040638af2 0x1f4411b839f093e 0x137c1db859d04ae 0x155403185fd087a)) (q (w 0x168418284db0c02 0x39a031c2310af2 0x8ec19b41f581ee 0xbf44458305059e) (w 0x71412f826304da 0xb3c205888a843b 0x87415a85b1059a 0x14940e783570f5a))) (q (q (w 0x1a24286818d146e 0x21e436a859f0cda 0x8762e086e90b7e 0x64e15b81930569) (w 0x8c606085e10f8d 0x2e7212bc1230c6d 0x20c4e443378612 0xede42c873a873f)) (q (w 0x25621f8c9350fa1 0x8ae08f8a450456 0x68c12b8009132e 0x20420ccc5e50332) (w 0x1f1a019c1990066 0x3cc093840b8b52 0x1c7c54f8009131e 0x95c3f186db07b6)))) (q (q (q (w 0xcc0268233046e 0x1e342f287b90332 0x2f9c54f80088067 0x8cc57e81a30d76) (w 0x66618286ef060a 0x2212bc6891309 0x2044422822b073e 0x8ac004443d83ce)) (q (w 0x139c3ca422b8346 0x13b431286c50576 0x5940b1825f0b7e 0x29d417d80b502ba) (w 0x8ac0f2884b0246 0x2c0a115c7b90306 0x97c48942fb953e 0x17843ce85b50f8e))) (q (q (w 0x1ee417d8be715d6 0xbfa17dc23503ca 0x1e742da825f02aa 0x55617d816517ce) (w 0x4443f180611481 0x1c7c0ad80f3024e 0x2d40aa42fb8db6 0x8dc21e87b905f6)) (q (w 0x1340cc822b0466 0x108446c40338066 0x666012878c82ab 0x2b9a115c55f0961) (w 0x97c4a142fb898a 0xfa4124850e8843 0x10f61ff87aa87d3 0x1e521f9c3f31125)))))) (q (q (q (q (q (w 0x8c63ad8231178a 0x103a017c02f0a7d 0xfcc212809f12c6 0xd403883530cba) (w 0x123a207c6d90dae 0x136e18689810766 0x137e2618501092d 0xd14261837b15b9)) (q (w 0x15e61858c5886f7 0x222d0c801079d 0x67c5b982730252 0x16a62fa850884e7) (w 0x406035810102a1 0x1b9a2f0c3ed0b39 0xd4417e46e18492 0x1f6603d815a86a3))) (q (q (w 0xa74141480181ca 0x230450f8180853b 0x180240ec1e714e6 0xd413a48598922) (w 0x1a444ff82bb16c6 0x266a13ac6410cda 0x2186101823f0476 0x1c002815f010d)) (q (w 0x188a043c0df021a 0x1aec0b882390516 0xb444b083590b6a 0x13b434087e0821b) (w 0x11cc53482228517 0x2f9a3f0c23f0b82 0x10a41d6489f82de 0x1f444a483df09d2)))) (q (q (q (w 0x1d143ce82cf113e 0xffc14787e100ce 0xa2c44986c70b82 0x1cc036861480cf) (w 0x39c01d890680db 0x19e03387e880e7 0x16e20abc1571321 0x574273428b9352)) (q (w 0x1eec1f083b6875b 0x118427b43b78afa 0x40448384a08afb 0x17cc56c862907b2) (w 0xda422047bb9126 0x243a3f0c4fb0942 0x224c35288630902 0xdfe0ab837e919f))) (q (q (w 0x1a4402c80f31039 0x2cac56348dd93fe 0xf0c2f948df8302 0x33436c43c38c7a) (w 0x223c5df87228c7b 0x1992391c5c108e6 0x1f7a05ec2d1017a 0x179406949098a1a)) (q (w 0xb4416f47cf8f9e 0x24660b786ec85bf 0x1e6c3c688b70629 0x1d8e0a48762862b) (w 0xca1facaaf07e9 0xb9c1104025804a 0x1a2432d8151130a 0xce449859f0c52))))) (q (q (q (q (w 0x1d12173c0f50e35 0x125a491c3550492 0x7f40ea44018802 0x7561c58a370a8e) (w 0x2f0a0fec6170f19 0x233c4a84547847a 0x206e40d8b068c2f 0x167a467c0f301cd)) (q (w 0x24fc304492b8026 0x31c2248921125b 0xf0e1e186d8818f 0x1e3232fc1f70cbd) (w 0x1b9c11b823f16f2 0x78639781e0925f 0x28d219ac3350ef1 0x22d451d472f80fa))) (q (q (w 0x1e2c3bd494b8006 0x26f426c85990eee 0x167c315864104be 0x13642cc80788f17) (w 0xb2c14f82a30bfe 0x167c320878b0592 0x166426b81468547 0xb2c14f82a103c2)) (q (w 0x1e9c39087e8828f 0x190461789430f0e 0x1d1444986a50b3e 0x10c0a382c904be) (w 0x1640c082a30b02 0x145c041813700fa 0x77c0e285e70f72 0x13b43408003154e)))) (q (q (q (w 0x67c2f2859f0c82 0x1caa021c94b003a 0x1e412486d9017e 0xb2c16d86eb0dce) (w 0x1904021817d050a 0x20c03e80590b3e 0x740cf85e70f72 0x221a021c94b000a)) (q (w 0x26043d187a70f42 0x1a0432086b111fa 0x1ee4276859f1126 0x1eb421082c880f3) (w 0x1e1a03cc0790596 0x30bc03c816b0b32 0xdfc2cf86410bce 0x145c55381c50086))) (q (q (w 0x20c02c819f0006 0x87c00e894b0bca 0x4de4c3841e8087 0x3cc3aa809d1191) (w 0x190436c8151017e 0x1e1c44986a50b3e 0x54204ec00502d6 0xf3c54c835310de)) (q (w 0x4b44648385028f 0x224c32086a5013a 0x10c3dc80050b3e 0x20c10f85e50bce) (w 0xd440c0409d80b2 0x67c4fc856910aa 0x4bc459833e83bf 0x97410f81b90302))))))) (q (q (q (q (q (q (w 0x8bc03e801d03be 0x6e60cf809d03ce 0x4dc2618a03100d 0xb2428b85e7067e) (w 0x77c12e81b90bca 0x2740f3821f045e 0x1400e807d0086 0x6f40c0401d833e)) (q (w 0x1fa2021c233050a 0x1eb204ec2cb125e 0xa6447c87ef0926 0x274164821f1236) (w 0xc5568043046e 0x7411980051022 0x244013409d833e 0x9742c0834306be))) (q (q (w 0x140018aad0086 0x179c45a85e50466 0x2740cf801d1022 0x1e841fc87868123) (w 0xd2c3e38451080a 0x224c01386b10d7a 0x26f424f883b0056 0x87c3dc809102de)) (q (w 0x59c0be82c90bce 0xc556804304ba 0x204404e8233000a 0x1b9a015c19f003a) (w 0x8cc11b802b0596 0x9a015c19f003a 0x23f2048c38106ea 0x56c2cf80790c82)))) (q (q (q (w 0xd1404887b90282 0x12bc11a81c50686 0x179c11985e50a2e 0x740158811043e) (w 0xc45414079833e 0x2ab4021817d00f2 0x179c2f2872f0006 0x7440880050056)) (q (w 0x21741aa4079833e 0x1e404ec16b0123 0x67c4088233046e 0x2ab40218157003a) (w 0x87c2f285170006 0x7440880050056 0x130c4c84079833e 0x153c4e188e08283))) (q (q (w 0xc20abc5090862 0xfbc1af8027013a 0x8cc11b823502ae 0x179c2f2872f02fa) (w 0x2ab402180790282 0x7440880050006 0xc6015821f033e 0x50401884c50121)) (q (w 0x14021802b00f2 0x8dc0018811155a 0xae0cf801d0466 0x1d740a782d505d1) (w 0x1eb424983090f12 0x1a0432083550dce 0x8dc00584ed0b3e 0x37407180b50466))))) (q (q (q (q (w 0x67c00e88110056 0x1f1c17282f08063 0x205c36b85c7161a 0x1eb43c385ff0c02) (w 0x71426c8355060a 0x1ac41a083348087 0x1e62cf88930c82 0x144c2ff858f092e)) (q (w 0x10c52c85e5000a 0x2d407180e90062 0xac11a8233046e 0x2460cf801d1022) (w 0x179404884c300f1 0x38c07480310086 0x8cc11b802b016a 0x67c00e8811046a))) (q (q (w 0xec176401d843e 0xac436b402b85d6 0x21e415740318cea 0x1b9c28683091012) (w 0x124c1aa85c10b7e 0x99c25840438fbe 0x117c22e838c80f3 0x17a4202814d0b7a)) (q (w 0x1af4358862906a6 0x10341aa40919126 0x60c31c409d863a 0x3a61a985a081bb) (w 0x296a0a6c1e917f9 0x25dc147814f86e2 0x1a043628985067a 0x13ac1ea835482af)))) (q (q (q (w 0x6e651f8ad90cce 0x6f619584dd0885 0x55a0efc25908e9 0x7862c6850f040a) (w 0x173c16982950671 0x8ce30a84a083d3 0xf1c1e5801106d2 0x3f608080fd0902)) (q (w 0x71e0e381cd1111 0x236a0e6c85d0fed 0x1e3211ac2370b3a 0x104c55d426796d6) (w 0x9843f7428581c2 0xa5612a878c84c3 0x284c1ec842b0e15 0x15ec36188190156))) (q (q (w 0x1c643c8830d094a 0x2ae27686810db6 0xe4a14cc23f1255 0x2842000c0010d32) (w 0x4431c429f80e2 0xf423b400f801e 0x112449040118076 0x76c3c642a1818a)) (q (w 0xa8e4fc878c83b7 0x235a158c8c10f19 0x29cc3c642d58a16 0xbb620787be85b7) (w 0x1f1a178c30d0089 0xc244c2433593ca 0xd2e20787da8683 0x1e321a8c8dd0f19)))))) (q (q (q (q (q (w 0xd343f7435f903a 0xda63e387e30f0e 0x3a21b8c3910c29 0x10240358151007a) (w 0x20cc49f83d91382 0x17cc06586410d5a 0x167c2df85c115b2 0x1ef21bac3530cba)) (q (w 0xccc1d943818ffe 0xcd63568334871b 0x1a6a1c8c3371309 0x13a41ef8353127e) (w 0x117422f83a28727 0x794095811a8747 0x93c0bd43b38012 0xfcc49f840882f7))) (q (q (w 0x1fa4274835300e2 0x224c35284ed0d8a 0x1b6436b803508be 0xf5630787d68797) (w 0x1124150892d09d1 0x1b143f483cb07be 0xa8644986a509da 0x1f1c3f1838b129d)) (q (w 0x32c1b843cb8fd2 0x101439284a1018a 0x1f1c3fd87870fc6 0xdc63dc845f0f5a) (w 0x286a1f7c37507a9 0x10140d344098c3e 0x21943bd87890f02 0x1a0426d41a78ef2)))) (q (q (q (w 0x101636d883509da 0x1a442d5440d92e2 0x1f8c1ef8618883f 0x10863e387e90fb6) (w 0x27fa218c2550bc1 0x224c314879d12d2 0x24043c344438f72 0x110c3c344518f5a)) (q (w 0x1e1c51787448903 0xf32250c8930c52 0x1a94224878712d2 0x112644984a10be6) (w 0x1cc20c9c64b0325 0x25d411144a1819a 0xed43c944af844a 0x12221dac78f0ec2))) (q (q (w 0x1dc21e0c6670782 0x1f443e383c1094e 0x224c38f862902a2 0x1e5226bc7630db6) (w 0x28d44b443b5876a 0x5f412d44db80b2 0xddc56f89990bae 0x60226ec56d0cfe)) (q (w 0xcac196898509a6 0x1eb2195c4dd060a 0x22f40c0432d8206 0x210437f44d394ca) (w 0x15b43c284d3093e 0x13ae48387e089a7 0x4043ce87e30f76 0x1bfa2c0c8930c52))))) (q (q (q (q (w 0x1c7c19684d3083e 0x179444986290db6 0xfc41e0441f89ae 0x1f44449862902a2) (w 0x1b6c38f841f065a 0x20843d6432d8f8e 0x1e3403a88930c52 0xcb65c787c7065a)) (q (w 0x54436b85810781 0x1cd21e0c8930c52 0x5ac376838f02da 0x1bb40b78734871f) (w 0xe3c3b18a0f12a2 0x224c31485e50f1e 0x24644b4438f865a 0x23442f2841f8f3a))) (q (q (w 0xcb61c7832d102e 0x1e743f7830d1145 0xcb619687c6871f 0xdc12389070c35) (w 0x234440b8309060e 0x9ac33a85c30fe6 0x134e081879d0fd2 0x1f1c2f287ad065a)) (q (w 0xf7c0ab858c865b 0xcb61968b8e82af 0xf4e1e984b709fd 0xb4c311846309f9) (w 0x99431f846387a6 0x151421a8a4a89af 0x132c1bb87270692 0x160642389908a8b)))) (q (q (q (w 0x1d140c08c1310c5 0x13944c8458d8fa2 0x93c4b4818108ca 0x22a411b87ad0f0a) (w 0x93e19684cb0ada 0x93c3c68a7f0065 0x132c2b688a9046e 0x93e3d6832d0292)) (q (w 0xf4c31781fb00a1 0x1b1c48382eb0116 0x1a1c07f86730c62 0x11444c486810d0a) (w 0xf84232830d091e 0x1d144b487ef04d6 0x17a028c1490f3a 0x186c314808b920e))) (q (q (w 0x9041c682cd0cf2 0x2a4c0eb41fb848a 0x199441680c903af 0x114407f80fb03f6) (w 0x25a43f7826b0482 0x7ee0a4879d0e8a 0xbae0a485e30901 0x1eb412781fb00a1)) (q (w 0x1d12028c5410bca 0x1f4402881fb8426 0x93e3c2818080a3 0x1e7407385550f1a) (w 0x264421a849701e6 0x2ebc42383490df2 0x1012228c4cb0ada 0x11963ce87ef0a82))))))))) (q (q (q (q (q (q (q (q (w 0xacc32d8073087d 0x1cc42cf86bb1286 0x1fbc135830d08ca 0x1443d684510f3a) (w 0x55a028c32d0bca 0xc1c35d42b38dee 0x18ac446838d173a 0x1b6c11f8243048e)) (q (w 0x1fa413587f30b3e 0x146c2f284518f3a 0x17ac3d680510a82 0x1fa420687ee88cb) (w 0x15042f284818f3a 0x2e3c23287ad00a2 0x28441e9860880a3 0x13b436b80710d8a))) (q (q (w 0x207a1e1c6d90786 0x1fcc36c8243048e 0x1a041a082b288cb 0xd0603a82988567) (w 0x30ca2d0c56d0b71 0x1ee40fd873102de 0x1fbc4b4848a83f7 0x131426187150ee2)) (q (w 0x2644127448b8e22 0x14b4084424f8aaa 0x122c12787ef017a 0x7ec066826b0f1a) (w 0x178c3dc87ad0f3a 0x1462f2832d00a2 0x1eb422885eb0901 0x248c44f86ba817b)))) (q (q (q (w 0x7ee1368bd88213 0x1794028851b0179 0x1dc2028cb8f0a82 0x224c314879d13be) (w 0x17943d685e30f72 0x1fbc06683c2817b 0x1ee43d6879d0fa2 0x2f426785e30bca)) (q (w 0x9ac2bc40bd865a 0x93e3d6879d0ee2 0x11462f2859f0c56 0x72c125808905d5) (w 0x1b344a181b1059a 0x9ac3f9830d1302 0x160c3d6879d0fde 0x14427686810fc6))) (q (q (w 0x5a41fb42eb8bca 0x2f9c0c0823708ea 0x17fc18286bb06aa 0x177c1a28435037a) (w 0xbac2658a651216 0xcb42f284510bc6 0x224205ec0bd00a2 0x1e743f48465019a)) (q (w 0x2f42f2851b0f5a 0xc438940bd971e 0x13b434080f50616 0x159c1d4870a85d7) (w 0x1c5c18686670c1a 0xc4c31143a989da 0x3240a944758e16 0x1b6414f86d68903))))) (q (q (q (q (w 0x3240618620853f 0xd043f4429f853e 0x1b640fd86d68917 0x1bb409c84370b6a) (w 0x11443ce816b17ce 0x179405e832d08fa 0x26426340bd971e 0x3d42bc89030512)) (q (w 0x1aec1aa87710362 0x18ac449862910ba 0x9843f441fb8b3e 0xa2631687bc84c3) (w 0xcb63de8b571679 0xcb4029800314bd 0x1ee43f180e70f1a 0x1643b181490262))) (q (q (w 0x224c35e86290b32 0x4c61da85e7017a 0x224c31487f90f8d 0x14c079840a876b) (w 0x1a41b382328817 0x224c35888d11362 0x1efa034c5f315b2 0x1a63c6806906ea)) (q (w 0x6044de81ef0591 0x7cc034819f0ad2 0x29943f1840b0006 0x5241b88ad9093e) (w 0x2d444986bd0c52 0x1ee41da80c50196 0x1a605e851706fe 0xe04119c32d0f99)))) (q (q (q (w 0x1af42f387b900d2 0x2f428b837f1126 0x1e5451083c080d3 0x4c43d680690f26) (w 0x145c1bf88930d7a 0x27b41aa4069817a 0x1644ca823704aa 0x224c31486a5028e)) (q (w 0x154c1c280bd0292 0x15842f387b90ada 0x22098c0bd0a2e 0x94c1fb8117144e) (w 0x10d40c088e118ce 0x168437c8991068a 0x2a3c2658131099e 0x145c2b0856d029a))) (q (q (w 0xc2c1734117817a 0x319c079871a8263 0x1be43008435060a 0x4c43b084cf0b42) (w 0x22b40e287ad022e 0x1a405e85170ada 0x14342bf8608822f 0x1f6c3b883750416)) (q (w 0x18843f184ed0d8a 0x54406580c500d6 0x224c31487590dae 0x1b6c37285e70f72) (w 0x86c2924147817a 0x1da41a9863b1462 0x1ee40a388570f96 0x1b5444986290bce)))))) (q (q (q (q (q (w 0x2f408b87ad0b7e 0x1f8c2a18a14828f 0xe1442680150c2a 0x3fc07d80330932) (w 0x1cc4073807501e6 0x242c1fd88930d4a 0x82e18286ee8067 0x10d40de85ff11fe)) (q (w 0x29942f385df068a 0x1e320dec4cf1216 0x51c26781bd0066 0x1a426581170f5a) (w 0xa9419740338f3a 0x22a41f68491025a 0x15b4367854506ee 0x9542c640698f8a))) (q (q (w 0x24940a4806904a6 0x15840a6803300c6 0x145c2b6855306fe 0x171c0204069817a) (w 0x1eb403484cf0df2 0x145c456837f038a 0x93a020c033017a 0x1a62cf862b055a)) (q (w 0x224c35e81030781 0x1eb43e882ad0f8e 0x1f8c28687da822f 0xfec0a3c5b1025b) (w 0x6f62df88791216 0x9ac0de84cf00d1 0x10408b84cb0f5a 0x1262019c0bd0066)))) (q (q (q (w 0x10607980f509ca 0x234400680911875 0x1f1c3ed87fb0f3a 0x2f444986290292) (w 0xab426987c680d3 0x1eb43e8803300d2 0x2df4035815080d3 0x1aec183861b120e)) (q (w 0xe3412182470192 0x179c3ce87f308ca 0x1f6c24583930f72 0x13b436287e90f5a) (w 0x224c35886a50c52 0x1f44048c59f0c56 0xcc034847d0a82 0xa843dc4117817a))) (q (q (w 0x2f43ed89490bce 0xa7c36041bd8066 0xbac0e989b3097a 0x1e7428684e90852) (w 0x1f6c3f187e91292 0x6f43d684ed0d8a 0x45c36d86e50bd6 0x1a423e80bd0066)) (q (w 0x40c05540338fa2 0x1f443d687c70fde 0x2d243dc40698066 0x2ae16485e70306) (w 0x45e05a83c31875 0x97c2d685cb0999 0x16fc43c86d50156 0x14aa0dec59f0c56))))) (q (q (q (q (w 0x93e26685a506c2 0x6044a181c50ad1 0x6f4127828704ca 0x145c10a8a8f022e) (w 0x18ac38b85830a82 0x1b141e987db0b3e 0x26040d882cb061a 0x45e24984ed0d02)) (q (w 0x9945098b050845 0x3cc231863f0b96 0x45c3c680e70472 0x1fbc4c084930362) (w 0x13b438b86c50d02 0x1cc50a4117855a 0x101416689430e62 0x1e744c0849304d6))) (q (q (w 0x45c27686810fde 0x150403480330f5a 0x242034c7d1017a 0x1fbc3f48587094a) (w 0x150401980bd0f5a 0x1fba034c7d100d2 0x135c2d640738066 0x15942a440918626)) (q (w 0x172c31f41178396 0x1c8a048c09108c6 0x3fc07d8265030e 0x1e3460b88f10d9a) (w 0xab404841bd8fc6 0x1aec0d885bf10f2 0x92a048c493061a 0xb3407f861b0116)))) (q (q (q (w 0x854048879d071e 0x1b940d88117037a 0x18a436387170c56 0x167c36d84930d76) (w 0x1f8c44984ed0a1a 0x1cc18685830fb6 0x2f401980690f5a 0x157c49384b280e7)) (q (w 0x1f8c3f488d9080e 0x13b438b86f70fb6 0xc3424989810362 0x1cc27686810fde) (w 0x1a401980bd0f5a 0x25a409f40338fa2 0x1dc426c816d0a12 0xe1444981310d4a))) (q (q (w 0x1a0c2a981c511e6 0x1a628b856d115a 0xb8c2a48bb108ed 0x188c379870d170e) (w 0x16fc43c83070612 0x40c1bc87c680e7 0x9bc13284c701e6 0x21e432885ad07f6)) (q (w 0x80c2a4408b8b7e 0x1d345c940918396 0x188c0de86e3149e 0x8dc04582930122) (w 0x160c0d6807306aa 0x1b543ed87e30a1a 0x1eb43f780690b7e 0x6cc0d5881a822f))))))) (q (q (q (q (q (q (w 0x143435d86e700e6 0x1b6c3728117027f 0xcc2c180690fc6 0x1fbc3d680bd0fb6) (w 0x1ee405f805e80d3 0x5b4472875b0e8a 0x14cc284816b0c36 0x15cc287851d07a2)) (q (w 0x1dc426c86010aba 0xc2c18383090666 0x42a05fc7ad060a 0x5bc61d875b18a6) (w 0x9241c687450f3a 0x1eb405f8355136e 0x224c31484ed0dee 0x2fe2a0859f0c56))) (q (q (w 0x1b84389810b0e89 0x13b434087ad017e 0x3401c861e817f 0xb8c36b815108ee) (w 0x1c345c3826f05ca 0xc1c184862302f2 0x16fc43c88930c52 0xe1402087c68073)) (q (w 0x10bc263891507f2 0x2e1c0f4826f0b4e 0x27f40b7870d0eb6 0x22c12482930e8a) (w 0x1fbc0d6803906aa 0x224c35e84ed0d02 0x14342df88790daa 0x1b9c12380388083)))) (q (q (q (w 0x1f8c28680410d76 0x1fa436d86e5017e 0x1f6c3d687ef00d2 0x54201cc033017a) (w 0x2dc174861f00b6 0x186c125805f0176 0x9bc0eb404182f2 0x8640fb8037001a)) (q (w 0x4c44818a310af2 0x167c31588930c52 0x239c381832e80b7 0x17e1bd814111d2) (w 0x1d1410982410081 0x5ac3ad85f102da 0x26040d8805b0ee2 0x1a042c187ad0926))) (q (q (w 0xe4449862909da 0x102034c5410066 0x7ea020c1b105a6 0x854020875b02d6) (w 0x1a043728091037a 0x143436d86bb0c52 0xc34249889309da 0x2f43ed87ad0fc6)) (q (w 0x160c01c85eb0066 0x16c085404180d2 0x124c34f87450a82 0x147a02dc7e90f5a) (w 0x172434a85310b16 0x55424284071366 0x16c3f1855f0a1a 0x21d440486e90362))))) (q (q (q (q (w 0xc344b784930d76 0xcc3ed87ad0fd2 0xce01c80bd0082 0x13a201cc9e11199) (w 0x1f1a020c3df01fa 0x103a02dc7ad0206 0x87c034c79d019a 0x10043dc87db08fa)) (q (w 0x3cc3f78771099e 0x2f402d87ad01ea 0x1c9c303405b8066 0xcc10f408b91ee) (w 0xdfc16a882e816f 0x1b5c4ad879c8177 0x16e01980b700b6 0x100a05fc4310f19))) (q (q (w 0xc435d40f58066 0x31432f40318f3a 0x1c6c33a86bb0362 0x3d43dc84930dae) (w 0xc340818031055a 0x16c01987ad0f8e 0x16e03e878c8063 0xf3c1d0803d0001)) (q (w 0x1f6a000c0cb1502 0x100c3dc847d00d2 0xcc01880bd016e 0x1f6c44387c68063) (w 0xb3c123833c8067 0x1f6038848080d3 0x22b40f6820706ed 0x249445440b78de2)))) (q (q (q (w 0x24415740c58ada 0x1f92065c50d027e 0x250c3ee40f5880a 0x1bdc0f0835481fb) (w 0xc24401410389da 0xa644db80ff00de 0x13b434080690cd6 0x32e065804280df)) (q (w 0xfec4ab89f50bf5 0x42e2d685b10b8e 0x41a08bc5c70845 0x2ed424b410787f6) (w 0x9ac28685b107f6 0x16fc43c84ed0d8a 0x1b6458782ba8263 0x19520a0c5bf0c4a))) (q (q (w 0x1ca401d81f70c3e 0x30c064814b0c4e 0x54401e84e08077 0x127c333403d80d6) (w 0x13a41a9865280d7 0x52e22f845d07be 0x1c09283971191 0x100c0a587b8824b)) (q (w 0x1a942a0871d0297 0x55644986c707be 0x1a743f5822d0edd 0x1dcc33384e913b2) (w 0x18ac44986c70d7a 0x5be27687170b3e 0x1dc43f784bb0755 0x42e135810a835b)))))) (q (q (q (q (q (w 0x1eb43f785d30f8d 0x6560ca878c837b 0x1e320e5c1e70f19 0x68c3c6419f833e) (w 0x65e0cb878c8347 0x1e32041c0830f19 0x94c3c641d7845e 0x79e10a81f083c3)) (q (w 0x1e320f4c21504b5 0x2043c641e583ca 0x1fe03f878c8103 0x1e320f6c2290f19) (w 0x9343c641f184a2 0x80e113878c83f7 0x1e32103c21510fd 0x8544dc42278c6e))) (q (q (w 0x8b6527878c8453 0x1e32117ca970f19 0x25f43c64247959e 0x94651d878c849b) (w 0x1e32129cb330f19 0x2b443c64255963e 0x9965b6878c84b7 0x1e32137ca630f19)) (q (w 0x2fb43c64293968e 0xa9610a8560853f 0x1e3216ac5690f19 0x85405b42e39136) (w 0x69610a81a4816f 0x1e32172cb730f19 0x212c3c642e796ea 0xbae4fb878c85d3)))) (q (q (q (w 0x209a189c8250f19 0x8544f5432f842a 0x17610a805c86c3 0x1e321b3ca2b0f19) (w 0x8043c6404b8096 0xdc61fa878c8403 0x14ea0eec1dd0f19 0x2ca43c64375842a)) (q (w 0xdee557878c86ef 0x1e321c0c54b0f19 0xdcc3c640218042 0xe4e10a882a86e7) (w 0x1e321d0c3e70f19 0x1c1c3c643b5912e 0xf0e49d878c8783 0x1e321e7c9050f19))) (q (q (w 0x263c3c643e790aa 0xfd6435878c87db 0x1e321fcc2150899 0x289c3c6440190a6) (w 0x103e23f878c880f 0x1e321d3c215074d 0xcfc3c644238fda 0x10be52e878c867f)) (q (w 0x1e32011c0230f19 0x1343c6411b8236 0xcee19d878c809b 0x1e32218c56f0f19) (w 0x5ec3c644359142 0x7060e0878c82f7 0x1e32177c2ef0f19 0x943c6439f873e))))) (q (q (q (q (w 0x10de519878c804b 0x21a139c2730f19 0x85418a4087842a 0x5360a6878c862b) (w 0x1e32226c72f0f19 0xecc3c6401d803a 0xcae10a832a8767 0x13720a0c1410f19)) (q (w 0x136c3c64215842a 0x1196253829088a3 0x2f4223fc0310f0d 0x1b9c0c18481846e) (w 0x12162cf866d14d6 0x1214124807f0e89 0x14c440744858dce 0xd54153850f0612))) (q (q (w 0x199c2148485071a 0x150415680671292 0x1fa43e883df0fb6 0x167c31584ed0dee) (w 0x12162f5847f0f5a 0x3cc2a281ed02b5 0xdfc3d68a6d0e0a 0x22b417781c50cd2)) (q (w 0xab428b8485054a 0x814407448588fe 0x12344918531040b 0x10ec04482490cc2) (w 0x199c37b81550852 0xf7c2a084ed1292 0x12142f587e90fa2 0xf1a044c7db08fe)))) (q (q (q (w 0xf842f986670746 0x11f402a80bf0e8a 0x2fe44986a506a6 0x16cc1e8806b0df1) (w 0x1b5405f837f0176 0xd4c2b685410b7e 0x100c3dc87d10fb6 0x2252035c089090a)) (q (w 0x1f6c2df86d517aa 0x1ac05b850b090a 0x58c491406b8112 0x16ec3f7830d0fd2) (w 0x1fbc276830d0d02 0x1ac23f87ad0fa2 0x2ee36e87ee8113 0x1fbc2a084051129))) (q (q (w 0x2f6a05fc06b0f5a 0x150420283a902ba 0x117422f87ef0fa2 0x5743b841558fa2) (w 0x5541d4c9330747 0x2fc05d8899059a 0x1fbc3d687d108fe 0x2e441e640bb80d6)) (q (w 0x86444480150a46 0x250c15d802b012e 0x2e4c288826b0fee 0x8e432486430dbe) (w 0x124c16782cd087e 0x19b432d830d0d76 0x224c352859f0c56 0x2ec53485bf0daa)))))))) (q (q (q (q (q (q (w 0x1eb43e887ef0fb6 0xab403580890b06 0x1c4c5c2402b8a82 0x11c4035c4ed0d02) (w 0x1e1c3d6802b055a 0x11c44c0402b8062 0x9240b387448113 0x2fe01887768177)) (q (w 0x5563af816b0e95 0xf1e3c189710f11 0x188a1e6c1650eb9 0x17c453583090312) (w 0x1a041ac82d1008a 0x6262cf866d09da 0x64a067c0cf0f71 0x29ac18483070356))) (q (q (w 0x167c33686bb0dce 0xe341c8419384d6 0x10140c982cf059a 0x16fc340862b10f2) (w 0x6ae13584ed0b3e 0x1eb21acc0c10eb5 0xac28d85410356 0xe360b288988357)) (q (w 0xb3c16683090d71 0xffc4b889b70b7e 0xac28d85410fd2 0xe463d6826b0356) (w 0xb3c16682391739 0xcac3b88713135e 0x1a0428d85410bd6 0x9ac2df887909da)))) (q (q (q (w 0x178c06781c6880b 0xb3410b82bb012e 0x123c4c089430476 0x1f4420287ef071e) (w 0x167c340866d0c56 0xab43d6826b09da 0x33e1c881ab0056 0x1dc41858167114d)) (q (w 0x1e1c04487ef0656 0x33c3d684ed0d02 0x6ac0158051055a 0xae0158b8f0722) (w 0x26dc03482cd066d 0x21e4085405187fe 0x20143e840898b7e 0x1f6c2868089093e))) (q (q (w 0x22601587ad0fc6 0x26c12183071111 0x2d2c37386bb0322 0x1a42cf866d14d6) (w 0x1102067c4ed0d02 0xb443e38467069e 0x25dc1ef81d3019e 0x16c421384ed0d8a)) (q (w 0x9ac2df88790b5a 0x143436d86e51366 0x20143f484210fb6 0x2312067c7e30fa2) (w 0x32c3eb410b82be 0x21e436d86e50daa 0x22406740cb8b7e 0x732044c7ad0056))))) (q (q (q (q (w 0x41a067c0f30226 0x982083c5b1070a 0x90c0a741918056 0x1f7415982cd1316) (w 0x1bdc098819307aa 0x24e2098c0f509da 0x92c30a84fd06da 0x188c213809f1072)) (q (w 0x1fdc16682cf0c36 0xf4c2d885ad03a6 0x143418689810122 0x4c43eb87eb0086) (w 0x1a9427686c50d02 0x21e436d86e51126 0x11fc06780f50b7e 0x1eb4015808904d6))) (q (q (w 0x28e4083860c8087 0x10c33e87d310ae 0x1b942df8879019e 0x9ac23f802b0db6) (w 0x1d72021c0890f5a 0x1f240b7818902ba 0x24601580f50fba 0x161c5ff815f10ed)) (q (w 0x13b437b80910a0e 0x22402180f508fe 0x15ea048c7ad0056 0x1fac3e1816f0216) (w 0x10c07a847f0122 0xb743d6802b0112 0x1eb4044804301ea 0x10e01586db0dca)))) (q (q (q (w 0x1d3c39a82d10dc1 0x10c05f816502ce 0x24243eb40438f56 0x24601587e28113) (w 0x1a0403486470c89 0x16fc43c850d09da 0x33e184830704d6 0x167c31581a10fed)) (q (w 0x33c07ac26b0056 0x10c2f580910fb6 0x1f7a067c47f0292 0xac2f580cf0196) (w 0x1912021c1910086 0x32e445864704da 0x12bc63081f9001e 0x6342998611059a))) (q (q (w 0x18743d487ab087a 0x1a0415687a70bb2 0x1b542cf865b09da 0x10c01585bf10f2) (w 0x1edc1998a6a819f 0x41e13586cd031a 0x15740828aed1101 0x31842bb81790316)) (q (w 0x217c11f83ff00d2 0xc1c18481070fae 0x73c33586cd060a 0xab4067826b0122) (w 0x196c27686f70d02 0x17ac021859f0cda 0x245c1e284ae819f 0x1eac3d7818d0cf6)))))) (q (q (q (q (q (w 0x196c3d385d90f52 0x1b942df86d50b3e 0x33c021802b0db6 0x73c08380fc820b) (w 0x33c082809104d6 0x167c32d866d0086 0x1e1c18583a28087 0x64c05e80f51132)) (q (w 0x10c3d680918a36 0xc4159877c817b 0x2f4276851b047e 0x1e0a067c0bf0086) (w 0x1f92067c0cf0062 0x1f7a07ec97100de 0x552082c7eb030a 0xc2c1848b9d00de))) (q (q (w 0x13c44db8953059a 0x17ac276868100d2 0x1be2df887904d6 0x3ec1838309172d) (w 0x19ac3668b9501fe 0x1bc3ef8c2d0f06 0x19b428d80bf04d6 0x167c32d80cf0086)) (q (w 0x412037c0bd0056 0x2fc13583c701fa 0x1be01580bd00de 0x2fe2af831b0aed) (w 0x13b434080510fbd 0x1462df887904d6 0x185404f81170bf9 0x15dc0c580350aba)))) (q (q (q (w 0x13c463088230c36 0x1bdc340823f00d2 0x73c2cf865b09da 0xc2418383050cd6) (w 0x1d02067c26b0d9a 0x33c3b7854702be 0x1440e786cd0616 0x9ac2cf865b0a36)) (q (w 0xac05e80430bd6 0x1f92028c7ad00de 0x1e92067c7df081a 0x1bdc021851b02ae) (w 0x1b3418484ed0fd6 0x9ac0e78943115e 0xac3d68051019e 0x1fac4a983cd017a))) (q (q (w 0x14406781cf1286 0x1a0403787ad04d6 0x10e01580bd09da 0x2252028c42b0b99) (w 0x27741f9406f8086 0x253c24f80c7070a 0xf2c40283df06a6 0x1bc3ed87d11292)) (q (w 0x1fa401588930d4a 0x11d2021c043171e 0x1be304845f08ba 0x1b621f826900d9) (w 0x10c01881650f0d 0x2f45f3806a817b 0xab43d680310f0e 0xc343f740438086))))) (q (q (q (q (w 0x2f62a3874480d7 0x1f6c28682af027d 0x160c07a83090fc6 0x1b9436a80310bd6) (w 0x1eb42df88790db6 0x1eb404880430056 0x23ac0ae875a8123 0x1ac43e887db06a6)) (q (w 0x100c3dc8b8f1126 0x113a063c09108fe 0x199c2f984b50972 0x1d140c183e10a46) (w 0x16ec35d843702c6 0xc2c34086d5046e 0x13b42df8353135e 0x31c3e887db0ee2))) (q (q (w 0x18c2c1802b0f5a 0x10c20187b9171e 0x1c4a021c09108fe 0x1eb40b08771071a) (w 0x10c23f84ed0d02 0x24611e83868087 0xc2c389806d0d99 0x29a444780910ee2)) (q (w 0x1eb423f82ad0dfa 0x13b434080430fc6 0x1b6015859f0cb6 0x2262048c8150875) (w 0x10c23f809102ba 0x3d45c740438272 0x1b402187710616 0xc7a021c0310f5a)))) (q (w 0x26d429b406d84c6 0x7fc11d806c8123 0x19b435d86e7056a 0x8e4409406d8b3e) (w 0x1ac07a40c78392 0xc602180310f5a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,454634856566628982002297133503377056088078),(7,517972787932028935),(8,58830448975883),(9,1950085030084861966),(13,4381532852081048213366829793575056),(14,1058469619772219438),(16,8892371099301103083566),(17,1058448726903808046),(18,69822365984778103064256558),(21,15772106807),(22,65289410679054060817121415),(23,76171219020333935068840108),(24,12483190839),(25,12618608894186114179094),(28,9335137998014946549874),(29,262474420308425731350280232983),(30,12323713132860325224459),(31,774704908217745549),(32,7140235210873996126758907024760859),(33,16980066359),(34,4026982425),(37,96767426256942),(38,12550529070),(40,1675403390463189044),(41,8486484159240810315873),(42,1139540462795399282),(45,79724190687278),(46,70730241085224981237751855),(47,626470506330039866774273867932),(48,14630608971),(49,139104395567159),(51,131956831862831),(52,175929444196393),(54,307043888500162773132920537116),(55,517249969219720247079276062945250390736936),(57,7342539320412397334309219953238056),(60,307043890308155370335036063782),(62,157233854013447),(63,87420906364974),(64,87420772114478),(65,87420772081710),(67,824246153520504879),(68,8855491124144945102947),(69,76473450479735144071774322),(72,4132543590057722085416),(78,68725986533402),(81,9335137999114123043026),(82,103366643605651),(83,50029859676174),(85,108205650081585034662043746),(86,8154433776309922652310),(88,9335137998014946975859),(91,9335137998015013797935),(93,123705729359921),(94,166035919855658),(95,7464236253309738527827062205874224),(98,626470506330021851826008490128),(99,11142315362309238022189),(101,4125806660891980966550614464600133954858975238),(105,1080990366688133217),(106,7933045819780329840787),(110,752164366870962246),(115,3154370586),(116,56630687907854),(119,842266599142613106),(128,157236269932555),(129,508962839496097840),(132,123707272863804),(134,3579078208105467813910),(135,87421711769734),(141,1035930730042179630),(146,8670956120620299018355),(150,128658296430691),(151,1139534413333717165),(153,104581381609640741120475162),(154,981886983818403975),(155,72543851175597248313688179),(157,5760432135305891039584357900853274),(158,648596970684858415),(160,6493501639416145502230),(162,121508719665298),(163,13651644583309428277298),(165,7140235158890185923868846765850713),(166,1062978719373680686),(168,157232243359758),(169,157232243326990),(172,1058466873409265803),(184,3154452505),(188,222104838832168),(189,8892366574258851520558),(195,31131758528153741401669642),(202,100616656707630),(203,92919940833326),(204,118210050646062),(207,100616522227758),(209,127004801294382),(210,467997858884264295008499187759),(211,623992510004023387682637668382),(212,111829881547431942942285874),(214,1585405617769676897),(215,108816532138533191454097478),(220,3579082714452800544794),(222,940939013525975979601892892701),(223,1139543212648169641),(224,6936818029516498550830),(229,129205167022126),(234,7342497225312351914061631659786246),(235,96768433111086),(237,102815948431406),(238,1085462628623540270),(239,1085494517749325969),(240,132503030800430),(242,102815813951534),(243,1053936882281431087),(244,797231703320035375),(246,97318255845422),(247,139102986379445),(248,97318121644078),(250,50030933434397),(253,97318390079534),(254,8633913987295756763182),(256,1058448728715903022),(257,97318256042030),(258,37480722275694266527842365),(259,833263249386504239),(261,1548465),(263,129206173704365),(265,3154370577),(266,626470506330044350028774793263),(269,3288653839),(270,4243233078744281702447),(271,1499250),(275,6899902023371278147630),(276,76473192009122788559372335),(277,4612203994514123972650),(278,1139543212312338478),(279,846779546095403054),(280,623989487689330232623090040919),(281,856725237611053799005921927194),(282,1062963870932803631),(291,765704855117422638),(294,792727003308638254),(295,284378441922686214143768367949206506389699641397854248),(296,8670987648018592907310),(297,500184299868538469886584078382),(298,6789226075724130082862),(299,29058629680),(301,96767157788718),(302,131953543487632),(306,792726452680319022),(307,1085460979356147758),(311,846779545893888046),(312,1378133375638200343),(313,71032730817071915744944174),(314,8782565635006407006921443971874822),(317,102816485367922),(319,102816619585650),(320,102816350888050),(321,819754100241612915),(322,65289927318518353005535366),(324,8634085152665811779610),(325,9335043409776911671411),(326,12765664863547799822362),(328,1558304301117038618),(329,8080516174183534911534),(330,132503030603822),(331,102816753819818),(332,62125561339918),(334,9335043393282626437235),(335,824251650273296430),(336,72539792391938797585752095),(337,8892172917275247042606),(338,76473450479738993033240623),(339,62129386946608),(343,61484056214734356912435675570136080428),(344,842268248410013742),(354,842273747041992855),(355,824250551701291150),(362,1085468126920122414),(364,3793263735438554786575352534868118),(365,1058448728111824942),(367,1441182120482643985),(369,6936818045460759494702),(370,1058470171943985198),(371,1058442679187234862),(372,842260551560159278),(373,6899911046514793930798),(374,69521277921717156292321302),(375,8671005642624014049326),(376,68723436609561),(381,1013430326775996573),(391,11585073224685896048666),(392,50031738830877),(393,6936818037214422122542),(394,72544035498868365467181078),(402,103916399558813),(406,856722215074679958388804870170),(407,8633918497493259206703),(410,15533140358010034118678),(412,21475328056),(413,716157013214765102),(414,21475295280),(415,9298240006267967332398),(416,7583686687),(419,981870490338205784),(421,8486015733747775954966),(422,4612203991214515216415),(424,86446866914381592246206495),(426,491568),(428,83568722632727),(430,8560329705973458714759),(431,1058448727105191982),(432,797231153564221487),(435,1058449279075696686),(436,9298212975319790280791),(439,50032745373715),(440,8670987630975223283758),(441,76171219020335034714685486),(442,8633923006042299793455),(443,1062978719843835950),(444,1139534415481421978),(445,1139539913509019694),(446,132506990485680),(447,1139543212648317146),(448,9335137998015013806126),(457,1053962721878499375),(463,1040424983082360878),(464,1441281085924638766),(467,76473450479729094610018351),(468,716156461780836440),(469,193523710959708),(470,106394770001256980044062807),(472,121510666264714),(473,8486488665038924070958),(474,1085460428459401262),(475,623989487541639186445048225879),(476,119857236893723),(477,8855504637149830373548),(478,819742003801505815),(480,1085494515199189038),(481,8080516178031087247406),(484,9003069574291767058546),(487,8080525187430506258478),(493,12215058480),(498,1855545175393804336),(499,72844680538322124657705006),(500,1657386792527863825),(501,83016886444082),(502,716157013416009774),(503,72544035197118946243960863),(504,138553499271261),(505,47834259308566),(506,842269897073451054),(508,131951059501103),(510,96768432914478),(511,7583760431),(512,132503232192558),(513,1761394),(515,792726452881645614),(516,1918682085887265816582),(517,7018283241174758522486049427169367),(519,1085496718316118062),(522,100953940049995807582715918),(524,139104664068210),(526,120410684416114),(527,1013409973797052431),(529,71031291678273249297186862),(534,1058448728715944075),(535,76170997447703980284264494),(536,9334894760748007702574),(537,70730241085215083955568755),(538,842267148361449518),(539,8633913992795328397358),(541,10670538768),(545,117659959164959),(548,711647912472010832),(549,103371643899066700337438802),(550,1085458779393286190),(552,1085458772748656655),(561,106390084248986297651494937),(562,12765628837499559452698),(563,3283907800872843280408),(564,842271545871089778),(565,1058448727910498350),(566,59380809293866),(567,1585335794821455960),(569,3481903),(571,58830449360938),(572,9335137998014879834326),(575,1523870),(576,91268994965550),(579,950359589014364275),(580,1558296054712582170),(581,16106512415),(585,8389091376),(586,343),(589,15705333875),(592,47832447180831),(593,76473413581726355199197299),(596,34456525915544702910005271),(597,1824008982483238941),(598,34456636623030742931537938),(600,517973337956999210),(608,134705409581170),(612,986399382491603098),(613,1139543211574403187),(614,6368939076971017257972522568499240),(618,124808731189362),(623,9335065931621728469106),(627,12987642820769193140311),(628,193521630584924),(629,2170458016069233113447835254317066),(630,413),(631,68727060832285),(633,15235440754),(634,1053962721878532243),(635,193520556769360),(636,8486484121854327742506),(639,193520556802128),(640,14161436786),(641,14020088508102268911645),(647,1657386792527724592),(649,1548336),(651,15436898419),(652,1711436585126035516),(663,47832447049754),(666,8633895941007986835498),(668,1139540460647653546),(671,76171219020333934464827560),(674,76473450479735144071774323),(675,166029410254865),(689,13356005721448724906026),(691,1711436585662906428),(693,58830046847058),(696,16443400306),(701,68725987041360),(702,1585320400987488281),(704,9335137998014544150709),(706,12215058492),(708,9335115471219240378523),(711,1103499570611110003),(712,134704738500723),(714,8634112174271494750222),(717,123159933321309),(719,432),(721,10469466160),(724,9335156013512968044752),(725,856725237389530740534217719834),(727,70730646931578211273465906),(729,16443531378),(730,30790016974870),(731,1103502317779632242),(732,1139540462862499955),(733,1441235450152321079),(735,420),(736,424),(738,68312389427989571186147442),(744,856725237389422654143160631322),(749,132503030833198),(750,896339319089546933522122850346),(751,70730278001254219290083443),(758,1139540462862540915),(759,1139543211641512051),(760,175925820301337),(761,6510280784),(763,1008926173768196176),(770,100954603745421208274419759),(771,9335038901779036323954),(772,1837521980254511180),(773,1139543212715114672),(775,7584096344),(777,193520556802136),(778,213856219643910),(779,10551974509355578040334),(781,213308745809960),(783,222652312666118),(784,224851335921670),(785,224853617901608),(786,3449143),(787,463901001343385614),(788,3514655),(789,3547451),(793,990912328974688403),(794,3514653),(796,517972787932479526),(797,3959816221),(798,47832447049742),(799,2103172047373022330904),(800,3547423),(803,220455571390504),(806,986391133402873998),(807,3186987),(811,193520556793933),(812,8855491084563197567006),(813,3547439),(819,6510313552),(820,126458199982195),(822,3547447),(823,102815008776326),(824,3350841),(827,896334481614917131935196561450),(833,1139543211977056371),(836,3547457),(837,1139540460714754163),(838,4243233078744349106190),(839,9298212941230567546955),(840,1288077325875011610),(841,1053962719663906930),(843,3874208114831176294440),(848,8080637777418975797363),(849,128657490837518),(850,3514703),(851,76473413581726354863652979),(853,9335002864184515059827),(855,50032745693198),(856,3514711),(857,139100906021032),(858,842273747042099354),(859,1450040),(861,491576),(862,3514715),(863,1548344),(865,68725987041368),(867,3514721),(868,8855256894083166822423),(871,1139543212648169648),(872,3383655),(873,7261379967809553588083963497644070),(874,3449191),(875,2080587798),(876,2080555022),(877,416),(882,3416427),(883,458800),(884,3481963),(887,1450044),(890,71031291804385585078034547),(892,1139544862318485724),(893,76171219020333936411238600),(895,1892438),(896,86446460955412531392208922),(897,1139543212312363181),(903,846853145309220564801958363154),(904,123709890977992),(905,175925820325917),(909,32989308600346),(910,53332421509149),(911,3416411),(916,463901001410535438),(918,702640715096104976),(920,3154370582),(929,1008927827197239452),(932,8634112154473641828406),(936,69519064483545852848431127),(949,1135033560404377661),(953,1135026963334570077),(999,1080987068153249904),(1004,716157013214765191),(1011,1837530227665338408),(1016,1504264404458881094),(1018,8389001245),(1022,175934075502640),(1024,968361341395017863),(1026,16106922076),(1028,3481959),(1029,76473450407667105478910067),(1030,1585405621930426465),(1033,11142297321521979711530),(1034,3758481425),(1037,517972787999858726),(1044,851280397144834163),(1048,1139543212648317130),(1049,3481935),(1051,1139534415481356442),(1053,139103322218696),(1054,8486322008206566809616),(1055,50583642456090),(1056,517964540790104090),(1057,12322888959833724559399),(1058,1058449279075737739),(1060,842273747041992818),(1063,9298244509318174343337),(1064,716157562165182554),(1067,8634112177563386011744),(1068,9335115471219240435867),(1069,6936818046562150465651),(1070,138550948626493),(1072,4575283464424284102703),(1074,8633787858466026315806),(1075,6936818044912748806259),(1076,8080367511959618904086),(1078,1085497268004847784),(1080,1103481976277581939),(1081,132505715417264),(1083,1135030266030686301),(1084,3449203),(1085,13577366650333239574575),(1086,9298244509318241452204),(1089,102816753819802),(1090,64684246680382504472526987),(1092,1918659564040838266886),(1093,32340684347767820887670790),(1094,3416435),(1097,428),(1098,933974),(1102,990912328639144095),(1103,123707273125945),(1106,129207784136843),(1107,175931524612143),(1109,129207784038539),(1110,1139543212648317098),(1112,6899902032168378056819),(1114,1859767),(1115,8855473083357954695207),(1116,9334894774494520754291),(1117,990912328639144083),(1118,139104060407989),(1119,287),(1121,1035914782559297551),(1122,131956428898385),(1123,8080642289266014240910),(1124,8080637785666051260531),(1125,1049465718582886446),(1127,10402258975),(1129,986391134678106271),(1130,8892344070006086434985),(1133,131951059410991),(1135,9334894775044209459368),(1136,1085497268005109960),(1137,1053962170175938590),(1138,123709622509772),(1142,1914056233065988110),(1143,132506252378321),(1146,8486186851289478258712),(1147,1139539913039519898),(1148,1139544861244612796),(1149,1053962723422060682),(1157,1053963273782313164),(1158,175930249510941),(1159,1504255606821888014),(1160,1135037413930541228),(1161,986391685037965471),(1163,13356005721448725102666),(1166,9298244509318241820880),(1167,8892344074404670046384),(1169,9664602172),(1172,1441220604195102737),(1176,1657386792527921249),(1178,138553095626845),(1179,1139531116678127770),(1182,10551947485560401289245),(1184,12617969311018801094687),(1186,986403780672577675),(1187,11437373169657520209951),(1188,16107962456),(1190,9335137990317962666160),(1192,157232243359761),(1194,9298244509318174744777),(1196,6936818032266620067982),(1198,96768431890447),(1199,1135039063399309484),(1204,9663930383),(1206,1080950779504091151),(1209,4243161010154053894150),(1216,175930249535544),(1217,13355960682153648021546),(1218,21475328048),(1232,1819522973028483112),(1236,15906463915),(1237,12618036865013211652127),(1238,1085496717980950733),(1239,53330273763357),(1243,7583793199),(1245,132506990739537),(1246,1139531664017686696),(1254,103371643899063401802555474),(1272,9298194903193631940710),(1273,96766553079847),(1279,1288077325875011598),(1285,981868287690743863),(1289,1711543788650594357),(1291,1824007878944710662),(1294,986403780672577695),(1295,102816485294234),(1297,1139531114798727325),(1314,103366643761299),(1320,8080516178031825715357),(1321,7505070978810781671668024774901776),(1322,1135011021960085660),(1323,98416425255046),(1328,13651113095330943262802),(1332,126456051392551),(1336,986404327542382734),(1342,129207784546474),(1344,1504258906229702670),(1350,1008892086827352125),(1359,842260551761551502),(1361,846779546565034131),(1362,986399381686542483),(1363,1058465771481809034),(1372,8634062633022300250250),(1374,986391685037899935),(1376,9664471121),(1378,9335151511563211866284),(1379,1139513522210095274),(1388,6510313560),(1390,1085491220020134100),(1391,1139544862318485692),(1396,76171219020333935337275560),(1397,123159664853081),(1401,120407194820742),(1402,126458133012614),(1404,968361341395034254),(1412,1134986279256858705),(1413,702640713217220636),(1417,1135033558256771143),(1420,100615985488010),(1421,100615917846558),(1425,225330477396380492665574211590),(1427,1139540463198101692),(1429,842273747646120104),(1431,8634089657373004750986),(1435,1058466323049701515),(1438,12765664862997775466522),(1446,1139513522210095258),(1451,1008926170479853643),(1452,1008927826593251472),(1455,1099002567986659442),(1471,9335137998015349260457),(1473,93469629595694),(1478,14315231909132372639788),(1479,1892466),(1485,100065759387671),(1495,1085497268072161425),(1498,193528878473313),(1500,123323641973908741550309414),(1501,886398921851752146982570098726),(1509,9298001285247925452954),(1512,96768164479022),(1514,13208332681419566800943),(1522,819741997224288271),(1523,12215058489),(1531,1139543211641364653),(1532,9664077871),(1542,6936818045460759527558),(1543,134702188298408),(1551,9298244509318241558704),(1553,12765628837499559469085),(1556,108203104088588605979025455),(1557,128655343083563),(1560,1058466322579603590),(1565,1499222),(1566,1058470170803527819),(1574,9664061455),(1575,12323506031602050981935),(1576,842273747645841542),(1584,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce437383190da5 0x16fc36a84ed0d02 0x33e1678bba80d7 0xae418c823b0951) (w 0x1a0419c86e7056a 0x3d62cf866d09da 0x1ee2021c0430fdd 0x159c25b840300de)) (q (w 0x904323870900a2 0xb3c0b183a90e8a 0x26043e885bb059a 0x1f8c021830d0926) (w 0x13b438b86810062 0xae23f87ad0056 0x10c17881650eb5 0xae3d6847f0056))) (q (q (w 0x38c3ec815f0269 0x1c7409d86128063 0x26bc38984a701f2 0x224c36386350616) (w 0x43c3b884ed0d02 0x882021c0530f8e 0x1466158745047a 0x2fa037c5910b51)) (q (w 0xac3ce40bf851e 0x124c102835481f3 0x58c3a2824907d2 0x2bac3d6845d08be) (w 0x1b1437b84e90c1e 0x3e42f387b909da 0x7f207dc54108fe 0x34c001819f0106)))) (q (q (q (w 0x3ec3f440fd8bca 0x1f4423f80f901fa 0x3f62f380f881f7 0x3fe1ef823f0205) (w 0x19c416b41058a36 0x15f408186090a66 0xf941ef860f054e 0x13b41ff89b7051e)) (q (w 0x1ee444986c7047e 0x1fa407d802b01fa 0x2ec2d1402b8fa2 0x11fc3d6802b02c2) (w 0x8e4231402b8fd2 0x1eb205dc4931302 0x4841bf885d0e36 0x240af815b01e6))) (q (q (w 0x71428b82e71632 0x2f4407c819f04ce 0xac14a847f00fe 0x7cc02582c681f7) (w 0x12e0158bd1045a 0xcec58c81dd0a7d 0x2f440cf829f15e6 0x99c03f82950096)) (q (w 0x1eb2025c47f0056 0x3ec02587d10086 0xa545e880f9033e 0x10e015847f00fe) (w 0x7840c0858902b5 0x53406281ed1632 0x15b41bf8831115a 0x12e015847f045a))))) (q (q (q (q (w 0x1b1403fc4e70fa1 0x179c0ae87b909da 0xf8421d40c581f2 0x13b4362813909ee) (w 0x2bac3e883b701f7 0x31407c85e70f72 0x1b1440687d0818b 0x145c02580c481fb)) (q (w 0x12e23f804301f2 0x26bc1f088430c71 0x1f6c3b8874506a6 0x170441987e30f5a) (w 0x5742f387b90fa2 0x3ec0bb40c581f2 0x3e42f38aeb0fa2 0x11fc021804b018a))) (q (q (w 0x1fbc0b880ba8087 0x58c025c7ad0eb6 0x13b434088930d8e 0x2ee28b802b016e) (w 0xe1430289290e89 0xeac089849f0932 0x1f4405d87ad035a 0x13b435286c70d02)) (q (w 0x145c01580b71126 0x261205dc47f0086 0x1534039838910c2 0x143425881710be2) (w 0x1f6c3ad87e31856 0xac2c185eb0f5a 0x170437484ed0d02 0x1b1c0b1804b02c6)))) (q (q (q (w 0x12e27686811126 0x10ca028cc4d00a1 0x12c02840738bce 0x2ec2cf865b0fa2) (w 0x1dc2025c47f0086 0x13b438b81bd02be 0x1f8a05dc59f0c56 0xac05d82a50816)) (q (w 0x1af42f387b90a2e 0xc607c80311126 0x145c01580b701f9 0x1443e8803109da) (w 0x167c32d87d10062 0xc623f80430096 0xc601885e501f1 0x10e018816708fd))) (q (q (w 0x10da025c16108fd 0x17c11687e301ba 0x2a02028c7db0056 0x2ac02c824f07ae) (w 0x214412f80df02b6 0x7409284cd0012 0x11f401585830a82 0x18ac3d684ed0e2e)) (q (w 0x170440488330b3e 0xf74540405f8f72 0x143431c81af0436 0x1443f7805f0fc6) (w 0x188c3dc83530dc6 0xb2c16985e70fb6 0x202411b82450482 0x18ec35d85e51066)))))) (q (q (q (q (q (w 0x10c3a285830b82 0x5843b8830b0eb6 0xc4015816501f2 0x168a028c7ad08fe) (w 0x1d14028804b047a 0x14601880430f5a 0x12aa018c04b0061 0x1f8c351868d07ba)) (q (w 0x6c41bf895d02f2 0x6f40e281f7046e 0xc3c188863b0e26 0x1a0438b862b0d7a) (w 0x167c44983b90ee2 0x145c3ed803109da 0x1443e387ad0056 0x3e42f280430e8a))) (q (q (w 0x1f9458986388057 0xac10f40318fba 0x10e170802b81f2 0xdac0d9869708cd) (w 0x3b425c84b50a1e 0x24c43f8860f09d2 0x2f9c3e8877107be 0x1bdc41983a10fd2)) (q (w 0x13b42e086810d8a 0x157451183850056 0x145c1bb833f0ab6 0x183a025c02b0396) (w 0x11f43f487d10296 0x20cc27686c50a82 0x1bbc1e740518b82 0x72c17e8303060a)))) (q (q (q (w 0x1443ed405f8056 0x7c4462404b8096 0x17c37b8b2b0a1e 0xac11b87e909da) (w 0xcfc1bd855d03ae 0x72c28b837704e6 0x12c10f802b0096 0x1464388ac48097)) (q (w 0x12c42ae8bb50b71 0x24dc3ed84ed0d8a 0x16e424f880480bf 0x1f6c0e284b10aba) (w 0xbdc56286a70baa 0xac0e287e900be 0xfbc15087da80bf 0x1f4402f87b90f0e))) (q (q (w 0xac0ed804b0fc6 0xa74563818080bf 0xecc3a2849f048e 0x3cc094895109d2) (w 0xac45c811b0f0e 0x167c32084ed0d8a 0x17e02f87d10fd2 0x2ae3ed822b0fdd)) (q (w 0x2de0e287e30fd2 0x1fbc08e84ef0ee1 0xac05b811b0fa2 0x17e025805f0fd2) (w 0xc0c113848711f5 0xaa05dc02b143e 0x9e401540c584ee 0x3e613d802a81bb))))) (q (q (q (q (w 0xaa07dc3230055 0x78c01540fd8642 0x41e0f5802a8207 0xaa085c1cb0055) (w 0x4ac015410f88d2 0x45e094802a8227 0xaa08ec11d0055 0x48c0154121824e)) (q (w 0x49e17c802a8247 0xaa094c2f50055 0x44401541198232 0x47e08f802a8223) (w 0xaa08ac1150055 0xc04015412b85fa 0x4d617f802a8263 0xaa09cc3290055))) (q (q (w 0x10c0ec413b8606 0x52613f802a827f 0xaa0a5c1db0055 0xa04015414d83ca) (w 0x55613e802a829f 0xaa0abc2f30055 0xbdc015416f864e 0x626337802a830b)) (q (w 0xaa0c5c8830055 0x22ec01541918c9a 0x3be077802a8327 0xaa0d0ca450055) (w 0x89c01541ab928a 0x6f6114802a835f 0xaa0e3cabd0055 0x8bc01541cb9546)))) (q (q (q (w 0x73e54f802a839b 0x9c20e9c2510055 0x11ac01541d98086 0x776158802a83b7) (w 0xaa0f1c2970055 0x2cdc01541e59656 0x7ce129802a83d7 0xaa0fbcaa50055)) (q (w 0x9bc01541f9969a 0x7fe149802a83fb 0xaa102c6a10055 0x694015421b85c6) (w 0x89e174802a834b 0xaa114cc0d0055 0xc4c015422f85d6 0x9165e5802a8483))) (q (q (w 0xaa123c32f0055 0x21240154249987a 0x93e42d802a8497 0xaa128c8670055) (w 0x10b4015425386ce 0x806100802a84c3 0xaa133c89d0055 0x13d4015426986e2)) (q (w 0x9b6162802a84d7 0xaa137ca510055 0xc9401542718a72 0x9e61ba802a84ef) (w 0xaa13dc5b70055 0xe04015427d86ee 0xa061b9802a84ff 0xaa147c2db0055))))))) (q (q (q (q (q (q (w 0x29401542938726 0xa5e35a802a814b 0xaa14fc6f50055 0x18cc01542a1908a) (w 0xa9e50e802a854b 0xaa158c6b30055 0xf3c01542b38786 0xb1e1f3802a858b)) (q (w 0xaa167c9590055 0x244c01542d39162 0xb6e2e2802a85af 0xaa16ec8b90055) (w 0x4bc01542e187ea 0xb8e1e4802a825f 0xaa173c4230055 0xb6401542e9867e))) (q (q (w 0xbae217802a85b3 0xaa178cbf70055 0x8c01542a38546 0x46e08d802a8047) (w 0xaa179ca1f0055 0x234c015404d809a 0xbde218802a85eb 0xaa17cc4350055)) (q (w 0x704015417b82f6 0xbee17d802a8383 0xaa0ccc1990055 0x9cc0154025804a) (w 0xbf6628802a84e7 0x9d217fc35f0055 0xd4401542758086 0xc0e46f802a8603)))) (q (q (q (w 0xaa0eac04303a9 0x10c01d402b8766 0xc1e02184ac8077 0x3d2036c04300d9) (w 0x1d242d840438086 0x26606180990136 0x26e3f284ef0ed9 0xbe4087841d05b5)) (q (w 0x1f8c2b187ee8187 0x1e1c066834a81eb 0xc263dc847d0f3a 0xc22185c1f1080d) (w 0x1ca02fc05f0806 0xc260698005029a 0x1e1a186c4a30591 0xc34187c0b50dae))) (q (q (w 0xc240798127030a 0xc36069819f0296 0xc2408e80ab0135 0x87c0e287e9061a) (w 0x26e02f804b0fa2 0x54446284491635 0x167c320805900b6 0x67c03980f31706)) (q (w 0x1f440698003000a 0x12c02f809b043e 0x1e1c4d587da8097 0x126202dc7b90f3a) (w 0x6041cd81e1129a 0x53408580fb0996 0x132437d834880bf 0x6040f082810a7a))))) (q (q (q (q (w 0x42c47d841101fa 0x5ec09a805f029a 0xc14377853e80e7 0x5f4198409b8216) (w 0x16c02f80730136 0x23ec1fd88930d62 0x534025817b026a 0x3c40b940738216)) (q (w 0x642ff81ef0552 0x96c4398bd1015a 0x614405866906b6 0x4740a681170012) (w 0xa540ba40198096 0x1dfc53087808137 0x17fc1fd81510b8e 0x64056845900b2))) (q (q (w 0xd6c04d825b10e6 0x21e42cf86411016 0x53408b80090b7e 0x42c0798185023a) (w 0x1e0200cc04b0cd2 0x1640a8877f0962 0x60434583b50aba 0x714025817b0032)) (q (w 0x45c004859f0c82 0x42c0798185029a 0x1640a887868033 0x167c32081e104ca) (w 0x1e1c4b481508157 0x2ac29f80ad852a 0x1904025817b0032 0x53408b80090b3e)))) (q (q (q (w 0x66039810b01e6 0x1ce1fd849500b5 0x145400c840305b6 0x17d405140ab8216) (w 0x10640c081e10c16 0xa54185853e8147 0xfec5af80a309ce 0x61420187b900b6)) (q (w 0x1ac427686c5023a 0x2ac08b80091126 0x5ec28a8019029a 0x1e5202dc10b0096) (w 0x167c320805b0e02 0x100c3dc80ab01e6 0x21e40a340198032 0x42c47d83fb0b7e))) (q (q (w 0x64093825f029a 0x23ec201807280b7 0x53400c812700b6 0x1bbc16240198216) (w 0x16e095813b060a 0x2bc0c981430661 0x1ce12982d305e6 0x28e27686c50359)) (q (w 0x19043be89510e75 0x7fc14a859f0146 0x16c03980f3023a 0x12c0bd851704fe) (w 0x1b2c03f40738032 0xac420187b904ae 0xb1411b829503c2 0x4ac09d8305023a)))))) (q (q (q (q (q (w 0x7ac279824880ff 0x9340cb82e71862 0x53c200818103ae 0x5ec039807f01f2) (w 0x7fa039c0190096 0x18a4056407f8416 0x2ec07981ff1126 0x1ce03980190096)) (q (w 0x2402485010355 0x6040eb83fd032e 0x16c07c814f0802 0x12c0bd801900e6) (w 0xb1c28b82728033 0x16e08582010496 0x24011819f0591 0x4ac158833103c6))) (q (q (w 0x45c0ff85db03ca 0xb54137805b0226 0x7dc21940238216 0x132c0a6805f0736) (w 0x16c14b81d680b7 0x1ce011822d0bce 0x14fc01781950591 0x10cc0aa826b005f)) (q (w 0x8c0a5814d0bce 0x4d2011c11b00e6 0x176c0f081e50a26 0x8e10f8023046e) (w 0x2f42039c0190096 0xbe40cf80ab809a 0x640398117049a 0xb2c18782c8815b)))) (q (q (q (w 0x1cc07982030dce 0x7842ed81e5046e 0xc0c00c804b015a 0x6405681e10bb6) (w 0x1fd43b440198096 0x50e182812a81e3 0x643f780a301e1 0x4740568237052a)) (q (w 0x1a9a00cc04b00e6 0x3dc0dc404b81ba 0xc1409c8771094e 0x13a427586d680e7) (w 0x25243e3803d0082 0x1a943f487870f3a 0x224c3f186410d8a 0x42c00c859f09da))) (q (q (w 0x1f8a020c11b0fa2 0x1ee2030c0f500c2 0x1e0c3cd84030d22 0x2b633b87968147) (w 0x3c63eb89830f85 0x75207bc8a503a5 0x1b5c064803d0132 0x1e1c3ce812d0f8e)) (q (w 0x190407987e30fd2 0x1ba444986a50b3e 0x3dc2df88790b82 0x47600c80410a2e) (w 0x1e1c3ce83011129 0x51e08e859f0c82 0x1b5c274803d09d5 0x1e1c3ce89490f8e))))) (q (q (q (q (w 0x190436286a50146 0x167c27688930fc6 0x1040798147023a 0x74a020c7d10032) (w 0x752051c0f7035e 0x145c051411d86de 0x1ee445f83008147 0x1e1c3ce80a30806)) (q (w 0x13e43f141478032 0x4b408e414f8aba 0x1f8c1c5810100fa 0x1704374859f0c82) (w 0x4e40e6411d8f8e 0x2b461181c50ec2 0x1af43e3811d0f32 0x642e086e91126))) (q (q (w 0x19430b40ad828e 0x2b414a87c70e8a 0x642cf86410082 0x1cc09a40ad8f0e) (w 0x1a440a080f304be 0x1ce2cf8641019a 0x27fc039829512d1 0x167c32087c70f3a)) (q (w 0x2b43c384030f72 0x2c8a020c0410032 0xa442b5842507b2 0x15ec03e81010cae) (w 0x1fbc49a87e30d86 0x1b142cf86410f8e 0x1e7444986bd09da 0x51c00c80410f0e)))) (q (q (q (w 0x22ac17f40418fa2 0x6428b81d301ee 0x22039c041043e 0x46c0cf8119022a) (w 0x308c0e287711706 0x1f6c3e387e31306 0x224c35e8787009a 0x10400c85c10dd2)) (q (w 0xd5c35740ad80e6 0xdbc08081d500e2 0x1ef43e6885716ae 0x1ba4056877d0f96) (w 0x1cc2cf85c10c82 0x66020821f0032 0x1060c0816f03f9 0x1ce00c81990cd1))) (q (q (w 0xbbc173808305fd 0x2bac1f6802a815b 0x22015c1210332 0x2d40c882270106) (w 0x484349802b10d2 0x48405681990f72 0xae3e880730032 0x15d410783b10c05)) (q (w 0x4ac07c84c10302 0x14943ed41158562 0x20fc2e084451012 0x1f443e387ef0d86) (w 0xa3c0c1811510ee 0x142c004808303b6 0x44408f824d01ee 0x42c17780ad01e6)))))))) (q (q (q (q (q (q (q (w 0x1cc00c81990f72 0x1afc09a40ad8056 0x56c5f383eb04be 0x167208ac08307da) (w 0xf7c2ae87e903c2 0x1f8c3e383d108da 0xbdc0fc80410bee 0x1cc08a810f05f2)) (q (w 0x71400c80ad0056 0x1063ce811b029a 0x1f1c3f184650ee1 0x1af402080f30222) (w 0x64056802b1126 0x34417c40418fa2 0x13408d85bb02b6 0x1cc08a81c1060a))) (q (q (w 0x1ce00c84ed0d02 0x21dc0b18aeb15b1 0x1e74039811109ce 0x10427686c50f72) (w 0x1f4400c81990056 0x8c06987d08057 0xac00c82b30242 0x38c041815a8047)) (q (w 0x1d92039c0530083 0x2b63da87b108ca 0x2f440bb81e105b1 0x1fa4151844d1706) (w 0x20c0cf85f707be 0x48c08f800901c6 0x8c3e880730222 0x1ce200cc02b0032)))) (q (q (q (w 0x8e1f0875302c6 0xae0858ab905f1 0x12fc4af81f111a9 0xa940c0808506f2) (w 0x29f413e82690836 0x2ec16982f305fe 0x6433481af0056 0xa2c24c402b8a2e)) (q (w 0x104405b80738986 0x42c21988fb0032 0xac00281af05a6 0x7b41018026810b) (w 0x244448e837d0706 0x2144778add0e22 0x52c22b845308aa 0x10cc47d841100e6))) (q (q (w 0x1416981af0216 0xb92013c0190056 0xbea015c1eb09e6 0x100417582e909aa) (w 0xb9c00f81d7041a 0x94c17984df0056 0x6408582ff0402 0xae0a680c2803f)) (q (w 0xff45c181b70301 0x4ea039c2f303ba 0x7c28a802b0a02 0x1240394085804e) (w 0x24042849d0177 0x7c28a802b01de 0x1ac42254085804e 0xebc284889308b6))))) (q (q (q (q (w 0xfec26184990736 0x2cbc24c40c391f6 0x96c016858481df 0x224c358844b08b6) (w 0x9140c586ef0f72 0x3bc2628711028a 0x224c358844b08b6 0xfec0028135060a)) (q (w 0x7c00180c311f6 0x21400c84030f72 0xc47d8501004e 0x7e013801f010a) (w 0x374013c1570d4d 0x248c44f8338810b 0x13b43408135060a 0x2163f480850187))) (q (q (w 0x104c5f3836301a9 0x78446a8339068a 0x4d40fc83050302 0x19a434184ed0d02) (w 0x28c0a582f9010a 0x2bd446a40d58032 0x295c0c0840108b2 0x239406a80dd015e)) (q (w 0xbe404286830cd2 0x5340a580190146 0x30e06187e8810b 0x30e061882900a1) (w 0x7e40c0804d0769 0x53c2fe40d58296 0x30c06a882910e2 0x7c0518085000a)))) (q (q (q (w 0x2160a581c50032 0x1efc3e4822b0f81 0x3564c189f08187 0x21f429f81bb17a1) (w 0x1f0a08cc04d022b 0x35407840c38186 0x71406187e309f2 0x35605185c10dd2)) (q (w 0x1dfc3c089830ef5 0x1fd44c187c881e3 0x1f8c0b587710ed6 0x13b434087fd06aa) (w 0x46208ec5c10dd2 0x21406a811d046e 0x7c05181c50296 0xc1408440858032))) (q (q (w 0x21408d40a38fd2 0x3560f98534810b 0x7e2084c0a30381 0x27fc3ce411d81f2) (w 0x9943dc8059028b 0x51e44986290806 0x1ee444986290289 0x640a38108828b)) (q (w 0x52c042811d0302 0x7c420184428213 0x4740c087870212 0x3d2084c14b010a) (w 0x1884354870f0906 0x27fc1f98035013e 0x1ac431480cd0d22 0x1fa42e086e91126)))))) (q (q (q (q (q (w 0x33403e8274806b 0x27c02c89f2813f 0x3543cf409f93fe 0x21420140d58f26) (w 0x224c314809e81eb 0x1fa406a87b90b3e 0x4240e2808501ea 0x534085801f073a)) (q (w 0x1dec32c846c81ab 0x70207ac7810f12 0xb344d041478a26 0x285c03489850dce) (w 0x1a4401a82ed1626 0x100c3dc87e9019a 0x8dc3ce81470016 0x1a0431480f501aa))) (q (q (w 0x7c08484ed1126 0xd608581c5010a 0x167c314809f0f39 0x78420187b91126) (w 0x52c08e81810f0e 0x3a204fc085006a 0x1640a2877f11c6 0x90206ac7b9022a)) (q (w 0x35411b81e10a26 0x52c01a8403013e 0x46c042801f0216 0x54420f86d6803f) (w 0x643c388930c52 0x2f4200fc01f01e6 0x69c3bf403580b2 0x27e0e28130810b)))) (q (q (q (w 0xce206acb9b0f71 0xadc12f8135060a 0x5945f380d50f3a 0x6642cf86890cda) (w 0x6206ac01f0032 0x1ff2084c01f02ca 0xae40c18bd1046e 0x19b434487b906b2)) (q (w 0x20c5f3879d0b3e 0x48c0cc81090012 0x7e00f80d5023e 0x356420868f1679) (w 0x1f243b38a0b1219 0x1a2444986bd01aa 0x145c45541098b3e 0xbfc100824b05fa))) (q (q (w 0x42c00f8019003a 0x45c0898008822b 0x45400f8019003a 0x3dc28b821e803b) (w 0x7608a801f003a 0x7a01ac03502a5 0x17b42b840f78bce 0x126407789a90bf6)) (q (w 0x53447d80190986 0x3b6076863e8227 0x3be388847b01dd 0x1ee401885030fc5) (w 0x3bc1a185df093e 0x6043b8828701da 0xb240c1819504ee 0xd5416581b10486))))) (q (q (q (q (w 0x1fa415680190d76 0x52c07b84ed0e2e 0xbe420b826b05fa 0x86c182814d11f6) (w 0x14540158113003e 0x10cc10f402b803a 0x7c0a6802b000a 0x10ca015c01d01ee)) (q (w 0x4ec0aa88c90176 0x7407b802b0496 0x9c0a4402b803e 0x2d401a4027818a) (w 0xd5416582370592 0xc644986290d76 0x87c2e086e901e2 0x7e41828181032a))) (q (q (w 0x7400f8027026a 0x9e0a581c50056 0x5e405380710c3d 0x60413b82870ee2) (w 0xd540ca81b10486 0x1fa408080310d76 0x30c44986290296 0xd610f8305038a)) (q (w 0x25417c819f0061 0x7c09a8305006a 0x1941f18594806b 0x1c60cf800880cb) (w 0x3dc10f80350109 0x7400f802b004e 0xbf41858744806b 0x214032803503ca)))) (q (q (q (w 0x53401380f7043e 0x7c3f4801d0296 0x8dc0eb40278056 0xc140f2819506aa) (w 0x6409781310276 0x79201ac01f004e 0xbf2053c1f103f6 0x29c17081d7033e)) (q (w 0x21409d80650e8a 0x9c12580350bce 0x7c3f4801d0056 0x4bc0f2813a804f) (w 0xc140ca80308057 0x52c0fc81350302 0x17fc2c9806e806b 0xed400b84d10386))) (q (q (w 0xaf4161860b11aa 0x10040ab81e505fa 0x44c0788035018a 0x87c2e086e90d06) (w 0x7400f8019004e 0x5e0a6814b038a 0x7840c0818b0591 0x2a40aa802f0406)) (q (w 0x87c07b88fb0866 0xbe0a6814b003e 0x52c0ca82030a7d 0xc41828134806b) (w 0x314200811880cb 0xbc078803500ca 0x1ba40e2814b002e 0x7c013821f0b82))))))) (q (q (q (q (q (q (w 0x8dc5744017803a 0x4c4017c30506aa 0x7400b82d50056 0x5e00f8019004e) (w 0x7400f83bb164d 0x6400b81850296 0x20fc1b28972804f 0x1af424f883b0912)) (q (w 0x3436b402b9126 0xac449862902a2 0x3c43e3814f0c02 0x71407985c10dd2) (w 0x6400b8185003a 0x3600f821f004e 0xb2c5e882370679 0x16405a80278592))) (q (q (w 0x2da032c1510dae 0x7c10f800d003a 0x23e42c7890a801b 0x7400c81170986) (w 0x247a037c017030a 0x28415585d50bea 0xafc0c082f90c16 0x9c0ca819f0406)) (q (w 0x54436b8059016a 0x18a434486e901e2 0x1bc449859f0b82 0x714079801d0d06) (w 0x87c0c281270296 0x5c00c800d0bce 0x18a40324027803e 0x1e1c2cf86891126)))) (q (q (q (w 0xd400b812701e6 0x7c00e800d004e 0x3403f812a801b 0x4a43534027802e) (w 0x4bc0138035818a 0x7c00e80170032 0xc42e88b1a80cb 0x6040ca88930d7a)) (q (w 0x4ac18280fb00ca 0x3400b80f3006a 0x6400f812f003a 0x212018c01f043e) (w 0x1641fe40358bce 0xd5411b803502a2 0x3cc0a188930c52 0xc4013800d002e))) (q (q (w 0x2e0a013c01f003a 0x224c314815100b2 0x5c00680f30586 0x87c00f80270f0e) (w 0x3ec0c04027803e 0xba018c12f0256 0xb54018812b05aa 0x7c00e800d004e)) (q (w 0x100412640198032 0x9c00c80c502aa 0x3600b801f001a 0x8bc16586bf0395) (w 0x3400f804105f2 0x2e0a00cc13b002f 0xbf411380810582 0x7c02080170032))))) (q (q (q (q (w 0x1adc5e84017801a 0xbe412a80830596 0x48c08f8071024e 0x6600f800d002e) (w 0x640c480831705 0x5c091811f00e2 0x1f1a006c00d003e 0x1dc43c3879d127a)) (q (w 0xd5402c8480802f 0x224c314878713fe 0x178c3dc81a30f3a 0x3417c8135060a) (w 0xf403e88888033 0x1fa40d882cd0486 0x1e7435d83550fa2 0x1a9431483050f0e))) (q (q (w 0x4d400c80951126 0x6609d81350146 0x42c0ab814b00a1 0x42c0ab814b0096) (w 0x2f9c0b4825c803b 0x1e7406689470282 0x1ee421980f5002e 0x224c31482830bc6)) (q (w 0x53400e859f0cda 0x6412f81c50216 0x23ec0304017801a 0x7400b80af0fd2) (w 0x5340e285c10dd2 0x3200bc10b0032 0x60200bc017171e 0x1ca00cc2dd05e6)))) (q (q (q (w 0x5e00b801d809a 0x7e60f85290155 0x10ca013c1e1109d 0x42c0a6800d0bc6) (w 0x3f404d801e805f 0x52c08580270302 0x1e7424a8940803f 0x25543888add08b6)) (q (w 0x105c20d87b9003e 0x23ec02f83fb005e 0x5340a58017001a 0x60200fc10b0f0e) (w 0x52c0fc85e30042 0x1f8c1a687c68063 0x7c2f187b90fde 0x126c01881350f0e))) (q (q (w 0x7e00680170216 0x18f2018c5350f25 0x68c018878708a2 0x3742fe82f90aba) (w 0x8402d8181181e 0x5c00685e30f72 0x42c24d814b038a 0x1ee2010c01f02ae)) (q (w 0x37401785e306d2 0x7c01080270302 0x42c0a58017001a 0xbcc2078180803f) (w 0x7c00680170782 0x10044658c1e8043 0xf0400c813105e6 0x5c010800d003e)))))) (q (q (q (q (q (w 0x1e7200bc00d171e 0x178c3dc87870a5e 0x5e00b80f3001a 0x662b682710301) (w 0x7e3e388770519 0x5e00685e5002d 0x52c010c025171d 0x7600e8017001a)) (q (w 0x340a5839f0011 0x8400b811f0246 0x179400b800d003a 0x1d442da400d801a) (w 0x5e2df8625056a 0x8fc11088131185 0x1b6401d8150803b 0x961a0800c8043))) (q (q (w 0x1dd4013c09f1025 0x8fc18280250efe 0x342e08473136e 0xbe4b68020804b) (w 0x1e6c3c188930c52 0x1504012800d0fae 0x32418b888a8063 0xc5435d823b0132)) (q (w 0x31c157806d0dce 0x2234239880900f2 0x1f7c36d85c10c72 0x1f5c45b80310112) (w 0x17ac01287830f36 0x11cc00e4025801a 0x26dc182809f0b82 0xc65f28298803b)))) (q (q (q (w 0x193c09f401d803a 0xc6c18c861b006e 0x26dc0348c610446 0x1dd43c4818d047e) (w 0x1a04239801d0efe 0x762a084ed0b82 0x9c3ea80bf0fb9 0x8fc4db83ff060a)) (q (w 0x170423984ed0dee 0xefc48b40278062 0x634432863910f6 0x1dfc3ba87810f12) (w 0x13b437286f7004e 0xad200ec01d0db6 0xba013c263059a 0x1aa017c7830a82))) (q (q (w 0x2243ef80c7019e 0x20243128027005e 0x17042df862908e6 0x1f5c3f588b71126) (w 0x34012801d0f36 0xe9430a8b8c803b 0x8942588477031e 0x82012c5c108e6)) (q (w 0x18a42a0800d00ea 0x1d400640219126 0x1e1c01087da805f 0x18845dc40218f3a) (w 0x26406481b303a2 0x21e436c87290c4e 0x20240c685210b7e 0x4b43f180750b82))))) (q (q (q (q (w 0x1e1c3ed800d0b06 0x7600e80210f3a 0x189c0d981c90121 0x18843f340218e52) (w 0x88c00a836b0366 0x170200ac6391036 0x233c00e403191da 0x216200ec787001a)) (q (w 0x22b42b68831030a 0x18e201ac51706fe 0x6d4065403780f2 0x21e400782190dce) (w 0x7242df86d51852 0x19b40c68027006e 0x8fc010400f8b3e 0x196c013800f0446))) (q (q (w 0x30a41b5859f0cda 0x63431c85bf0daa 0x1b6406686fe801f 0x1e743c3801d005e) (w 0x86398800c803b 0x32013c5e50039 0x52017c7870916 0x14340088025042e)) (q (w 0x962cf865b012e 0x20c461d838501d1 0x1d428b87ef0fb6 0x9c017801d001a) (w 0x4c11c8024806f 0x39c39887e30fb6 0x342c1859f00ea 0x96013802f006e)))) (q (q (q (w 0x30ec04b83530001 0x3403a854108fa 0x284c00584088003 0x17ac3e883f100a6) (w 0x7d4080877102da 0x4c3a280010f8e 0x224c35286290426 0x3cc27687170d12)) (q (w 0x1cc407387db012e 0x6006859f00ea 0x198c2d681d90d75 0x61c30f85cb0632) (w 0x4411c8015031e 0x1f8c3ed812d0026 0x196c03a85bf10f2 0x1cc407380970b3e))) (q (q (w 0x3401380250002 0x1e1c0178583003a 0x1f1c23787ee8003 0x4e410a40118fa2) (w 0x58c03b88848027 0x4f452b815a802b 0x164018401d801a 0x9609882cf038a)) (q (w 0xb4c141817f03cd 0x2be40044027848e 0x414f800d027a 0x3400e8246805f) (w 0x146c07f87d0806f 0xee00687e900ce 0x1c0b1813d039d 0x1f4408280d2807b))))))))) (q (q (q (q (q (q (q (w 0xec3e7803b001a 0xc4182809e8083 0x1f6446d805907f2 0x3402080e302b6) (w 0x17da020c03b0002 0x183c5758163118a 0x44401d85e70fa2 0x1fa400080410242)) (q (w 0x11c46388c88077 0x41698009009e 0x1efc08687548083 0xb444c187568097) (w 0x12c0c682b91416 0x1b942cf866d0bba 0xc74585404b8db6 0x14642ae8234809b))) (q (q (w 0xf44585831d0fea 0x13b438b88770cce 0x414f800880a3 0x1fbc486877080b7) (w 0x1b1c5f3880d02be 0x17e2cf86891126 0x56c05a80db0095 0xb4c00481c5008e)) (q (w 0x10402d8001001a 0x17da025c7d10bc6 0x56c075815d1582 0xb4c0048047002a) (w 0x10602580410002 0x71400a85470e75 0x3416980090082 0x12c2cf865b0002)))) (q (q (q (w 0xd1421c8284802b 0x17c15289ad09c6 0xc140d040418d9e 0x17c38186bb03ce) (w 0x145c5f380410526 0x57c047808d0bc6 0x10601e8007027a 0x12e3e98a8d0d75)) (q (w 0xa4c3e6821d0f79 0x1e543e5804b0d9e 0x23c04685e30082 0x3840ad813d02be) (w 0x10601e8be7000e 0x99c18280af05ad 0x2b64344849f0672 0x1045758be70b3e))) (q (q (w 0x400a803d0076 0x4c2cd404b801a 0x1ee4025823115b2 0xf401d804115d6) (w 0x12e0068001002a 0x127c17881df1379 0x8c4123803707a2 0x12c14985f315b2)) (q (w 0x10457587b9000e 0x400a803d0076 0xfec133404b801a 0x19a2030c49f139a) (w 0x5401d80410096 0x563e8800d0002 0x178c020c23d1079 0x167c018865b044a))))) (q (q (q (q (w 0x394400815b00b2 0x1416981c5001a 0x16040c0404b8002 0xd72032c259175e) (w 0x7a42cb83f7033a 0x15143348065074e 0xe54081803b001a 0xb4c464854f0aa2)) (q (w 0x2bac4344065800a 0x1ee43ec8163016a 0x2bac1ac886880d3 0x1b1c273879d02ba) (w 0x1943dc80691126 0x19600a80010096 0x178c01880410449 0x394400815b00b2))) (q (q (w 0x196c00282d3038a 0x26ec2fb40418b3e 0xdfc2b680130a4e 0x8c2009c03b001a) (w 0xeb2034c7b915d6 0x1a63dc806902c6 0x1a41bf80130a2d 0x19444986c70082)) (q (w 0x5401d8001001a 0x14001800d004e 0x179c00ac7d1002a 0x91404781be8083) (w 0x8240ad81770302 0x21c01e82f5034a 0x2417e822901be 0x3a439e403d801a)))) (q (q (q (w 0x1a942f2890f0e6e 0x56c1c280591126 0x1407187d91192 0x40208125007a) (w 0x14a01ec0150076 0x10601e80150bca 0x2034032c8b506fd 0x38c3ec88930d8e)) (q (w 0xec000803d0082 0x1ee201ec7d1002a 0x36457587d110d2 0x10cc102815b016a) (w 0x400682930bce 0x1f42020c03d002a 0x1cda029c5e500a6 0xf8439e87390352))) (q (q (w 0x1f442df88790fc6 0x179c44986a5082a 0x91c0ad825f00b2 0x14c00180e30fb2) (w 0x14e000800d0bca 0x14a034cbf906a9 0x5600a803d0082 0x3440528be70d7d)) (q (w 0x962898024807b 0x2c22020c23d14a5 0x17c0b18069009a 0xd443b87d109fe) (w 0x3444986c70bc6 0xec00a81210222 0x4c3e8404d8002 0x4e00080150242)))))) (q (q (q (q (q (w 0x7a029c8410f8d 0x1af408880f30026 0x48402687b91126 0x1d9a009c001002a) (w 0x1ef43e4801f813a 0x4c01a88771082 0x3cc01d804d0f72 0x400a81210222)) (q (w 0x2bac1ac83348027 0x14a01ac7b90b7e 0xc1413c829d093e 0x18c01a8163114e) (w 0x1ee42d5859f0d12 0x139a01ac8930d7a 0xd408487d102c6 0x1b1c2f187b90b56))) (q (q (w 0x3cc00688930d7a 0x54090811f0222 0x13600980010076 0x1e62007c50d001d) (w 0x1e543b0879308ca 0x97c53482b480a7 0x2f9c35d830504f2 0x6a034c59f0cda)) (q (w 0x93c355817d0536 0xc1422d827904a2 0x1a40b188a7068e 0x4842cf86890222) (w 0x6e09181e701ca 0x6c3e6800f0f95 0x14c0c485eb00c6 0x48408888930d7a)))) (q (q (q (w 0x58c02f400f81e6 0x21dc099828900a2 0x44444986bd001e 0x7a007c0f30242) (w 0xd443b813301aa 0x1af400787b90466 0x34009804d1126 0x47c08880f30076)) (q (w 0x3e00080150242 0x2bac3f7816300a1 0x21dc3e88ad90bce 0x44401d800d00ca) (w 0x3c00080150242 0x6e2f3800e8027 0x2b442084610045 0x1af414484ff0c26))) (q (q (w 0x24a00fc8930d8e 0xd1c03d802904b2 0x8e2fb83d109f6 0xa63e6832d0f65) (w 0xc0c2f780570045 0xa43b982f103ce 0x1af40c4801f093e 0x3c009801b1126)) (q (w 0x48c079803b001a 0x400a81210222 0xa4c1028432801f 0x9c02382d28027) (w 0x40b3802e802b 0x4f200dc5e7001e 0xa6538801f82ce 0xbe0008167001d))))) (q (q (q (q (w 0x14142a782350049 0x99c017801d0276 0x3402d8029054e 0x400d8125001e) (w 0x7e00f815a803b 0x6c092801d1632 0x6e0078001001a 0x4f40ad803d0001)) (q (w 0x3402d829f005e 0x144c150401d8002 0x3403288db0012 0x9b40ad40258002) (w 0x8442ac80490053 0x41c13082a114aa 0xbc00080250012 0x37c09e815a804b))) (q (q (w 0x740178025000e 0x584000800d0036 0xae200dc00f0002 0x178c2ee82df107a) (w 0x1b6c344866d0dca 0x2d441b8be70b3e 0xb4c0ad81c5009e 0x40048167002a)) (q (w 0x3c3ad800d0036 0x1aec3968746803b 0xd65f38025902a 0x58400e800d005e) (w 0x56a00ec00f0002 0x400e80eb002a 0xda00ac00d0036 0x400a8007005e)))) (q (q (q (w 0x17401440158036 0xd5200ec12f0026 0xc1412f80298082 0x56c02381310276) (w 0x743dc8033016a 0x16fc35888790bca 0x3c0b3800d1126 0x2fe43fa401d8002)) (q (w 0xde3f780338ee2 0x240b3801d02c2 0x3c00d80150bce 0x7a00dc00d0002) (w 0x5400d800701be 0x1e0078001001a 0x236c1ed40158096 0x2dfc11b83da8037))) (q (q (w 0x2c433488bd0302 0x40c00a801b0ada 0x1c0b3800505a6 0xd40068001001e) (w 0x3c0b3800d02c2 0x58401240158002 0x54013401d82ce 0x1c0028003001a)) (q (w 0x163c37c8136802b 0x2a9a00fc3790986 0x19446d8031038a 0xdc0ad8059003e) (w 0x59c00280030bce 0x1c00a80e302c2 0x160068001001e 0x179409883050051))))))) (q (q (q (q (q (w 0x4bc0de81e704be 0x1ee401b85bf10f2 0x58400285e70026 0x59c00a80e302b6) (w 0x400680070006 0x5940074003801e 0x1562001c0030002 0xe6445e868b030a)) (q (w 0x6c341856d0162 0xc0908123001a 0x16007802f0002 0x1a942f38c4f0f71) (w 0x142f280651126 0x40018121001a 0x340178037005e 0x1600080030222))) (q (q (w 0x18c13c849f0539 0x1ce439983050522 0x6c40a86bb0e7e 0x3cc5f388930d7a) (w 0x340028121023e 0x1e0008003005e 0x4e00081890005 0x171c2ff802b0f8d)) (q (w 0xc14164825f0b5e 0x8f440a89850596 0x1a242f387b90e8a 0xc0c0cd85e50b3e) (w 0x79c009800b01c6 0x3cc0078007025e 0x3400281210246 0x160008003005e)))) (q (q (q (w 0xbc0028111006d 0x5940008003001a 0x87c000c001001e 0x1600084028007) (w 0x82003c001171d 0xae2005c001077a 0x5c0c683070172 0x19b411c80070efe)) (q (w 0x167c0b886e7008a 0x1d2c168800d0002 0x410f800b0eea 0x3400380668017) (w 0xc6c0c68042801f 0x2f543ed40138eaa 0xc1419c86810da2 0xdfc28585b315be))) (q (q (w 0x184a00ac001001a 0x2bac3dc87d100c2 0x224c35884ed0d8a 0x5e0058005000e) (w 0x4627686c50021 0x2bac3dc8be7002a 0x5c0078005000e 0x2e6c2da40158f3a)) (q (w 0x1aec182827904be 0x1e74008800d00c6 0x1ee45758015002e 0x460078be7000a) (w 0x341ff86c90629 0x21b40b38360802b 0x15b401c80630032 0x1daa00bc001001a))))) (q (q (q (q (w 0x19b415c8161031a 0x34060859f0d76 0x1d7400985848033 0x1ee400a80170032) (w 0x40068b8f000a 0x1e740058be70022 0xad406088f48027 0x18c13c825f0b6a)) (q (w 0x1e742cf866d001a 0x143dc86bb060a 0x45c78be70026 0x2f9c006801d001e) (w 0x2e001800b0022 0x3400284a10f71 0xe00187870f3a 0x16fc3128a690575))) (q (q (w 0x13542fc85568023 0x7ac1cb8159020e 0x2a009c2610542 0x58c005401582ba) (w 0x35c01640178006 0x2cc10682070012 0x47430385fd05c6 0x4c13d80550116)) (q (w 0x4006812111ee 0x15b400180150016 0x1d0c5ac88e08013 0x241bf85b30df2) (w 0x54002856d08f2 0xca004c0030002 0x2c00487ef02ba 0x3400b800f0006)))) (q (q (q (w 0x11cc05e4009800e 0x15aa009c00d0b82 0xd1c3e38023088e 0x60401f87d10fc6) (w 0x14c08780630022 0x3cc091825f01f2 0x7140e381310256 0x1a2445383050026)) (q (w 0x1ee436d859f0e3e 0xc0008015000a 0x240068017001e 0x139c3b44007800e) (w 0x1fbc453831d002a 0x1a2436280050f72 0x34003859f09da 0xc0b280170006))) (w 0x821f0016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h39 h55 h59 h60 h61 h80 h95 h96 h123 h124 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1088 18),Z2070,(R (R Z3227 u125 125) u128 128)⟩,⟨Z340,Z1280,Z2285,Z3614⟩,⟨Z633,(R (R Z1497 u95 95) u125 125),(R Z2460 u16 16),Z3837⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),(R Z2805 u114 114),Z3976⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1153 u31 31) u55 55),(R Z2115 u97 97),Z3327⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),Z2330,Z3683⟩,⟨Z657,Z1532,(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨Z961,(R u34 Z1906 34),(R Z2911 u128 128),Z4054⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1196 32),Z2166,Z3467⟩,⟨Z522,Z1381,Z2357,Z3749⟩,⟨(R u80 Z701 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2700,Z3914⟩,⟨(R u82 Z1011 82),(R u39 Z1962 39),(R u123 Z2954 123),Z4128⟩⟩,⟨⟨(R u39 Z307 39),Z1236,Z2230,Z3559⟩,⟨Z551,Z1447,Z2380,Z3799⟩,⟨(R u80 Z807 80),(R (R Z1794 u97 97) u103 103),Z2757,Z3944⟩,⟨Z1057,(R u39 Z2020 39),(R u127 (R u123 Z3057 123) 127),Z4159⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1107 82),Z2080,(R u63 Z3266 63)⟩,⟨Z353,(R u18 Z1290 18),(R Z2300 u61 61),Z3619⟩,⟨Z639,(R u32 Z1502 32),(R (R Z2482 u111 111) u128 128),Z3847⟩,⟨Z926,(R u39 Z1855 39),Z2878,Z3980⟩⟩,⟨⟨Z173,Z1158,(R u34 Z2128 34),Z3337⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),Z2335,Z3706⟩,⟨Z663,Z1536,(R u123 Z2629 123),Z3886⟩,⟨Z970,(R u34 Z1917 34),Z2932,Z4060⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1202 32),Z2179,Z3493⟩,⟨Z529,(R Z1388 u95 95),Z2362,Z3763⟩,⟨Z724,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨Z1027,(R (R u39 Z1981 39) u55 55),Z2971,Z4132⟩⟩,⟨⟨Z314,Z1247,(R Z2249 u60 60),Z3577⟩,⟨Z558,Z1464,(R u63 (R u39 Z2390 39) 63),Z3806⟩,⟨(R u80 Z814 80),(R u34 Z1801 34),(R Z2778 u50 50),Z3952⟩,⟨Z1065,Z2031,(R (R u123 Z3068 123) u124 124),(R (R Z4163 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1120 82),Z2091,(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u80 Z396 80),(R u18 Z1302 18),Z2311,Z3635⟩,⟨Z647,Z1507,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3861⟩,⟨Z937,Z1872,(R Z2884 u55 55),Z4039⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3395⟩,⟨(R Z506 u66 66),Z1344,Z2339,Z3722⟩,⟨Z667,(R Z1552 u96 96),Z2653,Z3900⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z4114⟩⟩,⟨⟨(R Z272 u2 2),Z1214,(R Z2196 u59 59),Z3517⟩,⟨Z539,(R u32 Z1400 32),Z2367,Z3784⟩,⟨(R (R Z748 u16 16) u31 31),Z1754,Z2745,Z3929⟩,⟨Z1039,Z2011,Z2997,(R (R Z4139 u60 60) u124 124)⟩⟩,⟨⟨(R u39 Z318 39),(R Z1256 u17 17),Z2256,Z3587⟩,⟨Z615,(R (R Z1473 u31 31) u61 61),(R u63 Z2398 63),Z3816⟩,⟨(R (R u80 Z824 80) u96 96),(R u34 Z1813 34),Z2783,(R (R Z3959 u60 60) u124 124)⟩,⟨(R Z1072 u81 81),Z2056,(R Z3200 u61 61),(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1132,Z2102,Z3319⟩,⟨(R u1 Z420 1),(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3665⟩,⟨Z652,(R u32 Z1513 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3874⟩,⟨Z950,(R (R Z1900 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),Z4045⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1184 32),(R u98 Z2154 98),Z3462⟩,⟨Z515,(R (R Z1366 u31 31) u59 59),Z2344,Z3737⟩,⟨Z671,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2679,Z3908⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2947,(R (R Z4122 u60 60) u124 124)⟩⟩,⟨⟨Z300,Z1227,(R Z2218 u111 111),Z3540⟩,⟨Z544,Z1423,Z2371,Z3791⟩,⟨(R u80 Z755 80),Z1766,(R (R Z2750 u119 119) u125 125),Z3936⟩,⟨(R Z1048 u17 17),(R u39 Z2016 39),(R (R Z3015 u114 114) u124 124),Z4155⟩⟩,⟨⟨Z329,Z1267,(R Z2270 u124 124),Z3595⟩,⟨Z628,Z1490,Z2435,Z3829⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1829 98),Z2794,Z3970⟩,⟨(R u18 Z1081 18),(R Z2060 u103 103),Z3223,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1089 18),Z2074,(R Z3228 u125 125)⟩,⟨Z343,(R Z1285 u81 81),Z2294,Z3615⟩,⟨Z634,(R (R Z1499 u95 95) u125 125),(R u80 Z2474 80),Z3839⟩,⟨Z917,(R u98 Z1841 98),Z2859,Z3977⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1154 u31 31) u55 55),Z2117,Z3328⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),Z2331,Z3684⟩,⟨Z658,Z1533,(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨Z962,(R u34 Z1910 34),Z2912,Z4055⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1197 32),Z2170,Z3488⟩,⟨Z524,(R u123 Z1382 123),Z2358,Z3756⟩,⟨(R u80 Z713 80),(R u98 Z1735 98),Z2710,Z3915⟩,⟨Z1021,(R u39 Z1965 39),Z2958,Z4129⟩⟩,⟨⟨Z308,Z1239,Z2236,Z3560⟩,⟨Z555,Z1452,Z2381,Z3800⟩,⟨(R u80 Z808 80),(R (R Z1795 u97 97) u103 103),Z2761,Z3945⟩,⟨Z1058,(R u39 Z2021 39),(R u127 (R u123 Z3061 123) 127),(R (R Z4160 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1109 82),Z2083,(R u63 Z3267 63)⟩,⟨(R Z377 u16 16),(R u18 Z1293 18),(R Z2302 u61 61),Z3620⟩,⟨Z643,(R u32 Z1503 32),Z2488,Z3848⟩,⟨Z934,(R u39 Z1866 39),(R Z2880 u55 55),Z4030⟩⟩,⟨⟨Z174,Z1167,(R u34 Z2131 34),Z3339⟩,⟨(R u65 Z449 65),Z1337,Z2336,Z3718⟩,⟨Z664,Z1545,(R u123 Z2635 123),Z3895⟩,⟨(R u18 Z971 18),(R u34 Z1918 34),(R (R Z2933 u59 59) u61 61),Z4061⟩⟩,⟨⟨(R u65 Z237 65),Z1205,(R Z2191 u59 59),Z3495⟩,⟨Z530,Z1394,Z2363,Z3764⟩,⟨Z735,Z1746,(R (R Z2724 u55 55) u61 61),Z3919⟩,⟨Z1032,(R (R u39 Z1982 39) u55 55),Z2972,Z4135⟩⟩,⟨⟨(R u39 Z315 39),Z1248,Z2250,Z3578⟩,⟨Z562,(R (R Z1469 u31 31) u61 61),(R u63 Z2392 63),Z3808⟩,⟨(R u80 Z816 80),(R u34 Z1802 34),(R Z2779 u50 50),Z3955⟩,⟨Z1069,Z2051,Z3177,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1121 82),Z2094,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z402,(R u18 Z1303 18),Z2320,Z3639⟩,⟨Z648,Z1509,Z2525,Z3866⟩,⟨(R Z940 u17 17),(R Z1877 u33 33),Z2897,Z4040⟩⟩,⟨⟨Z194,(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3445⟩,⟨(R Z510 u66 66),Z1349,Z2341,Z3724⟩,⟨Z668,(R u32 Z1617 32),Z2654,Z3901⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),(R u123 Z2940 123),Z4115⟩⟩,⟨⟨(R Z294 u66 66),Z1215,(R u123 Z2199 123),Z3521⟩,⟨Z541,(R u32 Z1406 32),Z2368,Z3786⟩,⟨(R (R Z749 u16 16) u31 31),(R u39 Z1763 39),(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨Z1043,(R u39 Z2013 39),Z2998,Z4140⟩⟩,⟨⟨(R u39 Z319 39),(R Z1259 u17 17),Z2258,Z3589⟩,⟨Z618,Z1478,(R u63 (R u39 Z2399 39) 63),Z3817⟩,⟨(R (R u80 Z826 80) u96 96),(R u98 Z1826 98),Z2787,Z3960⟩,⟨(R Z1074 u81 81),Z2057,(R Z3201 u61 61),(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1135,Z2103,Z3321⟩,⟨(R u1 Z421 1),(R u82 Z1322 82),(R Z2327 u125 125),Z3670⟩,⟨Z653,(R u32 Z1515 32),Z2594,Z3875⟩,⟨Z951,(R (R Z1901 u97 97) u103 103),(R (R Z2907 u119 119) u128 128),Z4046⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1187 32),(R u98 Z2157 98),Z3463⟩,⟨Z517,(R (R Z1367 u31 31) u59 59),Z2345,Z3738⟩,⟨(R Z694 u16 16),(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2680,Z3909⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z2948,Z4123⟩⟩,⟨⟨Z302,(R Z1229 u96 96),Z2223,Z3543⟩,⟨Z545,Z1428,Z2374,Z3792⟩,⟨(R (R Z776 u95 95) u111 111),Z1781,(R (R Z2752 u119 119) u125 125),(R (R Z3938 u60 60) u124 124)⟩,⟨Z1051,(R u39 Z2017 39),(R (R Z3017 u114 114) u124 124),(R (R Z4156 u60 60) u124 124)⟩⟩,⟨⟨Z331,Z1268,(R Z2273 u124 124),Z3596⟩,⟨Z630,(R Z1494 u95 95),Z2446,Z3830⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2799,Z3971⟩,⟨(R u18 Z1082 18),Z2064,(R (R Z3224 u125 125) u128 128),(R u18 Z1082 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1094 18),Z2076,(R u63 Z3235 63)⟩,⟨(R Z348 u103 103),(R Z1286 u81 81),(R Z2297 u61 61),Z3617⟩,⟨Z637,Z1500,(R u80 Z2476 80),Z3840⟩,⟨Z922,Z1852,Z2872,Z3978⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),Z3333⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),Z2332,Z3686⟩,⟨Z659,Z1534,(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),Z2921,Z4056⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1199 32),Z2172,Z3489⟩,⟨Z525,(R u123 Z1383 123),Z2359,Z3758⟩,⟨Z716,(R u98 Z1736 98),Z2719,(R (R Z3916 u60 60) u124 124)⟩,⟨Z1023,(R u39 Z1971 39),(R Z2963 u125 125),Z4130⟩⟩,⟨⟨(R u39 Z309 39),Z1242,Z2241,Z3572⟩,⟨Z556,Z1453,(R u63 Z2385 63),Z3803⟩,⟨(R u80 Z810 80),Z1799,Z2762,Z3950⟩,⟨Z1063,Z2025,(R u127 (R u123 Z3062 123) 127),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1113 82),(R Z2086 u33 33),(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u80 Z387 80),(R u18 Z1297 18),Z2307,Z3632⟩,⟨Z645,(R u32 Z1504 32),Z2499,Z3849⟩,⟨Z935,(R u39 Z1867 39),(R Z2881 u55 55),(R (R Z4032 u60 60) u124 124)⟩⟩,⟨⟨Z176,(R Z1176 u95 95),(R u34 Z2132 34),Z3341⟩,⟨(R u65 Z450 65),Z1341,Z2337,Z3719⟩,⟨Z665,Z1546,(R Z2643 u119 119),Z3896⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),(R (R Z4063 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z1211,(R Z2193 u59 59),Z3496⟩,⟨Z531,(R u32 Z1395 32),Z2364,Z3765⟩,⟨(R Z746 u16 16),(R u39 Z1751 39),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨Z1037,(R (R u39 Z1983 39) u55 55),(R (R Z2989 u50 50) u60 60),Z4136⟩⟩,⟨⟨(R u39 Z316 39),Z1251,Z2253,Z3579⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),(R u63 Z2394 63),Z3810⟩,⟨(R u80 Z818 80),(R u34 Z1810 34),Z2781,Z3956⟩,⟨(R Z1070 u81 81),Z2053,Z3194,(R (R Z4165 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1129,Z2096,Z3317⟩,⟨Z406,(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨Z650,Z1510,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3868⟩,⟨Z948,Z1886,Z2901,Z4041⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3456⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),Z2342,Z3726⟩,⟨Z669,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R Z2671 u50 50) u60 60),Z3902⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R u123 Z2941 123),Z4119⟩⟩,⟨⟨(R Z296 u66 66),Z1218,(R u123 Z2210 123),Z3524⟩,⟨Z542,(R u32 Z1411 32),Z2369,Z3787⟩,⟨(R u80 Z751 80),(R u39 Z1764 39),(R (R Z2748 u119 119) u125 125),Z3934⟩,⟨(R Z1044 u17 17),(R u39 Z2014 39),Z3010,Z4153⟩⟩,⟨⟨(R u39 Z320 39),(R Z1260 u17 17),Z2262,Z3591⟩,⟨Z621,Z1479,(R u63 Z2401 63),Z3823⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1827 98),Z2788,Z3964⟩,⟨Z1076,(R Z2058 u103 103),Z3220,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1141,Z2109,Z3324⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨Z654,(R u32 Z1516 32),Z2610,Z3880⟩,⟨Z953,(R (R Z1904 u97 97) u103 103),(R (R Z2909 u119 119) u128 128),(R (R Z4048 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1190 32),(R u98 Z2160 98),Z3464⟩,⟨Z518,(R u123 Z1371 123),Z2354,Z3739⟩,⟨(R Z695 u16 16),(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2692,Z3912⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),(R u123 Z2952 123),Z4124⟩⟩,⟨⟨(R u39 Z304 39),(R Z1234 u96 96),Z2224,Z3546⟩,⟨Z546,(R (R Z1443 u96 96) u124 124),Z2375,Z3793⟩,⟨(R u80 Z804 80),Z1782,Z2753,Z3939⟩,⟨Z1052,(R u39 Z2018 39),(R u127 (R u123 Z3055 123) 127),Z4157⟩⟩,⟨⟨Z332,Z1273,Z2276,Z3602⟩,⟨Z631,(R (R Z1495 u95 95) u125 125),(R Z2458 u16 16),Z3832⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R Z2802 u114 114),Z3972⟩,⟨(R u18 Z1083 18),Z2065,(R (R Z3225 u125 125) u128 128),(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1103 82),Z2077,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z349 u103 103),Z1288,(R Z2299 u61 61),Z3618⟩,⟨Z638,(R u32 Z1501 32),(R u80 Z2479 80),Z3841⟩,⟨Z924,(R u39 Z1854 39),Z2875,(R (R Z3979 u60 60) u124 124)⟩⟩,⟨⟨Z139,Z1156,(R u34 Z2125 34),Z3335⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),Z2333,Z3688⟩,⟨Z660,Z1535,(R u123 Z2622 123),Z3885⟩,⟨(R Z967 u81 81),(R u34 Z1916 34),Z2922,Z4059⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1200 32),Z2174,Z3491⟩,⟨Z528,(R u123 Z1387 123),Z2361,Z3762⟩,⟨Z722,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨Z1025,(R (R u39 Z1979 39) u55 55),Z2965,(R (R Z4131 u60 60) u124 124)⟩⟩,⟨⟨(R u39 Z310 39),Z1245,(R Z2247 u60 60),Z3575⟩,⟨Z557,Z1455,(R u63 Z2388 63),Z3805⟩,⟨(R u80 Z812 80),(R u34 Z1800 34),(R Z2776 u50 50),Z3951⟩,⟨Z1064,Z2028,(R u127 (R u123 Z3063 123) 127),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),(R Z2089 u33 33),(R u63 Z3272 63)⟩,⟨(R u80 Z388 80),(R u18 Z1299 18),Z2309,Z3633⟩,⟨Z646,Z1506,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3854⟩,⟨Z936,(R u39 Z1868 39),(R Z2883 u55 55),Z4034⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1177 u95 95) u119 119),(R u34 Z2134 34),Z3372⟩,⟨(R u65 Z452 65),Z1343,Z2338,Z3721⟩,⟨Z666,(R Z1547 u96 96),Z2647,Z3897⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61),Z4064⟩⟩,⟨⟨(R u65 Z239 65),Z1212,(R Z2195 u59 59),Z3498⟩,⟨Z532,(R u32 Z1399 32),Z2365,Z3774⟩,⟨(R (R Z747 u16 16) u31 31),(R u39 Z1752 39),Z2736,Z3924⟩,⟨Z1038,(R (R u39 Z1984 39) u55 55),(R (R Z2991 u50 50) u60 60),Z4137⟩⟩,⟨⟨Z317,Z1254,Z2254,Z3582⟩,⟨Z575,(R (R Z1471 u31 31) u61 61),(R u63 (R u39 Z2396 39) 63),Z3813⟩,⟨(R u80 Z821 80),(R u34 Z1811 34),Z2782,Z3957⟩,⟨(R Z1071 u81 81),Z2054,(R Z3199 u61 61),(R (R Z4167 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1130,Z2097,Z3318⟩,⟨(R u1 Z417 1),(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3661⟩,⟨Z651,(R u32 Z1512 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3873⟩,⟨Z949,Z1898,Z2904,Z4044⟩⟩,⟨⟨(R u1 Z206 1),Z1182,(R u98 Z2152 98),Z3460⟩,⟨Z513,(R (R Z1364 u31 31) u59 59),Z2343,Z3735⟩,⟨Z670,(R u32 (R Z1628 u31 31) 32),(R (R Z2673 u50 50) u60 60),Z3907⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R u123 Z2942 123),Z4120⟩⟩,⟨⟨(R Z298 u66 66),Z1224,(R u123 Z2212 123),Z3536⟩,⟨Z543,(R Z1418 u60 60),Z2370,Z3789⟩,⟨(R u80 Z752 80),(R u39 Z1765 39),(R Z2749 u119 119),Z3935⟩,⟨(R Z1046 u17 17),(R u39 Z2015 39),(R (R Z3013 u114 114) u124 124),Z4154⟩⟩,⟨⟨Z328,Z1262,Z2267,Z3593⟩,⟨Z622,Z1481,(R u63 (R u39 Z2402 39) 63),Z3826⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1828 98),Z2793,Z3965⟩,⟨(R u18 Z1077 18),(R Z2059 u103 103),Z3222,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1151 u31 31) u55 55),(R Z2114 u97 97),Z3325⟩,⟨(R u1 Z424 1),(R u82 Z1325 82),Z2329,Z3682⟩,⟨Z656,Z1525,(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨Z960,Z1905,(R (R Z2910 u119 119) u128 128),Z4049⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1191 32),(R u98 Z2161 98),Z3465⟩,⟨Z519,(R u123 Z1376 123),Z2356,Z3741⟩,⟨(R u80 Z700 80),(R u34 Z1719 34),(R (R Z2697 u114 114) u124 124),Z3913⟩,⟨(R u82 Z1009 82),(R u39 Z1959 39),(R u123 Z2953 123),Z4127⟩⟩,⟨⟨Z305,Z1235,Z2228,Z3553⟩,⟨Z550,(R (R Z1445 u96 96) u124 124),Z2377,Z3794⟩,⟨(R u80 Z805 80),(R (R Z1793 u97 97) u103 103),Z2755,Z3940⟩,⟨Z1053,(R u39 Z2019 39),(R u127 (R u123 Z3056 123) 127),Z4158⟩⟩,⟨⟨Z334,Z1274,Z2281,Z3613⟩,⟨Z632,(R (R Z1496 u95 95) u125 125),(R Z2459 u16 16),Z3835⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R Z2804 u114 114),Z3975⟩,⟨(R u18 Z1087 18),Z2067,(R (R Z3226 u125 125) u128 128),(R u18 Z1087 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
