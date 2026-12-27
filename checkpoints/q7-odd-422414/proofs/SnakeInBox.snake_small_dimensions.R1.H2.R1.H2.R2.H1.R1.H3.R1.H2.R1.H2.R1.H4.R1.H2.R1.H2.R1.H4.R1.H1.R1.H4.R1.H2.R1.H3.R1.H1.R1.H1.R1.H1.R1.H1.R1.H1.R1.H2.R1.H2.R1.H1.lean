import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1968112 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 827422) (lf 286727) (lf 286727)) (lf 6715398561535624495238) (lf 15705137290) (lf 139104933028021)) (node (node (lf 17043571204107) (lf 138550679928886) (lf 17043571204107) (lf 17043571204107)) (lf 16174817449) (lf 9003002018649834406036) (lf 3244303)) (node (node (lf 12282159251) (lf 15704342629) (lf 12282159251) (lf 12282159251)) (lf 66524816023607) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 1288046537603203086) (lf 106115557073053) (lf 1062978719843958954) (lf 9663963152))) (node (node (node (lf 9597689991) (lf 1335363) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 8707854109071898132620) (lf 136905641238713)) (node (node (lf 10035389081661512728584) (lf 12885639232) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 133602810945683) (lf 12691900403601361141784) (lf 3309861)) (node (node (lf 7969822190145161576596) (lf 136355146301546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 57731273482311) (lf 3424615)) (node (lf 53330676293661) (lf 106115490054304) (lf 139104127639757) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 16643981347) (lf 110511187435657) (lf 110511187435657)) (lf 8633913990596238000266) (lf 62128917192781) (lf 139104664395965)) (node (node (lf 5570453523) (lf 16241279043) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 1558296054712582170) (lf 3506491)) (node (lf 50031738707979) (lf 1414163272303001642) (lf 66527500755017) (lf 3482023)) (node (lf 1368227) (lf 1630279) (lf 16175177937) (lf 126454038577176))) (node (node (node (lf 13624270987) (lf 16241770610) (lf 13624270987) (lf 13624270987)) (lf 11745452175) (lf 16309182611) (lf 8657969217)) (node (node (lf 117108525703317) (lf 15435874394) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501730326) (lf 138553297895628) (lf 3211591)) (node (lf 121508719730843) (lf 68723570860077) (lf 8855486620552901755048) (lf 3219847)) (node (lf 1876137) (lf 15638012103) (lf 2007157) (lf 15369207836)))) (node (node (node (node (lf 1204359) (lf 16107044894) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 7315529805) (lf 9150688575524852891828)) (node (node (lf 43432789794827) (lf 12482986042) (lf 43432789794827) (lf 43432789794827)) (lf 1466419) (lf 1777815) (lf 3244315)) (node (node (lf 48932092846103) (lf 16241279077) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023605) (lf 1053968771944571042) (lf 3244381)) (node (lf 35736342749213) (lf 139100905906333) (lf 62129722712141) (lf 102264245534736))) (node (node (node (lf 11208351879) (lf 1335386) (lf 11208351879) (lf 11208351879)) (lf 102816082665643) (lf 1504246261309063238) (lf 136904768684216)) (node (node (lf 9731940489) (lf 126456722931776) (lf 9731940489) (lf 9731940489)) (lf 133603213598867) (lf 14564270233) (lf 3326251)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 1612345298024710182) (lf 3359083)) (node (lf 88521223381137) (lf 811075) (lf 139104396091565) (lf 10200834072))) (node (node (node (lf 1006739467) (lf 12215238710) (lf 1006739467) (lf 1006739467)) (lf 7315365933) (lf 132505178579089) (lf 139104597278908)) (node (node (lf 10403111059) (lf 786510) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 53332555817037) (lf 3408193)) (node (lf 102814874558603) (lf 103916399648939) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 335907) (lf 12027736542807803314182) (lf 1666395641519816786) (lf 136349643374616))) (node (node (node (lf 7453250302387237781643) (lf 105565330604086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11745468561) (lf 7852433491) (lf 3195139)) (node (node (lf 1237015) (lf 16643981402) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 53332555800657) (lf 3408207)) (node (lf 121508719763613) (lf 68723839311901) (lf 59930565173323) (lf 3473789)) (node (lf 1026919682631073954) (lf 15638143177) (lf 68727597867093) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 1425443) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 14832738507) (lf 66528306077785)) (node (node (lf 96216999387271) (lf 126456320278586) (lf 96216999387271) (lf 96216999387271)) (lf 63225610002451) (lf 1630359) (lf 3359007)) (node (node (lf 88520954929289) (lf 16912449637) (lf 88520954929289) (lf 88520954929289)) (lf 106115288719541) (lf 860261) (lf 3440993)) (node (lf 53328528793625) (lf 1581121) (lf 68727060930637) (lf 9664413712))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 129205167038635) (lf 1504245711217672206) (lf 68727329235005)) (node (node (lf 7674566190327676371080) (lf 136352327729216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 1117012018828214424) (lf 3424567)) (node (lf 50029725442067) (lf 7084382990303170461848) (lf 127558852821190) (lf 3539307)) (node (lf 88521156264080) (lf 11953940565911115726914) (lf 9298226494919463764140) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 1425486) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 131955422757008) (lf 8658067577)) (node (node (lf 14161240211) (lf 15704342606) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424759956) (lf 68725718605853) (lf 3522881)) (node (lf 102264984453258) (lf 103366643761306) (lf 136904835915977) (lf 3277173)) (node (lf 827437) (lf 126457260597382) (lf 134706483716307) (lf 11678220316))) (node (node (node (lf 95118293049483) (lf 12214599734) (lf 95118293049483) (lf 95118293049483)) (lf 16174669993) (lf 14564368595) (lf 3326211)) (node (node (lf 30238650327059) (lf 15435874400) (lf 30238650327059) (lf 30238650327059)) (lf 101167352135830) (lf 12987084341976316444752) (lf 3211601)) (node (lf 8117414157133615939724) (lf 139101174472891) (lf 1630361895557480490) (lf 3408255)) (node (lf 96218610196615) (lf 50033081294923) (lf 112434676557187076642734132) (lf 1425438)))) (node (node (node (node (lf 2617368583) (lf 12482723875) (lf 2617368583) (lf 2617368583)) (lf 1908905) (lf 15906513101) (lf 13872528070710125199416)) (node (node (lf 95667176464518) (lf 136351925076026) (lf 95667176464518) (lf 95667176464518)) (lf 100617462112403) (lf 53332287332377) (lf 3490079)) (node (node (lf 101715094446217) (lf 136354877866086) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719513) (lf 1908965) (lf 3539297)) (node (lf 35736342732825) (lf 1441222253865304096) (lf 110016824881924623227781164) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 16107044899) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 62127843434569) (lf 14020102025498824769596)) (node (node (lf 3422740499) (lf 786499) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 50033349713947) (lf 3359035)) (node (lf 32437673615371) (lf 1531963) (lf 127008761233574) (lf 3285391)) (node (lf 319523) (lf 1745101) (lf 1657395039200706664) (lf 10201284632))) (node (node (node (lf 11476770955) (lf 1876142) (lf 11476770955) (lf 11476770955)) (lf 12684992653) (lf 63228026183699) (lf 8658034801)) (node (node (lf 15944596496403) (lf 16912449614) (lf 15944596496403) (lf 15944596496403)) (lf 30239992635415) (lf 68725987057693) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 35738222026797) (lf 136905372803241) (lf 3375481)) (node (lf 1417379) (lf 7047159881) (lf 134156727894226) (lf 10469531676))) (node (node (node (lf 112711552966797) (lf 128655075131446) (lf 112711552966797) (lf 112711552966797)) (lf 12953428113) (lf 14832836821) (lf 3514795)) (node (node (lf 10268893331) (lf 16643981408) (lf 10268893331) (lf 10268893331)) (lf 35737953558581) (lf 12987084341976047943712) (lf 3342675)) (node (lf 17044242358287) (lf 139100906021037) (lf 129758144512202) (lf 3539327)) (node (lf 100617059360903) (lf 58829979607051) (lf 139104664576213) (lf 548894))))) (node (node (node (node (node (lf 286739) (lf 1875998) (lf 286739) (lf 286739)) (lf 8486322024707362447522) (lf 1679437) (lf 136905641074869)) (node (node (lf 43431850270731) (lf 105565599039546) (lf 43431850270731) (lf 43431850270731)) (lf 16174620817) (lf 1777875) (lf 3375377)) (node (node (lf 12282159239) (lf 15705350250) (lf 12282159239) (lf 12282159239)) (lf 66524279136297) (lf 106994141352965631956762658) (lf 3473755)) (node (lf 1318945) (lf 139101174472877) (lf 129207784521898) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 639011) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 44535523139655) (lf 136905574121688)) (node (node (lf 9731956877) (lf 12885688384) (lf 9731956877) (lf 9731956877)) (lf 102816619585683) (lf 16711885013) (lf 3326245)) (node (node (lf 7969822186296669536392) (lf 138554169589866) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 1612345848116297798) (lf 3457383)) (node (lf 53328528744465) (lf 581699) (lf 139104127639725) (lf 138548129792016))) (node (node (node (lf 110512261177481) (lf 16644333688) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 62128917192777) (lf 139104127525053)) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (lf 16443154611) (lf 1558295504352788506) (lf 3522875)) (node (lf 85231410240267290920763402) (lf 1414163272303001626) (lf 66528037642313) (lf 3506545)) (node (lf 1400995) (lf 56630151028807) (lf 132506990739664) (lf 128653061865496))) (node (node (node (lf 11476885643) (lf 16644423800) (lf 11476885643) (lf 11476885643)) (lf 11745419407) (lf 133055135768722) (lf 8657838145)) (node (node (lf 117110136316053) (lf 15704342618) (lf 117110136316053) (lf 117110136316053)) (lf 1396146124410372118) (lf 121510263619740) (lf 3342663)) (node (lf 88521223348365) (lf 68723570860061) (lf 9150634525732254580904) (lf 3375485)) (node (lf 1482925) (lf 13490512009) (lf 68727597867123) (lf 128653330300956)))) (node (node (node (node (lf 1335431) (lf 16241279006) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 5436448781) (lf 9298262528114529304756)) (node (node (lf 43432789794823) (lf 12483035194) (lf 43432789794823) (lf 43432789794823)) (lf 32439284441139) (lf 14564253847) (lf 3375389)) (node (node (lf 84628054252200188107210760) (lf 16242221170) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953443865) (lf 1089997568963535010) (lf 3318163)) (node (lf 53328528793629) (lf 7084401006900703232156) (lf 62129722712109) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 786467) (lf 13355835527) (lf 13355835527)) (lf 96218878664843) (lf 12322785372643846045710) (lf 1121530463204868280)) (node (node (lf 10805715081) (lf 128655746220096) (lf 10805715081) (lf 10805715081)) (lf 6863008549520194945170) (lf 16711884953) (lf 3277107)) (node (node (lf 17044376608787) (lf 136355683172466) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184553) (lf 128108608643271) (lf 3391851)) (node (lf 106113677893785) (lf 696393) (lf 139104127393965) (lf 10939990040))) (node (node (node (lf 1812062219) (lf 12483674170) (lf 1812062219) (lf 1812062219)) (lf 1417387) (lf 132505178546321) (lf 139104060407996)) (node (node (lf 12013723795) (lf 827470) (lf 12013723795) (lf 12013723795)) (lf 12685058197) (lf 68725987057755) (lf 3440961)) (node (lf 85772310036618) (lf 102816351084699) (lf 136905372803303) (lf 3473779)) (node (lf 368675) (lf 15503794375) (lf 1666395641519816754) (lf 138548666662936))) (node (node (node (lf 1155085) (lf 12214362166) (lf 1155085) (lf 1155085)) (lf 16174669997) (lf 6241853525) (lf 3227907)) (node (node (lf 17044108140563) (lf 16912449626) (lf 17044108140563) (lf 17044108140563)) (lf 100617327796375) (lf 53332555800609) (lf 3457359)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 1630362445917470794) (lf 3506557)) (node (lf 1368103) (lf 15638012041) (lf 68727597867061) (lf 138548935098396)))) (node (node (node (node (lf 89070240874630) (lf 1425571) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 15906480331) (lf 66528305946681)) (node (node (lf 783705509597364358) (lf 128655343566906) (lf 783705509597364358) (lf 783705509597364358)) (lf 92484965266054652776169490) (lf 118761350283414) (lf 3408159)) (node (node (lf 101715631349911) (lf 16913309820) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 893029) (lf 3473761)) (node (lf 35736342749201) (lf 35738222010401) (lf 68727060930605) (lf 9664462864))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204227498123) (lf 1712209) (lf 68726792364093)) (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 51133398278219) (lf 3473719)) (node (lf 50031738724379) (lf 9150449853405433594024) (lf 127558852821158) (lf 3178861)) (node (lf 105563922071704) (lf 1679561) (lf 9298240007367613317292) (lf 105563317338136))) (node (node (node (lf 5033385995) (lf 1425498) (lf 5033385995) (lf 5033385995)) (lf 1548461) (lf 131955422724240) (lf 8658067569)) (node (node (lf 14161436819) (lf 16107044942) (lf 14161436819) (lf 14161436819)) (lf 1499191) (lf 68725987057749) (lf 3547567)) (node (lf 1286173) (lf 102816283967642) (lf 136904835915945) (lf 3309941)) (node (lf 827445) (lf 1646665) (lf 134706483716275) (lf 100066027552796))) (node (node (node (lf 112711552835723) (lf 12214640694) (lf 112711552835723) (lf 112711552835723)) (lf 12953444497) (lf 14832804051) (lf 3350935)) (node (node (lf 30238650327047) (lf 15704342624) (lf 30238650327047) (lf 30238650327047)) (lf 101167352037526) (lf 12986944727638820388896) (lf 3244369)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 130307900334283) (lf 3441023)) (node (lf 127005338443943) (lf 58829979623499) (lf 139104933028083) (lf 12214255646)))) (node (node (node (node (lf 4764852231) (lf 12483584058) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 15906611405) (lf 13872528070710125068344)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 133602945179827) (lf 66526963769417) (lf 3522847)) (node (node (lf 101715631349897) (lf 138553901154406) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184567) (lf 1941733) (lf 3162467)) (node (lf 53328528777241) (lf 1441222253865271328) (lf 139104396091627) (lf 128652524994576))) (node (node (node (lf 92919001325703) (lf 16107462768) (lf 92919001325703) (lf 92919001325703)) (lf 129205167022219) (lf 62128917192783) (lf 14020102025498287898684)) (node (node (lf 5570224147) (lf 15435874371) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 1558296054712647754) (lf 3391803)) (node (lf 50029859659787) (lf 33539064487979) (lf 1908841) (lf 3375473)) (node (lf 352291) (lf 1876173) (lf 1657395039200706640) (lf 10201333784))) (node (node (node (lf 13624254603) (lf 15436464230) (lf 13624254603) (lf 13624254603)) (lf 15906349229) (lf 12470404363979179180050) (lf 8658034785)) (node (node (lf 46731190542357) (lf 786522) (lf 46731190542357) (lf 46731190542357)) (lf 11437233557518980268054) (lf 105181121517887267174711324) (lf 3260741)) (node (lf 88521223397525) (lf 35738222026781) (lf 132506789159081) (lf 3424633)) (node (lf 1482915) (lf 5973286921) (lf 134156727894194) (lf 10469621788))) (node (node (node (lf 774704907479523466) (lf 131953610063926) (lf 774704907479523466) (lf 774704907479523466)) (lf 16174817453) (lf 16443449557) (lf 3547567)) (node (node (lf 100615582834823) (lf 16912449632) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136309) (lf 106390194929469984315408416) (lf 3211609)) (node (lf 1288047087694594070) (lf 139100906021021) (lf 129758144512170) (lf 83572547584016)) (node (lf 127005875364007) (lf 99740291179273090748661770) (lf 139104664576181) (lf 639006))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874334) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 5436448843) (lf 139104664330421)) (node (node (lf 43431850270727) (lf 12482797626) (lf 43431850270727) (lf 43431850270727)) (lf 16174817425) (lf 14564352151) (lf 3211543)) (node (node (lf 819738705199775878) (lf 16107044965) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524279136281) (lf 106994141370980030466244642) (lf 3490139)) (node (lf 18144022470681) (lf 139101174472861) (lf 1941613) (lf 11678122000))) (node (node (node (lf 13355786375) (lf 1335374) (lf 13355786375) (lf 13355786375)) (lf 10994520700901422022666) (lf 44535523139599) (lf 136905574121656)) (node (node (lf 88520417992841) (lf 12885729344) (lf 88520417992841) (lf 88520417992841)) (lf 133603213631667) (lf 14564368537) (lf 3162411)) (node (node (lf 7969822190145161576584) (lf 133057014022256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 1612345848116297766) (lf 3211625)) (node (lf 53330676293657) (lf 614467) (lf 130307900154029) (lf 85772107743256))) (node (node (node (lf 900812294115631238) (lf 16912449571) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 62128917192721) (lf 139104597410012)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 12685090997) (lf 1810525) (lf 3350935)) (node (lf 85232590957988797898440714) (lf 1414163272302936090) (lf 66528037642281) (lf 3359091)) (node (lf 1466531) (lf 56630151012359) (lf 1990771) (lf 131951596797976))) (node (node (node (lf 13624369291) (lf 16912859260) (lf 13624369291) (lf 13624369291)) (lf 96218677297294) (lf 1744981) (lf 3162371)) (node (node (lf 954862087250813074) (lf 16107044954) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107957927) (lf 138553297895580) (lf 3342667)) (node (lf 103914654638229) (lf 68723839311925) (lf 9150666052578913616040) (lf 3391869)) (node (lf 1876141) (lf 14564335817) (lf 66528306159701) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 16643981342) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 7315628109) (lf 9298276040562678857908)) (node (node (lf 9961593089371192508422) (lf 12483076154) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 32439284424723) (lf 1728711) (lf 3391773)) (node (node (lf 88520954929301) (lf 16643981413) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023593) (lf 1089999767986790562) (lf 3375457)) (node (lf 18144022437905) (lf 9298023808194401697964) (lf 68726792478797) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 1335392) (lf 11208417415) (lf 11208417415)) (lf 129204361732267) (lf 1504246261309063182) (lf 2072701)) (node (node (lf 114909770817673) (lf 131954281152576) (lf 114909770817673) (lf 114909770817673)) (lf 8929043885775664726162) (lf 136903762026649) (lf 3309875)) (node (node (lf 32437673631771) (lf 138554706460786) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184537) (lf 128108608413863) (lf 3457387)) (node (lf 106113677893777) (lf 827465) (lf 9298240007368016167084) (lf 11678187544))) (node (node (node (lf 2885804043) (lf 12886327360) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 131955422757064) (lf 1139544861982818492)) (node (node (lf 14161207443) (lf 1876046) (lf 14161207443) (lf 14161207443)) (lf 16443220149) (lf 53332555816989) (lf 3473729)) (node (lf 102265051635858) (lf 103366643826858) (lf 132506789404873) (lf 3506547)) (node (lf 434211) (lf 13490512007) (lf 1666395641519685682) (lf 10469228572))) (node (node (node (lf 86321394720907) (lf 12214452278) (lf 86321394720907) (lf 86321394720907)) (lf 12953444521) (lf 7852466261) (lf 3260675)) (node (node (lf 17044108140551) (lf 827488) (lf 17044108140551) (lf 17044108140551)) (lf 828762948696850582) (lf 53332555735073) (lf 3490127)) (node (lf 8117288054694580748428) (lf 106115557187757) (lf 1630362445917470762) (lf 3359103)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 112434528969722038816768052) (lf 286750)))) (node (node (node (node (lf 4764803079) (lf 12214255651) (lf 4764803079) (lf 4764803079)) (lf 1515689) (lf 13758980237) (lf 66527500640313)) (node (node (lf 79174434898054) (lf 131953878499386) (lf 79174434898054) (lf 79174434898054)) (lf 92487031319405306755432466) (lf 1777753) (lf 3440927)) (node (node (lf 101715094462601) (lf 128658296356966) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297269) (lf 958565) (lf 3490145)) (node (lf 53328528793617) (lf 1441222253865304120) (lf 110016382146554406048989228) (lf 9664503824))) (node (node (node (lf 1122313) (lf 15704342563) (lf 1122313) (lf 1122313)) (lf 102816082649227) (lf 53331750412365) (lf 14020102025498824900700)) (node (node (lf 1543675923) (lf 639043) (lf 1543675923) (lf 1543675923)) (lf 7852171315) (lf 51133398278171) (lf 3506487)) (node (lf 32437673615379) (lf 9150418326558640242840) (lf 1044962122311188646) (lf 3244397)) (node (lf 105563922071696) (lf 1745097) (lf 1974385) (lf 10201096216))) (node (node (node (lf 9597722763) (lf 1425504) (lf 9597722763) (lf 9597722763)) (lf 1417357) (lf 1728595) (lf 8658067553)) (node (node (lf 7748434236364146507923) (lf 16241279054) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772796951) (lf 68725987057741) (lf 3178821)) (node (lf 51131384569883) (lf 1548349) (lf 128108608430249) (lf 3342709)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 134706483585203) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 15369420854) (lf 95118293082253) (lf 95118293082253)) (lf 16174817455) (lf 16443416787) (lf 3449251)) (node (node (lf 10256632912558071889926) (lf 16107044960) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 100617260679318) (lf 12987084341976316444704) (lf 3162451)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 130307900334251) (lf 3473791)) (node (lf 100616656707719) (lf 58829979639883) (lf 136905641320661) (lf 12482723870)))) (node (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 15637749897) (lf 14832738445) (lf 13872528070709319761976)) (node (node (lf 44532435656719) (lf 12885450816) (lf 44532435656719) (lf 44532435656719)) (lf 102816485367955) (lf 53332287234073) (lf 3178789)) (node (node (lf 6789122479188201341064) (lf 131957099724906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 2007269) (lf 3309923)) (node (lf 35736342732817) (lf 12953559225) (lf 132507057873101) (lf 131951059927056))) (node (node (node (lf 110511187370119) (lf 16241279011) (lf 110511187370119) (lf 110511187370119)) (lf 6862972516324592599178) (lf 53331750412305) (lf 139104664527069)) (node (node (lf 3422773267) (lf 15704342595) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 12765561280206010400794) (lf 3440955)) (node (lf 50031738740763) (lf 33539064422427) (lf 66528037642343) (lf 3408241)) (node (lf 417827) (lf 1876181) (lf 1657395039200673872) (lf 10201374744))) (node (node (node (lf 10403045515) (lf 15704899690) (lf 10403045515) (lf 10403045515)) (lf 15906218125) (lf 12470512450370236071954) (lf 8658034753)) (node (node (lf 86321931657363) (lf 827482) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828646) (lf 139103053717661) (lf 3293509)) (node (lf 121506840682651) (lf 68723839311931) (lf 136904835670185) (lf 3449251)) (node (lf 1417385) (lf 14027399367) (lf 134156727763122) (lf 10469720092))) (node (node (node (lf 918828891648401546) (lf 133053121708086) (lf 918828891648401546) (lf 918828891648401546)) (lf 16174653585) (lf 16443482325) (lf 3383707)) (node (node (lf 10268893319) (lf 15435874405) (lf 10268893319) (lf 10268893319)) (lf 35737953558569) (lf 1859683) (lf 3359067)) (node (lf 1288047087694594062) (lf 106115557138589) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 127005338427527) (lf 129206375243915) (lf 134706483601589) (lf 737310))))) (node (node (node (node (node (lf 1138823) (lf 15704342558) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 6241755211) (lf 9298276040563618513076)) (node (node (lf 43432789811215) (lf 12482887738) (lf 43432789811215) (lf 43432789811215)) (lf 1080969475229286544) (lf 1777863) (lf 3490073)) (node (node (lf 1253401) (lf 16108003440) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 133606435250403) (lf 3539291)) (node (lf 18144022470673) (lf 139100905971869) (lf 68727060930667) (lf 100065222246416))) (node (node (node (lf 10134610055) (lf 737315) (lf 10134610055) (lf 10134610055)) (lf 10994736873683535806474) (lf 44535523106831) (lf 136905573990584)) (node (node (lf 9731956873) (lf 15369502784) (lf 9731956873) (lf 9731956873)) (lf 133602945163411) (lf 16711885001) (lf 3309867)) (node (node (lf 7969822190145161560200) (lf 136355548954736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 1612345848116068390) (lf 3309929)) (node (lf 53330676293649) (lf 680003) (lf 139104396091597) (lf 10200793112))) (node (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 101553901283135817486237712) (lf 139104597409980)) (node (node (lf 12013707411) (lf 737358) (lf 12013707411) (lf 12013707411)) (lf 12416622741) (lf 53332555817045) (lf 3375425)) (node (lf 102814874558611) (lf 1414162721943142426) (lf 108807456308923179341512744) (lf 3391859)) (node (lf 1859747) (lf 12027628456416746422278) (lf 64329148555347) (lf 133051108442136))) (node (node (node (lf 13624500363) (lf 102266795671606) (lf 13624500363) (lf 13624500363)) (lf 12953444525) (lf 5973385299) (lf 3187075)) (node (node (lf 954862087519248530) (lf 16241279066) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107957911) (lf 138553297830044) (lf 3359055)) (node (lf 121506840682645) (lf 68723839311917) (lf 1925227) (lf 3416479)) (node (lf 1876149) (lf 15638077641) (lf 68727329415253) (lf 133051376877596)))) (node (node (node (node (lf 1335435) (lf 16912449566) (lf 1335435) (lf 1335435)) (lf 1384615) (lf 14027432139) (lf 2039929)) (node (node (lf 96216999387275) (lf 15369453626) (lf 96216999387275) (lf 96216999387275)) (lf 63225878470707) (lf 1728663) (lf 3490077)) (node (node (lf 101715094462613) (lf 16644874360) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023577) (lf 827491) (lf 3408225)) (node (lf 35736342749209) (lf 9298023808193998979228) (lf 68726792478765) (lf 9664315408))) (node (node (node (lf 13355901063) (lf 827427) (lf 13355901063) (lf 13355901063)) (lf 102815948431499) (lf 1504246261309030414) (lf 68727329366109)) (node (node (lf 14026940553) (lf 133053792796736) (lf 14026940553) (lf 14026940553)) (lf 8929061900174174208146) (lf 136903761928345) (lf 3359031)) (node (node (lf 50029859676187) (lf 138555109113976) (lf 50029859676187) (lf 50029859676187)) (lf 136901614182553) (lf 127008828350631) (lf 3506539)) (node (lf 106113677861009) (lf 827469) (lf 8855504637150434525356) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 1425475) (lf 5033287691) (lf 5033287691)) (lf 11611234445) (lf 114912656949392) (lf 3129472)) (node (node (lf 12013756563) (lf 15435874382) (lf 12013756563) (lf 12013756563)) (lf 16443154581) (lf 68725718605909) (lf 3506497)) (node (lf 102265051635850) (lf 103366643826842) (lf 132506789404841) (lf 3539315)) (node (lf 827433) (lf 15503777927) (lf 1666395090623021106) (lf 10940022812))) (node (node (node (lf 95117487743115) (lf 12214550582) (lf 95117487743115) (lf 95117487743115)) (lf 11745435793) (lf 7852433429) (lf 3293443)) (node (node (lf 30238650343447) (lf 1876064) (lf 30238650343447) (lf 30238650343447)) (lf 101167352135846) (lf 53332287299617) (lf 3539279)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 1630362445917274154) (lf 3383707)) (node (lf 100617059377319) (lf 1663051) (lf 112434676543674628493180980) (lf 1335326)))) (node (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (lf 1384585) (lf 14832771277) (lf 13872528070710125199448)) (node (node (lf 95667176464522) (lf 133053390143546) (lf 95667176464522) (lf 95667176464522)) (lf 102816619602099) (lf 66526963769429) (lf 3473695)) (node (node (lf 101715631349909) (lf 131956831289446) (lf 101715631349909) (lf 101715631349909)) (lf 106115288719529) (lf 1876195) (lf 3514795)) (node (lf 53330676293663) (lf 11806492703664571351072) (lf 110016824868412175078228012) (lf 15369109520))) (node (node (node (lf 9740205152083657170950) (lf 15704809578) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167055019) (lf 53331750412361) (lf 14020102025498824900668)) (node (node (lf 1812127763) (lf 737347) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 51133398212635) (lf 3522871)) (node (lf 50029859659795) (lf 9150449853405299277976) (lf 127558852591782) (lf 3309933)) (node (lf 105563922038928) (lf 1876169) (lf 13577380161132188991568) (lf 10201186328))) (node (node (node (lf 10403029131) (lf 1425509) (lf 10403029131) (lf 10403029131)) (lf 1941677) (lf 63228026200147) (lf 8658067521)) (node (node (lf 1220629) (lf 16643981390) (lf 1220629) (lf 1220629)) (lf 31339772698647) (lf 53332555702301) (lf 3195205)) (node (lf 85837127663781805736280084) (lf 35738222026805) (lf 136905372803273) (lf 3252619)) (node (lf 1384611) (lf 5973352521) (lf 133605898215603) (lf 105563585773596))) (node (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 16174669969) (lf 14295916693) (lf 3482023)) (node (node (lf 100615582834835) (lf 16241279072) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 12987084341976316379168) (lf 3277139)) (node (lf 18144022454287) (lf 103916399599773) (lf 130307900137643) (lf 3506559)) (node (lf 127005875314855) (lf 50033081278475) (lf 136905641320629) (lf 12885426206)))) (node (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 1400875) (lf 15906480269) (lf 136905641238745)) (node (node (lf 10035389081661512728588) (lf 12885540928) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 133603213615283) (lf 66526963769369) (lf 3227941)) (node (node (lf 7969714099905612644488) (lf 133056611369066) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 1892455) (lf 3342691)) (node (lf 53328528777233) (lf 12953526433) (lf 132507057873069) (lf 133050571571216))) (node (node (node (lf 92919001391241) (lf 16241680498) (lf 92919001391241) (lf 92919001391241)) (lf 8633859947400709554314) (lf 62127843434513) (lf 139104664527037)) (node (node (lf 5570256915) (lf 16107044931) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 1558296054712647706) (lf 3473723)) (node (lf 50031738707987) (lf 32439015923739) (lf 62129454243913) (lf 3457393)) (node (lf 811043) (lf 125358554317000) (lf 16175177961) (lf 15369175064))) (node (node (node (lf 11476787339) (lf 16107552880) (lf 11476787339) (lf 11476787339)) (lf 11745452199) (lf 16309199059) (lf 8657969249)) (node (node (lf 99516339658901) (lf 1876058) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828630) (lf 139103053652125) (lf 3342661)) (node (lf 86322065875085) (lf 68723570860085) (lf 9150666052579048063144) (lf 3187075)) (node (lf 1482921) (lf 14564270279) (lf 133605831098546) (lf 10469769244))) (node (node (node (lf 1171471) (lf 136351656640566) (lf 1171471) (lf 1171471)) (lf 12953395345) (lf 16443416725) (lf 3326217)) (node (node (lf 12282175639) (lf 15436914790) (lf 12282175639) (lf 12282175639)) (lf 35737953558553) (lf 63229100089443) (lf 3391835)) (node (lf 1288047087694561294) (lf 139101174472885) (lf 129758144315562) (lf 9663922192)) (node (lf 127005875298439) (lf 13691871370) (lf 139104933028053) (lf 786462))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148a498c43b0851 0xefa499c3a30752 0x1dbc348493587ca 0x5ec49cc6c7126f) (w 0x23c429e88f89277 0x24fe24f87c0927b 0x1dbc36349418a7a 0x251649c83989287)) (q (w 0x249c47a849f0f89 0x252609e817a928f 0x23a44068899032e 0x1b4633d86d09297) (w 0x24fc478494d8736 0x19e436749199232 0xd3a49fc6990736 0x1d743ad494f8252))) (q (q (w 0x18644a9c6cb12a3 0xf9425849558736 0x2566283853092af 0x1c424adc4a9077d) (w 0x13e43adc75b0eba 0x13e24afc61b12bb 0x14f42de4961832e 0x259629e861692c7)) (q (w 0x193a4b3c9370e19 0x1c324b4c67d0eda 0x1dbc3b6496b8ede 0x25be327870d12db) (w 0x1dbc35c497189f2 0x245c22287988d73 0x2024222877e92e7 0x1b7438586a092eb)))) (q (q (q (w 0x13e24bbc3b103aa 0x19dc3914979834e 0xbc24bec52912f7 0x25b43ac497f8422) (w 0x25944c0c64f12db 0x261611b834c9307 0x15924c3c2f705e1 0x1dbc39d49898426)) (q (w 0x263621083be9317 0x1cd24c7c67b0d35 0xec42cb86d90eae 0x264611b82648b2f) (w 0x3ee07d81f905e5 0x1f924c9c2a50699 0x193a4cac8e5099a 0x19ec3bc49978eee))) (q (q (w 0x1a6e34d89998c9e 0x266e3f882370fe9 0xbd24cec0e905e1 0x5f24cfc52903d6) (w 0x268e0cb89a1827a 0x26960cb81930f25 0x13e44d3c6150b79 0x1b1c386873b0736)) (q (w 0x71415480129353 0x26b618082dc9357 0x18324d7c35d0729 0x3bc0bf49b18592) (w 0xaf415549b38322 0x9341288646936b 0x26e635c86c6936f 0x170a4ddc1ab1145))))) (q (q (q (q (w 0x7ec29949bd8b36 0x21a4454854b137f 0x270645888ad109a 0x17724e1c4ab0c51) (w 0x24e40bf49c58be6 0xdbc44d49398732 0xc8c0f449c79166 0xe141bd88829393)) (q (w 0x1d9c38749c7938e 0x19f43b149cb8eca 0x1fdc1c2880e939b 0x274638b8714939f) (w 0x275627b89d38d9e 0x1bb2375c7410dd5 0x19d435846ed8e2e 0x1ac64b384f68ceb))) (q (q (w 0x275e3b287670d91 0x1c344ecc76f0df9 0x277633c86c093b7 0x1c1235dc7670d75) (w 0x198c44549dd93ba 0x195c47d49df9106 0x20a6414801293c3 0xe624f1c9d90ec5)) (q (w 0x211c00949e593aa 0x207e40f801293cf 0x4a4f4c82d0025 0x1dcc327481b9036) (w 0x26664cc86b68ee7 0x27224f5c2570c95 0x12944ad49c98652 0x53c006814c92b7)))) (q (q (q (w 0x53e3b786ae829b 0xa241a149ed8d8e 0x146c28e864493df 0x27ce33a869493e3) (w 0xbd240bc8170025 0x1d9c3b249f583f6 0x19e633c869893ef 0x23e234cc4ab0c4d)) (q (w 0x27e643888a30602 0x21944fdc26703d1 0x21924fec913108e 0xec24fec9fd04da) (w 0x7141a649ff8daa 0x14743234a018386 0x28044e48a038a36 0x244c42381e89403))) (q (q (w 0x75433986a2908f 0x1a8e02e82648ce7 0xd3406782e50026 0x189a502c22906a2) (w 0x9b44fd4a078be6 0xdb4125834c93f7 0x282e28e85da9413 0x18c1a64a0d8a2e)) (q (w 0xe62508c34f141f 0x8dc2bf4a1393a6 0x285e2f985da942b 0x1b9a50cc5070af5) (w 0x28763868a1b8ede 0x22c250fc7670dfd 0x24a2510c6570ca2 0x24a2511c91b0a96)))))) (q (q (q (q (q (w 0x188a512c86504ea 0x19844584a278be6 0x1bac34b4a298cb2 0x2022516c42f1457) (w 0x1ffc402865f0a96 0x195432888f8945f 0x1ffc32d880c9463 0x196432f88f89467)) (q (w 0x228c32d88b0946b 0x198c32e88f8946f 0x27ec42a4a37946e 0x7a2416c82d11de) (w 0x189c31482cd0432 0x7141774a3984a6 0xafc1774a3b8382 0x27ee51d81fb13f6))) (q (q (w 0x99251dc1fb0a6d 0xd6c3f54a3d83f6 0x250c3b64a3f86ba 0xda4520c64f0732) (w 0x291611a82649487 0xd42523c93f02fd 0x4a351c2350d46 0x20940094a499026)) (q (w 0x202c27f8806904b 0x293616080e69497 0x293e3ef812f11b5 0x294628b851d0bb1) (w 0x5fa102c1c10409 0x196c4934a538d36 0x189252aca3511ea 0x1cfa52bc5190a3a)))) (q (q (q (w 0x134446d4a598cee 0x15fa52dc7df11f6 0x1ca252ec24d04b6 0x1d743a44a5f8ede) (w 0x29863b787448e93 0x1ca61cb89430e51 0x250e31c89d7072d 0x16c23a2c9cd0e89)) (q (w 0xb141a749cd8a36 0x26e41a149d7857a 0x1992531c3971373 0x1434e8a658ebe) (w 0x179430d4a6783aa 0x29a624f861a8bcb 0x1d1a535c355069d 0x199400247478ece))) (q (q (w 0x27dc39e46658cce 0x99412582408ccf 0x7040e182648483 0xc043e442418482) (w 0x704101473d85fe 0x2124180884c8407 0x29be18287a694db 0x1b0a538c5871011)) (q (w 0x178c31c467b8cf6 0x29a61828a688d87 0x142e0e385170a15 0x1aca539c35d113d) (w 0x1942c146b38cee 0x1842c14a7580c6 0xc041cd405f80be 0x29e62cd857a94ef))))) (q (q (q (q (w 0x16f4373c98b0dcd 0x19de33b86cc9317 0x7ac53dc21f04c9 0x19de33b873e94fb) (w 0x29fe2f083550c91 0x1912540c4450b79 0xc043fb4a838b36 0x2a1e23d8608950b)) (q (w 0x1912544c7410e59 0x1912545c64b059a 0x94c3254a8d84ae 0x1c8a548c257151f) (w 0xdfc32446b38d66 0x2a4e14783428e47 0x192a395c7670e55 0x19ec1a04a958b0a))) (q (q (w 0x2a662a685c2952f 0x192a54dc5850b85 0x1d7c37a4a9d88fa 0x178c46c46f58daa) (w 0x2a861b88648953f 0x22c2551c5870c75 0x161c2dd4aa5860a 0x1c863ae8720954f)) (q (w 0x158a3aec479077d 0xe2a2b1c5c30432 0x77419b4aa984a6 0x2ab62bf88aa9557) (w 0x182a557c473077d 0x2ac631186290592 0x2ace45484ff1155 0x2ad629d85e10c45)))) (q (q (q (w 0x158255bc2bd0661 0x2ae631186270436 0x99255dc2190c51 0x2a242b74abd8472) (w 0xbc41088204957f 0x4a561c2f51583 0x1d8c31d47ab8f56 0x299436a467d8cfa)) (q (w 0x299a532c3b1000a 0x1832146c28b051a 0x4a533c641059a 0x85419a41d783ae) (w 0x13f42ed43358742 0x2b1e1528352958b 0x192a564c36d06a1 0x11ec3224acb86aa))) (q (q (w 0x142628b8508959b 0x10e0f08043077d 0x2b3e32a86631165 0x139a568ca1309e9) (w 0x13e2272c4e50772 0x1c5c3a144e7888a 0x2b5615282f495a7 0xb14118821103d1)) (q (w 0xd3c1a982f105ea 0x11f42ec4ad7854a 0x26e64dc839895b3 0x2b6e2ae84a70c45) (w 0x2b76311821b0c4d 0x4a56fc64910c9 0x13d2570c1010206 0x177a571c17b12ce))))))) (q (q (q (q (q (q (w 0xa641784ae5854a 0x2ba63b3869295cf 0x186a575c66311e9 0x178c4b6c64f12da) (w 0x2bbe4b784f495db 0x12ec578ca1f0ee1 0x19542658af38c9e 0xfc41fb8a6495eb)) (q (w 0x2be628385d895ef 0x27ce16f89f302fd 0x1914162825b03d1 0xe5a57dc62715ba) (w 0x16c257ec65706d2 0x198432745b18836 0x15c419f85ce95ff 0x12ec33e86fc9603))) (q (q (w 0x10b450e84f08cfb 0x161c2b54b038876 0x2c1e0d583a0960b 0x252437fcae90dfd) (w 0xe6a574c13d0982 0x4bc2604b09861e 0x95c2d84b0b87ea 0x1d0438145b18b86)) (q (w 0x15c425d872d161b 0x8ac0f4472d87ea 0x2c3e0fe81f30026 0x2c4616182cd0699) (w 0x259e0be896709f1 0x5ea589c087087a 0x257430e4b15825a 0x13024aec53d093e)))) (q (q (q (w 0x83c1324b178996 0x2c6e4ed84f49633 0x1c142e487170e99 0x19c436286e48e9b) (w 0x1c521fdc00507f6 0xa942ed46e595a6 0x14fc22185b695a7 0x2c7e2a285b8963b)) (q (w 0x1592590c5a30c19 0x17d40f48b238b3e 0x189c5914b258bfa 0x11c414d82e503d2) (w 0xefc59285d90bb6 0x2c342614b238426 0x212c2db813d0e7e 0x1fc442a8ad70876))) (q (q (w 0x21644098455091e 0x2c840f44b0d90a6 0x2c342ec85df0586 0x154442f88630cb2) (w 0x80459183b50a9a 0x14c429c853b0426 0x161428388591026 0x29b40c18396961b)) (q (w 0xdbc0b68355109a 0x212c3e88ad706a2 0x1bf458b813d025e 0x1d8c3b3876f0d92) (w 0x196c26586350eca 0x11fc23e886310ca 0xefc2f085f50bf2 0x12443f885d910aa))))) (q (q (q (q (w 0x214c586848d0796 0x16c032858510a2 0x160c2bd83ef07fa 0x1bf628388591026) (w 0x177c11d85fd0555 0x204c28386fd0bb2 0x12943d64b0d801a 0x2c8607480ef0926)) (q (w 0x1c5c14486b505bd 0x42c23d86870bba 0x41424f83050926 0x21243f88b210f5a) (w 0x1a1e14485dc8217 0xa140f4837f0b65 0x7a235ac3a114ba 0x15d42fe806900de))) (q (q (w 0xb7a037c5df0bba 0x1bc14489999332 0x1e1401f86b514da 0x2164409807f010e) (w 0x44452988490772 0x3408584a50926 0x1fc4590803510a2 0xd64248b0d07a2)) (q (w 0x1eb4037c03f0d69 0x65c0c88785109a 0x1fc401a8183032a 0x21541dc88591026) (w 0x13e450e8428806b 0x4463ba864e8217 0x95c4e447418e82 0xb2415e85dc8eeb)))) (q (q (q (w 0x13d426687d09393 0x1a43c2870d00da 0x1abc03f80870ede 0x15d414482df13e6) (w 0x11ec0c885d90bba 0x3bc2498855092a 0x1a1e2f086868d5f 0x343f881050d5d)) (q (w 0x1abe42487ad060a 0xd543b7868b02ad 0xaac0bd83510d22 0x177409784cd0aea) (w 0x38c23f87d10bb2 0x1a2e40980d701c2 0x62c09380e10fa1 0x1a6c0bd46918306))) (q (q (w 0x2c963e8812f1647 0x1a4434581270352 0x2c42e0844c8d17 0x177414489f2889b) (w 0x5b4226847d00fe 0x65c59283b900da 0x43c0898775109a 0x2164409868b05ee)) (q (w 0x43e42a8849001a 0x129424981150069 0xf4442888530d5e 0x6545294035961a) (w 0xd40878785010e 0x1fc442a84931642 0x214c3578849094a 0xd64288b0d07a2)))))) (q (q (q (q (q (w 0x294a087c59b10c9 0xa144264113810e 0x1a2e2518492822b 0x2ae415e859f03d1) (w 0x7a2357c62715ba 0x1aba4f9c84d0656 0x1abe2fa85dd0946 0x217a592c8591026)) (q (w 0x1964328810f821e 0x2c944318035164f 0xd4c4254035961a 0x197c32a810e964b) (w 0x2ca621d85b6821f 0x1eb4226877500dd 0x65c0c88785109a 0x1a6c0bd8183032a))) (q (q (w 0x204c3f888551642 0x1fc2037c3b910b2 0x1bc424444d8322 0xd402e80570252) (w 0x218a01acb0d07a2 0x2c3401a8b270d5e 0x1aba01ac8591026 0x1a2037c5f515f2)) (q (w 0x1e1403f87d100da 0x2bbc589817d099a 0x176409e869b0aea 0x124c56b847b1096) (w 0x214c3f888591026 0x2b1a357c85110aa 0x12543574ad78476 0x4f40bd80e90926)))) (q (q (q (w 0x2b5c34d87f11096 0x129424946af90a6 0x64456bc7ad01fe 0x1fc401a83d10d5e) (w 0x153c29946af90aa 0x17e40f485b303ee 0x1bf42ec82330bfa 0xee442c88130a0e)) (q (w 0x2c3621b84f88dfb 0x1b7c3b783b10e1a 0x2bbc362876d0992 0x3ac00286710c9e) (w 0x125425287ad01da 0x204442780e90926 0x21443f8846510ae 0x13d2595c85510a6))) (q (q (w 0x2cac5914b2d893e 0x2b5a595c1290fe2 0xf443578b2b089a 0xd437e804710aa) (w 0x13e421d885e806b 0x1dbc432870d0b36 0x193c577876d0996 0x43e08788548d5f)) (q (w 0x1dc43274035806a 0x2b5e3b287670dfb 0x5cc3e84b2b8c6e 0x18d431b84d106aa) (w 0x193c3b6876f0ec6 0x11f44318865164e 0x17842fa85f908fe 0x1942b988530bb2))))) (q (q (q (q (w 0xd62c2803500b6 0x1be409885900dd 0x26ac2ef857506a5 0x129407c84928ae7) (w 0x212c0948572965f 0x1eb40c8894902f6 0x2154590869b165e 0x4c3f883d110a6)) (q (w 0x25222b9c813006a 0x1c3c27a4b218d36 0x26ac128823c965f 0x124a598c5df0b06) (w 0x11ec5708b3387a2 0x15cc42482a70bba 0x4c5988507021e 0xd41ff8813006a))) (q (q (w 0xdec3e840358772 0x132c26688650ae7 0x2b7e2658adf1663 0x132c59acad70c69) (w 0x2cde2f085f910ca 0x7d459cc31d05e5 0x2cf62658aee9677 0x1ad659d83190d69)) (q (w 0x2c1a56fc4c515bd 0x1ad44264b3f86de 0x6540cb87ad0f0a 0x1fc442c81830322) (w 0x204c0038ae110aa 0x2d0635788528d6b 0xbd414d825703d1 0x124c3d680311676)))) (q (q (q (w 0x1ad45a08495093e 0xee442c881315c2 0x21544288035000e 0xe43ba86908d6b) (w 0x1eb43c2884d094a 0x204c0c88195032e 0x129642a87f110b2 0x1a463b287670ee1)) (q (w 0x1e142cf828303d1 0x13dc21d843d10be 0x21644098adf053e 0x26d407181228ecb) (w 0x1c5c38a87650556 0x9459b85dd132e 0x127c3d680fd0926 0x1ad425286af092a))) (q (q (w 0x1614409885310aa 0x38e42880350012 0x1eb2252c6df0761 0xe1458346af8242) (w 0x1bc07188628d6b 0x1bc1dc83fe80df 0xd60878035000e 0x13c2037c0ff0f59)) (q (w 0x18ea071c76d12d6 0x26aa087c64f0d22 0x3411e46918476 0x19ec3bc46df8556) (w 0x1dc632783470ecb 0x1dd638c86d115f9 0x213235bc6d30d6d 0x69457746d39612)))))))) (q (q (q (q (q (q (q (w 0x2b7e15e862692d7 0x13c2570c3630685 0x1fc259bc5b70dca 0x1d0439f4b3b832e) (w 0x212a3a0c5b70e7f 0xc7c3144b41869a 0x2d162f08b349687 0x2d1e43286530bb2)) (q (w 0x1ddc15e8aff13e5 0x1c5429d87170c4a 0x2ae424a84f1166e 0x1dde42f88591026) (w 0x27ce431853d0e81 0x174c428843b0eee 0x216c42f8653168e 0x16942c288650996))) (q (q (w 0xd41df85a10b3a 0x2d142ee477790b2 0x194c2c284cb0eee 0x1684432859d10be) (w 0x1dde42c8035077e 0xbbc178802d0409 0x214c3bb885495ff 0x2cde21d8b368eef)) (q (w 0xc40fb86910dbd 0x18342a985310a66 0x177c2c182c303d2 0x16943bb85070bb2) (w 0xd41df84130b42 0x13da01ac8591026 0xd745a046df93b6 0x1d7c36a477786aa)))) (q (q (q (w 0x27ca36ac3b10e36 0x2b5c31a85e11572 0x10ec2d088650996 0x120c4288853077e) (w 0xd42c2885908be 0x1c6e42f865f10b6 0x1d4a4f9c5e11571 0xec42f786dd0e16)) (q (w 0x185c30e84410572 0x1cec3ac8b1d0b6e 0x148a5a0c53d0cbe 0x2d1e27e8b458a7a) (w 0x21525a4c21505e5 0xa143c2471b8e36 0x65c0ca8b4b909a 0x2d3e22f83be969b))) (q (q (w 0x216438d8b518b3a 0x334178471b806a 0x14cc1088628819b 0x16940f44b538aa6) (w 0x2d5623a85f7077e 0x2d5e2838b530c4e 0x14c4428853b166d 0x7dc2994b37891a)) (q (w 0x19225adc55316b3 0xefc238847315f6 0xec257dc5a10be6 0x2d4c5aa46d98db2) (w 0xd424a871b0a0e 0x2cda5aac81310b2 0x217c38d85070b0a 0xd457d88650996))))) (q (q (q (q (w 0x2d3a59bc81310b2 0x176c15e81e90b4a 0x12545aa8b5316ae 0xd438d8507166e) (w 0x214c42a881310b2 0x16dc3338634966f 0x14c44c48538969f 0x262424680349313)) (q (w 0x216438d8507166e 0x2cde166834e8e37 0x1c6a5aac54b0c45 0x1c6e01a885916a2) (w 0x2bec432865510a9 0x204c38d8b2710c6 0x191201ac03510b2 0x28e4583471b8be6))) (q (q (w 0x1eb43e8884d065a 0x12540c8818b032e 0x1dbc38684f109ee 0x204c265864f0eda) (w 0x62c5774a3990b2 0x13143e8849515f7 0x17cc38d84df1572 0x214c21d8a3910ca)) (q (w 0xd442a87f110a2 0x2c9e42f8859077e 0x1e125a8c65f10a9 0xe40584b57834e) (w 0x2d7610985608163 0xa6c2ee4b5f8c52 0x4f42604b618bee 0x217c5a88b2696c7)))) (q (q (q (w 0x1b7636e83b0964f 0x1c5438b87430b79 0x2d4627e85d88e2b 0x17642ef82c30c19) (w 0x2d9e39d85bc96cb 0x1db6327876d0ede 0x217c21d853d0cb2 0x2154428876f90b6)) (q (w 0x193a593cb2710c6 0x15640f440e381c6 0x105c15f8a5d0b86 0x1c6c2ee86470822) (w 0x2d345774b698be6 0x2da443284cb0caa 0x216401a83bf164e 0x13da5b5c7f11026))) (q (q (w 0x2876043842d143a 0xfbc5b6c43d032a 0x92c13e857f0f0a 0x204c2e1855903d2) (w 0x2b7c2ee4b6f90b2 0x10cc5b785f715bf 0x1fc45b584951472 0x2da443284cb0caa)) (q (w 0x216401a83bf164e 0x2da642a88511026 0x132c5b5c96f09ed 0x2dce431865b16e3) (w 0x4f409785731095 0x2dd634d817c8ae7 0x2dcc432864b0ae6 0x196c3f88195010e)))))) (q (q (q (q (q (w 0x214442a878510c6 0x158c21984170892 0x21641df803516d2 0x1bd41d84b27964e) (w 0x2c9e59388528deb 0x193a382c7170e09 0x10cc51c47658eca 0x2ae401a84cb16de)) (q (w 0xaf43f8885510b2 0x17d42ee84a30c4e 0x1a2a5b4c851164e 0x2ba400380e907a2) (w 0xfbc1ff884d0342 0x29741c187d11096 0x191c26284dd06f2 0x21541dc80350e36))) (q (q (w 0x189c15e81e90fe2 0x17d42518add0bba 0x1a2e42c8813164e 0x1a2c432865516d1) (w 0x217a345c85310aa 0x12025b4c85b1306 0x1dd427a4b6f81c2 0x2dce03383fe8eeb)) (q (w 0xd0a5bbc57b0af2 0xc3c03747658eca 0x2152037c84d14da 0x19144324b798cb6) (w 0x2df626284cb16f7 0x216c5bfc53d0ed9 0x2e0e42f843b1703 0x2e161e080e90925)))) (q (q (q (w 0x219432284c516d5 0x158c2198b4d16e2 0x218c5bc88590ede 0x10cc5b8476f8fe2) (w 0x21945c18563169a 0x2144429876f0bf2 0x218c5bc88550fe2 0xd442c8b270d16)) (q (w 0xd0614483408d17 0x1dbe3278af1097d 0xdbc1a74af18266 0x2de65a687f0964f) (w 0x2e0e1a4824d0479 0x15e450c83b916e5 0x2dce34580350a0e 0x204c2a9824b03d1))) (q (q (w 0x8025c3c2c310b2 0x121c0098b53054e 0x2e1c29885330062 0x2e0c2ec864b16ca) (w 0x204c50c85df00ce 0x21645b983bf0822 0x1a2c01a85070af2 0x204e2a585c28d17)) (q (w 0xbba5b9c08702f9 0x5f25c1c2f1005a 0xffa516c087145a 0xc6c3134b8780ca) (w 0x29360638a4c9713 0xaba284c1c70a11 0x70410042af838a 0x182628e86088403))))) (q (q (q (q (w 0x1432305c51d0c15 0x714156450d838e 0x8f60e1823c855b 0x81a11fc1c3047d) (w 0x147430342078382 0xaae0e282aa8c0f 0x18324d8c51d1361 0x146c2d7460d8a3a)) (q (w 0x157e28c855e8b5f 0x15922b0c5190ac1 0x146c2d945658a32 0x16b628d85ac8b67) (w 0x2a1a4dac1c51369 0x11f45334a878a3a 0x2bae3308aea94cf 0x2592113c1bb044d))) (q (q (w 0x14442a349658cb2 0x17be28a85ee8a8f 0xf224b0c66312c1 0x14442a443c98746) (w 0x17c628a85f08a93 0xa522f6c5150bd9 0x6f41494295837a 0x166628985988527)) (q (w 0x116a2cac5130b29 0xe9c22e445b874e 0x8960dd822488bb 0x140a1e3c3a3078d) (w 0x6fc2804503837e 0x14160df85048a03 0x29a2517ca2f1465 0x197c2734a698cb6)))) (q (q (q (w 0x27ee1ce89fa89cf 0x2c3a581c65f1605 0xe941fd4b0f8386 0x2bde1d28af687f7) (w 0x2812568c66315a1 0x195c5214a0583b2 0x257632d895c9487 0x124d4c65d1351)) (q (w 0x19c4002466f8cde 0x19a633480048ce3 0x12335c66b0009 0x1a740ea40058cda) (w 0x1a7634f81d48cdb 0xec20eac6a103a9 0x1b6c1d8469f8dae 0x193e3bc864e8763))) (q (q (w 0x1a3a346c7670d19 0x1d7c352468f8e2e 0x19a63b086688d43 0x19aa34fc7610d3d) (w 0x1d5c34e466b8eae 0x1a963ab86d88d3b 0xec2002c7390009 0x1c2c33743b18e72)) (q (w 0x1b5e38586dc8cdf 0x1aa233fc6c50cfd 0x1b1433846a98d8a 0x7060e080128ce3) (w 0x4a0edc1db0025 0x70c00941c7838e 0x7160e280128387 0x4a0ecc1d90025))))))) (q (q (q (q (q (q (w 0x1fbc00946c59042 0x1b6e41980128db3 0x4a36ec83f0025 0x1f3c009470b9076) (w 0x1ce642180128e2f 0x4a3abc8370025 0x2c0f440138f06 0x3e00781e88017)) (q (w 0x140a008c01103d1 0xea428041e98752 0x140e1d485048a03 0x14020f4c50f03d1) (w 0x143c28145018a1e 0x141628b850c8a07 0x26ba286c51d14cd 0xdc4500475f8cae))) (q (q (w 0x1d9e0ca8b128ec3 0x2dc23bcc6551679 0x287c37447838caa 0x1f3e12b89cc8dd3) (w 0x4cc57047ef8ac6 0x20ce17389b49043 0x16e241bc5090bb1 0xf4241dc11114b2)) (q (w 0x2c0e2483f8056 0xd6c1cb4843801e 0x273609987d0935f 0x2bca500ca1f0df9) (w 0x169c2b14a6787ea 0xd3c031814a95c3 0xd3c126823e95e7 0x25a4363423f86a6)))) (q (q (q (w 0x2cf636883989627 0x16ea39fc73f0b75 0x1bfc0be4b718cee 0x1ab633786ac9717) (w 0x177a56cc47315b1 0x5f25c6c5db08ea 0x1f3c2e14b8f9456 0x2e4654481108f9f)) (q (w 0x2e4e42e885f160a 0x19245cac25b0b5d 0x2e661b38672972f 0x4cc31d89e30981) (w 0x26225cdc36309a2 0x13445854b9d8782 0x2e8622a8b50973f 0x2c2a5d1c4fd0ad5))) (q (q (w 0x2dc41cc4ba59402 0x2e9e589839a96e3 0x18725d4c6c70731 0x170c29d839b12a6) (w 0x440058a489757 0xc8c13d8bad801e 0x2ebe42c83a10652 0xa245d8c4550bb9)) (q (w 0xbc40fb83369767 0x2e3c2164bb595aa 0x2b125c7c087087e 0x161c0874ac58512) (w 0x2ede0c68b8e821f 0x261a2d8c54b0b61 0x161c39f49878512 0x29261e78a489773))))) (q (q (q (q (w 0x2eee04283c5085d 0x13045dec45915ed 0xf042144bbf897e 0x2f0e2c286349783) (w 0x18e25e2c6d1072d 0xfd433e4bc795ae 0xcac5d6467d8b0e 0xe5a5e4c859064a)) (q (w 0x15a431a4bcb9626 0x15a64fb84bb0b92 0x19243e8847f02dd 0x2f360948573025e) (w 0x19225e7c5850b75 0x9442d94bd186f6 0x1aba5eac58317a7 0x213417b806f061e))) (q (q (w 0x2676144899c8d5f 0x2dda393c6d70e4d 0x1b5c39b4bd78b36 0x1fc25ecc2490b2a) (w 0x1a6c5b94bdb9646 0x164c2c8897697bb 0x2f862c385b697bf 0x2eb2410c67b1041)) (q (w 0x191432485a3058a 0x21642ff8add0c4e 0x2e5e5cb864497c7 0x17843134be58bfe) (w 0x2fa631c82f717cf 0x16f25f5c35d1481 0x12fa5f6c39b0cee 0x2dea5f7c12f09a2)))) (q (q (q (w 0x192a5bdc5e10bc6 0xb343044bf1859a 0x1d363a684ba97e7 0x170a5fac319160d) (w 0x1c044a886170a76 0x2fcc32547018976 0xd45ca4bf38c8a 0x17e42628b7d0c92)) (q (w 0x38c5cac859077e 0x2fde42f843b10c2 0x6c34f86e10791 0x185c498842d0a86) (w 0x1dcc4cb89510dda 0x215c2638bf98876 0x147c201885f109e 0x214c1fa886316d2))) (q (q (w 0xf241d5845c97f7 0x2fc33886e30df2 0x12ec260801b0096 0x1c3450d89d91262) (w 0xfd45fd84f11606 0x217c21d8811109e 0x2da428f885317ee 0xff452443ab90c6)) (q (w 0x141c23085791312 0xeac42e80350d16 0x2184431885916d2 0xeae428885317ee) (w 0x1cec2788bcf16f9 0x10ec4cb896913a2 0x15cc3f84a4990be 0x10442bc4b038982)))))) (q (q (q (q (q (w 0xeac2f08a4897ef 0xe621d5c85310a2 0x2d5e2e1844916ae 0x2fee1aa8385109a) (w 0x15ea5fec4330b85 0x17445988389047a 0x13345be864b0fa2 0x103c3804bff898a)) (q (w 0x91c2cc470187de 0x30062b885998ad6 0x13142d38bfb0c95 0x2e8a5fdc4cd0fa2) (w 0x117c5be85d90b0a 0x21645fd83bf0bf2 0x13f42fc85d89747 0x16142d3856b077e))) (q (q (w 0x13c422a84330b86 0x185c29d8ba30976 0x254450f872b13a2 0x1dcc37e89970da2) (w 0x2e8e1fa88590c9e 0x1b3c3c289d112f1 0x25e62e18b570892 0x25e25abc8591759)) (q (w 0x2d5c2a785c30866 0xd541c28389109a 0x169c5be864b0bf6 0x25e626687d1098a) (w 0x1cc40d2830f1789 0x3842b5884d0f5a 0x16141aa838509fa 0x2df432485d90902)))) (q (q (q (w 0x25e41df85f908be 0x216426284cd0fa2 0x12060d08ad081c3 0x94c5ab837f109a) (w 0xd542e187d10a9e 0x1914323841709be 0x276458147318b4e 0x2d5a581c4f10e1a)) (q (w 0x10cc2e1854f04a6 0x1172581c6471606 0x10dc21a86f58dea 0x12ec26084f1017e) (w 0x15ac397870513a2 0x2e8c4304bad8b0a 0x17441fe85789747 0x2a0a5e2cb7d17fe))) (q (q (w 0x141c2e88563082e 0x2ffc380857897ff 0x115422f83bf178a 0x2e8c42e80350d16) (w 0x1c06430886310b2 0xfd422f80e1106d 0x2a0c2d3885d077e 0x20de42c84c516fa)) (q (w 0x1cc432284170ac5 0x214441b88590b4e 0xafc5814ba390c6 0x14241fa8bad0c8e) (w 0x17642ee885d09fa 0xefc232845f0d16 0x1c042f088371746 0x213c42b88590756))))) (q (q (q (q (w 0x2194429885110c6 0x2cc432543ab90c2 0x6c1e44701898a 0x10ec2168931106f) (w 0x2cc621d85ba9607 0x1aba5d1c9690e76 0x192c23f896d070a 0x2dee5be8bf316f6)) (q (w 0x218c2e28ba30b0a 0x2eb626687d1098a 0x10dc026808b14c9 0x14c41e084290862) (w 0x11642e386170a76 0x216c3f88bcd0986 0x15ac2b783bf09fe 0x215c42c85850b4e))) (q (q (w 0x14141fa8811109e 0x2dea5ffc5c50ace 0x1f4426288630b8a 0x2ffc42e4b7b899a) (w 0x1bb45bd8c038b36 0x265c4a88a1f0e56 0x131443187730dfa 0x2eb442f84c70992)) (q (w 0x13c25bdc85110aa 0x10ec0714bad93a2 0x185c106854681c7 0x254427f85c712da) (w 0x1c9439a8c010ee6 0x299c22b869f0d4a 0x151e37e872b07ea 0x1c9642f8b7915dd)))) (q (q (q (w 0x214442a8b7b01c6 0x13fc2b54b7b90ca 0x16142cd885d07ea 0x21545bd83aa980b) (w 0xe5c42643ab90a6 0xd541c286af16f7 0x2df45f9864b08fe 0x13343e884c510c6)) (q (w 0x10a427f8836980f 0x21741fa856b085a 0x16145d1885f0b36 0x1b4439586ed180e) (w 0x171432786fd132e 0x13ac274869f0dc2 0x126c42788570992 0x1b8a604c863092e))) (q (q (w 0x144605c01b0ce2 0x24c42168b0308b2 0xfd4533856f0982 0x1bb437e872b143e) (w 0x302a606c43b132e 0x10b458184590096 0x10ec25d84c11262 0x10bc00e81809817)) (q (w 0x12e457b87f10116 0x1c7428085c908b2 0x303460583f10dae 0x215c2db86110a7a) (w 0x125c24d8811109e 0x1dcc3a4864f131e 0x265c37686fd143e 0x7621d89690e76))))))))) (q (q (q (q (q (q (q (q (w 0x12e626e84df077d 0x21341c28c0d8c96 0x21640c581970fa2 0x1614608c7f1181f) (w 0x274421d84f7003a 0x13743e84c13932e 0x1fc45e6cb0b179a 0xefc42e83f50982)) (q (w 0x305642c85a70b36 0xd5435782cf0c8d 0x2d5c42683990736 0x1e14141828504fa) (w 0x3044357c4f7087a 0x2144609885f182a 0x1bf450f864f0da2 0x258a609c99713a2))) (q (q (w 0x30343e84c158876 0x1fc442c812f0ae6 0x302460945738982 0x3026431885310a2) (w 0x10b427b81770fe1 0x287c37689d10982 0x30361fa86fd132e 0x304e21d803510ba)) (q (w 0x265c4e88c1109ed 0x15e41f784ba982f 0x1a2c28384551833 0x10ec6098c169837) (w 0x2f342604c1d90a6 0x1fc42b5872f0e0a 0x17e422f85d909fa 0x169c42e83bf07ea)))) (q (q (q (w 0x2f3642c8585006a 0x1b444e884ef0d5d 0x2f343278997182e 0x214460e885f10a2) (w 0x3024430886310a6 0x14842db4bcd90ca 0x1cec2b58b031262 0x265c4b4872b0dda)) (q (w 0x21741fa8b038dfa 0x307624d8585006a 0x2e545e2cbc50d15 0xc240ea4b9590c2) (w 0x2c0c368858b072e 0x2e5442e83f50c9e 0xe245ab884d0412 0x192c2fd8355070a))) (q (q (w 0x204442f8c1d16fa 0x13a427584c510c2 0x1a7c37084cd0fa2 0x213c42b84c90dae) (w 0x2dba2c5c49b092e 0x2f12581c5f908be 0x8740924b6f8b4e 0xe5c17b8bfb00de)) (q (w 0x2df42fd8b5706aa 0x192c1c2884d0712 0x13343e884c50b4e 0x162c58183bf1626) (w 0x131427584cd0fa2 0x1eb46048861179a 0x215442c83ab093e 0x2194429885110c6))))) (q (q (q (q (w 0x215424a80e28757 0x2e8c42a458b90be 0x2fca581c85110be 0x2c0c2c28b7d08f6) (w 0x2c0e26288550b8a 0x29245a085e117f1 0x217c427885712d2 0x161401a885d07ea)) (q (w 0x2862589c86110c6 0x12dc42e8345043e 0x193c5fc867b07ea 0x131c264884f10ae) (w 0xfd40854b418a3e 0x2ce60fb8b388217 0x17841aa8b4116d1 0x1c045be864b1096))) (q (q (w 0x131c58188611626 0x217c2c584c50992 0x2194428886310aa 0x10d45ff458b892a) (w 0x27444a8872b09e2 0x1dcc37e86ed0e0a 0x21742328479132e 0x21642d3859b077e)) (q (w 0x2c0e431849510ca 0x1f44589c3870c8d 0x213430b81a10bc2 0x9f4142853b16ae) (w 0x10f43c285c30506 0x27444a884f10866 0x21944cb877315de 0x2b3623c8acc9683)))) (q (q (q (w 0x218c42a8b031681 0x2d442b54b03892a 0x11c41fa86fd0e56 0x169c42e83bf0bf2) (w 0x2d4642c8585006a 0x2da642c8c1b0ac5 0x2d5a5cacc1115dd 0x12545ca4ba384fa)) (q (w 0x2154581886116a2 0xeac2c5886510a2 0x1cac6014b0390a6 0x1bf4376870512a2) (w 0x2fca5a8c9970ee6 0x218c2e28b51159a 0x1ca42b54b51892a 0x1eb427e81a5061e))) (q (q (w 0x213442c895b0bb2 0x11c43248355070a 0x21741df83f50bf2 0x21642c280350b4e) (w 0x2184429885110c6 0x8841a0472990ca 0x150436b81d505e2 0x29b4184806f0c2e)) (q (w 0x25b433d895105ee 0x216c42e864f0ee6 0x25e45b7884d0412 0xd541c4838516ae) (w 0x212c2f085fb077e 0x1c045be8acd0c96 0x1f445a888610e52 0x131426484c7099a)))))) (q (q (q (q (q (w 0xeac24a858b1606 0x2044427885710b2 0x214c428886310aa 0x2c04261422190ca) (w 0x10a437088368613 0x126c274869f085a 0xeae0d287ac8683 0x13c421b84350a8d)) (q (w 0x151e0d283968a83 0x21842c5c5e31669 0x16f2394c585006a 0x14f42804b018a8a) (w 0xacc15b85cb0c32 0x1b5c38e8b0103aa 0x18d431c85930b22 0x27dc52c849b092e))) (q (q (w 0x444071874912a2 0x10ec2f187730dfa 0x164e4b1885a8567 0x44450f8a591836) (w 0x2184394843b0dfa 0x2044265885f0566 0x1ca642e8857109e 0x218a581c48d1311)) (q (w 0x161c31a47298e52 0x27dc26585e30566 0x218c11082b38dfa 0x2d4642b884f1022) (w 0x1eb40d589a91099 0x13e4266849f0fa2 0x18225b7c18309ee 0xe1458386470646)))) (q (q (q (w 0x138c3f88197109a 0xecc43285c517e6 0x218c24f87ad076a 0x213c40882b30b0a) (w 0x25a45b78b5110ae 0x10ec4cb89d109ee 0x7643180e3003a 0x29642e28bcf17e5)) (q (w 0x2dbc5a883b50222 0x10ec4b4899713a2 0xacc432801d098a 0x215c427881110c6) (w 0x2cec5d7884c803b 0x2d462cd86ae8567 0x18d431c82490b29 0x2d4443285e30493))) (q (q (w 0x13dc21a86a50e6a 0x217c427885716f2 0x1bf44fb864f0da2 0x218c24b849b092a) (w 0x5c5df4b5190ba 0x4bc5918b9582fa 0x1e140d487d10fe2 0x215c0c184f7087a)) (q (w 0x1cd42ca4bbf9022 0xf2c2a685308b2b 0x216c27f8c00978b 0x1cac42f8221178a) (w 0x17142b385050dfa 0x2fe60458670979b 0xe6c5ab829714d9 0x9f4141884d069e))))) (q (q (q (q (w 0x1fc409e8baf1096 0x178c31c83550252 0x193c368885f179a 0xfd426086fd13ee) (w 0x1cd443189970e0a 0x10d421e86a50f0a 0x2efc5a88c0d09de 0x126c24b849f0f5a)) (q (w 0x19e400e884f10ae 0x218c4cb89d10e0a 0x21942cd8b4089df 0x18d429d8a9a8e6b) (w 0x254439a85e30c2e 0x10cc37e89f70ee6 0x1cd64cb89d109e2 0xadc106858f03a9))) (q (q (w 0x1b5c30b86350c72 0x150422b85e315da 0x10d439a885d14ce 0x27dc27784f1086e) (w 0x1dcc37e89d112a2 0x20444278857132e 0xade00e885f10c6 0x2522277c2c3069d)) (q (w 0x2d2a2a0c13d172a 0xd022c7c1a50346 0x166c602885d07ea 0x131c264884f10ae) (w 0x268a39ac4cb10ca 0x1e143f8884d010e 0x1c040d481ab1096 0x1f442658865180e)))) (q (q (q (w 0x1eb42758495099a 0x1cac39a8863093e 0x1bf433c86ed0da2 0x218c2e289970c9e) (w 0x1cd600e885f056e 0x6a40d686d30f59 0x60c27c843d0f0a 0x141442d8bc50442)) (q (w 0x21942e2859b180a 0x1b4e431899713a2 0xacc59d83851099 0x2fca159c8650306) (w 0x1e140d48221076a 0x219415984f9087a 0x1e1458481148567 0x1eb42c784f9087a))) (q (q (w 0x27442e286d30566 0x1b443958863132e 0x1f44262864f0dfa 0x217c15b84cb099a) (w 0x14c200ec735003a 0xade28382b38796 0x16dc29d853d10b6 0x4446068a5910ba)) (q (w 0x161460986d38876 0x296428385928e6b 0x10ec606885d0222 0x8841d98b7710be) (w 0x30344e88b6f10ba 0x1cd421d899712d2 0x218c00e886110be 0x1cd65c0885e8b27))))))) (q (q (q (q (q (q (w 0x161439a850716ed 0x217439483b30da6 0x218c00e8861181a 0x164e2c9885f0876) (w 0x2172369c3b316ed 0x1bdc22e472987ea 0x13041d887f1026e 0x1bf46068a1f086a)) (q (w 0x213c42b83f514ce 0x2d062838bc48e6b 0x2bd458b80bf08b9 0x1c7428185230846) (w 0x10d41d886d70dee 0x18d43088b7909ee 0x1c8450f89f713a2 0x215c3b986fd132e))) (q (q (w 0x166c4328585109e 0x217401a8b4110b6 0x218424d84970e6a 0xf841ee85c288bb) (w 0x138c2fd864487bb 0x86413e81a916ae 0x170c3c283b3076a 0x1abc219843d16d2)) (q (w 0x287c4e88b7909ee 0x193c37e89970da2 0x1eb439a885d10c2 0x125424d8497093e) (w 0x218c00e859308ba 0xd9c0ea46af90ca 0x14941cd83990416 0x2d5c281884d0562)))) (q (q (q (w 0x1c7413e828510b6 0x1e145a0853b0ab6 0x10f45b485c30dae 0x2de427b8433086a) (w 0x1b443908a1f13a2 0x193c3b986fd132e 0x2184408884f10ae 0x126c24b873510ba)) (q (w 0x218c00e859308ba 0x2d0401a445d8d5e 0x10b441b84288a07 0x141c3698c1a8b27) (w 0x1c9422e80e28d5f 0x256442e445d88ba 0x216c1a083cb07ea 0x29642db853b0a7a))) (q (q (w 0x30744cb81110dda 0x126c34f86e109d2 0x131c264884f10ae 0x2ec5ed46f78b0a) (w 0x4dc3f8471d896a 0x134338871d0986 0xd04214842d078a 0x287c39586ed0ade)) (q (w 0x21741fa86fd132e 0x161437b885f0b36 0x13ac26588651022 0x215c24d84a509d2) (w 0xd0626384c9109e 0x213237bc5070af1 0x192c1aa83851482 0x13343e884c50682))))) (q (q (q (q (w 0x218427584cb10ca 0xd0622e8863003a 0xfd442e82b70069 0x150c34f86e10b26) (w 0x215c2c285b70a76 0x24c215bc85b109e 0x2ddc1f783b3173a 0x164c39485070af2)) (q (w 0x218c42c885b056e 0x1a7c370885f0876 0x17ba15bc84f10ae 0x25942a1c61d0572) (w 0xec43a882b70a7a 0x29645b7822107a6 0x25a44a886ed13a2 0x10ec3b989970222))) (q (q (w 0x218c427885710be 0x117426584c70992 0xade1a0801d10c2 0x11ec38ec45f0bb1) (w 0x2f1407083bf0e4b 0x21741fa856b09fa 0x25e442c85850a06 0x14da070c4cb10ca)) (q (w 0x153c53683cb03ee 0x17e45ab896d077e 0xe241c283870bc2 0x1cac070864b16fa) (w 0x1f4426288590dfa 0x132c4328979099a 0xd0400e886110c6 0x1c72070c45d056e)))) (q (q (q (w 0x150c30b45038bf2 0xaec1c28b7a8a87 0x25b42f085ef0c92 0x1ca632786d110ca) (w 0x12a40d480410249 0x2134037830f0f5a 0x1ca4142806f85ee 0x10a421e84ed0f0a)) (q (w 0xec43a885430a42 0x15ac28183bf07a6 0x169c42e850907ea 0x215c42c85850b36) (w 0x13242628861109e 0x219426687d1098e 0x1cac3b989510996 0x216c4cb86ed0dfa))) (q (q (w 0x884037878489db 0x21344318183034e 0x1784426896d0732 0x192c5be8355070a) (w 0x38432786d109da 0x1f442628863056e 0x11742658865099a 0x176a00ec341003a)) (q (w 0x10342dd406f8bf6 0x8861c38b5681c3 0xade352870909b5 0x15aa1a0c4550bb1) (w 0x214a22ec40d080e 0x18f42e1401d803a 0x13b64e584f489b7 0x14861cb89d309e9)))))) (q (q (q (q (q (w 0x92636b87370491 0x14ca384ca4d0245 0xd42394c53907c2 0xd6c240473586e2) (w 0x1bdc2088b768903 0xafc15647378a0e 0x5ea41bc35306a2 0xfa44de49658d62)) (q (w 0x174432349cb87ca 0x2d2e0a4835094db 0x29b45bb4b518476 0x2da6186875e94db) (w 0xe525b7c6130c71 0x17ac2f48bdf061a 0xd42186c63b0c72 0x16da1cac36d0462))) (q (q (w 0x7442a4b7b8b22 0x2e0615282ee803b 0x49409380c301cd 0x2e7653f8396972b) (w 0x15e42c1841b17a5 0x2efe21d8b6a975f 0x14cc29880310401 0xbcc15e82ae979b)) (q (w 0xcb43d64bd385ea 0x6840cd8629109a 0x274407184f7092a 0x2f6e21d801d132e) (w 0x170c10a8ba3089d 0x129c25183be97e7 0xace2a882b297f7 0x2ffe25784ad077d)))) (q (q (q (w 0x24d623c84171269 0x30061da85571561 0x2d5a601c60b0c4d 0x18043148253042a) (w 0x166c541854b0c96 0x301e1628b56980b 0x21341c2832d0741 0x6440cb87d10f5a)) (q (w 0x16841df4c098316 0x12bc256864b181b 0x6443e887ad070a 0x258427c884d0316) (w 0x216421d899713a2 0x2132256c495003a 0x13e41408719167a 0xd54129843316ae))) (q (q (w 0x192c2e18601181e 0x166c541854b1396 0xcb431444af892a 0x2d5c13d884c92c3) (w 0x2cf617b82150736 0xe62607c35d072d 0x2b2c1cb4c1186ba 0x304e1c2864a9597)) (q (w 0x306e30083150c49 0x307630083750c91 0xd341a880cf0559 0x155c2db885e983f) (w 0x1a841124c218a76 0x1d242e446a18cda 0x14ec2984c238ee6 0xee45e18bf2984b))))) (q (q (q (q (w 0x2ac431485e10c06 0x219442c854b16aa 0x217c21d8a389787 0x30a615182f4984f) (w 0x21646008ad71785 0x214c42a88650996 0x2ad42db4bc3803a 0x27dc3898a590c6a)) (q (w 0xc54313470f8e1e 0x30ae22a8492956b 0x30b61b98297069d 0x21943f88bc3184d) (w 0x2f0e00e885310aa 0x3bc613c1291645 0xc5415e8849069e 0x2b74250835516ae))) (q (q (w 0x1bec425863b0c4e 0x15042c2859f0bc2 0x11945bb82490d3e 0x204442788570772) (w 0x1d8c2b3801d0c1e 0x265c382867912d2 0x150642f886110a6 0x115c17b8be70491)) (q (w 0xfbc4268af50736 0xefc2ce8579050a 0x215c42c87790a82 0x10dc2658567109e) (w 0x25a43b186c7086a 0x1e1421d885f10c2 0x214c00e8a39087a 0x10ec42f8c01169a)))) (q (q (q (w 0x1fc45e1850b1472 0x214c432801d10b2 0x2d4c5ab424990aa 0x28e651c87f08a83) (w 0x168c5a6c3890c95 0x13dc4e98b3c9787 0x9ec3c2884d034e 0x105c5f98b570896)) (q (w 0x18a430082150866 0x152c5aa85c3098a 0x7442a859b180a 0x192456e822097cf) (w 0x1b1c2d08aca8443 0x6941e58969077e 0x84442687ad0a6e 0x18a417b8bc9065e))) (q (q (w 0x8843008b570aa6 0x13345f187d11786 0x1fc2565c859098a 0x1c3427b81831812) (w 0x217c565843b12d2 0x214c42a824917ce 0x154c5a14acb803a 0x2f9e10a862897c7)) (q (w 0x2f3c42f4c018ab2 0xfc0924bcf9802 0x213459d8398980b 0x2f3c3258355070a) (w 0x2d5c600885f0876 0x1f445e182210c02 0x7442a84c5099a 0x25a439d86c70492)))))))) (q (q (q (q (q (q (q (w 0x18045ab422190a6 0x1044541824b1677 0x30042bc8b770af6 0xcbc1d54bcf8b36) (w 0x2f245ab8c09909a 0x188c3148601185f 0x16142d185b70a76 0x742ae8c169863)) (q (w 0xeac426455d8876 0x18a45e48c088757 0x10ec27b8b570aba 0x7430089690e1a) (w 0x142c36985608abb 0x2f0c26f8b768da7 0x7743698bdb0fa2 0x1c3427b8c310aba))) (q (q (w 0x142c5e7885f0876 0x2b2c4b4873b0442 0x157600e88550492 0x15743118add0da5) (w 0x217c21d84f71862 0x1c3439d8221179e 0x924565850b12d2 0x2d3a110c01d10aa)) (q (w 0x2e4c21d85870b8e 0x132c53383f510be 0x92642e886110a6 0xf0c028858d14c9) (w 0x148c2b8856b078a 0x9242a5885b09fe 0x1c14390872b162e 0x1dcc37e845708b2)))) (q (q (q (w 0x213c42b8a67132e 0xfd4430801d1022 0x14ec42984cb10ba 0x161c5f9885e8493) (w 0x178430186350b0a 0x188c31483b50772 0x21644b487631562 0x214c265885d003a)) (q (w 0x88442a88650492 0xe1c1c48b568abb 0x13343e8864b0b8f 0xf546054603898a) (w 0x16dc2c2860301c6 0x154c42f843b1262 0x2044427851f0a96 0x157442a83f5003a))) (q (q (w 0x1bb44b4873b0a76 0x88442e89970e0a 0x19c2369c86110a6 0x212c184822308b2) (w 0x13242638701094a 0x15c4408884f10ae 0x892111c56b0b0a 0x19bc35387f1027a)) (q (w 0x299c260845900a2 0xf141e182470446 0x13fc29185710ad6 0x1d2439586d310b6) (w 0x1dcc37e87050e42 0x2184408884f132e 0x214c110885d07ea 0x91e29d855d10aa))))) (q (q (q (q (w 0x217a184c5a90a81 0xc262c283091662 0x170c29884331781 0x180c10885348a83) (w 0x150442f89310782 0x188c31486010612 0x1eb42a3884c8a6b 0xa3c42483210636)) (q (w 0x178417b85cb0676 0x1c0442586230c52 0x13fc2b585710b0a 0x1d24395853510b6) (w 0x1bf4363873b0dda 0x21844b489970ee6 0x88442e83f50a0a 0x742ae885510a6))) (q (q (w 0xc242b9433b848e 0x265c39d87050566 0x21741fa850512d2 0xcec42a88530442) (w 0x7412386230c02 0xcfc59243098aba 0x188c2f085cb0512 0x13042b88129043e)) (q (w 0x1bf438287490e56 0x216c27f89970ee6 0x74123833b0612 0x88442e83f510c2) (w 0x115c5de422190a6 0x1eb42c78778848f 0x74071885f0956 0x214c2658221092a)))) (q (q (q (w 0xcee4ed84c08613 0x16143e885c70c99 0x38c2db84c5099a 0x25a442f873b0876) (w 0x14ec30f854b0aa6 0x2194110849510a6 0x12b219fc01d0612 0x88424a80e3098a)) (q (w 0x26f449a84ae895b 0x7442c84ad10be 0xc24432833f0442 0x10ec4de885e8613) (w 0xc243f844ad8866 0x12be24385308613 0x88419f83090a0a 0x69408a430990aa))) (q (q (w 0x10f425587850f5a 0x1de407184f110be 0x88424a801d0996 0x214c4b4870d10aa) (w 0x38c2c7885e822b 0x1eb45be833f89ea 0x21645fd84ab0b42 0x25a43868855092a)) (q (w 0x454432861f10a6 0xcfa29ac01d0442 0x148c1e283c30446 0x9241fa84ff10ca) (w 0x215429d853510ba 0x1c8438289690e1a 0x1bf439587730e92 0x216c4cb84ab0f5a)))))) (q (q (q (q (q (w 0x218442984950612 0x1f42124c221003a 0x66c262884d1826 0x12b427c84f1034a) (w 0x215408a88650b42 0x21645fd89690e1a 0x7424a84ab0f5a 0x2152124c2490442)) (q (w 0x1eb44b4870d067e 0x7411084950956 0xf141e182228443 0x88a19fc4ff07ea) (w 0x10c429484370032 0x2194110833f0852 0x21741fa84ff022a 0x1c843a4872b0492))) (q (q (w 0x1dcc37e86ed0e0a 0x2154184885b132e 0x124a00cc86110a6 0x2ad208ac68b07c2) (w 0x9f43c242218bee 0x8c41a64223887a 0xd744258249854a 0x1eb40d2894306aa)) (q (w 0xc7c190884d16ae 0x191a184c2f70636 0x684426433f8b0a 0x171c5ab87d10706) (w 0x3bc0bd44ad858a 0x14d636a81e88a53 0x1de22a0c2a5069d 0x7425587ad089a)))) (q (q (q (w 0x1136429849510aa 0x17722aec43b17c1 0x21922b9c5f7053e 0x66c577444d889a) (w 0x1c6c26284df0fa2 0x2fec25585a10f5a 0x7424a885510b2 0x217a2c7c019089a)) (q (w 0x125442a80e30e62 0x64226801d0be6 0x171c4bc8a488b8f 0x742f9849510aa) (w 0x17622e3c019089a 0x171c28486038906 0x742f9885917f6 0x214c2c78019089a))) (q (q (w 0x18d42198a9a889b 0x132c386876309e2 0x152c5aa85e112d2 0x113400e80e310be) (w 0x1aba2c7c8550996 0x15742db885d0b0a 0x217c39d87050876 0x14ec2a58969132e)) (q (w 0x21542658019003a 0x10dc1ea84288b8f 0x2c5c23380bf0dea 0x21741fa8a670b1a) (w 0x178431a85850d5e 0x1d8c37687050c46 0x213c42b8969132e 0x113400e80190b8a))))) (q (q (q (q (w 0x171c2c788550996 0x14241a08a668b1f 0x1de22e3c85d0683 0x132c071885f16f2) (w 0x266442446a790aa 0x45414480e905ce 0x6417b844d0bba 0x2f2419383aa822b)) (q (w 0x5c44e643ab96ae 0x2974118824f1096 0xeac357c1290afe 0x115425f84bb07de) (w 0x13842c28183022a 0xed461084f710ba 0x158421d855d0766 0x1c3442a84cb10be))) (q (q (w 0x265c38289690e76 0x189c29d88650b1e 0x45600e844d15ba 0x108c27b824b0755) (w 0x15e42bf84fd0a46 0xd422a84bb07de 0x4542ab85c70d16 0x7400c862715ba)) (q (w 0x1c3442a84cb089a 0x1c844cb870512d2 0x21942c7885b0ee6 0x10ec2de40358a76) (w 0x11542e88c18822b 0x28e2369c68b0b1f 0x119c05f86f5086e 0x21741fa8a67162e)))) (q (q (q (w 0x155c1df84030da6 0x18d42c2811510be 0x216401a85e10bea 0x642e2884f10ae) (w 0x1cec42a84cb003a 0x265c38289690ec6 0xd643286a70a76 0x16144cb87050b1d)) (q (w 0x178431a858710ba 0x215426589690ec6 0x2ec4cc458f8032 0x1a9e23386f50182) (w 0x12ec1f786af185d 0xf4c27086a7097e 0x21242c7868b0766 0x13dc42e81830612))) (q (q (w 0x10ec07185870b22 0x1c142e2884f10ae 0xbdc2fb85f5132e 0x178431a85850c52) (w 0x6422680350c46 0x2154265801d0e1a 0xc2643289690ec6 0x9ec2e987771099)) (q (w 0x2cf45bb8c2f0496 0x17dc26586d30766 0x1bd22c7c019003a 0x13c4214846707aa) (w 0x1e1410a8ba28b23 0x2c5c05f8591087a 0x21741fa8a670b1a 0x1614184885f0b1e))))))) (q (q (q (q (w 0x17842fb86350c72 0x1c1401a86230c52 0x1b1c38687630dda 0x213c42b8969132e) (w 0x113400e80190b8a 0x214c42a88650996 0x16dc256833e806b 0xc26386873b09ee)) (q (w 0x1c6c323837b09c5 0x25a4184458d8be6 0x189c56e88550876 0x11342f986230a76) (w 0xc2600e80350032 0x12b42c7c5a90c8d 0x152c2e343ab8756 0x17cc311830910be))) (q (q (w 0x7401a8019089a 0x191c1118c06895b 0x169c38d42238b36 0x12b44294591877e) (w 0xeac4b784f70446 0x2b7442a830910be 0x113401a85f30c4e 0x301a111c01d0032)) (q (w 0x131438d864904b6 0x17cc56e86270446 0x7400c844d006a 0x76128823c8033) (w 0xd61da85ff1571 0x17242e782b50be1 0xad62d186468447 0x16ea184cbe5077d)))) (w 0x113627b83ab8dca 0x1b82256c75b09e9 0xdfc5ab45c78d3e 0x68b8706)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,11677990991),(14,1067455377946534026),(26,76473745650164372365574357),(33,954875282531164297),(47,129207784038539),(55,1139544311555596466),(88,62870046267194771252543623),(102,950360688727310483),(112,13577380161131182161997),(113,4722875442960026763343),(125,828762948495417479),(133,2596413377755629715081002178101280),(135,4722929494952654897212),(136,3473536),(137,4722722284834474082321),(138,13577380161131920498767),(166,12483526811),(167,3383607),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,99515601338502),(244,194621209362531),(256,819750800968704134),(257,1035927981531660455),(258,1035923583082487942),(259,1035927981128999046),(272,1121529912375042229),(273,921139219441970303187357958226),(274,1342104577746755594),(275,1342130966025822218),(286,837765199746654346),(287,8633918497494601515146),(288,8633913992245169733770),(291,2332724719933924086383570313297926),(292,8966176069101918019757),(326,16616688732438838669006218255830958086),(329,11289668611578937106450),(330,11289920815357093109778),(341,837769598330101906),(342,1089971177462849682),(343,1089973376486105234),(345,136904701657289),(346,1139544861915447469),(347,2515266406971510306941989988876316),(388,626472924366164552817562976456),(390,34714232180086052712446159812967899255549509206050),(410,74960522106096258303393944),(413,1589821252104175642),(415,139104597016685),(416,4949509652880746804506025752485967),(458,1058452027854921882),(469,1589841044790149200),(472,14794739153262386675778),(483,1468216364308684806),(484,1468229558448218118),(494,132506990485703),(509,262466865186225991416331452422),(550,38689795678270884193894432),(557,1522266157712302098),(558,1630361895557636173),(576,3579082729848245280797),(594,15052993570294320398402),(598,13909421545661794025504),(599,127558852821209),(604,1139536064882999453),(621,9335156015712461103312),(626,16913244316),(627,12987016787981636993041),(630,14056995498251470438432),(631,1103485275349622938),(640,194620672491619),(641,139104530219221),(642,16242262243),(644,15705358563),(645,16242229475),(646,136355885326525),(656,316941969902780267199583420448),(660,10551785325735635533849),(666,282281160255261593010564563010),(672,1094478076094898330),(673,7627107077052457967525339046019156),(675,96718788372538105631539225),(676,13282196226605859799080),(686,911162559152462534475478999119),(687,1117024664621465768),(688,1080992019110232232),(689,74962293209726508034818248),(690,1117024664621220008),(692,567652471836961082712777695863899983405138),(697,1121529911972421813),(709,4722929499351238410332),(710,76473745663678468708729019),(711,1139544862318100653),(712,626472924476876542457211945160),(713,100957333674368742474727496),(714,14610325769466728251436),(715,2515288693821595292415957181939756),(716,7383693401798483610300883088785451),(726,1135039063399415980),(727,1080994218401956012),(728,623997044324487282064988283088),(729,1135039063399170220),(739,12064621030353373036610),(754,113643749955256794804297784),(758,13724918087124272185396),(759,13724936101522781667380),(760,13724936103172250435636),(769,134156727894233),(771,1135043461982863540),(772,1117027414004367540),(773,1135041812513849524),(774,1135043461982617780),(807,3539072),(818,14351864145614343323654),(819,3121521),(820,14499438098204019736582),(821,14647012050793696149510),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,3449143),(827,3023169),(828,3514655),(829,3547451),(830,2596457948433337581060219975884860),(831,3350793),(835,133604756594739),(837,1139516821281816744),(838,3416349),(839,3514653),(840,8966176068551625236614),(844,136905573728409),(845,2351232),(846,14647165183078376472610),(847,14499591248083033849922),(848,247605539200120032794440384522),(849,846779546028261515),(850,14647165200672710262850),(852,3350827),(854,11326598117525976858630),(856,10589007612394074669088),(857,2941239),(858,1139516820946133145),(859,3547447),(860,3383611),(861,3416379),(865,114852675792889122835365948),(866,80273610948675),(872,3547457),(875,14942313105852063088706),(876,80273610948638),(877,1035908187906162790),(878,1089951383434608754),(879,12802616901239220863008),(882,3023201),(883,3023183),(884,2842959),(885,3481935),(886,3514703),(890,282280555201983913344918634514),(891,1094504467595583690),(894,3408000),(895,2842911),(898,3514715),(900,534854176828931903333271257224),(901,1080944184179867760),(903,7160307149515320967715207623966800),(906,1589841044790116432),(907,702641815480746012),(909,1139547611231781084),(910,134156727894229),(912,3449191),(913,1139544860908855477),(914,133605831155925),(915,13318999627365622546498),(916,127008761258150),(917,3416427),(918,32342381650910976496230442),(922,1139516821147566234),(923,1094504467595583709),(924,1116972981198831736),(926,1116976274834137143),(927,70376328364112),(928,576522881959002192),(930,3121523),(931,3416435),(932,3449203),(934,35063091961364546388115530),(939,1053922586415644778),(942,1026942225639637192),(943,1441220604597854264),(944,9334921798841869369497),(946,576493741612089370),(947,38689205292378633242099729),(950,70376328331344),(951,576511335945879578),(952,576493191252230170),(953,3440768),(954,2596457943597080882250798084653085),(956,563003285842886688),(961,563003285842821152),(981,684627416971264024),(999,9298244509318241714380),(1015,5111781311226121239412233716990152),(1033,1121528814205984976),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1040,15975443367817631907869),(1042,80273610948686),(1044,80273610948698),(1046,12953485408),(1049,837771247530205330),(1051,8929066404872709161106),(1053,70376328364136),(1055,126457260597391),(1057,8412526043962317013138),(1059,1135006073687965820),(1164,1117019161626460249),(1176,12322934001327489499206),(1177,196819561537603),(1178,125359158403281),(1179,3383583),(1180,38688024574631287741136910),(1181,1445673074652561430),(1182,1117019159009239136),(1183,1292603466162044960),(1184,69518842983037269615321177),(1185,316950433268979299540374323232),(1186,1292603466162077728),(1187,1117024659184681049),(1188,10551947470165694996502),(1189,86447346525242053827764246),(1190,1950129011758137376),(1191,103366643826715),(1192,3449209),(1193,3088705),(1194,38690090862208707044245536),(1195,1117012018828288152),(1196,1094503917638443206),(1197,125358889861273),(1198,299615645461932312132019552281),(1199,316949224343182215555062366240),(1200,1121523865061171353),(1201,13577380165530571038800),(1202,316941969902744220258676195350),(1203,316941969755170267668999782414),(1204,3383424),(1205,4722803382616941142041),(1206,576527280542253112),(1207,2891904),(1208,576514084523606048),(1209,8855473062466563088465),(1210,1080943081916342302),(1211,2028448957264014187371642338213922),(1213,3481959),(1214,1914086473058533414),(1215,824256599686439062),(1216,3088512),(1217,4722911482203815600216),(1218,1058449279075893423),(1219,100615380738099),(1220,74962256293719262832951494),(1221,1508776251497447504),(1222,584376615431939793531317059724),(1223,3547423),(1224,1058448728514674830),(1225,1094478076094898346),(1226,1080949679992873053),(1227,3506304),(1228,576491542320398358),(1229,129204092354590),(1230,101167351095319),(1231,108205613165563492789141574),(1232,10551947470165694996494),(1233,86441775180659589822799886),(1234,79169199546399),(1235,111225898316026437010325561),(1236,124523824041332732282282016),(1237,1094477525801844870),(1238,11437526296992653131814),(1239,96718788228419618752167965),(1240,1135043461982617785),(1241,10551974489564368805902),(1242,837771247731761298),(1243,139104596893867),(1244,38688024574646132423262234),(1245,725165861937872960),(1246,1139543212648366288),(1247,1044962122311065775),(1248,68311392898444387619962934),(1249,136904768422041),(1250,1139547611231568050),(1251,851266649557827642),(1252,133604757151925),(1253,1139543212648243401),(1255,851266649557827614),(1256,3514721),(1257,2892097),(1258,11843386209406324178976),(1259,102816753819802),(1260,3383643),(1261,2892123),(1262,2842939),(1263,105565599572026),(1264,138547122929729),(1265,3121499),(1266,38689205310393583789375520),(1267,1134987379708313724),(1268,80273610948704),(1269,139102986404013),(1270,2629943),(1271,1414228693312036890),(1272,16980418780),(1273,75264487744119319828168821),(1274,1040432131183337622),(1275,3416445),(1276,1116998272918749241),(1277,8523422688884410474671),(1278,138551418585212),(1279,14315123807345938333762),(1280,2842752),(1281,16980418748),(1282,56826413437437686706446470),(1283,1139547611231617208),(1284,106115422896301),(1285,133606032556210),(1286,16309330098),(1287,846779546229497995),(1288,103366643826827),(1289,1589841041568530464),(1290,1062978718233223343),(1291,1139547611231699122),(1292,1094504467595583658),(1293,3383631),(1294,2596388617443280864051897781444625),(1295,3416411),(1296,136352327803005),(1297,9298280537558256320614),(1298,138551418126448),(1299,1139547611231748312),(1300,136352327802993),(1301,2744607),(1302,24181431293125797785845777),(1303,128101762514974),(1304,16644055165),(1305,16644055070),(1306,16644055153),(1307,16644571265),(1309,1044962120432017583),(1310,1040432130981970062),(1311,1134992872366907451),(1312,70373106745376),(1313,68723839074333),(1314,842269348726947979),(1315,38688024556616889231654926),(1317,1089999759597133854),(1318,116560246309013),(1319,85768349671451),(1320,16309330130),(1321,576478346570022926),(1322,16644964481),(1323,16711983288),(1324,3481969),(1325,138548934869085),(1326,129206173802669),(1327,3383659),(1328,3383667),(1329,316932297315501120111107112986),(1330,2028448957264014187361744988487686),(1331,4722848418613416312911),(1332,13872496542762679066649),(1333,102816283836477),(1334,76473524271223836979593404),(1335,684613667639451678),(1336,1080932637361397790),(1337,864759853166862395),(1338,129207784136843),(1339,11806492734451232464928),(1340,1139543212648317098),(1341,96218408665131),(1342,96216797241383),(1343,139102985822269),(1344,13577380161131920498705),(1345,1139544862318485724),(1346,864757652734271518),(1347,1117027414004408500),(1348,3481963),(1349,139104060407989),(1350,139104597278893),(1351,139104060407981),(1352,16980345005),(1353,11585073225236054728730),(1354,139102986403949),(1355,1950091627960090666),(1356,1085497268072218825),(1358,1139545411738575036),(1359,1134973634403524686),(1360,1139544860908855483),(1361,114852675792884724251983932),(1362,9150449786876590481433),(1363,13577380167729594327120),(1364,864795044787683484),(1365,9150449853405299318936),(1366,8707773035480162844736),(1367,1026942225236984008),(1369,8634112159971199967296),(1371,7084382990303103352984),(1372,75264635363109006095352008),(1373,136903694680233),(1374,1058442130840731787),(1375,1914089222441615402),(1376,69519986937908557633470598),(1377,8486326530506415587462),(1378,134156726853683),(1379,1094477526070542490),(1380,869297544030929050),(1382,139104060383445),(1383,138551351058529),(1384,3579082729848245288992),(1385,1099011914909311159),(1386,1094477526070509718),(1387,3121280),(1388,133605831188693),(1389,136905573867689),(1390,136905573990569),(1391,9187577560621595115701),(1392,626472622171585122908373622984),(1393,316941969902780249055695159318),(1394,1094498968359362743),(1395,828762948898046099),(1396,27808651491856696322809878),(1397,16107184193),(1398,4722929499351238246456),(1399,576514084792107040),(1400,4722780864068645773341),(1401,6936818042713121456274),(1402,563003285842837578),(1403,2028466290842674116885172300431366),(1404,1099011915513651410),(1405,4722803382616940863517),(1406,11806479192865420607517),(1407,8486331036855090659496),(1408,13577380165530570850345),(1409,74962256293719262833041608),(1410,13356005721448725102666),(1411,869298094524833945),(1412,11806492734451232276505),(1413,104576031414278396255133725),(1414,106390194929467784688115744),(1415,69823878608786598065922194),(1416,134702725243050),(1417,1139544861982498973),(1418,10551803340134145040406),(1419,12765709902292852490266),(1420,96218677321870),(1421,12802616901239220928544),(1422,111225898279994892151955529),(1423,13577380165530571079721),(1424,4722776342873476685846),(1425,576478346570055702),(1427,869297544366366874),(1428,111225898279994892219064399),(1429,576529479565672508),(1430,106390195037559124419411993),(1431,15348267583411139051552),(1433,8486475166888049688710),(1434,576529479565672540),(1435,1103484725191131290),(1436,1040432130579177622),(1437,9335174032306101125288),(1439,869297544769020057),(1440,1094507216374653129),(1441,1121523865061089449),(1442,13208413754460270772294),(1443,13208891140419489685574),(1444,100616656699542),(1445,846779545692643467),(1446,1139540462862180509),(1447,316950433269073898775002185808),(1448,1058449279075721355),(1449,1121523315976634537),(1450,1121530463808970968),(1451,98967724851368),(1452,1044962122311065769),(1453,1121523315976364201),(1454,8855486620552901755047),(1455,616566683599825468032359530663),(1456,1121529911972389045),(1457,12765561280205473407007),(1458,76171477315282266889027794),(1459,1855553422804975696),(1460,11806479223652350386217),(1461,576514084792041504),(1462,38689205310393034637303825),(1463,940873120095347681622732800057),(1464,38689795678261536532955168),(1465,10551893412126692425745),(1466,576478346570055694),(1467,129758144512204),(1469,111225898334040836526440525),(1471,576527280341049424),(1472,1094477526137757862),(1473,101167352135815),(1474,118761349242903),(1475,13691871387),(1476,1121530462130938039),(1477,1562766664964194318),(1478,133605831123122),(1479,34155069322960886986653713),(1480,2973824),(1482,534854176828936409132123234440),(1483,9335151511563212128460),(1484,1012672734756945604285477224482),(1485,38690238400125353480118301),(1486,792358097817877918741038563360),(1487,104576695564619044209549341),(1488,134156726853715),(1490,38689574245281106233647133),(1491,70373106712608),(1492,1855553419583389728),(1493,4888645085047460803088564462485536),(1494,15827882929327587393616),(1495,9298240006267967611082),(1496,134156727500883),(1497,134156726722611),(1498,41210997066852412905024768521708699798),(1499,34155069322960336895287313),(1500,576529479364337744),(1501,12322888955985366491143),(1503,4722875442960026689568),(1505,1139539913106366621),(1506,132506655146185),(1507,576529479565541436),(1508,1121502422503899308),(1509,576496490458316832),(1510,8560329705972183711912),(1512,1139544860908806301),(1513,8929061901822569136274),(1514,76171182140359338062610634),(1515,1139543212648317132),(1516,2271899778577775247328590166507581),(1518,4722722284834474115089),(1519,20771479616325677961960456857401491490),(1521,1121523315305275561),(1523,136904768684201),(1524,940909693458729988909940834361),(1525,576529476142719008),(1526,38689795660247138023440416),(1527,12765709898993713274909),(1528,1139545411738632373),(1530,869298094457725081),(1531,1062978719844114637),(1532,1012658830855501810954313785354),(1533,136904500256972),(1534,132506990739537),(1535,1121521666105114777),(1536,136905372663977),(1537,76171514204260216671240372),(1538,65288783422205408773849233),(1542,9335119983616638746824),(1543,96718788498638895130804256),(1544,11806492736650255753248),(1546,111225898316026437949988943),(1549,1139547610493149365),(1550,1139547609687875765),(1551,8929070911221921120426),(1553,576524531696156754),(1554,127008761233513),(1555,698128313134342166),(1556,842273746773524627),(1557,118760544583763),(1558,842273747780214938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968112,get4 s1968112 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968112 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd32353c3b509c5 0x1a2c32446af86e2 0x1b560d683a08da7 0x17b636b87530bd9) (w 0x2bd2380c4110eb9 0x11b42f6473188aa 0x17d42ec42bb8576 0xaec31a475b88be)) (q (w 0x2b341df42bb8c76 0x1c623aec59b1396 0xa842ee4777929a 0x1eb62088aae8f0b) (w 0xa4a3e8c9810c39 0x6442842938d56 0x1aae2a886228033 0x13e2408c6d70ea5))) (q (q (w 0x118a425c5b70dca 0x83c29b447188e2 0x14c41f4898890af 0x154c197862890b7) (w 0x25361dc85ae90bb 0x25e6222871509cd 0x189a4e6c9ab069d 0x187c3694a398c02)) (q (w 0x180432446d38ab2 0xa045ab868b1493 0x1b4e36985c30b52 0xefc345841b0c8d) (w 0x21641f485590c3e 0x169c5fd4a9b88f2 0x1b4c54d85c3155f 0x218c331884d10b2)))) (q (q (q (w 0x219432f885f0cb6 0x180431546d38caa 0x16a41408bc916ae 0x9ec59d4a9b8b86) (w 0x16fc345c68b0c8e 0x21343698a9b0ab2 0x217c32d88630cc6 0x1b4e32a88650cbe)) (q (w 0x1a2a54dc0ef15d1 0x213436985c10502 0x217c32d88630cc6 0x215432a88650cbe) (w 0x1a2e2fd86468b83 0x2e7a00cc5c10031 0x19ec1a245c19716 0x215619586288da7))) (q (q (w 0x191a42fc66f0ea5 0x8642b2486384ae 0x182a558c3e910cb 0x2b2e3128ab588f6) (w 0xeae22283ab09cd 0x2f7a273c48905e1 0x12fa2f4c5eb0bd2 0x27e430c4acd8266)) (q (w 0x22041bd87d2964b 0xd42598c4cb099a 0xd6c5094b3b846a 0x1dd626c87749427) (w 0xd4a59ec30f10fd 0x127c3bc4b79846e 0x132c4ea8c1096fb 0x19de33b8aa693ab))))) (q (q (q (q (w 0x148624f830f0a41 0x2e2e09a81390ce1 0xd941cb82b90c71 0x13dc4ed84bc8573) (w 0x12062668480897b 0x2e4e1a882bf06a5 0x2e8e4b4835b1751 0x21d4008800f102d)) (q (w 0x30925d4c00b102f 0x6443f94bbd89fa 0x2f261bd864a9783 0x13c25e7c23706a1) (w 0x1c9219dc13d0676 0x6d408e4bdb8a0e 0x2f960ca87f297c3 0x14ca5f9c3870c91))) (q (q (w 0x104c1ff4c0783e6 0x150a604c5830af6 0x21d45d445439022 0x2ea60cb87f29023) (w 0x302e1c0837d102d 0xe841918279102d 0x1eba40bc27f1816 0x60c3f988170322)) (q (w 0x1fca40bcba910d2 0x205e40b87d30316 0xdf4605c3230741 0x304c13c800a9827) (w 0x9fc3f9818b0fa6 0x2ea4434818310ea 0x2f043d74817902e 0xaa41a74817902e)))) (q (q (q (w 0x205e40b887090eb 0x265a5d4c37d0741 0x3140ba4bc18cc6 0x141c5ea40c582e2) (w 0x17dc2ed4bd58dee 0x184431a4c17853e 0x2e865d08b049833 0x30861a880cf0699)) (q (w 0x1f2612c41b0ac5 0x30be0b6816f04b2 0x1eea618c12f02f9 0x30ce17f89f90956) (w 0x1f3261ac1eb04c9 0xb0c1564c37833e 0x94c15f838e855b 0x30e606581c4871f))) (q (q (w 0x177c2ec82c30555 0x30f611a88369877 0xbca33bc6771821 0x7041324c3f83f6) (w 0x84c1004c418386 0x21c2621c5310a72 0xf2c6214c339866 0x160c00e8578988b)) (q (w 0x311e0128124803b 0x13ea624c3cb077d 0x138a27dcaa70dca 0x312e32486470836) (w 0xf1a626ca57121d 0x17321e3c3a30b8e 0xa3c16e45c78e8e 0x313e12d85b28b9b)))))) (q (q (q (q (q (w 0x3146014802b0a71 0x192a629c54b0a65 0x3640ab4c558b56 0x13fc2e540d98262) (w 0x315e2f98ad28263 0xaaa62cc5570b85 0x104415f85810692 0x16062d086450c8e)) (q (w 0x176c2ec80d317f6 0x16341554c5b8be6 0x1c9462d81e70a36 0x176c2ec80d30b02) (w 0xde432345818be6 0xaf428c88430b46 0x189c56e8623136a 0x176c2ec80d30b02))) (q (q (w 0x104c2c145818be6 0x10fc2de4c5b8af6 0x197c21d884a98bb 0x1fdc0ca878a9097) (w 0x8543124c5f9146 0x318e2cf857a98c3 0xd42632c6611251 0x160c2bd825b170e)) (q (w 0x210c4da823118b6 0x146456e8627057a 0x176406986030c46 0x10ec21646038bb6) (w 0x2ca632f8b28970f 0x316c2bd8c4f06a1 0xd7454b864e989f 0x319e36f84c0952f)))) (q (q (q (w 0x31a63cf8273115d 0x242c007800b0db9 0x9b4133800a8dbb 0x9b4133884298d7) (w 0x31be401801098db 0x223c007800b1035 0x3c00586d898e3 0x10b2637cc6f1006)) (q (w 0x31c2374c4c10dd2 0x8d40e14c718022 0x31d61298a0498e7 0x2a9c63bc6e70859) (w 0x191c23e860898f3 0x4440f4c7b8c96 0x31f6453800b001e 0x26c62ed8b8d1361))) (q (q (w 0xd3a256c4ad0c35 0xcca63fc353049a 0x320610882bd05ca 0xd32641c5070a65) (w 0xde460f4c85858a 0x2a7654e8608990f 0x3226132822d0481 0x8b4645c5a30af5)) (q (w 0x323e1298350991b 0xaf46424c918452 0x181e54e8606990b 0x2a7621e844511a5) (w 0x324e26584cd0fd5 0x2e6a64ac1f904c9 0x127c3d24b9b87ea 0x127c3dc4c978fd2))))) (q (q (q (q (w 0x11144ae4c9991d2 0x13343ea4c9b8346 0x1c7c0f44c9d9116 0xfd42144c9f8ce6) (w 0x328e1e084309943 0x2a652c1f905e9 0x23aa653c3250656 0x324e64987dd09b2)) (q (w 0x191a54fca9f11a9 0xa7c4c24ca98be6 0x32ae20d85ae930b 0x2ec2656c2371811) (w 0x324c52d4bb18bc2 0x21d406885dc94b7 0x191c655864890eb 0x127c0d183aa9927))) (q (q (w 0x9c41358c6e8757 0x12e420b84e29957 0x94c1a64caf88fa 0x32ce1168c629963) (w 0x189431383e916b9 0x11ec1da8b5e996b 0x114a23dccb50c16 0x113a228c4510766)) (q (w 0x18c1a744538772 0x2d7e16182cd1622 0x16e265bc43b09ed 0x174c2854cb98a7a) (w 0xf6c00a80369977 0x10f405084f9085e 0x166c5f88a82802b 0x191c657864a806f)))) (q (q (q (w 0x265c376842c8143 0xdd432343db87ea 0x198c4b54bf18c02 0x6943bb84f4995f) (w 0xc943d387f70cc6 0x189424a8bff05ee 0x131430088030c46 0x106c2df8cbd8ffe)) (q (w 0x18925f8cc1d17e2 0x300449a821509b6 0x1fc226dc5591006 0x15646304cab9956) (w 0x2fc65f88caa98c3 0x1bd265fc6010c45 0xa3c20580db07ae 0x5640ab84f709ea))) (q (q (w 0x27441a18acd01b2 0x1b3c35c89d90d1a 0x4cc1cb86c70d92 0x12e43fe87cd06b6) (w 0x198c0d28649098a 0x1fdc3d387f30ffe 0xb141928327062a 0x20043fc880305ee)) (q (w 0x191a06cc5570c02 0x36431340db8b36 0x30046378601197e 0x191206ccbf10fea) (w 0x32fe30f8803155e 0x191c1bf84810fed 0x1ff43e683bf0b4e 0x1ffc65f84b908f2))))))) (q (q (q (q (q (q (w 0x15642ab861f18de 0x12545f887f51006 0x169c65e448181b2 0x2fc640189350b86) (w 0x3645f884db18dd 0x180432244818902 0x3642408cab155e 0xfd426040d99006)) (q (w 0x136e22583be8903 0x1d02557c22d0fe1 0x1ff23a0c6530b0e 0xf7c4ac4bf18996) (w 0x24c43ff4cab87d2 0x1bdc1f781110dd6 0x20345b286590b42 0x2f6e2838bdb1006))) (q (q (w 0x7cc155800d0039 0x1a44637801d83ee 0x141c2ec85df0bee 0x14cc0f987f0997b) (w 0x33062a98532997f 0x160c661c2390fe1 0x153c00e8532998b 0x2f54128869118de)) (q (w 0x7628386f70b06 0x1d640918a6f0c31 0xf041ff896917b6 0x141c2ec85e10ff6) (w 0x874404880d0cb2 0x14cc29d854f0436 0x141c637823d03e6 0xee45b24a6f80ce)))) (q (q (q (w 0x93439b83ff0c96 0x31c06587f314de 0x200c06982a1054e 0x15de03385770a0e) (w 0x1b62537caaf18dd 0x15de0338577079e 0x15de2bb83391335 0xf3c4cdc4610db1)) (q (w 0x19c2bb85df155f 0x95c63745778a0e 0x331e283857b17b7 0x7742d9854f197d) (w 0x140c2ec85fd198e 0x316c1e583bf08be 0x141c40185770af6 0x17642fe801c8aef))) (q (q (w 0xee45c6845f0a06 0x15dc662401d8a0e 0x30345b24cbf8a0e 0x200c1e78aaf003a) (w 0x32fc2bb86f70a0e 0xc465e401d8796 0x94463785530a66 0x15de00e85070dee)) (q (w 0xc40f986910479 0x141c63785530a66 0xa9c36c4cbd803a 0x32fe2998bcd0062) (w 0x24c43e688210ddd 0x33c06387ff02e6 0xa243fd83c10db2 0xbc17982aa8ddf))))) (q (q (q (q (w 0x14b431086ef0012 0x8c411687f5197e 0x202465e81dd049a 0x104c20a87fd1026) (w 0x15dc1f7840f0822 0x17d440183bf18b6 0x141c2ef801d0bee 0xbe4078aaf0796)) (q (w 0x141c0178aaf0bb1 0x168c4db8a18805f 0x176c14d8b5b18de 0x104e28385f30b02) (w 0x8cc20ac2570af5 0x141c00e8413005e 0x7414d8b5b18de 0x2d4c5ed45778a0e))) (q (q (w 0x15ec62d83bf07be 0x17d42fb82ab0d22 0x3400385071006 0x15dc00e8413005e) (w 0x7428385770c06 0x200c62d8c488aef 0x330c2838577171a 0x7600e8413005e)) (q (w 0xbe2ce854d077d 0xbc2b283b317a9 0x176c5c685f70bf6 0x1bdc6218c6f0536) (w 0x1c03382390466 0x141c29c82131006 0x1b62119c01d12b2 0x176c11e80d303fa)))) (q (q (q (w 0x15de2fb8c170bb2 0xa7c36c81fd0479 0x180e2ec85db01a6 0x2d943f881fd1335) (w 0x15dc30185fd0bf6 0x141c29c880303c6 0x192a119c233003a 0x8cc5374577898a)) (q (w 0x256428385390426 0x196441d4233803a 0x104c2cd880d1012 0x161400e89590a76) (w 0x104e28382330af6 0x316c301c2570b65 0x141c119857b0826 0x31bc2fe871c8827))) (q (q (w 0x200c2098c63005e 0x744ac85390426 0x7628382330af6 0x24ba119c06502a1) (w 0x104e51888fb0cb6 0x1bbe56789e11145 0x193625c83890c99 0x2e9a37bc31b05dd)) (q (w 0x1c760d2866305fe 0x1fc627f897d0221 0x1e9a410c31b0c51 0x8ac132497d893e) (w 0x175406982ae8457 0xbac132499b8586 0x27861fa8922936f 0x16da518c2c305dd)))))) (q (q (q (q (q (w 0x1d1431b4a6f8e76 0xbbc06582ae8c6f 0x1c14566474585e6 0x3f40924aaf88aa) (w 0x107c03e4acf8076 0x5d4325805716b7 0x9ec6374bd582de 0x6142944bdb8502)) (q (w 0xd4411a8c388a53 0x69c3ff4c49869e 0x2c424d2c9a50efe 0x2a542dd4c63846e) (w 0x49a54ac73b098a 0x17841684cbd81be 0xd0c31c80d70512 0x1a3435d89f702ae))) (q (q (w 0x18141df40d786c6 0xd6c0d089e48c0b 0x279628c8b5c8d1b 0x304a5aec9a518bd) (w 0x195c6084c138356 0x2a9e3298aa69823 0x1b0a421c0111085 0x194c55146c38ca2)) (q (w 0x317e0818ca49547 0x32da619c3911865 0x146c0174ca58cbe 0x151e3318546805f) (w 0x1bd25b2ca5116c9 0xef401a46f5874e 0x17b628a85ec806b 0x19da2aec65f0ab9)))) (q (q (q (w 0x295c65a46778cc2 0x19360f2864c996b 0x2bb24c1c6591305 0x194c5a74aed8ca2) (w 0x38e32f80e2969f 0x250a580c6591601 0x144c5ef49438cae 0x148632d852097bf)) (q (w 0x17a215cc6570571 0x194c27d45e98a26 0xeae32d83aa89f7 0x2eaa41dc6511075) (w 0x194c3874bab8cba 0x2c2632e8b088e1f 0x25e04b80070131 0x21d204cc65f1639))) (q (q (w 0x3461e48758552 0x275633189d4963b 0x2faa290c1a50a41 0x195c54b4beb8cae) (w 0x19ac340808c952f 0x23ec0c587ea811b 0x30f64478c708d03 0x31c65c6860d0bb5)) (q (w 0x250a65bc1f917a5 0x13fc292494386d2 0x236421e87a2997f 0x1df421e87da9987) (w 0x331e28d8b76998b 0x332e28b8cc98776 0x333618b831116ad 0xbcc667c1fb1969))))) (q (q (q (q (w 0x42e21d810a99a3 0x334e29987290ac9 0x15ec2bc80670479 0x33561668624847b) (w 0x335e3c9843f1191 0x336631282c305e1 0x336e2bd8c5b0b65 0x3c66ec0111881)) (q (w 0x337e133826d18d6 0x31ac00780110db5 0x1ce2670c26d04ce 0x243c005800f0022) (w 0xfbc1fa8aac99c7 0x33961fa84c2955b 0x22ca673c3f50ae1 0x3240a54ce98996))) (q (q (w 0x33b6172834c99d7 0xbc2677c0c9069d 0xa944d84cf181fe 0x33ce2d4864a9363) (w 0x337a67ac2510699 0x33de1ce834d04c2 0x243c48585e31225 0x279c2f186dc99f3)) (q (w 0x2c00780110e72 0x8dc2bd473999f2 0x9cc04a8cde99f3 0x3c00881c699f7) (w 0xd3267ec5170016 0x334a67fc56d043e 0xa5c4214d0183f6 0x341600881c09a07)))) (q (q (q (w 0x341e49485e31249 0x21b2350c2450d41 0x1940a54d09810e 0x1862685cc2106a2) (w 0x3b43384d0d8a7a 0x344622284f69a1f 0x199e5518667154d 0xd4c1a883771a05)) (q (w 0x9e413f8d029a27 0x2e0401682f09a2b 0x95c63d4d17854a 0x346e27a87fe9a33) (w 0x324c63d894d0c11 0x14241e785368c13 0xa401382f2929b 0xf9c1f286288053))) (q (q (w 0xa9414b860a87cb 0x182e064835287cf 0x340a63dc05f1321 0x34643044d1d84a6) (w 0x346620a8cda8c13 0xbba68fc10105e1 0x7dc6814d2183f6 0x1b0a691c2f105e6)) (q (w 0x18e2692c65115ae 0x1d8c5d8c4bf1762 0x349e4cb89690e0a 0x201a694cacb1041) (w 0xcac312401d803a 0x34b614782de9a57 0xba467e827b0661 0x14c429b82c90422)))))))) (q (q (q (q (q (q (q (w 0x1224248862916aa 0x18dc2e54d2f8a96 0x321410a8cfc8c6f 0x34ac1928cfc9a63) (w 0xc7c67e4d2b8c4a 0xdd41a74d33862a 0x34de19886269a6b 0x1efc00780110f55)) (q (w 0x1d5a3d5c7bf0016 0x240c008800f0016 0xc740f782f29a73 0x34f634d89a09a77) (w 0x8a46104d3f810e 0x4400581c29a83 0x351667e8c709a87 0x44007800b1049))) (q (q (w 0xa641774d47919a 0x352e09687dc9a93 0x626a6c17d1342 0x9d45ab4d4f84ea) (w 0x172c3a4869496af 0x35462f986248d2b 0x236a2a4c7270a91 0x352a393c8c907ea)) (q (w 0xfd45744d4b827a 0x354e1b8864695d3 0x2bba6aac65b16d5 0x1ec46abc65b093e) (w 0x2c4f44d599116 0x1f26adc00f0022 0x1f60ba816f00ae 0x1f326aec65b12e1)))) (q (q (q (w 0x1f526afc133027a 0x6443c94d61825e 0x3c0094d63831a 0x356e4778d5a8027) (w 0x3c008800b0db5 0xdfc1d046db91fe 0x1b7600886dc9acb 0x2b126b3c6530221)) (q (w 0x18644d685250bc2 0x2b164a886750e42 0x322a037c29f00dd 0x1acc2924c8b8462) (w 0xbfc0c783968d67 0x107e20f85b29ad3 0x16ce07c80fd0385 0x28da42ac55310a9))) (q (q (w 0x7026b5c6ef0c02 0xb41668b5f19de 0xb0c16482ef05e2 0x35b637f8bee99df) (w 0x188a6b7cafd0fbd 0x249a6b8c51d0a32 0xaaa6b9c6610cba 0xc045d34d75801a)) (q (w 0xc9c1978d469aef 0x35ee15285dc9af3 0x151a555c1e31555 0xd945cc4d7d8da2) (w 0x2dee2208b7a9733 0x12926bfc21f0add 0x2c326c0c4d509a6 0x17143a24b0d8936))))) (q (q (q (q (w 0x178c2f58c9e9b07 0x327e14e834e8bd7 0x19ca60ccc1909e1 0x32c2181c30305f6) (w 0x10342cb4673846a 0x165e26584f6881b 0x19926c2c3030949 0x152c3124d878272)) (q (w 0x33060f98cc09b13 0x193a2cac69d0b29 0x65c5e5469d8da6 0x362e02083be8da7) (w 0x81a6c6c43d16d5 0xf5c37a4d8f841e 0x27dc50f8bb09b23 0x364e3868ca49763))) (q (q (w 0x36562fb83250c4d 0x165e32984450b2d 0x29926cbc0f30cc9 0x11bc05a801707ae) (w 0x13dc31c840b0092 0x55c0be817b09ea 0x19e44e8876302b2 0xd0c36086b90d1e)) (q (w 0x19541b1812d09b2 0x2d637a84be8093 0x16ec27b85850aed 0x1b343678a5913a2) (w 0x56637f8b0a82af 0x17c2205c4cd1599 0xb0c324446f88d2 0x17cc32445f1857e)))) (q (q (q (w 0x1b362c28b288d1f 0x361a6ccc4cd16d5 0x366e3368d87826a 0x13c26cbc0f11b2d) (w 0xc941d04d9d8936 0x172c23785ce9b3f 0x3686283858088df 0x2ec26d1c0d30555)) (q (w 0x1b4a6d2c4cb027a 0x27bc6d246d38cc6 0xfd45b14da5827a 0x1a7c37d84a09b4f) (w 0x92c12b857e8943 0x112622484da8df7 0x136e65a82c308f5 0x36a616482c50c8d))) (q (q (w 0x354434783e90971 0xfa43134dab940e 0x306e60d86010ac2 0x17ba5acc21b16b1) (w 0x17be30c861d08da 0x187615f82c505dd 0x2d8a6d6c3c30a45 0x7bc3a24daf898a)) (q (w 0x36ce03086fa9b63 0x23a214ac6ad0529 0x5ca356c92f0996 0x8d45a54b5b96b6) (w 0x344e0a48d129697 0x2c00781c105e9 0x5126dacd030022 0xa520a2c66b0d12)))))) (q (q (q (q (q (w 0xe6a05ec1bd017a 0x132c31c429585fa 0x36e62838c5a9b6f 0x1f6a2d2c5a50afd) (w 0xbe43364dbb86d2 0x22404581449b7b 0x169611885a4828b 0x2a743c7843b0f39)) (q (w 0x36fe1258ac8953b 0x2b8a6e0cb5f001d 0x154c29b4ae3825e 0x5a40ae834e9b87) (w 0x371632988f482d3 0x13e4265843d118d 0x132c5e34dc789ea 0x1cf459e87ae978f))) (q (q (w 0x1cf455287b2967b 0x2a960f78b488e7b 0x189a6a1c00f1a85 0x33f26e4c601064e) (w 0x17cc50b8dcb95ba 0x44007814a9b9b 0x28441bc800e9b9f 0xde41ba8d5a9ba3)) (q (w 0x3d433486849ba7 0x9f414188429bab 0x1e742cd879a9baf 0xc741898db49bb3) (w 0x33d61bc8cf49b6b 0x33be1ba8cef0c8d 0x2b8a6dacdb505e1 0x242c36e4ae3899a)))) (q (q (q (w 0x33f46a1857a8dbb 0x33ce1bc8cf29bb7 0x37763d083010f0d 0x3c6efc1c105dd) (w 0x138c4f84de18016 0x32926f1c3bb077a 0x1b945944de58dca 0x1c5465246e5994a)) (q (w 0x132c3c847158876 0x11fc5264de78f46 0x2fc65f8880e9bd3 0x37ae3f283691251) (w 0x37b63f2812f11c9 0xd4a277c37309dd 0x13ba6f7c8431a86 0x10f43c144ef8252))) (q (q (w 0x37ce46e82b69be3 0xd4a0acc1591861 0x124a6facd431b9e 0x299c45e4ca39946) (w 0x36d26fbc3a7116e 0x330c5b54df99a06 0x37f614487649bf7 0x185a6ffc1f70e89)) (q (w 0x1e4a700c5150a22 0x210c6e64e0396e6 0x1fcc1808bca9b9b 0x152c3144e05901a) (w 0x382633c8c309c0f 0x18d431c840917b1 0x166c13e8dda97b3 0x287c20284c09c17))))) (q (q (q (q (w 0x383626486fd16d6 0x52a117c22f06a1 0x37d2707c0070012 0x93c0b54df59086) (w 0x8ba127c37706a2 0x2d444d5422f86ee 0x440094e11869e 0xb0c42140138016)) (q (w 0x1c00481509c27 0x385e2ac86289c2b 0x315270cc0df0239 0x1d1262ac38909be) (w 0x386e3148a070426 0x5ba6f0c8431bc1 0x377a70ec0df070e 0x1c1e84ddf838a))) (q (q (w 0x301270fc3ff0926 0x1a1407a4c05863a 0x1a161528db481eb 0x36d62d183891951) (w 0x3886189829b19e1 0xd345088b830385 0x5240a389e89707 0xf9e1f386269c47)) (q (w 0x8c42d183ff0afd 0x8442994e2598aa 0xa3c3b24e278436 0x19ac34481429c53) (w 0x1a12335c0bf0287 0x10dc6ce46858492 0x130412384be8d13 0x36761978e16848f)))) (q (q (q (w 0x246a70bc5f70c4d 0x161c4694e2b8996 0xdcc6a34e2d91a2 0xc0446b4e2f8fb6) (w 0x4438b4e3190da 0x30f238bc00f0016 0x1c2a719c389070e 0x38d6007800b0022)) (q (w 0x2e8a71bc1a10fb5 0x25da71cc6630342 0x38ee46e8827116e 0x20e448288bf12ed) (w 0x248c26588e29c7b 0xe3412c816c9c7f 0x15ec126823c84b3 0x176c06989b4847b))) (q (q (w 0x368c2ed4e418bb2 0x174c3234da38bb2 0x96c2bd4e43869a 0x391e4e387d69c8b) (w 0x1892348c69118b5 0x62c3eb4e498ba6 0x393626687d69c97 0x2c5a727c4cd1615)) (q (w 0x278c31a4e518e0a 0x39560a4881e9ca7 0x86472bc24b1a85 0xfd40978b8e9cb3) (w 0x225468688989cb7 0xdfc67e4e5d9122 0x1ac46184e5f8706 0x6543be4e61899a))))))) (q (q (q (q (q (q (w 0xdfc6714e638316 0xdfc6494e658706 0xb342ed4e6783c6 0x120c0904e69857e) (w 0x2a42104e6b891e 0x195449440a9815e 0x1a0440740af8cbe 0x226c4d0880e8d03)) (q (w 0x35164218d449cdb 0x124a737c36b1815 0xdfc6054e71892a 0x37860088de09817) (w 0x1c2607f870919e1 0x30de7318c370efd 0x37d2739c1950f1d 0x355273accfd1992))) (q (q (w 0x33246a14e77887a 0x1f7a664ccfd1812 0x17ec6494e79830e 0x28440a54e7b83c6) (w 0x6944564e7d869e 0x6443d94e7f8f8a 0x6943d34e81832e 0x12bc5a94e83832e)) (q (w 0x3c0058828895f 0x9e43d54b538022 0x3a160ca81910ef6 0x3a1e0c8818b0f49) (w 0x3a1c3d3819b0f99 0x38d64838e349d0f 0x3a263db849f11ad 0x22625a9c8df16a5)))) (q (q (q (w 0x127c3bd4e8b893e 0x13dc744843d0f42 0xc5451c4e8d89ea 0x340c6a186ae9d1f) (w 0x1e5c0094e919406 0x1f2c24f892e9d27 0x3a2e74587b09d2b 0x13e427a84cb1985)) (q (w 0x3a342658e949d2f 0x10ec4a34e979d2e 0x3a6627a84f71d12 0x3a6e0ca81a30f4d) (w 0x3a6c3bf81910ef5 0x1d1630e87449d37 0x3a7646c8e2d0c75 0x2d4a74fcc4d1085))) (q (q (w 0x1b521c0c38106fa 0xdb412446d5870a 0x3a8e21d89709d43 0x379c4758c991b8d) (w 0x23aa752ce8d1d2e 0x4f44754e6d9cda 0x105c2704ea79136 0x40408181c69d53)) (q (w 0x235421e879e9d57 0x24bc02487e89d5b 0x22644618841121a 0x37fe0ef8dfe9d5f) (w 0x300a758c5190a61 0x34a42b083b507d2 0x2bfe18d8aff052e 0x2b0e421800b1585))))) (q (q (q (q (w 0x300e007800b1a09 0xad2431c8631925 0x14f43e842b58706 0x327664e88888fa3) (w 0xbc4179820f1a05 0x2b0a682c3711406 0x18bc5374ac3862e 0x14f44c180e312d2)) (q (w 0x304c009462f8876 0x4e0ca8e630f2e 0x1f54537c12f1111 0x3de07b8ae69a53) (w 0x1e6c3ce85871971 0x341c0984ae78f46 0x1f72098c925123a 0x2cd2731cb151292))) (q (q (w 0x8642994eb38b0e 0x1c5a75bc1f71d6b 0x8ec6ef47178fc2 0x25ce4b98aa69d73) (w 0x226275dcaa311c9 0x97420f4d599ab2 0x8be0a4822e84bb 0x338220fc37b1c65)) (q (w 0x198462e4ce191fe 0x370628e8dc09c67 0x3362257c553095d 0x194c5bd4cd9862a) (w 0x32e632c8cb896f7 0x3892344c65b0d11 0x3a147404e25845e 0x1a860dd86a09d0b)))) (q (q (q (w 0x16522f5c1bf0bd5 0x144c20645958a26 0x386e18f8e1a881b 0x396a6f9c8b71be5) (w 0x196c4af4e5b830e 0x1a36331868c92bf 0x1224bcc65f12f1 0x6f414640498316)) (q (w 0x2f1e32a8bc6851b 0x11ea3bac6550ee9 0x295c26d447b94ae 0x306632d8c1889b7) (w 0x55a2a1ce010a85 0x198418641578cbe 0x2c3632d8b0c861b 0x17aa6dbc6551b6d))) (q (q (w 0x197c38a45eb8a2a 0x386e0ef8e1a8e2b 0x2ee26bbc65d1aed 0x62c5714bb98ca6) (w 0x1dd60d0877495c7 0x3692730c18b1cc1 0x10f42164da58caa 0x114e1da84529d7b)) (q (w 0x4c64938131122d 0x25e2128c2511a85 0x68c3d849798a7a 0xc446b24ebf8f12) (w 0x280c5618d049acb 0x19ec1a14ac386e2 0x3b062c388f29a0b 0x15a650f87470ad1)))))) (q (q (q (q (q (w 0x23dc47d8a5b1a49 0x6143f24ec391f2 0x161c65c4ec59012 0x264c1258e909d8f) (w 0x712748cd6506e2 0x141494ec98546 0xa4e7638ce0800b 0x30dc3c98e790ffd)) (q (w 0xdf41498d3899c3 0xa4e1d0826d04ce 0xf1a73ccec50f89 0x1f7a00fc525003e) (w 0x13fc31b43c7830a 0x325c3ef46378bc6 0x3abe75788f89d8b 0x27641a18bb31599))) (q (q (w 0x77c6d84ec78d72 0x3b2e13380189b63 0x1fea766ceb71a01 0x3b3e3ff877f1cee) (w 0x2d925d4c3111751 0x14f44254ed195b2 0x146c42185da9da7 0x3b5615a864719fa)) (q (w 0x226444a89791121 0xcfe19f8cb89daf 0x20343ff89790efd 0x3b66133884292f3) (w 0x133465289db0901 0xc5c74849db8266 0x35941b883a10c12 0x3b6e1518d1e8c13)))) (q (q (q (w 0x3b76177825f0699 0x3b7276fc2291a85 0x2a045734ee19a06 0x25cc48a4a818a7a) (w 0x3b5a4b9ca811236 0x2b9e3c48e8b1d7e 0x1fda75fc2a71a3d 0x1ec2741ce811d06)) (q (w 0x2b5276bc883034a 0x313a560c2a51582 0x65c4044c4f94ea 0x71c4d88dde9dc7) (w 0x132c2768db69dcb 0xbd40698bd289db 0x7bc10a8b809dcf 0xdd41bc8dcf1dd3))) (q (q (w 0xa9411a899306a6 0x1f5c0a38e549b9f 0x70a72ac7f70316 0x3bae1a8834f0546) (w 0x3bb64438b21118d 0x3bbe06e81a90239 0x1772725ce4b0fed 0x6a40b54ef188be)) (q (w 0x393672688a09de7 0x3bd60d081970f99 0x65c36c4e4b9c96 0x227c0cb87fa9def) (w 0x22a40cb88049df3 0x3bf677b881e9df7 0x22ac4508ce5113d 0x39540a38ef69dff))))) (q (q (q (q (w 0x2ec37a4e559c96 0x3c060cb880c9def 0x22aa781c1b5023d 0x1fc645488af0fe2) (w 0x3c164418b210fed 0x6ec0de87711031 0x1fec53388069e0f 0x2b8657083be9e13)) (q (w 0x33259dcb3b1dd5 0xf8c09140cd81a6 0x10c1f643df87be 0x13643eb40438ab6) (w 0x6dc03e43e39166 0x156e71588e080fb 0x33e06780d10bbd 0x34640384810ff5))) (q (q (w 0x3952715c19718f9 0x339a72ace4b0292 0x2b642704eeb89fe 0x200c0cb88a69e17) (w 0x1aec1ae8da49e1b 0xe5c4c383429e1f 0xa1a4c3c6cf0d82 0x26c468b4f11842a)) (q (w 0x99410a8ede9e27 0x3c561b487d49dbf 0x177a2fcc5f91de1 0x3c5e1538ef188c2) (w 0x1fbe3e785190fdd 0x170a384c3210e11 0xf4278cc5190a36 0x3ac442d4f1b87c2)))) (q (q (q (w 0x37fe5ac8dfe90b7 0x2eba685cd0b0b05 0x3ac656c8b650f5a 0x3c76208841b0af1) (w 0x189c56e8ab70bb5 0x3c7e1078532956f 0x21a2653cca70741 0x1944494473d8e7a)) (q (w 0x120447546598cb2 0x1202790c92311b2 0x19440998f239402 0x1f5c455889f1166) (w 0x3c9645888831142 0x12fc75dcebb11c5 0x3c9e4fb8a1f1e42 0x22cc2c386531735))) (q (q (w 0x1f5c45088ab113e 0x3c9c3644b9b915a 0x194432989269e4f 0x64c0c4877c9e53) (w 0x3cb613980189e57 0x2c8452980870f21 0x3c2678487fc9e5f 0x12fa797cf2f1dd9)) (q (w 0x21c3d14f31827a 0x11545334f33885a 0x3cde5008f309e6b 0x2bba754c4531d51) (w 0x1e3c3db8e890346 0x2a6c3ff4f399192 0x21c447987bb0e4e 0x3cee07781129537))))))))) (q (q (q (q (q (q (q (q (w 0x1ffa79ecbeb1141 0x3a6e74d87bb1ac6 0x22aa77ccef91191 0x228279fc8f3032e) (w 0x9dc00c4f41832e 0x228c0c787ba9e87 0x227c0d3878e9e8b 0x278c5514f479192)) (q (w 0x1c9c3ff835d16c6 0x228c47a88db11e6 0x3d067a087fc9e93 0x203a7a5cf3f100d) (w 0x3cb43c94f4d832e 0x1ffc09e8b8f1e9f 0x23d446d88f30e4e 0x3d464ec8480971f))) (q (q (w 0x1f5c3d981850fed 0x3d560c787a49ea7 0x15bc240833d1545 0x25a454487050ec6) (w 0x161c3298d67132e 0x3d5e0778b20867b 0x1f0a19ec3f50679 0x3aea0d2c8ab034a)) (q (w 0x1daa75dc8a106ba 0x3aec21d8bad975a 0x2eb45514f5991ca 0xd740cb88090876) (w 0x1fdc21d833a975b 0x3d2c1fa8bad115a 0x2bba19dcf5915de 0x2eb624a84c5015e)))) (q (q (q (w 0x9e4609827f1a8d 0x6540c8878f0f6e 0x2eb627287fb175a 0x369e4728da71011) (w 0x50a7a5c0871365 0x10f475e8bbb0106 0x50e6fe8d268107 0x2eee6b480ef1275)) (q (w 0x2ec2663c517198d 0xed427049ef93de 0xd740a14d278766 0x39dc4584dfd827a) (w 0x39de44f88a30f16 0x227c4518df10f15 0x2d7479e8b5d17d6 0x3cf637f84809d7b))) (q (q (w 0x2bbc36989f716dd 0x3d0c75e4b6f8dfa 0x141c20d8f0a9d7b 0x1ae44f74f0b8e6e) (w 0x17b24f7c6c70d92 0x11b421a84370572 0x1de45b586d113ee 0xae632786fd178e)) (q (w 0x11b621e86b116e5 0x26847acc42516c5 0x1bf43c1898f143e 0x89c3b84f5b8c9e) (w 0x1bd425280c10d52 0x1b4c4fb8be89ebb 0x9f45a94f5f8dfa 0x13f47684f618506))))) (q (q (q (q (w 0x232479188f29da3 0x125c37a8f309e47 0x383450f80f107ae 0x1bf459087830ef2) (w 0x115479b4f63827a 0x3af66a78ebc9ecb 0x1bea612c4171849 0x385c67e4f678822)) (q (w 0x15e4140827b073e 0x32c599439f8836 0xa143c84e178012 0x287c7ac8e6c9ed3) (w 0x193c37e8b6b131e 0x39b640788eb0672 0x39b27b5c5591685 0x131437788b3032e))) (q (q (w 0x3af440788d911f6 0x26d670b89b49edb 0x1bac1428cc31e65 0x248c79083f50e06) (w 0x23ac46c88fb098a 0xd0c12282269e67 0x2bdc35480c1068e 0xfdc1f88467094a)) (q (w 0x1c345b18f3109e6 0x1a4c49b86bb143e 0x28b45b983c50786 0x23144228cc30f46) (w 0x89e09e88d91222 0x17745c489b50c4d 0x89a1e1c47308fa 0x246c14287a3032a)))) (q (q (q (w 0x3db479985671e16 0x23ec475880f027a 0x3a72279c4c51d7a 0x22aa4dac89f06ba) (w 0x287c0a1848106ba 0xcf44554a2d8dfa 0x28b45394af7915a 0x2b5c75d4a2d8286)) (q (w 0x2484344830c94e7 0x144c4798835123a 0x18ec5388f290c76 0x26d46fb8af706ba) (w 0x1b444fb89d1027a 0x193c37e8997145a 0x131453984c51e52 0x50a186c4f31e52))) (q (q (w 0x3c22538c3630266 0x9cc3c74a739e62 0x232c4368f63032a 0xa6c1538c6c95ef) (w 0x11542ee801915ee 0x2cd42f087fb1e62 0x23244668e2d11ae 0x3ca437e8a1f0b8a)) (q (w 0xcf619e8da6854f 0xfdc1f883611eb9 0x2d8c7988da5092e 0x201c0718689027a) (w 0x23cc480891d1242 0x27441538df7067a 0x1bf44cb867b143e 0x131479485c50c9e)))))) (q (q (q (q (q (w 0x1d02153c30d09e6 0x10ec0718eb30c22 0x239447488e311b6 0x131415388c7061b) (w 0x2032153c4f31e52 0x1a242f443f1827a 0x1fec3ff87f90fda 0x2da43fb45e9827a)) (q (w 0x18e409e88090bd2 0x193c36881430c76 0x265c4e886fd13ee 0x125c5808bde8bd3) (w 0x10ec07186891652 0x22b445488a30a7a 0xd7c40e889f113a 0x274439d85e906ba))) (q (q (w 0x17a6794899712d2 0x22c437e8f0f1019 0x131478585e911f2 0x17a615384f31e52) (w 0x1e72308c4610555 0x20247ad81951e5a 0x380a31dc8f511a6 0x6ac7678f391d4a)) (q (w 0x193c4c78183035a 0x33f257bc99713a2 0xe8437d82151392 0x11541f78baf15ee) (w 0x50c25f84c106aa 0x1bf450f84e5098a 0xf1433841439e52 0x2dec27e84a5168a)))) (q (q (q (w 0x1a2429e8eb1092e 0x1fe43f688030c5e 0x1ffc40088050ff6 0x13140a0813d027e) (w 0x25a439d899713a2 0x4fe79487730e42 0x1fec3db81911d31 0x4fc0a141419192)) (q (w 0x349c2f484c50c76 0x13cc79482a71e16 0x65479687a0827f 0x235c4938ca5101a) (w 0x265c4e8813f11f2 0x13cc2f48f29098a 0x1cec08a88da827f 0x238429e88c712d2))) (q (q (w 0x239479482a71e16 0x45609f88e909e6 0x27dc4da833d100d 0x28b437e813d143e) (w 0x3c2c09fc4f3098a 0x227c6fe87fa8287 0xcf61ec8dac854f 0x200c1ae89f3178d)) (q (w 0x115479887f70ffe 0x1bd22f4cd27098a 0x1dc423380c1067a 0x87c09e8f3101c6) (w 0x1fdc45488a309fa 0x10442bc857f115a 0x1614289835d0806 0x11f459a863909c2))))) (q (q (q (q (w 0x17a45288ab90bc2 0x1c8409f8d27054e 0x1bf43b98a1f13ee 0x13cc2e284c50286) (w 0xf045de40c1822a 0x2964650856b0aba 0x1d8c3b48a1b14be 0xfd455185870876)) (q (w 0x50e0658832827f 0xa9e2c38e530901 0x2ae219ec32119e1 0x278c24045e99ae2) (w 0x195c456463b9546 0x13cc06087698ca6 0x20ce35d8da48183 0x14ac2ec49b58d26))) (q (q (w 0x99c67e49c98c46 0xc94720801913e7 0x215419c8b890c4e 0x27440ca8596945b) (w 0x18d413c876b0f1e 0x234c3fd8e2d1a8e 0x3b2c6374ab99192 0x34e41538e3495ef)) (q (w 0x2bde57b813d1d96 0x28b42f085f71572 0x13cc26288551e16 0x1842516c1150182) (w 0x189c2ec85db064a 0x1c3c2cb46119712 0x234c716878f153a 0x2ae413f8e731192)))) (q (q (q (w 0x2aea55cc8c90ff6 0x2ae457b8b358656 0x2daa55cc5e90bc2 0x1bec6ed4af7953a) (w 0x1e4a5b4cd71166a 0x2da455c4b7b97ba 0xefc2fb841b0822 0x28b469385e90786)) (q (w 0x35c42798339098a 0x3712060c1150182 0x13cc06083c38caa 0x23943298b6a8183) (w 0x236c21d84c51e82 0x13cc06088e5118e 0xc941968e84945b 0x32940c183a10ffa))) (q (q (w 0xe0447185870e1e 0x28b426288551e16 0x236c21d84e5022a 0x13cc06088e5118e) (w 0x2cd47658b528703 0x349c1c085e90bee 0x13cc08a80c1145a 0xe060cb8b6a8183)) (q (w 0x1c3e47d880f0876 0x24a426288b30cc2 0x215606088d909e6 0x211a32cc659125d) (w 0x99c516c27f1826 0x64400c87a30f96 0x10b465280871573 0x1c0c4ec86eb0e1a))))))) (q (q (q (q (q (q (w 0x23ac4918f2107ea 0x28b25b4c8d90876 0x65455c4a2d84f2 0x203c057843b16d6) (w 0x24a442a84e511f6 0x131427980c111b2 0x13ce0c48f548183 0x23d219dc33b1e91)) (q (w 0x3c3c59748559d82 0x151a55cc7fb1df2 0x2ae444f454785ee 0x2eb255cc8c9118e) (w 0x10ec4724b2f9a9e 0x3cb46b14bad918e 0x2ebe43880ef1642 0x1fec5dec19115dd))) (q (q (w 0x6444044bdf8f6e 0x369657780e30f8a 0x304c133826d19f9 0x142430f85d89bfb) (w 0x380e52885b10b86 0xcee377833b1571 0xe82597cb2f1191 0x17642ee8cfd057a)) (q (w 0x178413c827f06aa 0xa9c0c18e9b0c76 0x1ffc47a8b8f027a 0x369c48e463b91e6) (w 0x369e1fa8b04971f 0x23940c8843b09f5 0x1ee446d88e30ffa 0x369431d44fb898a)))) (q (q (q (w 0x380c19d8b2f09f6 0x24d423c84e10836 0x131424a848314a2 0xf0c06081150956) (w 0x120c52889351c06 0x30423c84e10836 0x2a5c451433b822a 0x228409e87f68787)) (q (w 0x1b4433d8c11068e 0xf0c74184f50e32 0x170c30f85dd0512 0x294449a8495098a) (w 0x33421e1c57f043e 0x13ee00c82f11976 0x27bc4388c0f05ee 0xd740c7813d1776))) (q (q (w 0x236c45187bb0ffe 0x1bbc55c83c31b4a 0x12ac2448495098a 0xcec2bc8f0b022a) (w 0x349c2418a510e02 0x30423c84e10836 0x13ee18d84fa8787 0x1ffc47a8653175d)) (q (w 0x2f7a31dc8db0f76 0x13ec31d86551b4a 0x3c2c2bc83c31a9e 0x106c08a84ab0676) (w 0x294469384e10e02 0x125426284830912 0x2d9208ac0c108f2 0xcee49185091e6a))))) (q (q (q (q (w 0x203c0cb8b1b16c5 0x23ac46c892307ea 0xf0e37788b311f6 0x3c2c07185631251) (w 0x236424a84c50786 0x244c69388fb126a 0x30423c84e10836 0x32bc3e543c3822a)) (q (w 0x131445983c30956 0x30408a88fb092a 0x646fe8b648787 0x349c27284b10906) (w 0x13ee1e180c108f2 0x203c494813d16d1 0x23ac26284831c06 0xa14113463b8836))) (q (q (w 0x203c0c88e6d015e 0x18ec2b38f0b1236 0xf0c27d84ab0f96 0x24d427288fb09c2) (w 0x45448988d911d6 0x30626280c108f2 0x4565148d731159 0x115436087050815)) (q (w 0x248459687c2844f 0x265c53389d111e6 0x236c64c8aee8787 0x18ee65787b689f7) (w 0x1ffa0d2c1a511e5 0x392c45187df0312 0x1c9c5b187fe9237 0x32c2ef49ef91e6)))) (q (q (q (w 0x10ec6aa4a299876 0x1bd405d8b14952f 0x2ae646587db0ff6 0x12042128d4d100d) (w 0x38341eb84671572 0x29cc26084f709ea 0x287c33c89d113de 0x2c566af86fd132e)) (q (w 0x2c6e51b85c5098a 0x174c12b82530c8d 0x7ec6808cfd05ea 0x6471080ff1a76) (w 0x125c77b8a72965f 0x3bb45778e0d143e 0x12e409e83d30dfa 0x232c46688d70ff6))) (q (q (w 0x3042e284c51192 0x2da658d8a370672 0x1fca4f7ca0113dd 0x2c844a58d770536) (w 0x85c67e85dd1e0a 0xfb42d4863d01d2 0x15345e28a990926 0x115478c84b90796)) (q (w 0x10cc21d8a73171e 0x265c5b58a1f0cf2 0x2c6c19c80c10dfa 0x131451b89ef16d2) (w 0x2c8413e877e9533 0x124c10c80e91086 0x18f42fd83dd0b86 0x3c642ec85df0972)))))) (q (q (q (q (q (w 0x10f45398b8f08aa 0x2dac50f84330876 0x27bc54c85090dfa 0x28dc06084c516d2) (w 0x12342984a999636 0x2da628b851914a2 0x9bc67e83871cf5 0x124c07c8c3b04d2)) (q (w 0x1bf450f8a7308aa 0xce41e58277165e 0x27bc74180191236 0x47a5d7cb5d146e) (w 0x210a657c0dd01f2 0x30ec07f8c0504d2 0x17642ef85fb195e 0x1bf450f8a7308aa))) (q (q (w 0x640208baf0a12 0x27bc7868e830972 0x28dc19c80c1098a 0x2a6448d8b5d0306) (w 0x2ebe71c87dc9533 0x3d0c3c84c0591b6 0x32ee21d843d11ca 0x35ce46d88e91aaa)) (q (w 0x2a6446388db1e82 0x140c2714a99898a 0x380e39b85070836 0x1cdc31e8f6515f1) (w 0x3752725c0c1098a 0xfdc0458301061e 0x2d8c4d0839b0176 0x287c33c86d11e62)))) (q (q (q (w 0x1bf44cb864f1646 0x23e445187ff027a 0x28dc45c882b1192 0x1a9a1fbc8db098a) (w 0x10ec40446a78766 0x341438c4dd58ff6 0x17e427b83550512 0x158c27184330142)) (q (w 0x1a9c262859b184a 0x10ec6a688089a0b 0x13042338ab9084a 0xf5c50f8679097e) (w 0x2dac37e89971c1a 0x13146af8d0515de 0x2ae60608e030b8a 0x28dc55c8baf1141))) (q (q (w 0x3cc25d7c0c11bc6 0x2c8438280e91856 0x17ec5894d05932e 0x64135827119fa) (w 0xfea589c59b16ee 0x13c00b80bb084a 0x3cc45b18f071c1a 0x375409e8b211342)) (q (w 0x265c5b586790e0a 0x28dc2b383391626 0x394e2fd8cfc9627 0x2ebc26f84c51625) (w 0x2c4e0608a9907ee 0x2daa736c27711c9 0x2c4c4638a371976 0x1f7a1fbc4c507ee))))) (q (q (q (q (w 0x23c77e4af195e2 0x10ec29e8b669627 0x22c44568b6792d2 0x2440f580329977) (w 0x14942d983cd1ce7 0x15fc27e82390386 0x2d1a742c04116ee 0x18f42db85d90846)) (q (w 0x23d449e8e850b0a 0x2d8c22a83ef04ee 0x1cec38287211e62 0x1dcc00c8041195e) (w 0x23c43dd8969132e 0x228c3ff8e4b031e 0x60c26288db11f2 0xefc5ae8ef9146e))) (q (q (w 0x137c26e8a99198e 0x108e06083f71236 0x18f47208cbd1b45 0x2d1e39b8507165e) (w 0x20344048dd516fd 0x2d1c77d8cbb032e 0x3a0c00c804104ee 0x137466383bf0846)) (q (w 0x3be45ae891b09be 0x2a641fb8183146e 0x2fb21fbc0c10672 0x228c47a866119ae) (w 0x197c33188ac8847 0x1ffc3308f369533 0x2d1e46d88a311ea 0x50e24781431389)))) (q (q (q (w 0x11cc62582c51551 0x2dfe720852b0926 0x312a4e4c9c90925 0x8844e484731552) (w 0x50c2f9862316fe 0x210a65dc339140e 0x312c15e8cbd84a6 0x32ec28485030bb6)) (q (w 0x17cc56e8d71140e 0x210c1c488629977 0x154428485db057a 0x35c465d84b90aae) (w 0x17cc3118a0715ba 0x387a65dc0c107ee 0x376c52e84110f5a 0x17a42cd8ca91b52))) (q (q (w 0x35c450386a71c06 0x34123d6c5f315ba 0x228c47a87ff0cc2 0x37545b54e1f91b6) (w 0x364e4ec8d929c97 0x29b2682cd051c95 0xe5c59483550b0a 0x1c6438986d114b2)) (q (w 0x231c45088e5194a 0x387c54c8d051532 0x188c29d8a0705ee 0x3a0c5a34a6d8be6) (w 0x36d46e68dc914da 0x155c1f0849308aa 0x32ec3d684df0972 0x35c43118add0286)))))))) (q (q (q (q (q (q (q (w 0x13141fb85f3140e 0x235a1fbc0c10672 0xfda3d6c8c90cb6 0x385c1554a6d9a9e) (w 0x28423985f906fe 0x9cc6704b4789c6 0x2c5652a8b151977 0x1ff421d818b1aa9)) (q (w 0x23a446d87dd11ca 0x2c5400c4d05918e 0x3a1c55c4d059a0a 0x1ffc29487ba9c3f) (w 0x357c70f87df10e2 0x1ffc6ea89629c97 0x1cec4068809100a 0x3047018a5512d2))) (q (q (w 0x6bc605882c9d0b 0x20b46708b7a905b 0x9fc38b482d9192 0x33840c58c0b04ce) (w 0x3a144168ab90306 0x357c4cb86791c96 0x17146828a551bc6 0x376a38bc0c1098a)) (q (w 0x9fc2c28c0b04ce 0x29643dc8b29035e 0x25943c8871301de 0x10ec6a5846d194a) (w 0x21bc470853d0316 0x236c3ee88e50ffa 0x378c38b88c711d2 0x17146828e0314aa)))) (q (q (q (w 0x6438bc0c1098a 0x3a6a416c3f714da 0x295474c896584e6 0x177c19488429573) (w 0x2ae46fe8b0704ce 0x1c14539845514a2 0x27bc4b489970e1a 0x39ec00c8a55070a)) (q (w 0x9cc3c84a73870a 0x35cc0ca8b7b8032 0x29cc46388db0ffa 0xfdc41684c514da) (w 0x9ec7294a738182 0x166c5bb86470502 0x1ffc7ab87ba9817 0x25bc55c4d0590e2))) (q (q (w 0x29542628d051573 0x18f47204d0592ca 0x34146fe8b0716ee 0x137c1c28c0b0672) (w 0x2ae2682c0190182 0x2d4a55cc8db14aa 0x2c1c60982670652 0x341400c83851572)) (q (w 0x137c1c28a731816 0xfdc06084c5105a 0x29ce6af8342905b 0x2ae626285c51629) (w 0x388469d8ed905e1 0x2dea58ac0ff0632 0x1ff464c8d4b0ece 0x2c5455c88c711b6))))) (q (q (q (q (w 0x2ae600c8a551bc6 0x1eec0c28bdd1e9d 0x295446487df0ffe 0x378c58a8e1f1abe) (w 0x20b46a78ab914aa 0x61600c80c107ee 0x23943fe818b177d 0x61446388db0fba)) (q (w 0xfdc2628d4f14aa 0xe1426f8c0a830b 0x1ffc69f87929573 0x2fd44b28a551192) (w 0x302e060838504e6 0x302a6b9c5071d99 0x13144b2827315ee 0x2954060838517ea))) (q (q (w 0x20b40c28c0b8032 0x1c5270fca6d07ee 0x1b841e48e418a7a 0x4e409a80ed0cd2) (w 0x21c5b9817f085e 0x9cc4c78a1b0f22 0xf4c00c87190e1a 0x12e421d84f10322)) (q (w 0x23943fe8c990f72 0x237c46388e911b6 0x295470f88b7104e 0x6141c28bf514da) (w 0x3041fb84c5105a 0x11cc0a184928273 0x106c2a8852b077e 0x397c15a8ca90a12)))) (q (q (q (w 0x2b74308832519fa 0x17cc5038d710c46 0x30419c83f70272 0x61671b889e8273) (w 0xf263538e031849 0x240a1fbc63b113d 0x14ae4668a511e6a 0x1d92308ccc70eb9)) (q (w 0xd6c22a89830d0e 0x23d457888f10266 0x45447c88a30fbe 0x1a1e26289ee8c77) (w 0xfda370c7d111e1 0x256c416ce7f01c6 0x14ae24a852b15de 0x45424a882d15dd))) (q (q (w 0xf245d7863a822b 0x3042628b1b1c06 0x138c2418a51092a 0x18ee09c891b08f2) (w 0x18ee31d8c051141 0x272c65586e111e9 0x228c3dd830f13de 0x1b8651b849511f2)) (q (w 0x3c12416cb3d0735 0x21a43d987f701de 0x83c67e829b105a 0x17642ee85090a6e) (w 0xce42e1863d04ae 0xfa42958a51126a 0x3a0c27a87190da2 0x256c3708495146e)))))) (q (q (q (q (q (w 0x294431d84b909be 0x30409c84870906 0x272c08a452b898a 0x12e426286e10a56) (w 0x30431d84df12b6 0x45609c848314a2 0x45446d8f4109f5 0x28dc31d84df12b6)) (q (w 0x304262848314a2 0x14ae6a781158272 0x18ee2958a550d0d 0x1a1e3ae84df0791) (w 0x17642a184fd1b59 0x178423487590e42 0x11544c189690ee6 0x2bc4478893d0806))) (q (q (w 0x17142628e0309c6 0x23e423c84950c5a 0x1a1c47a8a551172 0x4e431d88c911de) (w 0x16142dc44698182 0x25a42f0873b0c8e 0x32ac478893d1306 0x23d423483850972)) (q (w 0x23bc47c868714aa 0x45409c84950c76 0x38c3f244698182 0x357c068818b0fb6) (w 0x295437e8aef143e 0x4e424a84c50a56 0x36940a0454388d2 0x14ac52a899713a2)))) (q (q (q (w 0x137c1c28a0312b6 0x4e424a84c50a86 0x50623480c1022a 0xf2400c8b150e2d) (w 0x1a9c27184b10776 0x45409c84790182 0x302c68244698282 0x50423484df0c22)) (q (w 0x45608a81390182 0x13143ee8afb0ff9 0x4e446d865b092a 0x1ff20a0c11511d2) (w 0x137c4ad87b9177a 0x196c24a84c50282 0x30409c88df11b6 0x177208ac11511d2))) (q (q (w 0xd0c14481418906 0x4cc24087070cf6 0x17cc46488f30fbe 0x61421d8e7e88d3) (w 0x13c654c84f509e2 0x357c5398bb3097d 0x1c344ec87190cf6 0x142440984f08a57)) (q (w 0x125424185d90a56 0x138c20d84170956 0x11e4625835508d2 0x30409c81150be6) (w 0x154c6954469898a 0x27142ec88430a12 0x353c73383830906 0x312c27183bb08d2))))) (q (q (q (q (w 0x45406085f308f2 0x66c56844698272 0x236c26284950fba 0x17cc23c8c4b06aa) (w 0x45425587b90182 0x22822a1c8a10272 0xd5424a84c515a2 0x3042f984791896)) (q (w 0x12ac3dc87dd0336 0x4e408a846911b6 0x353c07188e48c23 0x11a446388db0c22) (w 0x11a609c8495098a 0x12ec4538d7d0e0d 0xbdc1fa8355070a 0x240c3df8a0308aa))) (q (q (w 0x237c4668a5114ae 0x131423484b911de 0x45425384ab0182 0x2abc36044698272) (w 0x87c15f83450bba 0x15642bf8a5d1ab6 0x4cc1aa85f3137a 0x184457583988c23)) (q (w 0x4cc0cc8ec70d8e 0x17cc3dd87df1146 0x502308c3550956 0x15e452e8cfd057e) (w 0x5062f989bd0ab2 0x18440a0852b09e1 0xd5425585f3092a 0x641368dda8283)))) (q (q (q (w 0x17cc0a082b506fe 0x106c20885430283 0x312c27183bb082e 0x30423485f308f2) (w 0x13c609c8115098a 0xcac6a8853b0e29 0xdfc4728b530a87 0x66c2788d4f056a)) (q (w 0x231c46d87b90fba 0x105c20d84110282 0x13142718c4b0776 0x12ac06085f308f2) (w 0x5062348139022a 0x50426f8cc70971 0x4e408a84a708d2 0x197445940c18182))) (q (q (w 0x1fda08aca21125e 0x227c45587d7174a 0x22b408788aa8273 0x1f32087c1151166) (w 0x3d4c27987a70332 0xad66dd88d88283 0x2e82234cad71d39 0x3acc533872b0bc2)) (q (w 0x1962278c3f50dfa 0x13c43fd46119e52 0x203a31dc8071012 0x23643f589231616) (w 0x1b8609785288cb3 0x1f243f4880d10fe 0x23ac32b88a08e0f 0x1f6c5f787fa8e2f))))))) (q (q (q (q (q (q (w 0x1f8c5f788068ebb 0x1d7625d875d07ea 0x272e3ed8c310ff5 0x24744048ded0b81) (w 0x234c32986348b83 0x8a442149ef9c5a 0x10f450e4a21853e 0x27365a589cc943b)) (q (w 0xfde4648e8907ed 0x120402580850cd5 0x286c4ec842d0976 0xfd421e84f70e1a) (w 0x1bd409b84808097 0x125c24d8705086a 0x1de45e08b6b14ce 0x19ae13b8788810b))) (q (q (w 0x1bbc26287f5143a 0x287644983f51116 0x2874536c1970fe9 0x30444388831116) (w 0x1bac0748ca2943b 0x299c088811308aa 0x1ffc3c983f5010e 0x21b2539c8c911e6)) (q (w 0x1dfa557c8d71aee 0x201c3fc87ed0096 0x1e843ca80848097 0x2abc0258df10f36) (w 0x23e46bb8870810b 0xd3a042ce77010a 0x212510c3511442 0x1bbc0a985c5098a)))) (q (q (q (w 0x34c2568c0c109ca 0x26c47728aab046a 0xbd45c0810101fe 0x26c615281fb18be) (w 0x23ec4978cc31aa9 0x287426289b115a2 0x2aac78c85b09557 0x2dbc15c45b19d52)) (q (w 0x16c613b85b08573 0x16c62d8827716b9 0x1bbc2628d8d0f21 0x3d0413b88c711b6) (w 0x37ea2d8c5b111b6 0x1e6a555c6ef010a 0x2b46236817d1e7a 0x5f22d8c5b10031))) (q (q (w 0x26ac11f4ad79e7a 0x2bae24b86f4847f 0x7fe0ff810315a9 0x150403181470385) (w 0x299c4794af19326 0x13841dd8c2495f7 0x16c42848ad91a4e 0x3c04a8c409637)) (q (w 0x9ac13b800b0022 0x305c27083bb04e2 0x16c42848ad9143a 0x1e422d8c0191636) (w 0x2dac21e8a1d84ee 0x1c5c26288db1e82 0x16c62d888c710a6 0x1eec3c98f3b0ffd))))) (q (q (q (q (w 0x16c238bce9b10e2 0x2c7c2f545b19a9e 0x2a243b18da70c6a 0xd9c38189d914b2) (w 0x161c1fa867d0976 0x1d8c60c855c8bd7 0x1cbc52f89d10e76 0x369a33ec43b0b0e)) (q (w 0x1154445867d1da2 0x220c44a88990bd6 0x131444388931136 0x25322f5c1150a3e) (w 0x71a397c1fd10ca 0x21965a589cd028e 0x2aac539472f8e5e 0x3514137811516ba))) (q (q (w 0x1314397837306ee 0x2da44d881530b8a 0x2aac47d472f8bd6 0x21608a8b5d010a) (w 0x29ce0fe8ab11299 0xdcc1bb826f1a89 0x2da43978a7310ca 0x54c2f589b1010a)) (q (w 0x2d922f5c4c50b8a 0x2da42f58ad91606 0x13942d88d270032 0x123c56a45eb8182) (w 0x26c66bd81f70e5f 0x10ec52f873b154d 0x1447a8873a94bf 0x1c7c3548225154e)))) (q (q (q (w 0x297c582856f03d2 0x4fc2c3843b06ce 0x220c44a888b07ea 0x147c44388931136) (w 0x227c4b587b680a3 0x33f24b5c6ef1192 0x9c2a982650452 0xf3c0fe84930a6e)) (q (w 0x33f42a98be694bf 0x15cc52f886506ee 0x2344716856c94bf 0x694652456d91b2) (w 0x15b439688f3123a 0x27641938a890e1a 0x8a425f8cfd0e06 0xd3c1a68129043e))) (q (q (w 0xddc67e41a589fa 0x2b7431381a506e6 0x297c22a85d70ba2 0x30cc21141a5898a) (w 0x2b44025456d9146 0x9945ae807f0ada 0x288411482690252 0x253429d855319fa)) (q (w 0x145c0a9886503fa 0x15b60f98dc28097 0x8a44c9804b12d5 0x15cc2b68cfd06ee) (w 0x12542558483090e 0x171402886ef034a 0x7f429c404b898a 0x70c1a641a5879e)))))) (q (q (q (q (w 0x27342e8c9ab028e 0x33046f7472d9696 0x694396816106ee 0x2b6460b84e10776) (w 0x171426280510096 0x13942f585b10182 0x14642a88fa8097 0xa9469981f705dd)) (q (w 0x5240a3882482c3 0x21960ff8af08bd7 0x3a2e8c1490ba1 0x12c00c496b845e) (w 0x2ca47a08de48097 0xf3c0fe85370a76 0xd543334a5f8e5a 0x10ec471858714be))) (q (q (w 0x222446d885311ca 0x131402588c711d6 0x12e2d884e50182 0x1aa440d80470449) (w 0x2d940d2871f08c2 0x13f40f4824515b2 0x4fc33e8b050ade 0x226444583f50b0e)) (q (w 0x221c449889b112a 0x11e28f85c5098a 0x14dc09fc26d0ac9 0xdbc39683cf03fa) (w 0x16c46938019008e 0x11e272804b0182 0x7f40d2813f1299 0x349c429836f0e5a)))) (q (q (q (w 0x139406080471112 0x1e22023c04b0b62 0xfd43fa827316da 0x225444580190ca6) (w 0x4fe44388931136 0x28840ae8267194d 0xdbc136872d16d2 0x131409f801902bb)) (q (w 0x22240ae8852827f 0x3040258047027e 0x222a023c5b109ca 0x12ec3818a590aba) (w 0x226444883f50a7a 0x221c449889b112a 0x244058404b898a 0x2160a980850352))) (q (q (w 0xfdc57d8e830785 0x14242e28f13010a 0x2bec0cb82b8810b 0x43c234833b1bee) (w 0x21439683551e12 0x12c30885c5098a 0x13942d88b6508aa 0x138420e84170182)) (w 0x64023850915b2 0x10b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,477896845173195353846318374943),(10,3925385817382702776461946627131732947917479950),(12,174),(14,133606165790750),(15,59485062437019639940388342522091995207),(20,101167351849095),(23,8892398125847945208020),(26,9335174029561080512725),(27,1139543212648267957),(33,4888595568657767060404891605606545),(35,1135040712465506525),(36,2535548817783202240660741470543901),(37,41875712499088505114662720760181309498),(40,1135039063197065312),(47,129207784038539),(55,1139544311555645621),(62,4462635250374772020399927075176592),(65,30509995299703008737437946126565901905083842576401),(66,76171477315285565088202843),(70,193138594659002634868287946758),(75,11678122127),(76,13577312604388663763017),(80,9335115476167445512380),(84,8707854107422428897417),(87,138554572284001),(90,57491423260008244302130942364726018066),(94,282270278373146871828672757766),(96,16309264443),(98,8117414157133615882380),(102,116010826260627),(103,133605830647955),(104,12766200791903456444442),(107,567622228614437842636289078378078121730074),(108,1139547611097038878),(109,1139544862318485692),(112,13577380161131182161997),(113,508960090381549647),(122,14462490561363849658374),(123,828762948898070675),(125,828762948495417479),(133,2596428236058637063124955347599392),(136,3473536),(137,4722722284834474082321),(138,138555109671041),(152,7505115550093248009750285254524978),(156,70729244699812027976867904),(160,105563586494497),(161,9335174031207394910359),(162,14955417426364607916704153666395979791),(166,12483526811),(167,3383607),(171,97025631923314147166126112),(172,264946977058585738679398146062),(176,616567590331079147607972741289),(180,995398333932773533),(194,864776896872300577),(210,127008761045127),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,99515601338502),(255,1094501715594895495),(256,819750800968704134),(257,1035927981531660455),(258,1035923583082487942),(259,1035927981128999046),(272,1121529912375042229),(273,921139219441970303187357958226),(275,11622399079290814029853),(277,788225053686874251),(279,102815948316811),(281,111612913737874),(286,8707921672960839467182),(287,73450877460084016599351430),(288,8633913992245169733770),(291,57491443542417847953778846112267059206),(292,8966176069101918019757),(295,6899861494274374975636),(296,1067478468093370536),(300,41875144472763757057525538908229812372),(302,138554573168781),(326,2028404386284037923462673126735878),(329,500934528691930236319462996151055676285041),(330,11806492703664235683872),(339,2596457949340253374254621141884954),(341,837769598330101906),(342,1103514961828012178),(343,1089973376486105234),(345,136904701657289),(346,1134992873239355453),(347,2515266406971510306941989988876316),(348,1427417852832886911765096263452624867691855903),(349,4237315833064303522959802078134545244209348674),(385,123617129618052973334986786),(388,626472924366164552817562976456),(390,614090803668378250074473054287),(410,74960522106096258303393944),(414,136901480038553),(415,111230510556028852398596199),(416,4949509652880746804506025752485967),(448,4722803382616404271135),(455,1135012671898673308),(458,1058452027854921882),(463,41377150591097325381933436711313350817),(469,4464621031975742021649),(472,14794739153262386675778),(483,702614320642777113),(484,5132063721434494096578526498627740),(493,4722848418062922276878),(494,132506990485703),(495,7416487435122425118868),(497,9298023790046486437952),(498,136903225057464),(499,623997043402050974995499638963),(504,1116958684392939547),(509,262466865186225991416331452422),(517,12765583798204147130397),(518,307042076882487431396084695084),(521,16913465473),(522,129207784284330),(527,1139514620849135674),(529,72542633375177582339096608),(548,1085492868750647441),(550,38689795678270884193894432),(552,16107839632),(553,14295900304),(557,1522266157712302098),(558,1630361895557636173),(566,316941969902739716659048824849),(567,921139219441970303187357696050),(568,133055471313042),(573,623997044361407791257462669479),(576,12765628834750780792858),(592,297135835857880420980431011864),(594,15052993570294320398402),(598,316949224343182217754622492704),(599,136904701657257),(604,1139536064882999453),(606,2596388617443686705935619627155482),(621,623997044361407791257462661287),(626,16913244316),(627,119309361143986),(630,316950433269001831834041417760),(631,1103484725190959131),(632,601677549331117465749892587599),(633,702645109115854879),(637,9150269678078216847392),(640,194620672491619),(641,139104530219221),(642,16242262243),(644,15705358563),(645,16242229475),(646,136355885326525),(656,4464548965583463874585),(660,10551785325185745502233),(661,874059421176295198406792937531),(666,282281160255261593010564563010),(672,1094478076094898330),(673,42041886288386469745518137609799983136),(675,11806749426435853090841),(676,2434166482744992868098160277864488),(685,1135033556780458077),(686,111225787599529900205940815),(687,1117024664621465768),(688,1080992019110232232),(689,74962293209726508034818248),(690,1117024664621220008),(692,8458081755156015649691427482067026),(694,1121523314097250473),(697,1121529911972421813),(699,139104060145757),(704,9335174031210683580598),(709,4722929499351238410332),(710,76473745663678468708729019),(711,1139544862318100653),(712,626472924476876542457211945160),(713,100957333674368742474727496),(714,277331515939561726010775109666),(715,106390084321065885076029457),(716,7383693401798483610300883088785451),(722,1058458625931436205),(726,1135039063399415980),(727,1080994218401956012),(728,1135040712935293149),(729,94018513068170),(736,39881586343669805999375561905334886414),(739,1878064824006098994),(742,11437499272096421175334),(744,8965964399367662297222),(754,113643749955256794804297784),(756,9187577558973267247304),(757,842259452384034894),(758,297140974714950986839901093940),(759,7627107077052457967525339045756980),(760,139102986346675),(764,139104530112690),(769,138554573168844),(770,9335156008563756302517),(771,9150688575525389566132),(772,626472622134709629916601049248),(773,842270998262898835),(774,1135043461982617780),(776,138555110064257),(782,103916131229862),(791,316950433453541336762848837711),(795,2596457950851484440261049218203698),(797,601711403275524447325481820190),(806,9335151509361906786461),(807,3539072),(812,104581381609606656260014171),(818,14351864145614343323654),(820,14499438098204019736582),(821,1085469776522199056),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,842270998598623371),(826,3449143),(827,37783101309046965024546848),(828,3514655),(829,3547451),(831,3350793),(832,138548935098401),(834,601709891897159250223108923542),(835,626472622245421642648745910489),(836,12987052816778924777545),(837,1139544312226742453),(838,3579082725450198769693),(839,1139547611231649980),(840,73450914529229594131062918),(842,1292596872448065586),(844,136905573728409),(845,2351232),(846,576493741612023834),(847,14499591248083033849922),(848,30225396254380090508771338),(849,846779546028261515),(850,14647165200672710262850),(851,14832705692),(853,1121530463137759433),(854,1135043453593067613),(855,1139516821147631786),(856,10589007612394074669088),(857,1400676665629884454),(858,1139516820946133145),(859,3547447),(860,3383611),(861,3416379),(865,14020088512500852293692),(866,80273610948675),(870,13577871053491303882831),(872,3547457),(873,436884902009831455),(874,1139516820946133137),(875,14942313105852063088706),(876,80273610948638),(877,1035926881885814886),(878,1089970077414260850),(879,12802616901239220863008),(880,10551947467966604615705),(882,34156139369260889183739936),(883,3023183),(884,27808651518889292021841934),(885,3481935),(886,3514703),(887,16913006721),(890,34458075586179676921987090),(891,1121502422369714342),(893,15772237997),(894,3408000),(895,2842911),(896,1026942225639629000),(898,3514715),(899,86447346507247450219020379),(900,75263602219314245438480520),(901,1080944184179867760),(903,76167049560712990027276353),(906,4169432588352093806624),(907,6715299469147065024591),(909,1139547611231781084),(910,53330676473881),(912,3449191),(913,1139544860908855477),(914,133605831155925),(915,7181434955),(916,127008761258150),(917,3416427),(918,8965964399368870273158),(919,1094490720478617766),(920,950328247362216010),(922,1139516821147566234),(923,1094504467595583709),(924,76171477310752275358351477),(926,9150449851754151936057),(927,70376328364112),(928,563012083009781840),(930,8929075414271926919334),(931,3416435),(932,3449203),(934,35063091961364546388115530),(939,1053922586415644778),(941,136905506963669),(942,104580717175522187203534930),(943,1441220604597854264),(944,9334921798841869369497),(946,576493741612089370),(947,38689205292378633242099729),(948,131954281291901),(950,70376328331344),(951,576511335945879578),(952,576493191252230170),(953,3440768),(954,4612122915974116999197),(955,1589841041568497696),(956,563003285842886688),(961,563003285842821152),(962,1099011913835520147),(981,810742502202212376),(982,16644055118),(999,9298244509318241714380),(1000,4722911480553876947000),(1015,623996742093032377856596476104),(1016,599233709660938544266187636774),(1032,819754099772031030),(1033,1121528814205984976),(1035,100065289355297),(1037,837749804301860922),(1039,864771402066083904),(1040,1121523865061171383),(1042,80273610948686),(1044,80273610948698),(1046,96723215973969597569703968),(1049,1032515439619671655611281924127),(1051,8929066404872709161106),(1053,563016481458978920),(1055,126457260597391),(1057,1026919683100868776),(1059,1135006073687965820),(1061,34156139369260888915304480),(1066,1080992561818869856),(1067,127558852591785),(1069,9150666051479267909830),(1070,1121523315305160857),(1071,13761568335255637671942),(1073,1139544862251368636),(1074,8966158054703408537757),(1082,1099011912359174291),(1164,1117019161626460249),(1165,12886179873),(1176,12322934001327489499206),(1177,196819561537603),(1178,125359158403281),(1179,3383583),(1180,38688024574631287741136910),(1181,1445673074652561430),(1182,1117019159009239136),(1183,1292603466162044960),(1184,69518842983037269615321177),(1185,37783211921949165929889821),(1186,1292603466162077728),(1187,1117024659184681049),(1188,10551947470165694996502),(1189,86447346525242053827764246),(1190,1053969871388590215),(1191,103366643826715),(1192,3449209),(1193,3088705),(1194,38690090862208707044245536),(1195,1117012018828288152),(1196,1094503917638443206),(1197,125358889861273),(1198,299615645461932312132019552281),(1199,36574286124865180886564896),(1200,1121523865061171353),(1201,13577380165530571038800),(1202,106114617376801),(1203,316941969755170267668999782414),(1204,3383424),(1205,8412557569709195894923),(1206,576527280542253112),(1207,2891904),(1208,576514084523606048),(1209,61149599567608199878102809868120236129),(1210,1080943081916342302),(1211,2028448957264014187371642338213922),(1212,74958713987363625830187038),(1213,3481959),(1214,684613670324084766),(1215,824256599686439062),(1216,3088512),(1217,544999334170386520),(1218,8966176069101918003375),(1219,8681324441756734285428465414176794),(1220,74962256293719262832951494),(1221,1508776251497447504),(1222,584376615431939793531317059724),(1223,3547423),(1224,1058448728514674830),(1225,1094478076094898346),(1226,1080949679992873053),(1227,3506304),(1228,576491542320398358),(1229,134704335896755),(1230,101167351095319),(1231,108205613165563492789141574),(1232,10551947470165694996494),(1233,86441775180659589822799886),(1234,9664208929),(1235,111225898316026437010325561),(1236,124523824041332732282282016),(1237,1094477525801844870),(1238,11437526296992653131814),(1239,96718788228419618752167965),(1240,9003105609685856084137),(1241,10551974489564368805902),(1242,710651029405472784137509625887),(1243,6752314571529672384654),(1244,38688024574646132423262234),(1245,725165861937872960),(1246,1139543212648366288),(1247,1044962122311065775),(1248,68311392898444387619962934),(1249,136904768422041),(1250,1139547611231568050),(1251,851266649557827642),(1252,75264635376620353927921814),(1253,10552240221736747139086),(1254,73449180359629785277874310),(1255,851266649557827614),(1256,3514721),(1257,2892097),(1258,37782510941179012280967200),(1259,102816753819802),(1260,3383643),(1261,279806791223248854758038175773),(1262,2842939),(1263,105565599572026),(1264,9298212923638247186507),(1265,3121499),(1266,1080992019110232231),(1267,1134987379708313724),(1268,80273610948704),(1269,139102986404013),(1270,2629943),(1271,114856808354456192248676430),(1272,16980418780),(1273,1022423230366212264),(1274,1040432131183337622),(1275,3416445),(1276,1116998272918749241),(1277,8523422688884410474671),(1278,138551418585212),(1279,14315123807345938333762),(1280,2842752),(1281,16980418748),(1282,56826413437437686706446470),(1283,1139547611231617208),(1284,106115422896301),(1285,133606032556210),(1286,16309330098),(1287,846779546229497995),(1288,103366643826827),(1289,13023977812529334452253),(1290,1062978718233223343),(1291,1139547611231699122),(1292,1094504467595583658),(1293,3383631),(1294,132502895935504),(1295,3416411),(1296,73450656103665879947215002),(1297,9298280537558256320614),(1298,138551418126448),(1299,1139547611231748312),(1300,8966135548799832473751),(1301,2744607),(1302,9298028294199628144764),(1303,128101762514974),(1304,1103483076057931942),(1305,16644055070),(1306,16644055153),(1307,16644571265),(1308,1139547609419415733),(1309,1044962120432017583),(1310,1040432130981970062),(1311,1134992872366907451),(1312,70373106745376),(1313,68723839074333),(1314,842269348726947979),(1315,38688024556616889231654926),(1316,1139547609687883957),(1317,1089999759597133854),(1318,116560246309013),(1319,85768349671451),(1320,16309330130),(1321,576478346570022926),(1322,16644964481),(1323,16711983288),(1324,3481969),(1325,16912711773),(1326,129206173802669),(1328,3383667),(1329,316932297315501120111107112986),(1330,2028448957264014187361744988487686),(1331,4722848418613416312911),(1332,13872496542762679066649),(1333,102816283836477),(1334,837722861367410721),(1335,837701418608730139),(1336,73446966471072129072193565),(1338,129207784136843),(1339,11806492734451232464928),(1340,1139543212648317098),(1341,96218408665131),(1342,96216797241383),(1343,139102985822269),(1344,61149599567608196705190767747211780193),(1345,1139544862318485724),(1346,864757652734271518),(1347,1117027414004408500),(1348,3481963),(1349,139104060407989),(1350,139104597278893),(1351,139104060407981),(1352,16980345005),(1353,11585073225236054728730),(1354,124528694319555208301748304),(1355,4464621025928092966944),(1356,131954281291873),(1357,579410950118593028835812794400),(1358,131951059804241),(1359,1135040155125456974),(1360,1139544860908855483),(1361,14020088508102268911676),(1362,100617059377302),(1363,1657393389933256784),(1364,864795044787683484),(1366,71333707672649395509747776),(1367,1116992768381034528),(1369,8634112159971199967296),(1370,1135041812513890484),(1371,616567893005251421378190950552),(1372,76473524293741835787444381),(1373,136903694680233),(1374,1058442130840731787),(1375,1914089222441615402),(1376,73450729886136376067539078),(1377,5132019140479514595132232758034582),(1378,69955552220664109067963232467118645286),(1379,1094477526070542490),(1380,869297544030929050),(1381,76171514204269013099806900),(1382,12765561280206010277917),(1383,7969822195093433688199),(1385,1099011914909311159),(1386,1094477526070509718),(1387,264946977058585738679398121486),(1388,133605831188693),(1389,136905573867689),(1390,136905573990569),(1391,9187577560621595115701),(1392,626472622171585122908642083016),(1393,38689205305894379926560790),(1394,1094498968359362743),(1395,614090803521065521110080823354),(1396,264946977058585753522872246294),(1397,2454453842597533747582325095989266),(1398,563016481593032760),(1399,576514084792107040),(1400,8965964399369407144070),(1401,6936818042713121456274),(1402,563003285842837578),(1403,8855085744102180618272),(1404,1099011915513651410),(1406,11806479192865420607517),(1407,41875732786451682312077987517155360936),(1408,1657391190909780009),(1411,869298094524833945),(1412,1441218405574377497),(1413,104576031414278396255133725),(1414,12987052816778052313120),(1415,69823878608786598065922194),(1416,134702725243050),(1417,475421870977296535680889659425),(1418,8966144546653036994713),(1419,12765709902292852490266),(1420,96218677321870),(1422,8929066404873044705419),(1424,4722776342873476685846),(1425,576478346570055702),(1426,7626800087267668160892827654226016),(1427,869297544366366874),(1428,13577312604388730871887),(1429,576529479565672508),(1430,106390195037559124419411993),(1431,76473708770192521587777689),(1432,57128644878783260614418486),(1433,8486475166888049688710),(1434,136903694753961),(1435,1103484725191131290),(1436,1040432130579177622),(1437,6936818045462168944774),(1438,1116992773347090489),(1439,869297544769020057),(1440,1094507216374653129),(1441,1121523865061089449),(1442,13208413754460270772294),(1443,189339275281213834592164358287514646047600592473735324),(1444,100616656699542),(1445,846779546028187787),(1446,1139540462862180509),(1447,37783212016548400826384464),(1448,1058449279075721355),(1449,98967590600794),(1450,1121530463808970968),(1451,1085473625149374632),(1452,1040455771153162409),(1453,4807475826508591366795195292188810),(1454,12886081569),(1455,134702725243019),(1456,1121529911972389045),(1457,12765561280205473407007),(1458,9298276039463033012434),(1459,4722911480553877020751),(1460,16309346533),(1461,576514084792041504),(1462,38689205310393034637303825),(1463,2596457950850820285393709006323743),(1464,38689795678261536532955168),(1465,10551893412126692425745),(1466,576478346570055694),(1467,129758144512204),(1468,1058448728716075162),(1469,12952748048),(1470,4612231007314720849945),(1471,23112715662002302228432309166132582851570623021206),(1472,1094477526137757862),(1473,6936818046012461826194),(1474,118761349242903),(1475,12322934001327489499150),(1476,1121530462130938039),(1477,123615100291544634567647238),(1478,133605831123122),(1479,104580938887724695827374139),(1480,2973824),(1481,102816485294234),(1482,534854176828936409132123234440),(1483,9335151511563212128460),(1484,123617277192009961460531234),(1485,76171182126824894981734459),(1486,792358097817877918741038563360),(1487,104576695564619044209549341),(1489,576496490391011357),(1490,38689574245281106233647133),(1491,70373106712608),(1492,869295345544462493),(1493,596758433233301074223644999712),(1494,131947905630289),(1496,8458366497383761163934009743867930),(1498,41210997066852412905024768521708699798),(1499,34155069322960336895287313),(1500,68727060914256),(1501,316932297315483092517182980121),(1503,4722875442960026689568),(1504,28723388481),(1505,1139539913106366621),(1506,132506655146185),(1507,563013731606028348),(1508,1139540462862295197),(1509,576496490458316832),(1510,8560329705972183711912),(1511,1058449279075868826),(1512,1139544860908806301),(1513,8929061901822569136274),(1514,626464157735231702525732356240),(1515,1139543212648317132),(1516,4237315833064222388369022851401518292576829506),(1517,132504104632350),(1518,4722722284834474115089),(1519,5608386712492495798350),(1520,475424591429361582716973351048),(1521,1121523315305275561),(1522,819708462119526417),(1523,136904768684201),(1524,940909693458729988909940834361),(1525,68723839295520),(1526,38689795660247138023440416),(1528,138544975421470),(1529,1139544860908757149),(1530,869298094457725081),(1531,1062978719844114637),(1532,1012658830855501810954313785354),(1533,136904500256972),(1534,132506990739537),(1535,1121521666105114777),(1536,136905372663977),(1537,1026919682631073959),(1539,1044962122311000233),(1540,129207784259722),(1542,9335119983616638746824),(1543,96718788498638895130804256),(1544,1441220604597854240),(1545,106115020071065),(1546,111225898316026437949988943),(1547,1121529913046163637),(1549,626472924366146514227314466984),(1550,1139547609687875765),(1551,8929070911221921120426),(1552,103366643761299),(1553,576524531696156754),(1555,698128313134342166),(1556,842273746773524627),(1557,118760544583763),(1558,842273747780214938),(1559,544755278406032920444406988938),(1560,10551947455322220896270),(1561,977381181140508729),(1562,96218677100583),(1563,85771571437601),(1564,98416425255046),(1565,8966135548799832473746),(1566,837768498281513018),(1567,1040432681274695830),(1569,8523413684433464967302),(1570,8523413686082732408966),(1571,65289336892081614470955143),(1572,6936818041062713122950),(1573,1139544860371943580),(1574,15369437304),(1575,76171182131347188388020363),(1576,127008760782983),(1577,1121528813870399654),(1578,139101979648157),(1579,9335174031210079281335),(1580,1121528814205796553),(1581,129207784546474),(1582,13577380161131920351249),(1583,100617260753031),(1584,136905574195369),(1585,1103511113872875695),(1586,1135039056150757441),(1587,316941969902793786245742067738),(1588,1089967324742025232),(1589,1026926829993582727),(1590,8412584591307698462866),(1591,98967590600734),(1592,9298276039463032750258),(1593,842269349062525062),(1594,6899915550115495256198),(1595,1661872248267030542),(1596,316950433158366397340139995150),(1597,8670987630975357599883),(1598,864790096045736000),(1599,102816283992218),(1600,1116998273120755879),(1601,1094503917638443174),(1602,102816753819818),(1603,76473487157030168680571050),(1604,6862977020473640075402),(1605,1139539913509134509),(1606,1139539913509036205),(1607,102815948423322),(1608,102816082665626),(1609,9335151511563211866284),(1610,824254950485901447),(1611,9150287705671201398812),(1612,1116976276981891161),(1613,36574175471427282584936465),(1614,102265051127866),(1615,846779546430816403),(1616,12322906976431257542726),(1618,12987016787981905813536),(1620,1139547611231781052),(1622,1058470169796796554),(1623,7969714102104837218440),(1624,102816283992234),(1625,1085496717980590253),(1626,9187577558973266985127),(1627,73146875099735434166681735),(1628,1657391190910009447),(1629,106114617409569),(1630,1026924630970359976),(1631,13208386729564038815782),(1633,1134986279256858705),(1634,702640713217220636),(1635,15772459212),(1636,1058444880022667402),(1637,1925349),(1638,869296445190422700),(1639,75264635363083714307678375),(1640,75264635363083714307678358),(1641,9150666051479267508390),(1642,1121523863249158325),(1643,79172421288017),(1644,1121523862846480534),(1645,9298240006267967209642),(1646,564555066033151200969620537478),(1647,1026926829993582734),(1648,10470162465),(1649,1116991675178483832),(1650,12765628834200420999194),(1651,13355924648408021327914),(1652,9298023757610624966720),(1653,85772310077578),(1654,6936818046562217574567),(1655,1139540460647669941),(1656,101167352135833),(1657,1139543211641364653),(1658,1139541010403442861),(1659,68915893003521162070081711),(1660,1062978719843836079),(1661,8412584591307429724294),(1662,124806650757288),(1663,109414723493166649204105314),(1664,74962256293718160435437736),(1665,8412557571359201657000),(1667,9298249016208954138736),(1668,819684821075894287),(1669,8670987631525918752924),(1670,113643749955257346237980728),(1671,1012654900665982928595003260938),(1672,106390195001530327400448017),(1673,68915671624569631903293579),(1674,8412584595156257628305),(1675,1094477526137757831),(1676,1135039063265132714),(1677,12987084339227268481054),(1678,8412566580757748146344),(1679,101167352135827),(1680,1040432681274720431),(1681,69823878640316744065187990),(1682,563016481593065532),(1683,16913244361),(1684,837755296490446875),(1686,11437499272096421175318),(1687,1121528813869793431),(1688,1022419932166848682),(1689,1121521114201645228),(1690,1139513522210095258),(1691,616567892008974100318041473176),(1692,1053941280395296874),(1693,824254950418882710),(1694,4722776342873476685838),(1695,38688983890906357032017937),(1696,846779546028318867),(1697,1026919682631098536),(1698,76171477315282263801692328),(1699,98967590600782),(1700,828762948898177171),(1701,85765866643483),(1702,10552240204141474078734),(1703,1974465),(1704,1139547611231748280),(1705,1139544861982597307),(1706,544988887400448032),(1707,544988887400054809),(1708,9150422813659686715424),(1709,98967590600800),(1710,544988887132012576),(1711,85768014356507),(1712,6862891406993494630427),(1713,79167052046361),(1714,1139516820879220896),(1715,28455182449),(1716,96718788228420168440864793),(1717,134703060787329),(1718,10588994098295986184221),(1719,96719821516324065698578464),(1720,16711983320),(1721,74962367014719950362697903),(1722,837769598330101899),(1723,66524816007200),(1724,1121498023584800846),(1725,1099011913835569335),(1726,15975317252734481530905),(1727,1630397080600928330),(1728,123315045737123898500644930),(1729,6863017558368784269427),(1730,20106601885204116591857456178595725346),(1731,117570471193471488694116358),(1732,1121530463808970936),(1733,8412670172893012959369),(1734,4722803382616336891921),(1735,126456052375686),(1736,282280555386455861530536280082),(1737,12802549347244810297376),(1738,1121529912375124149),(1739,117570471175457090184601610),(1740,4722803382066648186909),(1741,16616688732437931716369072554770653190),(1742,1121528812863299737),(1743,1121502422705283232),(1744,9335174031210683621558),(1745,9003105606937009897652),(1746,72541157563590242978168911),(1747,109412398870107956041179215),(1748,139104060121269),(1749,76473745663674069051441309),(1751,12766142244557404200991),(1752,8929061902373466005673),(1753,129204227268747),(1754,9335174031210683146397),(1755,14020088509750865256508),(1756,1094503917571121322),(1758,960671696029278924051612762146),(1759,106115422855322),(1760,1103484724587069579),(1762,131950053400672),(1763,106390195055573522660458513),(1764,1139547609419391129),(1765,9187577551825501847724),(1766,626472924476817989062301679784),(1767,626471110534501579180253347979),(1768,76472970648195005167239307),(1769,1139514622124294240),(1770,131947905556510),(1771,1085492866602918033),(1772,9335119933581074186256),(1773,8707921674059747000488),(1774,9150404794861318774800),(1775,828762946549137542),(1776,8412544060560386654376),(1777,16980418716),(1779,1134986277444886544),(1780,134702188167317),(1781,9298239962829606625341),(1784,4612122917624323768337),(1785,37480131907821365445066780),(1786,8412557569709464420508),(1788,68915671624570731414888598),(1790,1022423230030520473),(1791,8929264587446643253417),(1792,1693423836756484184),(1793,9335147005214604370076),(1794,74960116007446329566691358),(1795,1121528813870317752),(1796,15827716260403152658446),(1797,76473450479740092142649489),(1798,4722803382066446860314),(1799,10470252679),(1800,73450914358082910672863366),(1801,1103507265045233832),(1802,12483518599),(1803,8486475166888049926291),(1804,55617266144289887205113992),(1805,9335174016363987919017),(1806,76472675473257231524511897),(1808,133602945179801),(1809,842259452384034912),(1810,1139539910891774109),(1811,127008761127081),(1812,4722884429816101527578),(1813,58035080944080237218766879),(1814,1080992561818869838),(1815,6973711527561803710492),(1816,1116992768381034553),(1817,13577312602188029632529),(1818,1080962878159519856),(1820,53330676506653),(1821,27203930336646697224339496),(1822,594245071879327059109264850984),(1823,1135035756072149085),(1824,36574175471427285001297952),(1825,76473524271219437389439146),(1826,1058470169930997930),(1827,7084400972808057208860),(1828,9187573050975391776947),(1830,864776896872423488),(1831,104576031436796394391986205),(1832,15827869418528638058522),(1834,7084391982655930638369),(1835,125356406562984),(1836,128108406931627),(1837,34156102417216046910119953),(1838,7626800101776549144912080545464376),(1839,1139535513248047272),(1840,38689205305889981880049678),(1841,10552240204141474078742),(1842,9335169500120178032760),(1843,9335151511563211907253),(1844,133605830926517),(1845,950360687183601812),(1846,96216999133274),(1847,869297544567718041),(1848,115462009700441),(1849,59848285106969610317520935),(1850,8670811986741398143132),(1852,1080949682677350433),(1853,9335147007963584495797),(1854,846779546229506194),(1855,8855301930079440609313),(1856,864774697848676383),(1857,105563317608481),(1859,85772108308513),(1860,1116976276981882958),(1861,9150422813660022513722),(1862,871584746666182607667114770464),(1863,1139547609419407541),(1864,76473524077542662844252320),(1865,810742502202146832),(1866,9298275989428407902297),(1867,7140032177224197095782119742595104),(1868,871584749912845593437014818848),(1869,10201727009),(1870,940910601039015798629649203260),(1871,6789212565475876470904),(1872,8966176071850697089197),(1873,4722875442959758254112),(1874,871585959133813122043715788832),(1875,1135009369000501275),(1877,124806851911818),(1878,1089950282312065105),(1879,623996740063539188493866762271),(1880,5111781311830805532666432163913928),(1881,4722929496602325114972),(1882,127008760996006),(1883,127008761110697),(1884,71031291813405979613216902),(1887,133603012305043),(1889,9298276038908578627644),(1890,1116978479696125980),(1892,842273747645841542),(1893,1581229),(1897,299615645646426783814875996192),(1898,626471413319574983329378107560),(1899,7084387477404552478753),(1901,102816686727315),(1902,6936818046012461826223),(1903,68915671633582329186009230),(1904,564557484327566339441079713960),(1905,1080925489730166817),(1907,8929174493463661822102),(1908,1094477526070583465),(1909,109412029908202684592807978),(1911,55616380669045303061651592),(1912,133605830836371),(1913,56825306493165181198278796),(1914,85768417058849),(1916,12885540897),(1917,1035933474257379361),(1918,7084207325725359611937),(1919,12766200846878434131994),(1920,1116958684795641889),(1921,534848131166699065170480726152),(1924,1053912687723560990),(1925,1135040712532615389),(1926,125906967076897),(1927,1032515439619671655611617468447),(1928,1080969476101734544),(1930,6862891425685662310458),(1931,133605830877331),(1933,128108541304966),(1934,129207784677581),(1935,127558852821161),(1936,12766281934764289785882),(1937,8633652740031106474010),(1938,623996741834588785447566803008),(1939,794833676403340906399672008730),(1941,702640711069343775),(1942,1581201),(1943,56220363850866675018883094),(1944,12765561280206010277919),(1947,4722780864068645773343),(1951,1053947873034772511),(1952,105559626563617),(1953,1974417),(1954,864774697781567519),(1955,105562780581921),(1957,86441775126610894857117713),(1958,1134975282328379425),(1963,38688983800832165461352473),(1964,856682315837006543120836583439),(1967,5050854820096475570427928722767903),(1968,132503231930458),(1971,129207449002157),(1972,132504103895056),(1973,1121528812863414441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968112 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a41a7829f18d9 0x184437e8a1f097e 0xeec042801906de 0x304262804b09c2) (w 0x118422a85b109ca 0x11c2848ad916ca 0x231c18688ea8097 0x16c426286110096)) (q (w 0x224c26284f08097 0x226c44a8653110e 0x2c61368c3c810b 0x43e3b48c651165) (w 0x26415d8ef915dd 0x1bf44b489f70e76 0x236471688d3119e 0x43c46488cb116a))) (q (q (w 0x23d473f84f4827f 0x5764cb84f113a2 0x1e0a0f4cda511e5 0x2882112cf3f0876) (w 0xd54094879d04de 0x22b47af8b1716da 0x13c431d8a1f11ea 0x201a122c3f50dfa)) (q (w 0x914479891d044a 0x22cc3878928844b 0x5740f44245821e 0x91411284950956) (w 0x100c09f810f0776 0x2142848ad909c2 0x11c025860f0182 0x6426285c50b62)))) (q (q (q (w 0xdbc635872c821f 0x13841dd810f0032 0x13940608085182e 0x11c2848ad90b62) (w 0x14fc15d40858096 0x1bf4071874113ee 0x161c32988dd116e 0x138446d84030876)) (q (w 0x183c56c85c5098a 0x239447188eb118e 0x12c04288e10b62 0xe6a023c0470a12) (w 0x2bbc24b8bd90c26 0x27443638d55161a 0x265c4b4819713ee 0x220c44587f50dfa))) (q (q (w 0x221c0238567098a 0x22643288885111a 0x9d42da80c11136 0x10ec1c087f48097) (w 0x194426288831116 0x12c44a889b1132 0x18ba042c0c1110e 0x3ac44488dfd1d16)) (q (w 0x2146938f0b1116 0x11c272804b112a 0x22643288887111e 0x12e00c80c11136) (w 0x21620d84111429 0x43e13582711085 0x21ec40481971aed 0x4fe49388ad11ea))))) (q (q (q (q (w 0x27e45a28b8505bd 0x35da0aec8f110e2 0x3bea0f4c86d1df2 0x7a421d8ca512c6) (w 0x227c60a88a883d3 0x265c4e8815d03d2 0x1c8433a89690e76 0x32920aec1150ee6)) (q (w 0x22c447c880d032e 0x274409f815d11ae 0x43c6368115132e 0x13f4144829f0552) (w 0x2b6423c8d7b0bba 0x1384663847308fa 0x11c2628f0b010a 0xc04562404b8096))) (q (q (w 0x12e0258018822b 0x4fe1dd83bd09c1 0x576239847d1af5 0x23ea0f4cbdf1191) (w 0x1652112c0af1b8a 0xd941b382bb052a 0x27dc6528435086e 0x2bbc5b582b90da2)) (q (w 0x65c32786fd13a2 0x220c44587f51782 0x2234442889b10ce 0x9163778819110e) (w 0x15cc56e826b19f9 0x2fec239847d15b2 0xa5609f808509c2 0x11f42b98add1a6d)))) (q (q (q (w 0xa7c4a742b988e6 0x91414a80188577 0x11c2b3804b0c1e 0xc3626285c50182) (w 0x13845fd847d0bd1 0x6219dc13f1a4e 0xc341c0c33b010a 0x3042e284c5048a)) (q (w 0x3c2c025860f0ace 0x15844b04245808e 0x12540c88b350f62 0x353c44a80e3194a) (w 0x1fd432a89690e1a 0x1314443889b1116 0x3c2c693804b0182 0x33f2186c245008e))) (q (q (w 0x16941cf82811b3e 0xe7e20d84110af2 0x11f456c85731b95 0xe7e1cf84e108e6) (w 0x106c2b982811bb5 0x9ec1cf8bfb0906 0xc341c0836f027e 0x3c2c02584e5048a)) (q (w 0x322400c4245808e 0x124c1e8802b000e 0x189c2ee82e505ce 0x3d9c270847308fa) (w 0x349c1108f6b187a 0x156467e430d8182 0x3d9c2e18b610af2 0x2fec49a84830836)))))) (q (q (q (q (q (w 0x349c025830d0e02 0x91409f80471e16 0xbcc0fc8dde827f 0x8e46998eab1d7e) (w 0x15e42bf8019045a 0x4fc19d841b0822 0x9140238f0b0096 0x345c76d8eb8827f)) (q (w 0x15e42bf85a51a66 0x574270841b0822 0x914023804b027e 0x21414a833a827f) (w 0x11c0258f0b10a6 0x11e060813f1112 0x13dc27a843515d5 0x120405f87f5032e))) (q (q (w 0x265c38687050d12 0x131444c8a6712d2 0x221c449888b111a 0x224a025c9df1106) (w 0xbfc6be413f8682 0x312c3d8871906aa 0x125423c84ab09ea 0x222c3ea81a1098a)) (q (w 0x188c0a18b7e848b 0x220c4338245140e 0x1aaa0a1c5f313be 0x50c26f84b917f6) (w 0x277c02585f3027e 0x223c02385c5098a 0x12e06088871112 0x2db40a1cf2d0f11)))) (q (q (q (w 0x226414ac65b0fea 0x224c1fa888b098a 0x12c06088871112 0x393c0c586de861b) (w 0x222426287d50fea 0x225421d865f1126 0xcee06088871a9e 0x12e45fd86ab027d)) (q (w 0x225432f833b09be 0x12c18685f31a9e 0x22244478047098a 0x12e060888b110e) (w 0x1e2209fce411129 0x13dc21e830d9e86 0x196c1cd86cf13a2 0x329219dc88b1132))) (q (q (w 0xcec44a83418eee 0x220c18087f5032e 0x196c4338887098a 0xe06060888b1132) (w 0xf242b18687168d 0x380c353888f0b36 0x3040258381008e 0x22443fa818b027e)) (q (w 0x11c26287d51c06 0x222c44c804b110e 0x6546aa439f8182 0x225421d81430787) (w 0xe041cf8ab90fea 0x221c02384c51132 0x50e02580c11116 0x166c6548da91551))))) (q (q (q (q (w 0x1a9c1228a070bd2 0x9164ef88830be6 0x161476b86e51129 0x36a4193853b0aae) (w 0x2b6c67e8a070c46 0x137c25c8db517f6 0x219c44784c5048a 0x36842c085f31116)) (q (w 0x397c0cd8542848b 0x11e42558c4b0f62 0x131435387d50bd2 0x222c6a788950be6) (w 0x36ac1928ed48337 0x66c25c838515b6 0x17cc2c08da1048a 0x223c443804b0286))) (q (q (w 0x22aa025c0470182 0x20320a1c7d702b2 0x66e3f48921174a 0x125c50f80f10169) (w 0x1bf45918e0d07ae 0x17ba05acd5515de 0x1b2c158875112a2 0x126c1cd8d470762)) (q (w 0x9ac138853b092e 0x105c20d85c31756 0x91645a88cb0806 0x13d407883f31b21) (w 0x5ec25f84c109ee 0x1b3c49b89d913a2 0x138c232839b0d8e 0x1fec0978851048a)))) (q (q (q (w 0x235c3ed88d11c62 0x232446588c7113e 0x131451b862d0b8a 0x19c2122c0471236) (w 0x1294044808b01e2 0x13146bb819a8703 0x246c2628a370272 0x3d843c8439f848a)) (q (w 0xac41e7c43d0763 0x25444e885ef09ee 0x1b5c36586cf0ea6 0x14ec24d84970736) (w 0x105c20d85c31756 0x237445b84c50806 0x27441e784f687e7 0xe6c14f88db0d9e))) (q (q (w 0xc041f984e30bf2 0xe7c47488a111b6 0x1714262891b048a 0x28dc02580470c5a) (w 0x1fec09780b4848b 0x232c46388d70fb6 0x2e943ff40b59192 0x1f921cfc7df11e6)) (q (w 0x287c21d8dd51616 0x24721e7c6fd16d6 0xc041cf83cf0682 0x28dc48d81390336) (w 0x236c18083408273 0x28dc47488a111ca 0x246c05a81391236 0x28dc2e284c5048a))))))) (q (q (q (q (q (q (w 0x1e1c13b8848816b 0x21c426287f316da 0x1fca09cc86f07ea 0x329438689d91616) (w 0x21a40d0813910f6 0x21b43e9887110f2 0x28dc26280b510de 0x4e67018046816b)) (q (w 0x66e3e6819d0efd 0x166c2b1827708a5 0x1fc49f89ca833b 0x1acc4d642459322) (w 0x234c29e824503d6 0x17e427e8289033a 0x6404284e315b2 0x235c718886d119e))) (q (q (w 0x6766f186a7118e 0x114c1ba8dd70bf1 0xf242b180a109c6 0x11c6f186a70b36) (w 0x264441f8492848b 0x26b416f81eb01d2 0xc041cd86c7029e 0x9a41378e748683)) (q (w 0x23e4097846d0f42 0xd0447487e9101a 0x17e423c8289053e 0x131404284e308e6) (w 0x28dc00c86a7008e 0x21dc720887a8683 0x9141a0887f10e2 0x12c02384c5033a)))) (q (q (q (w 0x67651b80b50272 0x6720c2c1851191 0x3904456419d9236 0x22a444f84c5048a) (w 0x67448d88a31162 0x2d605a81390096 0x23e20cecbbf124d 0x95c72142459e02)) (q (w 0x155473d800b0452 0x7f40d2894d0a9a 0xd061bd8a030e5a 0x9c4005439f8032) (w 0xf26284806f04d6 0x3a621e7cd7711f1 0x39cc3cd43f392de 0x14f41e18711022a))) (q (q (w 0x247448a843b194a 0x124c22a8f0914ce 0xfcc25480fd007a 0x39044724115879a) (w 0xf3c0ce811511c2 0x2abc3968a370792 0xdec50184b9073e 0x131402580b5008e)) (q (w 0x124c07e87ae822b 0x2bbc22a8495093e 0x21fc438887914ce 0xf34557811510de) (w 0x280c25c8a370e5a 0x11c02580b506f6 0x2a08ac019098a 0x1424134806f04de))))) (q (q (q (q (w 0xdec501872d0682 0x4545ae819d8032 0x12c1bd8a030972 0x346a08ac047016a) (w 0x1b3c49b89d102fa 0x1254254882d0d8e 0x2d7413283ed00fe 0x83c10c821708a2)) (q (w 0x4a414f884304de 0xd441a683cd0b36 0xdec11b872d142a 0x38941ff8019146e) (w 0x137c262811516a2 0x12c1bd8a030972 0x1e2a08ac047016a 0x22ac1fa8b6d033a))) (q (q (w 0x1fdc451889f146e 0x10ec1e1878a833b 0xa7c42188ad04de 0x8dc50a834d0b36) (w 0x2d4471283ff0032 0x22c445187f7033a 0x12e408a88a1113e 0xdec26f84c51406)) (q (w 0x2d6023804b016a 0x4561b88af30d5d 0x7a20cec4610baa 0x7a646487ad1d12) (w 0xd06133826d1be9 0x280c00c82751cf6 0x11c02580b506e2 0x6413a80b4873f)))) (q (q (q (w 0xf364b78e8c8793 0x60c0d681e90e2e 0xf2473d8a55066a 0x2d41b8839f098a) (w 0x1d820f4c0470096 0x7a459f801904ce 0x11c05a804b073e 0x1abc14f834083d3)) (q (w 0xd061b88a03046e 0xe7e2818f1d09c5 0x12c05a83410031 0x210a1a0c1e9008e) (w 0x8dc357829f04da 0x36a21e4c3711406 0x62037c06f0aea 0x7a41a08e250792))) (q (q (w 0x2d605a804b008e 0x1ffa0f4c3f516d9 0x23cc47a87931cb6 0xae21a0c8db0fbe) (w 0x15b400c42b988f2 0x120c24385d90a12 0xdd41bc8df515ba 0x378c2f982b91896)) (q (w 0xf2612b8ca88573 0x372456e8df506f2 0x12c6f182b90956 0xae602380b50be6) (w 0x27121e7c5590b85 0xd2456e83f78906 0xde4208857f1bea 0x312c271864306ea)))))) (q (q (q (q (q (w 0xde42c7441d8be6 0x15cc56e85e91bea 0x1a9c20e847308f2 0xae409c85810a2e) (w 0x11c05a85f30096 0x272470781048273 0x1a9c62585e908e6 0xcb412887351842)) (q (w 0x2fec5038add064a 0xdc46a98a030836 0x17cc02581391a9e 0x218a09cc047016a) (w 0x280c5fd86230aae 0x34c215cc5f306f6 0xae42c085a30aea 0x280c25c84df1b56))) (q (q (w 0x137c26e858d06f6 0x11c02580b50272 0x1fd45b6830c8097 0x222c44c88830cba) (w 0x2d454b8894816b 0x220c44c87f5032e 0x221c445889307ea 0x2d606084c51112)) (q (w 0x4e62a080631325 0x9ac6908da91be9 0x2b842e1854f0032 0x106c20b815d054a) (w 0x124475589888573 0xc360fd8dcf15aa 0x28446e886411361 0xa945da4417854a)))) (q (q (q (w 0x1074080814a883b 0xc346778417047e 0x1a9c6f181ff165e 0x8fe0ae84e30836) (w 0x14342a081390295 0x8fc2848f1715a6 0x378c35384e30572 0x12c05a815d008e)) (q (w 0x2bc462f8018847f 0xa9411f837b0573 0x2d60258047016a 0x11b43c48f43027d) (w 0x1f54701812f1122 0x222405a8047098a 0x65c44c865d110e 0x304441888b0fea))) (q (q (w 0x3a2c29d884a847f 0x2cbc4ac8585112a 0x11c1e587371682 0x30444588870096) (w 0x33c42eb8492861b 0xbdc18787b101fe 0xcec34383dd16ee 0x12c02384c50b36)) (q (w 0x65c44c8887111e 0x4fc060888b0fea 0x137c25c830d1122 0x222c3fa8197047e) (w 0x223c44388991106 0x2d402380c1098a 0x8fe1bc8248827f 0x3aac56a81f51581))))) (q (q (q (q (w 0x15fc677823b1bea 0x138c20d8411010a 0x5746f1839f1c06 0x216023804b047e) (w 0x1a140fa806f066d 0x264c0818d1715aa 0x137c1bd8cc715e2 0x11c05a813f010a)) (q (w 0xa54445406f8096 0x226444384c507ea 0x9d460a8894816b 0x29644438e031122) (w 0x64474584f50e26 0x196c00c8b150f62 0x222c3fa888f1132 0x11c44480b51126))) (q (q (w 0x1314060804b00de 0x35cc1398ae6827f 0x6458a813f1572 0x222405a88931116) (w 0x1bc02380c1111e 0x12c424940b58096 0x30a418c85090a5e 0x67476d81011e2e)) (q (w 0xa9462586a7022a 0x3a4209fc37102ba 0x4fc0b486090502 0x2d4152804700de) (w 0x40c561413f8096 0x5a44328af11aca 0x4fc7508237010a 0x2d415283710d5e)))) (q (q (q (w 0x1be025804700de 0x1c3465282771129 0x1e24585801913b2 0x221c1fa87f516da) (w 0x107c1e48dcc810b 0x12e45fd8adb0442 0x65c04287d509be 0x224c44589df0fea)) (q (w 0x1bc2f9804b098a 0x220c444888f008e 0x88461e40858182 0x36d425c8bfb15b6) (w 0x2d644785f309be 0x312c52e8b610715 0x17a423c87010906 0x4bc23687891e86))) (q (q (w 0x1a9c70187f51dea 0x2d43ea888b13be 0x22244438883010a 0x12c06084c5111e) (w 0x216023806f0be6 0xdd41bc816119f9 0x315c0ff81c70272 0x2d62f98d7b08c2)) (q (w 0x34cc503848505e1 0x35ec05a8509047e 0x2d62f98c57054a 0xdfc1c180b10031) (w 0x2e245fd841b1952 0x17cc05a888f010a 0x304023804b00de 0x12e795819a808f)))))))) (q (q (q (q (q (q (q (w 0x70a037ca9f11ad 0x21617a8c5f0202 0x992058ceaf1019 0xa8c17581c5004e) (w 0x3060138c94816b 0x265a09cc2530d45 0x353c492413f9c12 0x27c42c8415d8cbe)) (q (w 0x5a6135801882c3 0x2b7205ec08b0179 0x841f6419b8bea 0x5643ea419d8056) (w 0x56644488871126 0x70e0bd89491ac1 0x342a0e3c08702fd 0x1b40b641f5846e))) (q (q (w 0x126424e84a482db 0x8fe164833083ff 0x1032124c3c1085d 0x28c43134295898e) (w 0xa6468f430d862a 0x1cec07084f68677 0x13da070c4410e1a 0x6c21c5c4350992)) (q (w 0x55c1cd439f99e2 0x3604029867082af 0x36c21e4c4f7085a 0x28c46c443dd842a) (w 0x95c409440d862a 0x106620c857e882f 0x2c6220dc13d0ec9 0x110436b441d846e)))) (q (q (q (w 0xa8c305441f8886 0x340c6d982648883 0x207a221c23505d6 0xa8c0e044538206) (w 0x119617982f103f2 0x14e2234c1fb0a71 0xc4c17844798a0a 0x12162e88e1088fb)) (q (w 0x85425dc16918f9 0x180445380a107ca 0x156425d40a18c8e 0x228c54c80a10b86) (w 0x28dc37786470c02 0x11641fc885e8143 0x102c260846f03da 0x25ec38287490a4a))) (q (q (w 0x13fc35f86c10d7a 0x39a4457828f1526 0x28dc30788ab0a12 0x228c44e881d0c5a) (w 0x4cc15888a906aa 0x7b637783870fae 0x87c2ee82270689 0x7b42bc857f0a16)) (q (w 0x131438088a10266 0xafc54586270fae 0x31f416682c5070e 0x3164129853b0ab2) (w 0x1bbc51b88130b86 0xd544518a99114e 0x24d431341338142 0x7b616682c51516))))) (q (q (q (q (w 0x2a64113c2710031 0x94c05043459146 0xf941a28c7c87cb 0x229c3778a3703da) (w 0x139c43443458142 0xafc44186270266 0x31f41ba82cd058a 0xd142e182530ab2)) (q (w 0x28dc4518a990142 0x15e454d40a18dde 0x11c48d82f10a16 0x189c38086990912) (w 0x356c46d82c5057e 0x94c26284b913be 0x23bc32386451ba6 0x156462c88130dde))) (q (q (w 0x198c33088f50b86 0x356a099ca370142 0x4cc300834582d2 0x1bbc51b85c30ab2) (w 0x284331866111ea 0x35ac0f686468267 0x198c47786ef146e 0x23d2099c1330142)) (q (w 0xd143318661044e 0x198c33088f50266 0x37246ad40a18142 0x14a2099cbff1b3a) (w 0x1f7c5278b0b0dfe 0x21c425c84c511b6 0xb1418a85570c92 0x35ac5fd86270c46)))) (q (q (q (w 0x1eec2cd87ff11e6 0x23d42d485a70266 0x1bbc050851b0cc2 0x356a099c8a3146e) (w 0x16a409981ed844e 0x284451866111ea 0x2cca099c8c90dde 0x28442398e0f19d6)) (q (w 0x220c1df84b91a6a 0x2d543118ae90aae 0x3bc5fd88a1113e 0x22ac2d3851b1d02) (w 0xaf40508a990b36 0xc5443483270f66 0x13140998663146e 0x35ac37782c50c92))) (q (q (w 0xd1609986630fee 0x35ac1a28bfb0c4d 0x2a642d3851b146e 0xd1609986ef0142) (w 0x31f42ac8bfb17cd 0x198c2d485a7068a 0x28428d81331532 0x391a050ca370dde)) (q (w 0x1922099c13d025e 0x18043138345858a 0x102e37f84c287cb 0x3372208c41107fd) (w 0x350a239c00f0016 0x307a197c32f064e 0x99400c44bb990a 0x13866bb87a089bb)))))) (q (q (q (q (q (w 0x2cf439e44e58f16 0x10b45158b7289e3 0x14a62d48b4c8a1b 0x14be741818f1145) (w 0x102e09e840b1341 0x14fe6a3826b10a1 0x150e5aa86011802 0x228c44589af0fbd)) (q (w 0x70c44445558142 0x293c5dd41c39cc6 0x28445188710f76 0x15be34d81c28ac7) (w 0x16362bc840f16ed 0x14fe7b58e8f0a7d 0xbdc2918b851331 0x1c8431186270a76))) (q (q (w 0x173c2f084550ee6 0x1d24467828f0b96 0x150c29f886d0ee6 0x6643db45918142) (w 0x18ac17b8d79072e 0xdec6a387db0ab2 0x192460e835506f2 0x18f45fe8b6a8333)) (q (w 0x30046a34595898a 0x33fa2d2c64b06f2 0x1cac2d285850c7e 0x18042c888870dfa) (w 0x1d242f085cb0512 0x169646a80a10ee6 0x23242ac8f470b29 0x2841358d470506)))) (q (q (q (w 0x16562d288510c02 0xbdc25c81850735 0x66431186270aae 0x23542c888870b2a) (w 0x227c4b486c7119a 0xde415541998142 0x37246bc80d30b1e 0x17cc55b85d90bb6)) (q (w 0x66229fc53f140e 0x142429f88d509fe 0x6662a188cf0ace 0x15e403384111505) (w 0x6644688a790b36 0x11247a38a408a7f 0xd541268d47079e 0x18042ff84110c96))) (q (q (w 0x29e42bc80670a7e 0x166c050889f119a 0x612033c19911a2 0xd541cb8cfd0c9a) (w 0x32a417b8da90aae 0x30045038a270be6 0x23442cd80670a16 0x227c4b486c70332)) (q (w 0x2eea033c0a10a86 0x8642af4185831e 0xf3e718889e8333 0x269a224c3551481) (w 0x14fe0888ba714b2 0x150e4638f37110d 0xd322afc4d114e1 0xa3c436458f86f6))))) (q (q (q (q (w 0x165632988d88b23 0x1bf22d2c4d11761 0xafc2ee45b18b8e 0x8b472245c7859a) (w 0x99c1368ee08ba3 0x17d60f3836b0bdf 0xe6a2fcc18717b9 0x4422ffc3910142)) (q (w 0x132c27a4609957e 0xca61948b3e8c17 0x562315c49515dd 0x276c403462f993a) (w 0x1fd43ff88090ffa 0x335231dc7cd0ff6 0x8fc3144641858a 0x194c595423f8c46))) (q (q (w 0x92429b46238b0e 0x99410c807f0493 0x7cc75a464383e6 0x19f621d84f88ccf) (w 0x350a342c53d0e81 0x8a464982c304da 0x78c3008c928d0f 0xdd458886468d13)) (q (w 0x1aa637689968d4f 0x1aae2e1853b12a9 0x1abe6c48ab51c0d 0x1ff2304c3f50c11) (w 0x13c53246b394a6 0x2b345b180bb08ce 0x5f400b87051c1a 0x4b459189970cf2)))) (q (q (q (w 0x4b65b58aef07ae 0x2c22286c0870a19 0x85472b46bd8d8e 0x3022360c3a10d7f) (w 0x3cb445646cb8a0e 0x23d40ca81970f3a 0x172c2f088628d9f 0x24743b984ff0e92)) (q (w 0x19413385830142 0xa2468189250a16 0x30841a689930e16 0x7ec48b81ef120e) (w 0x3b6a36fc1f91676 0x8d4649870b0592 0x1b7c11b82291a86 0x1b7e0fc81ef120e))) (q (q (w 0x1b7c1ba83791c69 0xb1417846df83de 0x7bc4838d031c6a 0x7e459d46e584a6) (w 0x52438546ef8dca 0x8a467646ff828e 0x22b47958a428e03 0x1f9448385ef04d2)) (q (w 0x1bbc40486ff0e02 0x1b7c49486e503f2 0x249c68389428e03 0xc5473c88ad10ea) (w 0xbdc18983110592 0x134417887e51252 0x38d4507870b11ca 0x7bc48387011a06))))))) (q (q (q (q (q (q (w 0x1f9437286df1252 0x13460fc86ef0dfe 0x28445681930891 0x31b4404879d1676) (w 0x99414b808f00ba 0x1c268890705da 0x38d2176c235001a 0x1b7e162821504a6)) (q (w 0x17459d42ed85da 0x8d4176800704ca 0xa5c63642ed89a2 0x1192372c9070546) (w 0x64c5d3446585da 0x3b7c048879d1012 0xa8c3858297120e 0x1b9445680a105da))) (q (q (w 0xbb6268846505ee 0x38d2232cc511479 0xbd218ec313063a 0x38d2176c4d105da) (w 0x23c14344d1842a 0x1bbe11a86e584ca 0x3a4404818f14a5 0x1fc45680a10f8a)) (q (w 0x1bba380c31105da 0x214132470f83be 0x134418887010e1e 0xc7417682e705d2) (w 0x8a436f834c85d3 0xba617682e705d2 0x994060805d0e15 0x24ec1cc431d85da)))) (q (q (q (w 0xdac30888ad0312 0x241c129847306ea 0x1f94094880906aa 0x7e438586ff00ba) (w 0x3a41a9831d03de 0x24e218ec2ed0882 0x28445688090326 0x1fc0478c6d0f3a)) (q (w 0xa5c1758265016a 0x3a44838355063a 0x2d218ec2ed0882 0x2d6175826500ba) (w 0xbb418e834d06a2 0x110676d870a863b 0x8d417781031871 0x134618e82ed05d2))) (q (q (w 0x8d426881f90881 0x18a218ec31d05d2 0x40c38544419596 0x184617684d18202) (w 0x1bf236fc2cd199d 0x1d1c63686ff8142 0x31ec48e84ff0b96 0x3448389170a16)) (q (w 0xa5c14489250c22 0xba45c085e105de 0x2f8c245856c8e03 0x1c0410c86248e1f) (w 0xba418e82ed0e1e 0xba417789071a3a 0x38d2312c6110d46 0xc7417482530dbe))))) (q (q (q (q (w 0x8d41a6862503de 0x189417682eb0c22 0xbb60c48a4285d3 0x220a2b8cb910ae1) (w 0x2252308c8990602 0xb7a312c8e5027a 0x32e236fc87113f2 0x1d1c37f470190aa)) (q (w 0xa3c3b8470f8b96 0x1c5e6b686e08e23 0x3a4a2fac3110be9 0x1cde2fa826704da) (w 0x203c4038445154d 0x29643bf88090ffe 0x22f239ec2250222 0x1d461d283a90ad6))) (q (q (w 0xbf41ac8d9b02f9 0x29044c780f305f2 0x2843278a53174e 0xd5c33647618722) (w 0xd0e0bc8d970686 0x2c8c4cc8d871b79 0x193c33d828d0686 0x22c146c3910142)) (q (w 0x1d841ac82fd0112 0x25a436383990736 0x16ea1a1c3910142 0xf4091476198ee) (w 0x1da610c89bc807b 0x1dde17f80ef148d 0x1eb63248b11183d 0x29609180a50241)))) (q (q (q (w 0x25720b5c14702d5 0x25145b947d38876 0x208610c8820905b 0x210c1338d15012d) (w 0xb9c52b82971042 0x122c23c8afe9043 0x24c02e8735072a 0x99c13d824b1a2a)) (q (w 0xbac14b82a51086 0x20841738a57004e 0xe5613680188127 0x86422040938126) (w 0x11e61738297054a 0x1abc37782531891 0xf9a357c05d004e 0x11042b083b507d2))) (q (q (w 0xf9e1738297054a 0xf9c1358a571085 0xa5c15284790d5e 0xf9e04982eb05ce) (w 0x2ee223cc297021d 0x40c76446af8876 0x1f942e088e48ddf 0x1eec29787fe8b83)) (q (w 0x3a6c68a87359d06 0x103e20784189043 0xb9c52b84790031 0x1bbc11a89b68833) (w 0x1ff421d8d98907f 0x294c3fd87ff0f9a 0xf9c0508b3b06f6 0x20fc03f805d0126)))))) (q (q (q (q (q (w 0xba4377800701d2 0xb9c52b88210832 0xba623a84628127 0x24e07f80930031) (w 0xe621f3c4910a71 0x189a20cc8ad1bd6 0x1ffa174c47105d2 0x5240b6447197e2)) (q (w 0x5b60c1891b16ba 0x23d223acf0d11dd 0x296a377ca9d19ae 0x292c38741498292) (w 0x313a387c80b100a 0x156422048218476 0x348c26d4441863e 0x210c18f844105e6))) (q (q (w 0x11060498297054a 0xdc450183951085 0x237a1cacecb052e 0x16f43a189d10b2e) (w 0x340422288ff0a7a 0x145c48788ef1d26 0x17bc139826d063a 0x3b2c14b801913fa)) (q (w 0xe840c183950826 0x15641408b568ab3 0x18da2accecb052e 0x336c47f8d390b0e) (w 0x1b7467e8e9f1a02 0x9b41448843108e 0x6414b82a5063a 0x15641aa83491a9e)))) (q (q (q (w 0xc761ca84131d96 0x172c27f8cf91205 0x333430d875914c2 0x146c299849f11fe) (w 0x338c39c87ab0a32 0x210c36e8cfd1ab6 0xbdc1728319062e 0xa941448413063a)) (q (w 0xc5e1ca8ecb052e 0x183c18d8c4d0881 0xc5e7658395062e 0x642fa81ef1bc1) (w 0x183c626831d9412 0xd2618d83170dee 0xc7618b831d05dd 0x62c48385971d25))) (q (q (w 0x200c13a827311be 0x1364361876b13a2 0x1b741aa836f0fc2 0x28240f3851715a6) (w 0x146c6a9891303c2 0x3b7448788590a3a 0xc5c18e88ef10b2 0x9cc39b431d8692)) (q (w 0x23fc13a89071936 0x23bc3df8ccd137e 0x145c0f28519121e 0xc7418c82f70692) (w 0x641888cf68693 0xc5e18b831d0692 0x9d41398a9d1aa9 0x13146b28183063b))))) (q (q (q (q (w 0x196c25643498c96 0xd240238606872b 0x37821a4c6470c96 0x9b46f1839d873a) (w 0xd241c1838506fe 0xdfc136839c8693 0x1eaa220c51b0706 0xc6471a8e930756)) (q (w 0xeae6f0827504e6 0x161432d8a9d0899 0x9d46b282730306 0xbbc2f884c50692) (w 0x1ac40bf444d8622 0x134455e807f153a 0x60c32d844d1012 0x359417980e904e6))) (q (q (w 0x131413a82c31cce 0x113618882ef0be2 0x30c168863d16b5 0x3dc17881b10192) (w 0x1cfa061cddf0532 0x9d4139865b153a 0xe7a256c3490b0a 0x160c53a805b02e6)) (q (w 0x19242fd82cf0a16 0x59c08681b080b7 0xbc402d863d05a2 0x17c42628af680b7) (w 0x202202dc18300b6 0x3a4469898f038e 0x399c16182f10c9e 0x30c256879d00b6)))) (q (q (q (w 0x11340fc81fb04be 0xc440c1827504e6 0x146c32d83ab1aca 0xd24220826d0b0a) (w 0x5ec406405b84ce 0x3442061c18301d2 0x295449387a112de 0x35940c1827504e6)) (q (w 0x99c02d826d19c6 0xbc434d80c2821b 0x359408684c50be2 0x338c188827514aa) (w 0xfc402d826704da 0x23a402d83171132 0x99c671405b80b6 0x235a061cba904da))) (q (q (w 0x1e84406813d08da 0x132c0618183035a 0x104c18b889911d2 0x2032061c05b125e) (w 0x230c4868413025a 0x1fa449784cb1082 0x2032086c3171132 0x30c3f4810d0316)) (q (w 0x30da061c05b11d2 0x644637410d84e6 0xe74665829282cf 0x59c3d58bf50632) (w 0x60c1368ba904ce 0x34044238d6714b2 0x99c6a78cfd1c6a 0x60c136810d1752))))))))) (q (q (q (q (q (q (q (q (w 0x10ec6a3410d8032 0x353c2658e351aaa 0x9b45d48267108e 0x351a0b3c10d0032) (w 0x3a4c637813d08da 0x30f442384cb04e6 0xafc23e429384da 0x43418e80c285a3)) (q (w 0xc6600c805b0186 0x1e8c09e876711b1 0x304c0d68e95101e 0xc642658a5b02ce) (w 0x104c061810d0526 0x59e18b801900b6 0x59c44d84cb0639 0x6402d80c3021a))) (q (q (w 0x43600c8267062e 0x13dc46c843b1251 0x1ec2149c63902cf 0x12245c4431992ba) (w 0x104c2af8ec2863b 0x1f7c17888db063a 0xdf415f82cd11f6 0xc44445835506fe)) (q (w 0x99c18b826d1ab6 0xd2659088da863b 0x1ffc1a4868b0449 0x60c14d82f101d2) (w 0x3a41a487fe86fb 0xb0c51a82f10693 0xe760c186470c02 0x23e21a4c1830691)))) (q (q (q (w 0x97c26d8cdb0e02 0x29641a482f305e2 0xe7447d82251ace 0xdf447a88f10a16) (w 0xe764a488da8693 0x1841f3857f0a09 0x87c13280c11872 0x1aec46d813d068e)) (q (w 0x3a43ff839d0d26 0x7ec6908c3f0512 0xe840c1837d0692 0x356c188831d04ea) (w 0xc5c445826704da 0x1e4c5ee88c8863b 0x386c7478de08693 0xd241128a550636))) (q (q (w 0x23bc133848904ea 0x1ffc46d813d0306 0x34021a4c3171116 0xc3455e829b0a0a) (w 0xdf618881fb1a42 0x359a1a4c2730691 0x23c447c8cb914b2 0x187416689fb196a)) (q (w 0x353c1d088fb11ea 0xc742c288ef1aca 0x99c1368d5b0622 0x25a439d8cb8873b) (w 0x23d466888f9146a 0x30fc13a82c311e2 0xc441ce834905e2 0xc742c2826d1ab6))))) (q (q (q (q (w 0x25cc098431d84ce 0x4443b98a590e92 0x2954139825f19b6 0x3344285805b0186) (w 0xa2413a82c30536 0x99c17982f1187e 0x16f2098c311063a 0x2964472853d153a)) (q (w 0x43452a88e10222 0x9cc13a831d0186 0x894797873c8187 0x224c26581e88693) (w 0x22243c487f5110e 0x97c66d83491136 0x12245b0830d0a16 0x99c18b8225091e))) (q (q (w 0x30c1398275063a 0x7a60c1813101d2 0x30c0f484891d1d 0x3fc09841e98262) (w 0x349c02a8172862f 0x16c2b2837d00ba 0x40c51d830d03b6 0xc5c0d884910912)) (q (w 0x352413a82730582 0x7a40fd8d2113f6 0x79c0ef831d0262 0x32d406140558622) (w 0xe8430e82cd13f6 0x79c18880551a9e 0x31341368de080ab 0x2d4a02dc60f0636)))) (q (q (q (w 0x99c02d810d04da 0x15600c8055063a 0x6202dc22d0031 0x9a400c40c38452) (w 0x4c621f842e821b 0x6c610889d71a85 0x234a0f4ca9d1771 0x26743b243118b2a)) (q (w 0x14b44f243179646 0x24e04982f28637 0x282a18ec1f90031 0x2b1c12681b119fa) (w 0x6c61628211054a 0x1ff43e685a5101d 0x1b1c364893702fa 0x5f42d286928693))) (q (q (w 0x1fdc3eb88a11166 0xd260508349072e 0xbc417a81b10a81 0x78c64341b1854a) (w 0x24e04982ee86fb 0x9421cec9371351 0xc740e042518a36 0x1fdc0c3878a873f)) (q (w 0x23ea025c04b0fae 0x5740504187832e 0xeae02a80a082bb 0x19a1f8c5f30bb1) (w 0x41c29740679a9e 0x11366a780a08883 0x303a07bc31301ed 0x197c68844ad8cae)))))) (q (q (q (q (q (w 0x136632a860a89a3 0x13b226dc65f0cf9 0x197c07044ed8caa 0x63e0c7877681c3) (w 0x371a297c25719f1 0x1da470545418caa 0x159625587088ab3 0x385a236c19508d9)) (q (w 0xd2c05a40d381a6 0xc461888e9c816b 0x2fb21a5c6531d65 0xed402145958cc2) (w 0x165e33083988087 0x2e9a20cc0a10831 0x10f41e145a58cc6 0x17be54d88da8787))) (q (q (w 0x2a022fac66316dd 0x197435546078cb6 0x187611b86868c17 0xf220abc66302ad) (w 0x2841cc43c98caa 0x2843f846378722 0x162e328858a8c7b 0x3a8a328c3151835)) (q (w 0x112c02146578cbe 0xa9e32982a68087 0xdd61bc837519f9 0xca225c1b5024d) (w 0x2a143f94097812e 0x257c3688b9c8ca7 0x197626d843b0e32 0x395a1bac3750c91)))) (q (q (q (w 0x6a40ba826f01be 0x1dc4ad811e8cc3 0xd3c330815f0cc7 0x640d48039069a) (w 0x57e07e8b730f22 0x198660981ab0d81 0x146c48580470c89 0x332c007467d8a3a)) (q (w 0x157c3e6400f9992 0x352c53746878fea 0xc6e1f0831a8d57 0x236c393813d0a19) (w 0x1ac61fa888887c3 0x7621f0c3e10f25 0x1fd2361c1030202 0x3b1426d46f782b2))) (q (q (w 0x1a3c3f287df0fb6 0x11c1cc835506b6 0xd6e02a891b0756 0x228c44f8e4d0285) (w 0x165c2e047019142 0x296c51f8f210622 0x1b1c386870106b6 0x1a4c49b8a1f13ee)) (q (w 0x18ec3178d4b1a9a 0x3532188c0551236 0x28437b8a3f128a 0x18e21adc39109e6) (w 0x1241b1828b0bda 0x21bc21a849f0932 0x237446387b90fba 0xf5c32a8827116e))))) (q (q (q (q (w 0x1f8c56b87da8517 0x13d4145883306c6 0x1c34790865509ee 0x24dc2f78a1f13ee) (w 0x1c046a680550d26 0xa2e6a58a5b0b8a 0xd8e74383c70f75 0xd6c1b1828b0ded)) (q (w 0x9dc3bf428b94b6 0x1ba421e835b8032 0x201c3fa8d5f07ea 0xa2c3fd87fd0ffe) (w 0x2cb4406428b94b6 0x3621b1c7ff1466 0xd8c404871b0b52 0x35421b1c7ff194a))) (q (q (w 0x2a8429d87f70a8e 0x14ac40487f51652 0x161412d835501b2 0x13342f9871b0d1e) (w 0x296438c86d10f9a 0x28cc4b440d98e26 0x1fec1b1870d01b2 0x1ff43ff87cd099a)) (q (w 0xd8e5be880c81b3 0x14ac2418d7b0fe9 0x13b417b85e10c4e 0x1ffc26684d90eea) (w 0x1543fb83690ffa 0x9f463743c78f9a 0x202421e8f6b0efe 0x8844b78ca509ee)))) (q (q (q (w 0x13343fd83c7092a 0x36440783630caa 0x1ffc3e68e87008e 0x2f2a1e3c7a70ffa) (w 0x1fcc32a836905fe 0x32945ed880889b3 0xf1c26c87f71b2a 0x203c1b187fb099a)) (q (w 0x1f34743804701b2 0x25bc3d387fd0ffe 0x3644078655092a 0x1e9c3ff8e87008e) (w 0x3a1c06c880f0ef2 0x11c3d387fd0ffe 0x17e02f841c81b3 0x34641e3c5f11085))) (q (q (w 0x8e450c802f04ae 0x256429c81c503e6 0x123422f85db034a 0x11c57c850708c2) (w 0x17c656402f9996 0x3c2a78c0680bf 0x35d463844d99966 0x8b42978c8d0d96)) (q (w 0x141c26c800f1a02 0x304441986c889b3 0x26d44d144ed86ba 0x208465644f386ba) (w 0x163472c85c28a57 0x180a2a3cc5b0b3a 0x16361dc8b770a06 0x167e2cf8227001d))))))) (q (q (q (q (q (q (w 0x16361dc8b770b1a 0x5060c1816f0281 0x1ff43ff8363101d 0x3bc43743638f4e) (w 0x3bc44045c18f72 0x29d41a845ed8f96 0x17c00c45ef9812 0x1f2c53488808c07)) (q (w 0x21ba317c8fb125e 0x132c3dc88e914d2 0xc1407789988d93 0x21c4374c7bb11f2) (w 0x48a37bc4710d92 0x9401580311dbe 0x1a8a012c0fd0926 0xc044cc47099b1e))) (q (q (w 0x1c4e4978881138e 0x23a44378d771141 0x5b436f87131b6e 0x25a43b1833906de) (w 0xd54209864f0d6e 0x18e432c88ea82db 0x3a41aa816d14b6 0xf440e284930e12)) (q (w 0x34c1448019004a 0x265c38289690ec6 0x35a4451416d8826 0xdbc0e2c8710f76) (w 0x18e42388a5b0d92 0x1b26317841306aa 0x25a43ac86f70c5d 0x1ba43ff462f8826)))) (q (q (q (w 0x3a6421987ee8dbf 0xcd474146e989ee 0x21c237bc6e90306 0x18bc37b87138dbe) (w 0x1d643b1816d0d92 0x30ec4b486c70e1a 0xa241dc83bd008e 0x11fc2f0875b0826)) (q (w 0x140c2c6845f0bb2 0x1c941da8b8d01a6 0x228c1ae841a82db 0x1ffc47d88db1116) (w 0xc3c4b6441b8826 0x1ee464c88a10d93 0x3a5436488b28def 0x1ab437b84cb0f96))) (q (q (w 0x3a0c4b4870d0dd2 0x1c12046c98826 0x124c1e8802b0062 0x106c364801901fe) (w 0xed40b68055054a 0xa243ad87250772 0x117c2ec85e1171a 0x35120b6c5030b1a)) (q (w 0x7ec59c8cd304d6 0x1d6c28183bd01fe 0xcca364c16d0032 0x90404a80a50436) (w 0x4b43f540a58a66 0x231442289111136 0x28fc78a46e991d6 0x1f3c31d86e90bea))))) (q (q (q (q (w 0x2b452d80b11e4a 0x48402281830352 0x7cc2968c810246 0x340658493014a) (w 0x640d286c91876 0xa2439283b9076a 0x11fc3ad8413171a 0x140c2c6845f0bb2)) (q (w 0x25bc74b40a582da 0x18bc27d83f31bae 0x104c5c68289077a 0x117c2ec85e10eb6) (w 0x2b60528e830a06 0x5440a6805702e9 0x96612c816e829b 0x17d63d8830f1131))) (q (q (w 0xf9c61f8219066d 0x2b400c89bf03f6 0x2960b6875b014a 0x2400c83bd19f5) (w 0x29402a8c3b001a 0x6ac0b740a588be 0x157c3b287df06aa 0x30ec43880cf0dbe)) (q (w 0x1ffc445813d00aa 0x228c1ae8764815b 0x236c445813d015a 0x11c05287ff11f6) (w 0x1d6c2098b8d0512 0x140c22f85d908fe 0x9c431188f4814b 0x1f7c396896b06aa)))) (q (q (q (w 0x1c140d28b9f13d2 0x236c46489970032 0xef43ff88fb11e6 0x17642f0875b0826) (w 0xaa40b6858d08be 0x2b62818b8d014a 0x9a41358a9d0f05 0x7cc636891b1a8a)) (q (w 0x2f1c1aa86a30e5a 0x1b4a0d5c9ab0552 0xd544e3847f8602 0x220472787eb0e5a) (w 0x23644078923125e 0x104c4cb87050356 0x1e2a0d5c2a50672 0x26b46a2826908da))) (q (q (w 0x7cc094814918da 0xa24351835103d6 0x52611a82a90826 0x239452d827112d5) (w 0x5241aa86230c72 0x25a432787630d6e 0x1ff447588e910de 0x26ac0d588e3118e)) (q (w 0x1d6c20983bd034a 0x163422f85d90bc2 0x2e3405282a502da 0x13ea052c0ad0a06) (w 0x2b63fe87b90322 0x3a0c743836f0669 0x29400c41498306 0x27643ae8658814b)))))) (q (q (q (q (q (w 0x2b41358e990e1a 0xbc6a2896b14b6 0x123429c8c4303e6 0x183420989ab08aa) (w 0x5245b480a516ca 0xde44f5402f854a 0x5b652a83f2815b 0x33cc421854f1e3d)) (q (w 0x2da4023816d0357 0xfce01782a50292 0x3c1df805f1889 0x2da40528c8b0d22) (w 0x216c249445f854a 0x2e5c1df85d50796 0x25b2281cb69008e 0x1aa4498454f860a))) (q (q (w 0x1f0c3db87c507ea 0x42c43d458d8f72 0x153c436887910de 0xdec396410b893e) (w 0x23a426687e90a9f 0x17842c680190216 0x26241e0848d0bb2 0x2da452a85030766)) (q (w 0x6ac15482a5020a 0x2da4052804708be 0xfcc01782a50292 0x176430f8492805f) (w 0x120c2ea86268217 0x310c13383310216 0x2da425788430a62 0x6ae15482a5020a)))) (q (q (q (w 0x14b41f9c1390031 0x2f34133823e88bf 0x26ac0d5848708be 0x2da401784af1086) (w 0x114781402f854a 0x25ac6f482690357 0x14c44b089ab0922 0x210c25582b30032)) (q (w 0x112a11fcb69095e 0x25ac1348de9008a 0x112e421801904ce 0x161c21d84cb169d) (w 0x20a441289e70e16 0x14ec310844b0eae 0x17641f885e1047e 0x14bc25582b30552))) (q (q (w 0x2da4257884304d6 0x6aa11fc02f0032 0x99c4b58269149a 0x210c11f848f1356) (w 0x29425782b30956 0x6ae017801916d2 0x320473580ad16c9 0x9a41338a4d036a)) (q (w 0x294023896b0272 0x2da44d588430032 0x6433381ab005e 0x9ac1348340805f) (w 0x199c421896b0a5e 0x27a44648b690032 0x62017c2a9005e 0xddc0b941ab8cce))))) (q (q (q (q (w 0x69400c423f80ea 0x2804261402f805e 0x1ff400e8a2f07ea 0x379a00ec51f0ff6) (w 0x65c71984f7021a 0x14ec51188b30876 0x10cc2008420821b 0x161425e8a1100f2)) (q (w 0x22b436783551bd6 0x132c2ae8db70c6a 0x27643868763021a 0x4a429d83f50986) (w 0x1574472410d98fe 0x43629d810d11d6 0x3cfc48e8d93097d 0x4a408688e31c7e))) (q (q (w 0x278c4f7410d98fe 0x231c46c84cb097e 0xde467a864a8897 0x25a439d810c88bf) (w 0xefc2f0851f0896 0x176c5048b690566 0x115463f8129003a 0x1234298854b015e)) (q (w 0x2be023845f0bbe 0x43653a82310d95 0xddc5448d7f0699 0xa9c2618a5b0e06) (w 0x23d442a88f307ea 0x2bc46d88c911f6 0x117c306854b021a 0x84c6018c7f0252)))) (q (q (q (w 0x12342f085310a72 0xbc2ef85db08aa 0xbe5b480a5008e 0x9a412b84510841) (w 0x8cc0a88c4300ae 0x27543c840579c2a 0x2be3c4878b0f46 0x7600e850d0895)) (q (w 0x18940438c791c7d 0x1fda086cb6d1d4e 0x1ff43fa880f13aa 0x221c4ea889e8463) (w 0x8c4753810d118e 0x2d7454e80af003a 0xfbc0308cdf04d2 0x4f4443401d844a))) (q (q (w 0x1a2086c7fb118e 0x1cc621801d04c6 0x14c41098c03000e 0x69458781d90a72) (w 0x15c50b85e108aa 0x123c2ed862105e2 0x152c05282b3077e 0x2da429882131806)) (q (w 0x177c230848d0a72 0x7600c8047005e 0x7402bc05b1b71 0x300c05282b3077e) (w 0x14e45b485310426 0x14d200ec5df091a 0x2a242db8da70872 0x130c267870314b2)))))))) (q (q (q (q (q (w 0x21544798727054e 0x23ec47a813d00ae 0x22e446d88c91116 0x100c00e87ff11da) (w 0x285c2a583bf044a 0x147c05285c50566 0x176c2f08455005e 0x14c41098c030a76)) (q (w 0x177c246853916d2 0x15e2d58a8e803b 0x1bf202dc9f50031 0xefc50f854d14aa) (w 0x4f439380570986 0x1ffc46d888b11e6 0x4f467240698a62 0x125c2c48e3a80e7))) (q (q (w 0x10ec5808b2905f6 0x21bc47286190c2e 0x2ca2119c07311d2 0x238c48e8f31052a) (w 0x3612119c233117a 0xa5630c84c9098e 0x208c43688d70a86 0x8cc45a88c71196)) (q (w 0x1dcc4a886fd143e 0x3c22119c9690e76 0x1ff43f9880d052a 0xa563fc87ed1002) (w 0x10ec2c983030dc5 0x219c44a83f50c32 0x206444688931132 0xa5411988871112)))) (q (q (q (w 0x265c3b986ed12a2 0x147c1e9854d14aa 0x15c1df42338a76 0x1a431682430466) (w 0x14e429882131806 0x123c02d8455091a 0x168c11e864a80b7 0x74638805b09b2)) (q (w 0x14c429c82131806 0x177c2ed848d0bc2 0xbc5b480a5008e 0x23242768886803b) (w 0x132c290405b918e 0x14e40fd801880d3 0x7424684610556 0xbac2814233805e))) (q (q (w 0x16a42d585a319a6 0x11c2f98a8f03ba 0x188424882f2852b 0x18a2155c5330a72) (w 0x14c217dc4870a5a 0xb9417d83038216 0xaae2ec82ab05d6 0x183414a8eb71085)) (q (w 0x745b480a50556 0x210a14ac2330bb2 0x1ca41df80570356 0x745b480a5008e) (w 0x192c1078cbc8557 0x10e65e283bf0b4e 0x80464680570a05 0xaac21c81ab1086))))) (q (q (q (q (w 0x2da405280470be6 0x30ec06580090bb2 0x740178233052a 0x1f5409782a680af) (w 0x222444d8893112a 0x99c19841ab910e 0x28fc53142a78402 0x18ec0d58d4b1736)) (q (w 0xaae1128a5b1236 0xaac03c825302e5 0xbdc02382a712c2 0xcc611686ca854f) (w 0xbec198826b054d 0x80624382010a5a 0x6412082690129 0xa9c1988018854f))) (q (q (w 0x210c1df83030402 0x15c5b284af0566 0x3406780c70196 0x178414a8c3b0012) (w 0x7414482330bb2 0x760528b69005e 0xbe03b825d16ed 0x239444a8f570f89)) (q (w 0x3d5c445405790f6 0x1ffc46d88710f76 0x15e02b88088403 0x39a119ce591a31) (w 0x20b212ecde91de2 0x222c3c9835d027a 0x236c46488fb1376 0x6a40c182250ffe)))) (q (q (w 0xa9e69f889a852b 0x13cc45642fb8996 0xc0e49488e5112a 0xcc6463878311b1) (w 0x25c2119cccb0465 0x3a6c1008439953a 0x316c1168d4304de 0x18a44e1849517f6)) (w 0x117e29582251996 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(7,129204697268392),(8,1026919682631073939),(9,477896845173195353846318374943),(10,3925385817382702776461946627131732947917479950),(12,174),(14,133606166773940),(15,59485062437019639940388342522091995207),(18,4624924243205057563734479222243463),(20,101167351849095),(23,76171182131347186374549645),(26,9335174029561080512725),(27,1139543212648267957),(30,65289410679054060817121415),(33,72845750544066088493457553),(35,1990877),(36,2535548817783202240660741470543901),(37,105563586428961),(40,1135039063197065312),(42,1581239),(43,72542412185411874091565088),(45,73449106293376981053734943),(47,1058470169796796585),(51,1139547611097399374),(52,37783396411922195417628697),(55,1135043461780512846),(57,104576031409769848825667615),(62,4462635250374772020399927075176592),(65,30509995299703008737437946126565901905083842576401),(66,6752310067930112245898),(70,193138594659002634868287946758),(73,1121499123901980838),(75,59848248285541806252294279),(76,13577312604388663763017),(80,1572993),(82,133605831123124),(84,8707854107422428897417),(86,139102986395821),(87,623979815102010527847521976336),(88,76171477058537498595442720),(90,6899906540717217112215),(94,18943101413719356199588435142595698698),(96,824254950485975175),(97,12550774955),(98,8117414157133615882380),(102,116010826260627),(103,133605830647955),(104,12766200791903456444442),(105,1035946674974253203),(107,567622228614437842636289078378078121730074),(108,133601133002782),(109,1139544862318485692),(112,1855545175393804320),(113,508960090381549647),(122,14462490561363849658374),(123,100617461899411),(125,828762948495417479),(133,75264598438093461053292694),(134,12482887707),(135,1085492866602918063),(136,3473536),(137,4722722284834474082321),(138,9334921798841399476370),(150,174241189181089344768597269868398887821341),(152,12322933991431280402446),(153,58035412769258448464633883),(156,842269349196906635),(159,4722776328030002585614),(160,66498004475290311619412001),(161,38883813485617791311710777597212483598),(162,14955417426364607916704153666395979791),(164,74960300718144674633359393),(166,66497856892333821424468114),(167,3383607),(171,626454483561325360477209296928),(172,579412159191968562960497106958),(174,133049564938337),(175,214031436609308636737594530367907685561281896463458330),(176,76473745663681218024734920),(179,871585958838557119476109377568),(180,1974445),(181,56826413324833400558870668),(182,9150666008039900545056),(194,38688024574643932124889113),(195,1134975280180633631),(199,4722659247084074639374),(204,136355549880550),(205,1121529912375287977),(206,8560262142083443318919),(210,127008761045127),(213,5111761502068101268243205295915039),(216,1094477526070411414),(224,91819019944070),(225,10552375365456609140758),(226,792339660297284338484649623583),(227,10551893412126692392977),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,99515601338502),(244,8855085742453987041377),(246,132503232151648),(250,8670987631525918793884),(255,123314123386405014953541657),(256,6863008534123609063456),(257,1035927981531660455),(258,1035923583082487942),(259,1035927981128999046),(272,1121529912375042229),(273,921139219441970303187357958226),(274,16913399937),(275,1974441),(277,788225053686874251),(279,102815948316811),(280,76169411023168804848140318),(281,9298240006268437414068),(286,8707921672960839467182),(287,66497819940297229514997905),(288,8633913992245169733770),(290,136347495440417),(291,57491443542417847953778846112267059206),(292,100953866267494516076961806),(295,6899861494274374975636),(296,130304208887976),(300,5111711971772808855189187672096916),(302,74055672586945935891988629),(325,623995230935757835377382195214),(326,9135121246392914320891094153031535434934031302662),(329,63145469831958309422817554854318669856),(330,76171181910635070505558112),(339,5111627772505036538366382305435665),(341,5111761502068322764302070474801202),(342,1103514961828012178),(343,1089973376486105234),(345,136904701657289),(346,1134992873239355453),(347,2515266406971510306941989988876316),(348,8965964399369407316125),(349,1094478076094881819),(360,851280947034923158),(372,1121529362283692178),(374,68723839066141),(381,41874454712353099146856050428156829713),(385,5111768931521947205981473100521486),(388,626472924366164552817562976456),(390,1121515066753458342),(392,601711403275785687994001981454),(395,455617247535904041732648722458),(396,30907634127874694560850266265867452448),(397,131957033328807),(398,12282290311),(404,869297543762387097),(407,9187505471138766872729),(408,1134960437780660256),(410,74960522106096258303393944),(413,101167352160403),(414,136901480038553),(415,111230510556028852398596199),(416,8855491083464960901199),(417,2028436574841048498591739681177631),(418,1139544860908789941),(420,41875610968181315392596215903927091214),(421,563013732679901276),(429,16173482000),(433,1135043455740018718),(442,9335151504415446753448),(446,9335142475223409205418),(448,136126905264829674339568645238185835814927),(453,106390194929469433955590176),(455,1135012671898673308),(458,36574286124867380446691360),(462,86744892178375570572714016),(463,100616522317962),(469,1499265),(472,132503231479824),(481,4464548965584403161105),(483,9335079442970366541992),(484,2158003661430264906565246617357488003359393888857611157510),(486,74959009274894138131316768),(487,1116998272918601785),(493,4722848418062922276878),(494,1089973376687399081),(495,7416487435122425118868),(496,356559073621999404058463698975),(497,9298023790046486437952),(498,1139547609688113333),(499,127008760971415),(504,1139547611231699154),(505,102815948390539),(507,1139547611231625394),(509,262466865186225991416331452422),(517,27506087995559712257204238),(518,9187564043223428407462),(519,129206643695786),(520,14832722058),(521,16913465473),(522,129207784284330),(523,1121528813870252205),(524,96723363809152957745594400),(525,9298276011422801199154),(526,1058448728514699406),(527,122407908650555156986470466),(529,72542633375177582339096608),(540,8855085744102180585504),(544,105555331112985),(545,4766930814040091064588401508540555),(548,103912439291936),(549,623994323982607233684303626266),(550,1974401),(552,16107839632),(553,7084373966059203543104),(557,1522266157712302098),(558,1630361895557636173),(559,41875732781498411071597541564297412783),(562,8523413676186657964167),(564,1040455772025577647),(566,38689205310393031751581713),(567,921139219441970303187357696050),(568,16912195614),(569,8412526041763293757582),(570,15369502753),(572,8892357567059663937711),(573,623997044361407791257462669479),(574,824258249557745814),(575,4464548950739721314335),(576,12765628834750780792858),(578,8966176069101917806726),(592,297135835857880420980431011864),(594,15052993570294320398402),(598,11806479192865622130720),(604,1139536064882999453),(605,8929070911222122463402),(616,12987016787981905428497),(621,12987016787981637378080),(622,11409866894),(624,9150233614644098105360),(626,9150449830856921186320),(627,119309361143986),(630,601676641603635984366515257375),(631,1103484725190959131),(632,1116998272919207993),(633,601676641603635984366515249166),(637,9150269678078216847392),(640,194620672491619),(642,16242262243),(644,15705358563),(645,16242229475),(646,24181431311140196295327761),(660,1139543211641249949),(661,9298240006267967332527),(663,1058470169796796589),(671,38690090848689662831632416),(672,12987070831177165438993),(673,6862765306755295068191),(675,8892389114799929794740),(676,2434166482744992868098160277864488),(679,9335146978822566682758),(682,96721149956649937485103136),(684,76473450479740094021795985),(685,1135033556780458077),(687,8965694149300729634845),(688,1080992019110232232),(689,475423986966447242110038179871),(690,9187433412444143427720),(692,8458081755156015649691427482067026),(694,1121523314097250473),(695,6862891427332714913814),(696,576519582752784426),(697,1121529911972421813),(699,139104060145757),(704,9335174031210683580598),(709,563016481593196636),(711,1139513522008703133),(712,819718359335002163),(714,4169432579004432842784),(715,1441214007528095776),(716,7383693401798483610300883088785451),(719,132507057873076),(722,53330676482080),(726,1135039063399415980),(727,1080994218401956012),(728,576524531696025650),(729,94018513068170),(736,819738701105192983),(739,133604757184693),(742,11437499272096421175334),(744,1058470169931014317),(754,113643749955256794804297784),(756,9187577558973267247304),(757,842259452384034894),(758,9297978751853000908823),(759,1058470169864003754),(760,139102986346675),(762,9150422813657874776121),(764,4722722284284584083473),(767,175926222979104),(769,129207784399017),(770,9335156008563756302517),(771,7464550728467797449360258563367009),(772,4722852930459380867114),(773,596758433233301089616807788576),(774,1135043461982617780),(776,9150449853946866901047),(782,5132043909858622607816467296936107),(785,563013732679901244),(786,1080966172666748955),(789,977351494393888800),(795,175926223011872),(797,8855491099958440099870),(798,73148646198845033249505318),(800,136904768463029),(801,100953829121806994521063503),(806,9335151509361906786461),(807,3539072),(808,76473745650164369345388712),(809,864791192133902366),(811,508960090113040416),(814,344402311690321855124094302530657011040288),(816,8412584595705207955609),(817,4624785577901135977530008940945544),(818,14351864145614343323654),(819,127008761045161),(820,14499438098204019736582),(821,1085469776522199056),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,842270998598623371),(826,3449143),(827,37783101309046965024546848),(828,3514655),(829,3547451),(830,16980418674),(831,3350793),(832,138548935098401),(834,4612231016111888195664),(835,73449106433016061319929886),(836,9335174029561348718773),(837,1139544312226742453),(838,3579082725450198769693),(839,1139547611231649980),(842,1292596872448065586),(844,136905573728409),(845,2351232),(846,576493741612023834),(847,14499591248083033849922),(848,30225396254380090508771338),(849,846779546028261515),(850,14647165200672710262850),(851,1139540460647653546),(852,2744448),(853,837755294678491163),(854,1135043453593067613),(855,563012083009724495),(856,837728359865212986),(857,576510232474337294),(858,1139516820946133145),(859,3547447),(860,3383611),(861,3416379),(862,1855549571292463129),(863,125356742181035),(864,8412584595705812050080),(865,100616925012106),(866,80273610948675),(870,13577871053491303882831),(872,3547457),(873,436884902009831455),(874,1139516820946133137),(875,14942313105852063088706),(876,80273610948638),(877,1035926881885814886),(878,1089970077414260850),(880,10551947467966604615705),(882,594269253753459172555980325003),(883,3023183),(884,5111627780967664998250063539208223),(885,3481935),(886,3514703),(887,16107307089),(890,34458075586179676921987090),(893,15772237997),(894,3408000),(895,3408064),(896,70729244699776839577755662),(898,3514715),(899,86447346507247450219020379),(900,69520171445886089958613126),(901,1080944184179867760),(903,73148646198845036336398366),(904,4722884429266077171738),(905,9150404799263593463858),(906,4169432588352093806624),(907,37782289539703984942719001),(909,1139547611231781084),(910,53330676473881),(912,3449191),(913,1139544860908855477),(916,127008761258150),(917,3416427),(918,8965964399368870273158),(919,1094490720478617766),(920,950328247362216010),(922,12886147105),(928,563012083009781840),(930,8929075414271926919334),(931,3416435),(932,3449203),(934,35063091961364546388115530),(936,199027308986435),(943,1441220604597854264),(944,38689795678261537472593934),(946,576493741612089370),(947,38689205292378633242099729),(950,70376328331344),(951,576511335945879578),(952,576493191252230170),(953,3440768),(956,563003285842886688),(961,563003285842821152),(962,1099011913835520147),(981,810742502202212376),(982,76473487305652255388516522),(1000,4722911480553876947000),(1001,299615645461932311582263738393),(1032,819754099772031030),(1033,1121528814205984976),(1035,100065289355297),(1037,837749804301860922),(1039,864771402066083904),(1042,80273610948686),(1044,80273610948698),(1051,8929066404872709161106),(1053,563016481458978920),(1057,1026919683100868776),(1059,1135006073687965820),(1067,127558852591785),(1070,1121523315305160857),(1082,1099011912359174291),(1164,1117019161626460249),(1165,12886179873),(1176,12322934001327489499206),(1177,196819561537603),(1179,3383583),(1182,1117019159009239136),(1184,69518842983037269615321177),(1187,1117024659184681049),(1188,10551947470165694996502),(1189,86447346525242053827764246),(1190,1053969871388590215),(1192,3449209),(1193,3088705),(1195,1117012018828288152),(1197,125358889861273),(1198,299615645461932312132019552281),(1199,36574286124865180886564896),(1200,1121523865061171353),(1202,106114617376801),(1203,316941969755170267668999782414),(1204,3383424),(1205,8412557569709195894923),(1206,576527280542253112),(1207,2891904),(1208,576514084523606048),(1210,1080943081916342302),(1211,2028448957264014187371642338213922),(1212,74958713987363625830187038),(1213,3481959),(1214,684613670324084766),(1215,824256599686439062),(1216,3088512),(1217,544999334170386520),(1218,8966176069101918003375),(1219,8681324441756734285428465414176794),(1221,1508776251497447504),(1222,584376615431939793531317059724),(1223,3547423),(1224,1058448728514674830),(1226,1080949679992873053),(1227,3506304),(1228,576491542320398358),(1229,134704335896755),(1231,108205613165563492789141574),(1232,10551947470165694996494),(1234,9664208929),(1237,1094477525801844870),(1238,11437526296992653131814),(1241,10551974489564368805902),(1244,38688024574646132423262234),(1247,1044962122311065775),(1248,68311392898444387619962934),(1249,136904768422041),(1253,10552240221736747139086),(1254,73449180359629785277874310),(1255,851266649557827614),(1256,3514721),(1257,2892097),(1258,37782510941179012280967200),(1259,102816753819802),(1260,3383643),(1262,2842939),(1264,9298212923638247186507),(1266,1080992019110232231),(1267,1134987379708313724),(1268,80273610948704),(1270,2629943),(1271,114856808354456192248676430),(1272,16980418780),(1273,1022423230366212264),(1274,1040432131183337622),(1275,3416445),(1276,1116998272918749241),(1279,14315123807345938333762),(1280,2842752),(1281,16980418748),(1282,56826413437437686706446470),(1286,16309330098),(1288,103366643826827),(1289,13023977812529334452253),(1291,1139547611231699122),(1292,1094504467595583658),(1293,3383631),(1294,132502895935504),(1295,3416411),(1296,73450656103665879947215002),(1298,138551418126448),(1300,8966135548799832473751),(1301,2744607),(1302,9298028294199628144764),(1308,1139547609419415733),(1309,1044962120432017583),(1310,1040432130981970062),(1311,1134992872366907451),(1312,70373106745376),(1314,842269348726947979),(1315,38688024556616889231654926),(1316,1139547609687883957),(1318,116560246309013),(1319,85768349671451),(1320,16309330130),(1321,576478346570022926),(1322,16644964481),(1324,3481969),(1325,16912711773),(1331,4722848418613416312911),(1332,13872496542762679066649),(1333,102816283836477),(1334,837722861367410721),(1338,129207784136843),(1339,11806492734451232464928),(1341,96218408665131),(1342,96216797241383),(1343,139102985822269),(1347,1117027414004408500),(1348,3481963),(1350,139104597278893),(1351,139104060407981),(1352,16980345005),(1353,11585073225236054728730),(1354,124528694319555208301748304),(1358,131951059804241),(1360,1139544860908855483),(1361,14020088508102268911676),(1362,100617059377302),(1364,864795044787683484),(1366,71333707672649395509747776),(1367,1116992768381034528),(1369,8634112159971199967296),(1373,136903694680233),(1380,869297544030929050),(1383,7969822195093433688199),(1385,1099011914909311159),(1386,1094477526070509718),(1389,136905573867689),(1390,136905573990569),(1391,9187577560621595115701),(1393,38689205305894379926560790),(1394,1094498968359362743),(1397,2454453842597533747582325095989266),(1398,563016481593032760),(1399,576514084792107040),(1400,8965964399369407144070),(1402,563003285842837578),(1403,8855085744102180618272),(1406,11806479192865420607517),(1411,869298094524833945),(1414,12987052816778052313120),(1416,134702725243050),(1417,475421870977296535680889659425),(1419,12765709902292852490266),(1420,96218677321870),(1422,8929066404873044705419),(1424,4722776342873476685846),(1425,576478346570055702),(1426,7626800087267668160892827654226016),(1427,869297544366366874),(1428,13577312604388730871887),(1432,57128644878783260614418486),(1433,8486475166888049688710),(1435,1103484725191131290),(1438,1116992773347090489),(1439,869297544769020057),(1441,1121523865061089449),(1444,100616656699542),(1445,846779546028187787),(1448,1058449279075721355),(1449,98967590600794),(1450,1121530463808970968),(1452,1040455771153162409),(1454,12886081569),(1455,134702725243019),(1456,1121529911972389045),(1457,12765561280205473407007),(1458,9298276039463033012434),(1459,4722911480553877020751),(1461,576514084792041504),(1464,38689795678261536532955168),(1465,10551893412126692425745),(1466,576478346570055694),(1467,129758144512204),(1468,1058448728716075162),(1469,12952748048),(1470,4612231007314720849945),(1473,6936818046012461826194),(1475,12322934001327489499150),(1477,123615100291544634567647238),(1479,104580938887724695827374139),(1481,102816485294234),(1482,534854176828936409132123234440),(1484,123617277192009961460531234),(1485,76171182126824894981734459),(1489,576496490391011357),(1491,70373106712608),(1494,131947905630289),(1499,34155069322960336895287313),(1500,68727060914256),(1505,1139539913106366621),(1506,132506655146185),(1507,563013731606028348),(1508,1139540462862295197),(1509,576496490458316832),(1511,1058449279075868826),(1512,1139544860908806301),(1513,8929061901822569136274),(1514,626464157735231702525732356240),(1515,1139543212648317132),(1516,4237315833064222388369022851401518292576829506),(1517,132504104632350),(1518,4722722284834474115089),(1520,475424591429361582716973351048),(1522,819708462119526417),(1524,940909693458729988909940834361),(1525,68723839295520),(1529,1139544860908757149),(1531,1062978719844114637),(1532,1012658830855501810954313785354),(1533,136904500256972),(1536,136905372663977),(1537,1026919682631073959),(1542,9335119983616638746824),(1544,1441220604597854240),(1545,106115020071065),(1550,1139547609687875765),(1551,8929070911221921120426),(1552,103366643761299),(1553,576524531696156754),(1555,698128313134342166),(1556,842273746773524627),(1557,118760544583763),(1558,842273747780214938),(1559,544755278406032920444406988938),(1560,10551947455322220896270),(1561,977381181140508729),(1562,96218677100583),(1563,85771571437601),(1564,98416425255046),(1565,8966135548799832473746),(1566,837768498281513018),(1567,1040432681274695830),(1571,65289336892081614470955143),(1577,1121528813870399654),(1578,139101979648157),(1581,129207784546474),(1582,13577380161131920351249),(1583,100617260753031),(1584,136905574195369),(1585,1103511113872875695),(1587,316941969902793786245742067738),(1588,1089967324742025232),(1590,8412584591307698462866),(1591,98967590600734),(1592,9298276039463032750258),(1593,842269349062525062),(1594,6899915550115495256198),(1598,864790096045736000),(1599,102816283992218),(1601,1094503917638443174),(1602,102816753819818),(1606,1139539913509036205),(1607,102815948423322),(1608,102816082665626),(1609,9335151511563211866284),(1611,9150287705671201398812),(1612,1116976276981891161),(1615,846779546430816403),(1616,12322906976431257542726),(1618,12987016787981905813536),(1622,1058470169796796554),(1623,7969714102104837218440),(1624,102816283992234),(1627,73146875099735434166681735),(1629,106114617409569),(1631,13208386729564038815782),(1633,1134986279256858705),(1634,702640713217220636),(1637,1925349),(1639,75264635363083714307678375),(1641,9150666051479267508390),(1643,79172421288017),(1644,1121523862846480534),(1647,1026926829993582734),(1648,10470162465),(1649,1116991675178483832),(1650,12765628834200420999194),(1651,13355924648408021327914),(1652,9298023757610624966720),(1656,101167352135833),(1657,1139543211641364653),(1660,1062978719843836079),(1662,124806650757288),(1665,8412557571359201657000),(1668,819684821075894287),(1670,113643749955257346237980728),(1671,1012654900665982928595003260938),(1673,68915671624569631903293579),(1676,1135039063265132714),(1680,1040432681274720431),(1682,563016481593065532),(1684,837755296490446875),(1686,11437499272096421175318),(1687,1121528813869793431),(1688,1022419932166848682),(1689,1121521114201645228),(1692,1053941280395296874),(1693,824254950418882710),(1694,4722776342873476685838),(1695,38688983890906357032017937),(1696,846779546028318867),(1697,1026919682631098536),(1699,98967590600782),(1701,85765866643483),(1702,10552240204141474078734),(1703,1974465),(1705,1139544861982597307),(1706,544988887400448032),(1707,544988887400054809),(1708,9150422813659686715424),(1709,98967590600800),(1710,544988887132012576),(1713,79167052046361),(1716,96718788228420168440864793),(1719,96719821516324065698578464),(1720,16711983320),(1723,66524816007200),(1728,123315045737123898500644930),(1729,6863017558368784269427),(1731,117570471193471488694116358),(1733,8412670172893012959369),(1734,4722803382616336891921),(1738,1121529912375124149),(1739,117570471175457090184601610),(1740,4722803382066648186909),(1742,1121528812863299737),(1745,9003105606937009897652),(1748,139104060121269),(1751,12766142244557404200991),(1759,106115422855322),(1760,1103484724587069579),(1764,1139547609419391129),(1770,131947905556510),(1772,9335119933581074186256),(1773,8707921674059747000488),(1774,9150404794861318774800),(1775,828762946549137542),(1776,8412544060560386654376),(1779,1134986277444886544),(1784,4612122917624323768337),(1785,37480131907821365445066780),(1786,8412557569709464420508),(1788,68915671624570731414888598),(1791,8929264587446643253417),(1792,1693423836756484184),(1794,74960116007446329566691358),(1795,1121528813870317752),(1798,4722803382066446860314),(1799,10470252679),(1801,1103507265045233832),(1802,12483518599),(1804,55617266144289887205113992),(1805,9335174016363987919017),(1806,76472675473257231524511897),(1808,133602945179801),(1809,842259452384034912),(1811,127008761127081),(1812,4722884429816101527578),(1813,58035080944080237218766879),(1815,6973711527561803710492),(1816,1116992768381034553),(1818,1080962878159519856),(1820,53330676506653),(1821,27203930336646697224339496),(1822,594245071879327059109264850984),(1823,1135035756072149085),(1828,9187573050975391776947),(1830,864776896872423488),(1831,104576031436796394391986205),(1832,15827869418528638058522),(1834,7084391982655930638369),(1835,125356406562984),(1838,7626800101776549144912080545464376),(1840,38689205305889981880049678),(1842,9335169500120178032760),(1845,950360687183601812),(1846,96216999133274),(1847,869297544567718041),(1848,115462009700441),(1854,846779546229506194),(1857,105563317608481),(1860,1116976276981882958),(1861,9150422813660022513722),(1865,810742502202146832),(1866,9298275989428407902297),(1868,871584749912845593437014818848),(1869,10201727009),(1874,871585959133813122043715788832),(1875,1135009369000501275),(1877,124806851911818),(1878,1089950282312065105),(1883,127008761110697),(1887,133603012305043),(1893,1581229),(1897,299615645646426783814875996192),(1901,102816686727315),(1902,6936818046012461826223),(1903,68915671633582329186009230),(1905,1080925489730166817),(1907,8929174493463661822102),(1908,1094477526070583465),(1909,109412029908202684592807978),(1911,55616380669045303061651592),(1912,133605830836371),(1913,56825306493165181198278796),(1916,12885540897),(1917,1035933474257379361),(1918,7084207325725359611937),(1919,12766200846878434131994),(1926,125906967076897),(1927,1032515439619671655611617468447),(1928,1080969476101734544),(1931,133605830877331),(1933,128108541304966),(1937,8633652740031106474010),(1939,794833676403340906399672008730),(1942,1581201),(1943,56220363850866675018883094),(1944,12765561280206010277919),(1951,1053947873034772511),(1952,105559626563617),(1953,1974417),(1954,864774697781567519),(1957,86441775126610894857117713),(1958,1134975282328379425),(1963,38688983800832165461352473),(1964,856682315837006543120836583439),(1972,132504103895056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968112 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117c66586bf1a31 0x118406985de88bf 0x8cc22f801881a7 0x368c29580188467) (w 0x8ce05282330c1a 0x1c3431a816711f5 0x894349893713ee 0x3534694817c82cf)) (q (w 0x12be112869a88bf 0x3c25ec22d1a31 0x70c0748aa5099f 0x14ac11980d9095e) (w 0x29d40a844af8032 0xe362e8838c89b3 0x9640db802f02e5 0xbc0a084ae805f))) (q (q (w 0x1364052804701ca 0x64295838d1e2e 0x133a017c23300aa 0x6401780ff1a76) (w 0xaa42ef402f8466 0x167c5bb423388c2 0xbe0178ccb0a8e 0x23d21c6c20f1691)) (q (w 0x5340a043038606 0x1cbc57241418306 0x2d941738aba895f 0x294244848f0bbe) (w 0xfb44c642e7871a 0x31f478684ec899f 0x30f45a98d5b18de 0xc4226cc843108e)))) (q (q (q (w 0x9a403f81b702ea 0x11c072801904ca 0x92c129825500aa 0x1740a8450382d2) (w 0x117c1ce87008a43 0x5ca058c2310162 0x14840588171022e 0x2d7454e82310606)) (q (w 0x994134841b00fe 0x5a428180190642 0x136412a82530496 0x11c17a82f30512) (w 0x3c5c02a802f014a 0x1372058c4af05ce 0x5cc0a880630a42 0x6dc0a88c2e822f))) (q (q (w 0x1c603a807100f2 0x11c0388253022d 0x3c5c07284af00aa 0x177c1738a511086) (w 0x2c407f80a5091e 0x45e145831080eb 0x1fc115c22b0481 0x210c03a8019022e)) (q (w 0x3fc2478a510bbe 0xb9c01784af0162 0xbac24785de80eb 0xe6c51f8f268163) (w 0x9ac0d58b9b1a96 0x178417b801900aa 0x176c1788c0308aa 0xb9c1d58a0d0bbe))))) (q (q (q (q (w 0x246c52d80750162 0x45e01780d900aa 0x2bd2145c2690799 0x211c5a98d4707ea) (w 0x106c00c828b1a72 0x1154241899b0c4e 0x15448d8a5b0756 0x26e2145c2e50512)) (q (w 0x6ac5cd8d4b147e 0x178400c805504d6 0xa2c52885d91086 0xbc06c81170512) (w 0x296c03a82e70756 0x2cca08bc0551236 0x12ac4e183eb0baa 0x18341908565067a))) (q (q (w 0x7e4058801d014a 0x6d2145c0750032 0x120c09081230156 0xa2c2ed85d905ca) (w 0x15405280e7022e 0x45e03a80b11e2e 0x13641348b5d15ed 0x2392145c2890836)) (q (w 0xbae26588e10d0a 0xbac46c82a711d5 0xa2c11886ad1c7e 0x9ac5ae8a9d015e) (w 0xa2420d84d904d2 0x248c1fa840a8517 0x236440788eb1136 0x224c27988aa854f)))) (q (q (q (w 0xa2a175c80711c6 0x742ed82e50d32 0xb9c02a83ab005e 0x124a145c0750032) (w 0x12ac4e185d51e36 0xa2c3068321067a 0x74052801903f2 0x5d2145c0750162)) (q (w 0x13cc40d42e584a6 0x279c41486d9103e 0xc4603f808f13d2 0xcf66b8848314a1) (w 0x1c41728269036d 0x300c038c01900aa 0x1d41738047067a 0x29414580e5022e))) (q (q (w 0xd7403442e59e2e 0x30f45a98c7d19c6 0x106c03888470f56 0x3941728c710512) (w 0x29402381170516 0x1a617380551e2e 0x812038c96b073d 0x1c40a58e0f0ce6)) (q (w 0xa940d8851d1806 0x1d4058806915a6 0x1a600e8f1705ce 0x22cc2658715113d) (w 0x108c5d388ad1142 0x175429d862705ee 0x2845fd849307da 0xfb2038c45116ba)))))) (q (q (q (q (q (w 0x1c45b281990906 0xd342288421077e 0x9a4135825504ae 0x79402382670452) (w 0x1144267407584a6 0x79412a825704d2 0x45e023826b0163 0x135445b88dd0941)) (q (w 0x11ac04382a705f6 0x6c4086844a8363 0x2dac118896f09f2 0x97414a8a9d015e) (w 0xbc083803d024a 0x30ec24184550bc2 0x368c306860f0012 0xf4c11280a500d2))) (q (q (w 0x296c5b541b196ba 0x8040b98205953a 0x9a45ae81b101ca 0x11c11289e504aa) (w 0x45c31082671c2a 0x18340048c3b0906 0x1c20080751b46 0xbc01680230062)) (q (w 0x80c1038253014a 0x8e0ee801d00d2 0x14941ea850f0941 0x11ac2ad89330a4e) (w 0x2dac3b989710e42 0xf84445402d8a76 0xc63ff88c911e6 0x9ac011402d805a)))) (q (q (q (w 0x774034801d0406 0x183c13e802c8047 0x8c43a08302805b 0x49412e829505d6) (w 0x30ec133848f0246 0x188430f853b001a 0x2940348da30c1a 0x740ee856107d6)) (q (w 0x64115807f054e 0x6c203ac02f0046 0x1d404a80fd04ce 0x8c01780190456) (w 0x1a46d1860d0c42 0x7742b083eb014a 0x1d043e14075803a 0x1d208bc0570f96))) (q (q (w 0xbc08b801904d2 0x12b203ac53b00d2 0x21bc44488a105ae 0x1b441538a530996) (w 0x8ac00c41178c9e 0x45c01641b180fe 0x11c40d8827b0806 0x9f41df803116d6)) (q (w 0xbc00e80750aae 0x368c306802303ca 0x1aca016c0a500d2 0xa9c23884cb0b82) (w 0x41c10081b116d6 0x1a4011802f005a 0x32c78d810a805b 0x11542ef8c3b0012))))) (q (q (q (q (w 0x368c306801d005a 0x30ea016c0a500d2 0x6742468095001a 0x46c0d4845107da) (w 0x1d606785208063 0xc42065c0610801 0x34c21084510122 0x1e602383b300f2)) (q (w 0x37461d848d0161 0xefc01882590232 0x79400e804700f2 0x32c03a82570956) (w 0xbc01180190456 0x368c306832d0c42 0xd22018c0a500d2 0x1c041448d4b147e))) (q (q (w 0x296c31d82ab02b2 0x178417b832d0062 0x2940348da30c1a 0x8c00c822b00fe) (w 0xa4c0284031805e 0x24dc0b389f70e1a 0x6c422f40798d26 0x6ac5cd8a3f00f2)) (q (w 0x246c0508a5b0c76 0x1784011802f02d2 0x1e676580691b46 0x2c6004800d0129) (w 0x32e0db825901ca 0xa544e18a9d0059 0x94c13581710062 0x1a46d1860d04aa)))) (q (q (q (w 0x9a40658b5d0142 0xbc011822b00ea 0x11c05280791d96 0x3940638ef0805b) (w 0xb601680188063 0x36fc0db823f0365 0x294018802d008e 0x2b241b686c080eb)) (q (w 0x288400c407983ca 0x1e41c781e503ba 0xb463f8075049e 0x5d203ac0a50062) (w 0xfcc0a5407984aa 0x8c023825300f2 0x294018802d0466 0x8a4132407980ea))) (q (q (w 0x2daa065c07f0032 0x278447540d388e2 0x45e22682248217 0x21ec08cc0ef1645) (w 0x4643dd411b8f8a 0x32c5ba415990e2 0x11c450080d082cf 0x45c0b3819d8ffa)) (q (w 0x1d409480790306 0x1d60168023005e 0xefc26780710331 0xd34228842112b6) (w 0x25401380210056 0x954129826904d6 0x8a4200826504ce 0x1d400c82570272))))))) (q (q (q (q (q (q (w 0x11c0f28023005a 0x86017801d014a 0x2b3c091816300f5 0x1c0f08215099e) (w 0x38d43038ce28047 0x8a016c6db1ab6 0x8e10b80070802 0x1c60b2815b1399)) (q (w 0x48c0118125149a 0x1cec0168215042e 0x120c247848d12d2 0x11c6388b650332) (w 0x89400c801d014a 0x1144010802f0b5a 0x270c4b08f108047 0x7a471a402d8956))) (q (q (w 0x86469c88471ab6 0x840178023005a 0x23cc02886088047 0xb611288db1192) (w 0x231c3c781950f05 0x6546c640518ff6 0x38fc3cd865500eb 0x1e640388d11246)) (q (w 0x237447083c50791 0x2dc1ea8827116e 0x44c2a08783085e 0x19e40ca808716e6) (w 0x19544cb89d10dda 0xfd40bb842c80f7 0x379c3c88b6b0902 0x1bb437e8a1f00f6)))) (q (q (q (w 0x20a03dc655132e 0xfd453380bf033e 0x11c4069819d0efe 0x1fe43f687fd100a) (w 0x1e44cb86ed00f6 0x9c442340798caa 0x10f41388e9280f7 0x351a03dc07b00f2)) (q (w 0x356a03dc07b04e2 0x74011807b04e2 0x6419c8021005e 0x20e1378d5a8047) (w 0x177a04ac26f0031 0x2bd422a8a511086 0x211c5a98d4707ea 0x8c04180951a72))) (q (q (w 0x8e010802f0032 0x115403f8a5108e5 0x64457a8a530032 0x1eac077865507ea) (w 0x211c5a98c6f1a8e 0x89205bc8111a72 0x2da05fc0a10502 0x1a40108023012a)) (q (w 0x37c43c34095805e 0x2de436886f1102 0x2dc03c8f4b0f95 0x14446c40799d36) (w 0x19e46f3807900a3 0x2a744cb8b6b01a6 0x3a6c00c807b044a 0x1a4017801d012a))))) (q (q (q (q (w 0x1e601183390042 0x44c3c980830031 0x3a6c13f844080f7 0x1eec07780bf00f6) (w 0x1ffc4648d5b10e2 0x84034802300f2 0x3a6c13f8e828047 0x1e610c82151386)) (q (w 0x38d403dc4cb0695 0x20e69c884716a6 0x238204acca513dd 0xd841af8e3b0132) (w 0x13542c386231112 0x25471f84cb09a6 0x25a44e889f70e76 0x22ca04ac9970dfa))) (q (q (w 0xd0c5b58de704fe 0x3a9c085843b0a1a 0x2114488889b1102 0x25446c880f118a) (w 0xfd472840958412 0x24a4472813d132e 0x225440488d3123a 0x8940418079012a)) (q (w 0x6413688a280f3 0x222c47a862306ba 0x1e46ad88fb11e6 0xfd43988c3a80f3) (w 0x34e400888471a8e 0x2d4c6d1851d044e 0x183403c81ed044e 0x840118da30bc2)))) (q (q (q (w 0x74052802f00d2 0x1bf450f80728043 0x338c61d865b08aa 0x356c6378d47187a) (w 0x8e69c801116a6 0x17cc2e2867d044e 0x2a3a017c0211b46 0x84023802f0b52)) (q (w 0x15419b8de0805f 0x1a407f82f480d3 0x89c034cc031086 0x5a42e280210cfa) (w 0x2b6c421402f805e 0xbc50b85f302c2 0x19f4052804702d2 0x2282017c5c50042))) (q (q (w 0x19e43fb88831292 0x3a6c07489971482 0xeac00c826f071a 0x3fc69d407380aa) (w 0x15bc06c40798032 0x6413781b717aa 0xd540a0838d01d2 0xeac010804700e6)) (q (w 0xc40ee80551e2e 0x386a039c0a500f2 0x96c42140838906 0x25650b868f0e36) (w 0x1ffc4038dd507b5 0xf6a04cc7fb0ffa 0x117a05fc8950876 0x2a44034410b8d36)))))) (q (q (q (q (q (w 0x171433e8073012a 0x28a2034c0470042 0x117c04c4073891e 0x8ac325807f0712) (w 0x2c208bca5504ae 0x45c120884304de 0x343443f4117801a 0x45c0f582dd10ee)) (q (w 0x1c4c74180570032 0x118406780d50512 0x19e42e2867d008e 0x1cc32786b7132e) (w 0x178427880a50062 0x295400e877312a2 0x840348da30be6 0x250430c40cf805e))) (q (q (w 0x3563b9895112da 0x20344748f570f91 0x80402b80d510fe 0x29543b989511cba) (w 0xd540e287fe80af 0x33c02b81411d06 0x294023803109e2 0x7432786d10bc2)) (q (w 0x846d185f314aa 0x2c9202bc069005e 0x295447a88f9127a 0x45e12288b0819f) (w 0x25b468684eb171d 0x254437e8a1f1cba 0x13ac5b141418ee6 0x22b444183f51306)))) (q (q (q (w 0x50432981971e7e 0x3be477d8f41022e 0x254406786fd143e 0x1db20a0ca550ee6) (w 0xe2c25041618876 0xf640b1c8c311d2 0x20320b2c5110c2a 0x184443341678ca6)) (q (w 0x584235816482ef 0x265c4e88ca50cae 0x22b4180892682cb 0xf3c0b2819990f6) (w 0x22fc1a188ac82cb 0x234c43d89051072 0x1dcc4a88e5d1012 0x21dc1a188a8833b))) (q (q (w 0x254468688bb1062 0xf640b185110ee6 0x254472e81610a22 0x329432b846b0ee6) (w 0x20320b0c99713a2 0x235a0b1c8051a1a 0x5840cfc8cf1a1a 0x5040b2819d02c6)) (q (w 0x178402b8107019e 0x295400e877312a2 0x840348da30be6 0xe044a4402f805e) (w 0x20c443b838b1342 0x8a02bc8e11176 0x17cc00c826704da 0xbc2e2867d1b46))))) (q (q (q (q (w 0x4b2011c02100d2 0x9b4007402f899a 0x67c64683cf00d3 0x234c3b989510032) (w 0x3234034412d94aa 0x1a601080230032 0x20240b3898102c5 0x2c3447e80568283)) (q (w 0x2e9c45840579a1a 0x19e44e8846b00ae 0x39744cb865716d6 0x504096843b1302) (w 0x38341c0405794aa 0x2c844b6849b092e 0x22fc49386251a7a 0x21ec482883911ca))) (q (q (w 0x5040968057112a 0x2d9c454405794aa 0xc045b3887682c3 0x22c20b0c19902c2) (w 0x2104461890d0686 0x15c0bb816110fe 0x178452a8141025a 0xbdc09240579b46)) (q (w 0x260c01f8d0d092a 0x1dcc456800f12a2 0x45c77d81971786 0x60c5ae891b1d06) (w 0x11c034814100ae 0x7403980230042 0x15e52a8da30bc2 0x3c2fc827f0f25)))) (q (q (q (w 0x6435a8c8d0fbe 0x33c17b83050f76 0x4f43b989511a1a 0x21c444588f511f2) (w 0x15c3ff88db11e2 0x8c0108a55025a 0x15e6d185e1003a 0x2a92034c54717ad)) (q (w 0x2c8400c807381d2 0x222c3dd8441025b 0x50602a87ff11b6 0x231c4728c991da5) (w 0x17d474587d082c3 0x58409688951106 0x195a096c05514aa 0x58646789171232))) (q (q (w 0x1e9c0b1c30f12b9 0x4b44048dd50fee 0x29540a08e8302c2 0x29642dd412d80aa) (w 0x252a0b0c43b0d2e 0x249c00c816100e6 0x50409688d71162 0x16142d1800f00f2)) (q (w 0x1540348a5516ee 0x75c0818aa480e7 0x8f412683fd001e 0x316c2d0864b0af2) (w 0x11c02b8f1700e6 0x19f40118069003a 0x25202bc0210b8a 0x15c1f885810106)))))))) (q (q (q (q (q (q (q (w 0x8433e80470046 0x120c56e40238b8a 0x11c2f983f1012a 0x15e2e280210cfa) (w 0x299a039c6030045 0x22ac450889f1c9a 0x13c406c85630da6 0x6d2041c91b0142)) (q (w 0x8540918121007e 0xdec07380730106 0x2b4c3248aa106aa 0x8cc01080a5008e) (w 0x123c22a80570046 0x52c02e8b1880e7 0x2440da405d86a6 0x7c401d8033023e))) (q (q (w 0x97402e823503ae 0x123c0118233014a 0x6403985d5091a 0x1ff430488068107) (w 0x2444d2817d0ff6 0x87c0198eff00fe 0x16140f8803b0252 0x192c396834f069a)) (q (w 0x287c33c808306f6 0x11c05086ff132e 0x123424784550042 0x1754011801900be) (w 0xca408a408380e6 0x8c11980210106 0x1eca041c0730baa 0x158c43488b114d2)))) (q (q (q (w 0x1b1c1a78355072e 0x1dcc4b4814b12a2 0x13c4050805d046a 0x45406c80191236) (w 0x178401182330042 0x1f4c456405d80ae 0x227c45488b10f66 0x5247a240959146)) (q (w 0x235c672892081cf 0x46c06a8a1f0b82 0x17c37f81591646 0x35627880a10032) (w 0x169c1df804300f9 0x127c32e404383ba 0x1ffc40687a71012 0x28406a80950ff6))) (q (q (w 0x39c3ff407d89e2 0x192c021807d0292 0x10e1bd834f0252 0x9b41078217012d) (w 0x75c0218335035a 0xc402e837b1422 0x7405280470106 0x8cc2e280210cfa)) (q (w 0x123c22a80570046 0x1cc2ea85e1091a 0xc44bf8ad48063 0x8c24780730baa) (w 0x16bc11d85ee8063 0x1e00383d10766 0x9bc10b81b51729 0x64351837b06e2))))) (q (q (q (q (w 0x177c4d580228087 0x174107804280bb 0xc401080a501fa 0x252021c2150046) (w 0x2842788e9b174e 0x337c138807384de 0x10c08280270032 0x8cc2e280210cfa)) (q (w 0x15c011803115ca 0x31b40394027803a 0x1714010867d04e2 0x8c57285df0466) (w 0x64018801d00ae 0x22b46bb89268087 0x33c54e85bb10f6 0x1dcc4b489510e76))) (q (q (w 0x26ac567818304de 0x192c2c28271000e 0x2b942f081dd008e 0x6463680a1003a) (w 0x85401384930086 0x15c01885df0bb2 0x8433e80230466 0x941e840078b8a)) (q (w 0x1c1bd825d07be 0x9c24980430032 0x29401885d9042a 0x1714010867d003a) (w 0x9bc5f040078046 0x9741b88489042e 0x176410a80a506f6 0x8401180070906)))) (q (q (q (w 0x170c3698094804f 0x364278856307d2 0xc648d84b112ae 0x18fc01880270031) (w 0x2941aa837b06e2 0x176402b8021003a 0x1c241802315ca 0x52c7078708804f)) (q (w 0x10e241805c8063 0x235c47c8657124d 0x6d408e82f712da 0xcc4ad80910b4e) (w 0x246c021803b03e2 0x12542e2867d0142 0x15c2f084870912 0x97402380210c96))) (q (q (w 0xd4411a80a50bb2 0x1c2418ae50062 0x8c013801d0466 0x4a433c817c803b) (w 0x9841a889970132 0x169c5ae807f0142 0x7c4019895b0122 0x745a580430076)) (q (w 0x12242e2867d04da 0x9c3258007090e 0x8c02f80470042 0xecc13885ae803b) (w 0x29402f801d0962 0x1c0ee80570046 0x11c01080270c96 0x163c6fa40078032)))))) (q (q (q (q (q (w 0x1c05688431a86 0x1714010867d0046 0x6dc0ba4007808e 0x104c21c401d81ca) (w 0x1e4c66b850c8043 0x8e3ff88c911ea 0x94249815b188d 0x3f40118021092a)) (q (w 0xfbc1ff83b9003a 0xccc117848516ba 0xc413482550df6 0x33f428b826b04ce) (w 0x174c1ba82a90bae 0x1c2848129008e 0x861a88019054a 0x5f439681fd0195))) (q (q (w 0x2dac33c847114b6 0x2d742098a9d132e 0x23cc1fa8022804b 0x94011c8db1192) (w 0x99c135826916ba 0x33f401085070032 0x11c00385d306ea 0x379a010c3510252)) (q (w 0x2dac33c847116e6 0x14346f34025932e 0x9e1fa8c6708e2 0xcc40508b5d0049) (w 0x9a45ae8023153a 0x12ac00e402599fa 0xffc1d983b90bd2 0x141c37d803100ca)))) (q (q (q (w 0x9ac1348255004a 0xa941548cfd04ce 0x11c00385d306ea 0x6401083510252) (w 0x25c43c18c98803b 0x33f4061801c8043 0xddc1c7401d800e 0x174c1ba801d06da)) (q (w 0x760038cfd008e 0x7400c82291961 0x1a00ec00719fa 0x2a42012c01913e6) (w 0xc60038cfd008e 0x1fec46c805b113d 0x1d8433b86b08077 0x21c18182eb0b0e))) (q (q (w 0xec0508a9d015e 0x4f4011404396ba 0x9a011c8db1116 0x220c45088ab027a) (w 0x248a02bcb5d0142 0x10c4758ea7004e 0x2840118a9d00ae 0x8c2011cb5d0076)) (q (w 0x8c3ff80279baa 0x8e135826916ba 0x227a021c47f11d1 0x15e37f88871e1e) (w 0x1c67e80310045 0x8e00c8025003a 0x335a018c3031011 0xc4354842d170e))))) (q (q (q (q (w 0x2a7405740318142 0x3754069405b8f26 0xc402d80870ffe 0x2d7432583ef0076) (w 0x9a412b82530df6 0x11c00c802304d6 0x28400e800719fa 0xd740c2401d804a)) (q (w 0x1fd45f587f68047 0x3e47774025901e 0x16e4ad8cae8063 0x7202ec4a30335) (w 0x34c3ff405f84de 0x1ce29e859480cb 0x1f63fb8167101a 0x1c6c02e8adb1819))) (q (q (w 0x19403e805d8be6 0x1ffc4028dd51012 0x28400e8517008e 0x1965ae80070a0e) (w 0x1c28b804700b9 0x664369405d803a 0x1f60508b7111ea 0x227c3c5813317b9)) (q (w 0x16141aa807d1142 0x18b405086450c92 0x1e2c69f88828107 0x25605088a1113e) (w 0x222c44a817702ad 0x208c146886c812f 0x21c04088b51196 0x2667978d3d002e)))) (q (q (q (w 0x2394474830100e5 0xd6404c886f11c2 0x1ce04a80a1012e 0x1e746ee89811a19) (w 0x1f403987a10f32 0x15d431f834d012a 0x178428380a10b0a 0x28452040738ba6)) (q (w 0xdec726407d86aa 0x22c43c580950786 0x192c03e88a3113e 0x11c02e808300e6) (w 0x2d74003801d0412 0x2282039c05f00ca 0x1f645188b30f06 0x222c0948355179d))) (q (q (w 0x21c69e8bdd1482 0x20e46d88c90f26 0x3f40158e7112cd 0x2f3c24285d70252) (w 0x25e11b80a1069a 0x1fac3e5841d0892 0x34f4730818f1136 0x1e0c46c87a3010e)) (q (w 0x2d74041801d000e 0x1f7204cc0a100be 0x29041aa8369012e 0x63c44487b9083a) (w 0x23ac3c8808717d6 0x20c05b8099118e 0x28400e807300fa 0x17c0328b5d000e))))))) (q (q (q (q (q (q (w 0x1e4c69f888a80cb 0x2843ff88db1192 0x28469f407396ba 0x17474489708107) (w 0x2844ea808311b2 0xbbc10c8e4880bb 0x20e0f781dd1a66 0x23843dc816311d1)) (q (w 0x1e640b1877a812f 0x14fc4bc40998f42 0x26402e8805101a 0x1c28380a1012e) (w 0x2543fb405d96ba 0x249c4a38d5c812f 0x1763778b5d00ba 0x17d444883191129))) (q (q (w 0x20c04b805d1132 0x19403c8ee900e6 0x1c283801d0dde 0x74138805f16ba) (w 0x25c40108e9480bb 0x17043c185ec8043 0x1ce10c85c280cb 0x231c46c8e890ef1)) (q (w 0x17602e80188107 0x14da04cc38d0039 0x7dc04c84910432 0x1c02e8509003a) (w 0x15b424386288133 0xf3c5d340a58aa6 0x1e1a056c0a1113e 0x2be043826f09c2)))) (q (q (q (w 0x126c1ae845d1be5 0x195c369872b08d6 0x23a45b583010dfe 0x21bc47188e5175a) (w 0x2de0508d3d11b6 0x222c44480bf1125 0x2bc0858153016e 0x25da057c0ad0142)) (q (w 0xd5c26484c70936 0x38145b5865706b2 0x375440487f5101a 0x1fb440087fd0ffe) (w 0x28410480af0ff2 0x9bc04a40ad815a 0x2d72056c0ad0fee 0x29405680af84de))) (q (q (w 0x7427e8019042a 0x264003805d0a12 0x48c03881b4815b 0x25342488487024a) (w 0x86410b826f0a6e 0x142400e81f3015a 0x228a038c00700ba 0x13c40508ba70042)) (q (w 0x5b45d38e4c816f 0x232205fc4f10142 0x2dc2a780bf0682 0x2b404c8219129a) (w 0x17428480af03e6 0x1bbc0388007003a 0x17e00e821500be 0x7402f82150149))))) (q (q (q (q (w 0x1e003805d0a12 0x6202ec4cb11b1 0x1e00e8227000e 0x64003826d0039) (w 0x760e38792800f 0x1cd46bb405f9ac6 0x3bc02f8f2d1146 0x19e446487ff0f76)) (q (w 0x8dc0164071932e 0x1d7c13b821f1116 0x7ac47d807f04ca 0x5bc1b9888a805b) (w 0xb40c08129027a 0x26606f88db0352 0x763ff8b5d0039 0xb404c891b02fd))) (q (q (w 0x23243ff82e1003a 0x246c6b7401d9146 0xd5415d402d9146 0x12b41cb817d1116) (w 0x5d401c86628133 0x79c02383730e5a 0x6a400380df0032 0x2943af888a814b)) (q (w 0x6400e80e91146 0x19e43b9867500e2 0x11c0038871132e 0x23ec4b486c7005a) (w 0x1e4c0438098803b 0x228c4fc801d16ba 0x23e446487ff000e 0x265c33c89690d8e)))) (q (q (q (w 0x261200ec41311f6 0x23cc22a888b0b8e 0x293c24084bf0abe 0x746098a5b0fbe) (w 0x265c38280710032 0x23243ff800710e2 0x236c47d841311f2 0xd5415c888a803b)) (q (w 0x1b1c1cb802d095a 0x1cd4451829b12d2 0xc3c0038e2100aa 0x15471088a30f76) (w 0x1c20988fb003a 0x1b1c2aa401d91f2 0x28417889f912d2 0xdfc162848f1236))) (q (q (w 0xdd432485dd070e 0x742fd85f10bb6 0x7600381df008e 0x11c2f883f707c9) (w 0x4ec05e402d800e 0x3d5c591899914a6 0x1eec39a807181de 0x28417b832710e2)) (q (w 0x120c6ca86270442 0x1ffc15885c50bba 0x1c2fb88c91172 0x228a04cc8db003a) (w 0x892011c0a10046 0xe840c182011a9e 0x1a6409e87bb0046 0xaf415f888b10e2)))))) (q (q (q (q (q (w 0x23ec04c829f0536 0x236c00e85f7005a 0x289200ec0070ffe 0x7432f8655005a) (w 0x24bc73286488047 0x77c02380230133 0x7432d8655000e 0x17dc2fd892e8047)) (q (w 0x195432d8023015b 0x1faa011c01d000e 0x1d9c57187a3035a 0x1f2c1d08ea701de) (w 0x120c25585c70ae6 0x23ac44088d9092a 0xb46ca8325101e 0x2be011801d000e))) (q (q (w 0x17140c8830500e1 0x2314475880f0562 0xf0c13987a280e3 0x1f2c00c8c1314b6) (w 0x203c44088d900e2 0x11c05780990e46 0x8c00e800703be 0x296c1e187a280e3)) (q (w 0x296a04ccc13035e 0x257c1ca8cc3035a 0x2643e58e95060a 0x220446c83a10306) (w 0x17ec16680ad101e 0x1c42f085f70592 0x3a92038c01d000e 0x3cb4316809992de)))) (q (q (q (w 0xb341d081830bee 0x9d410240ad8592 0x2b400c8c13035e 0x1c43168023003a) (w 0xb2416683a10306 0x3a6c04c40ad800e 0x1ff204cc62d1e5a 0xe840c184950ef2)) (q (w 0xc946ca84830b8e 0x7401180710132 0x6b479740af800e 0x2bbc2e0888914b6) (w 0xe840c180af0ef2 0x125424185c70ae6 0x1c04c8d95064a 0x1c43168023003a))) (q (q (w 0xa7c02488888133 0x237445b88270512 0x11b47b48bac8093 0x1f7446386ab16d6) (w 0x2bc1b58e7c815f 0x1f7402485dd08c2 0x304c52d801d0ffa 0x39f2024c62d000e)) (q (w 0x2be14f836b10ea 0x2ec21288cb0de9 0x383425f8b1708ce 0x19e40e1845f02f2) (w 0x2dac1eb89970e0a 0x12434380b78ef2 0x18b452d801d0b8a 0x8c0038c13015e))))) (q (q (q (q (w 0x32ec056809900e2 0x1c04c80191826 0x296c48d80b68047 0x7401180a10c5a) (w 0x2a44ad40498b8a 0x22245d6868c80e3 0x9c02488a10fba 0x246c00e862d14b6)) (q (w 0x26600c82770046 0x2a616282cb1cd5 0x11c2f886490bba 0x284c65240ad800e) (w 0x296c3f589291136 0x26405688d91166 0x8c48d80a1003a 0x2eb204cc01904ee))) (q (q (w 0x9c3748b6b016e 0x2642fd80af94b6 0x28400e80070b8a 0x6413b80231236) (w 0x16b420080708133 0x16cc11b8121023a 0xb3c2fd8b5f1622 0x79c0f180470592)) (q (w 0x1c600c8277000e 0x177423080a91cf9 0x1c04c829f00e2 0xb14165812280e3) (w 0x120c24784611cfa 0x266003829f0bba 0x2a6241848f0245 0x2dac37480491759)))) (q (q (q (w 0x9e3248a5b004e 0x7400380470b8e 0x126011891b0142 0x2a41658649015d) (w 0x1c02385c50092 0x8c48d80a1003a 0xb1401340498132 0x1c02380990092)) (q (w 0x8c48d80a1003a 0x10ec15a889e804f 0x1b1c38684190526 0x1bfc4b48b6b13ee) (w 0x9c2f085fb14b6 0x1c13b80710156 0x8c48d80a1003a 0x122409340278032))) (q (q (w 0x123c0924049823a 0xb3c16085dd0906 0x1e22024c0070092 0x10f4662878b1c72) (w 0xee01d80a116d6 0x296c011891b003a 0x39ac1658e7c80e3 0x1c414f85dd08c2)) (q (w 0x9c0da8007015a 0x12a402240998046 0x39f42d980090242 0xb0c0ef8b5f1622) (w 0x296c01d82cd059e 0x1c02480990bf6 0x9c0da891b003a 0x118473e403b8046))))))))) (q (q (q (q (q (q (q (q (w 0xaf405685dd00e2 0x6d401d82c9058a 0x9e0118007004e 0xee00384610f09) (w 0x1c64078beb0fe9 0x2bf4383849f0f65 0x1b1c33c8e95192e 0x2844b4899715de)) (q (w 0x28400e84fb09e2 0x296c01380231236 0x1b4c099876e8133 0xd5427880a109f6) (w 0x2a43698e4c8153 0x19242ee835508aa 0x26431685fb0be2 0x74003804709e2))) (q (q (w 0x9c06c80231236 0x17040bc84be8133 0x24dc4ec81c308be 0xb141cb8e7d0d8e) (w 0x1154241862705ee 0x8c48d80a10bba 0x17dc01d802701b2 0x2640168a5b000e)) (q (w 0xaf431586268153 0x246c050801d0152 0x296c00385f70046 0x226a054c099005a) (w 0x2b651f87d506d2 0xd54056829f1cf9 0x17dc01d802d0152 0x2b7a01dc0070132)))) (q (q (q (w 0x1c5c5718455092a 0x1ecc3eb88b301de 0x17dc05088691142 0x36404c802d0076) (w 0x8c00e8007004e 0xb62fd8bf2804f 0xbfc16d89ed0959 0x1ee42e088eb1112)) (q (w 0x10a01dc86f1142 0x222401d835d0d32 0xee43788a111d6 0x2664408f0f10cd) (w 0x3d6469e40a9935a 0x22cc441807d0996 0x3c3c44c407d8142 0x19d403e80a9125e))) (q (q (w 0x28437f8773143e 0x3a9c08c87ca8153 0x189c24a87791102 0x7401d80a90d32) (w 0x9c01680230142 0xa7c1618289008e 0x1f201dc007057a 0x226203ec6ff143e)) (q (w 0x189c054cd7709da 0xb0c15e8779092a 0x9c016829f00fa 0x740118047000e) (w 0x2be1a1889a815b 0x6e405688c51222 0xb414f807d0076 0x740238007004e))))) (q (q (q (q (w 0x1f437f80990046 0x1c013802d053e 0xee00e8023008e 0x1b4a021c04310dd) (w 0x10c34c87b905fe 0x2284475888906ba 0x8c00e803b10de 0xb0c0238027005a)) (q (w 0xee00382bd053e 0x74463805711b1 0x11c013802d0046 0x5ba02bc007053e) (w 0xec02b407d829a 0xafc150807d0306 0x9c003829f0582 0x1f40c18025008e))) (q (q (w 0xa7c16082bf0542 0x1c013802d0046 0x287c0684025808e 0x4a400c86ff046e) (w 0x1c41b9834f069a 0xee3fe87f708e2 0x109458b815f0b81 0x3c4575405782fa)) (q (w 0x21b446b8e0d0ede 0xf5c59188c71196 0x23aa038caef16d6 0x1c421280570982) (w 0x19e40be8b2316d6 0x1af43e54057932e 0x2942e084cb0133 0x19e44b48b731bce)))) (q (q (q (w 0x1ab459180e9132e 0x76c37f8a1f00ae 0xd3c09481471422 0x284012803b06e6) (w 0xb42e281e70046 0x740238007004e 0x17602e88c6815b 0x1740568ce91141)) (q (w 0x171437f8a1f00ae 0x8c01d80a103ce 0xb40ed8129003a 0xd3c0a38a11008e) (w 0x9c012800706e6 0x12fc212805c80af 0x170403284c302fa 0x265c5918a1f0cf2))) (q (q (w 0x120c31383270dfe 0x15c2fb857308aa 0x2841b9834f0252 0x11c01680250076) (w 0x1c00e8023004e 0x244405788b280af 0x132c44088c5108a 0x8c02b80250076)) (q (w 0x1c013802d00ba 0x1ee2032c01d008e 0x35a417b85f70d32 0x22241ae84ad0086) (w 0x28443788a111d6 0x11c01680250076 0x1c00e8023004e 0x19ac312404380ae)))))) (q (q (q (q (q (w 0x150c3b78ca5087a 0x1c342ee84551e62 0x226a056cb6b12d2 0x2a644188670152) (w 0x34f45b1842500e1 0x17142fb80a9027a 0x62038c0a116d6 0x10c0328071015a)) (q (w 0x1bfc4b48a1f0d8e 0xb4012803b0142 0x740118027008e 0x122016c057000e) (w 0x17f416480771b16 0x79c2e385dd02ea 0x37c5ae8183004a 0x9c011802d0e6a))) (q (q (w 0x1f2012c047000e 0x118473580a5058a 0x1cd406f8025091e 0x9c016818316ba) (w 0x8e00380470046 0xb1417a831d15e1 0x8c14d848f05e2 0x274c74c4025800e)) (q (w 0x1cd400c82770736 0x123c17882f71c42 0x1c24182210536 0x7401183ab00aa) (w 0x25b43188098804f 0x25a4369802109d2 0x388439a80270d5a 0xb24162864905ee)))) (q (q (q (w 0x11c14d848f05e2 0x15400384830442 0x8600e80230756 0x22cc4588b7d0f65) (w 0x1cd400e80211142 0x120c11080551c42 0xbc416482c50c92 0x1c011829b091e)) (q (w 0x1cd41b14021808e 0x9c01081b6804f 0x388402a802500fa 0xb1c241822108c2) (w 0xbc416482c50c92 0x1c011829b091e 0x27444c34025808e 0x3a9404b8a3f1a96))) (q (q (w 0x39f452d80211ab2 0xb14324802501b2 0x118411082f10592 0x740238483091e) (w 0x388439a829b0756 0x860118055000e 0x1f438c898f0385 0x9639a81b71d4a)) (q (w 0x3a2c74a812f01ad 0x1c3427a8c971932 0x296c0e18693126e 0x1b46138172805b) (w 0x3aac0138025005a 0x3afc1788b8301d2 0x177c16482cf0bf6 0x842e385dd16c2))))) (q (q (q (q (w 0xeac14d8e210e6a 0x1c00e802300aa 0x304c6704007808e 0x9442c1401d9d36) (w 0x3ec6ef40218af2 0x2d72011c31301ee 0x8e4372402584da 0x13e421b8d80804f)) (q (w 0xc3c406402d89ea 0x9bc637403b8f4e 0x9cc39a404384d2 0x21e453b8920808f) (w 0xb1c08f40499156 0x1842084057824a 0x1c66a58d2880cb 0x25e3dc82ff1141))) (q (q (w 0xd1200fc01f0a45 0xb4423940998592 0x34ec6fc40a584a6 0x1014204856a8153) (w 0x8341058524815b 0x166c5fb8bd6815f 0x10f40d18970816f 0x2fe4f883c6817b)) (q (w 0x3862061c009196d 0x15448d40cb8626 0x14cc10d8cd2819f 0x300c67e8c5281a3) (w 0x1fc131824881a7 0x35e3738c5c81ab 0x6ec0df8ce71069 0x131401b86ac81b3)))) (q (q (q (w 0x5745008e4e81cb 0x57447b40e791ce 0x131c21b84a4820b 0xe2c0ff8aef12e2) (w 0x130a085c99713a2 0x1c1409b8b230176 0x18542a440bb932e 0x2a5208ac20d07b2)) (q (w 0x11140ae8b6b12d2 0x46e1cc88ae8233 0x1674409825f081d 0x46e13a811a823f) (w 0x49e457835d0d39 0x16ea096cb731015 0x25a45b5873b0c66 0x31a449284450d3a))) (q (q (w 0x23dc082886104ea 0x49e08281270722 0x235208dc11b10c1 0x218413b879f025a) (w 0x41608289970cf2 0x1b3208cc11911ed 0x329446a412d87b2 0x1334473413391ee)) (q (w 0x2840c4843b16d6 0x12920a0c8f70722 0x1314338864b025a 0x2dac23580170112) (w 0x2e41aa8e0d1a7a 0x239c21d86570e76 0x25a459187710d3a 0x414496892511aa))))))) (q (q (q (q (q (q (w 0x230441e8897024e 0x41647b815d1212 0x132c2c28bc91259 0x120430487e7098a) (w 0x57446a88e701ce 0x8dc48f86fd143e 0x574430821f020a 0x2f4449640e791ee)) (q (w 0x2c443c184c50fce 0x1b7421d8ca50282 0x9bc6348269124a 0x19e45b9879f04ee) (w 0x25a44cb88e70e1a 0x23dc0ae886111aa 0xf1c17840e781ce 0x24b417b887d098a))) (q (q (w 0x2fac1cd8343194a 0x9bc6348269124a 0x3a45b9879f04ee 0x2c8c363870d0cf2) (w 0x20f446a8969132e 0x218448589091182 0x39c44b88f702ba 0x65c0ca8c6881cf)) (q (w 0x2e9c457410590c2 0x49e314896105ee 0x31a446a80870029 0x49c495853f0a8a) (w 0x14ec1ec84a50cfe 0x242446080e10b7a 0x1c34341810710c2 0x44437589690e76)))) (q (q (q (w 0x2dac4b8846b092a 0x5647b815d020a 0x1ac04f808711a9 0x1b743f380df02e6) (w 0x9c43cf835502aa 0x5449282770236 0x4a44308b6b098a 0x1a0c363810501ce)) (q (w 0x5647b815d12d2 0x2352035cead11ed 0x1ac13b89250876 0x5600a88f710c2) (w 0xb3c17884890c4d 0x21f40b7892b0582 0x1c740db82f7061e 0x23dc0ae8391174e))) (q (q (w 0x3d2c46a409f8f8e 0x1f1c457805510fa 0x23dc0ae89970cf2 0x4140358b6a81c3) (w 0xf72035c8f702ba 0x27c36e820f0126 0x1ac26281550fce 0xbdc187887d1256)) (q (w 0x29045d3871d06aa 0x574430809b01c2 0x23dc08280e70252 0x1f9a035c0150f8e) (w 0x30441b48897185a 0x4cc2628a488137 0x21f4495809b125a 0x249436e8355061e))))) (q (q (q (q (w 0x9bc5208ba70e3a 0x1ac3cf8c6904ee 0x21844b486c70e1a 0x414073812902ba) (w 0x5600a87c711ee 0x464496406b84a6 0xd443cf889717d6 0x92c1348925115e)) (q (w 0x54035826b04ce 0x23dc08280e70252 0xaf44fa401590c2 0x26e0d08d9880d7) (w 0x215a00ac0151015 0x94c698409f8432 0x34846428c7c81c3 0x229c23c827104d6))) (q (q (w 0x3841a640e780aa 0x4a45db40e19a42 0x9a45e783ef0f16 0x34c43d982530df6) (w 0x178c45880930642 0x1fdc37e87470b96 0x13f40708289113e 0x7ec050862d0a56)) (q (w 0x15411b80e7115a 0x10b429d898a820b 0x1e2c015843f0a6e 0x1bec1348a0507de) (w 0x28410a8d0304a6 0x227c4c8807f114e 0x8dc07388ad03f6 0x28ac321411980aa)))) (q (q (q (w 0x1e2c025843f038e 0x23c22188b306f6 0x2d46ef8105179e 0x46461f802901d2) (w 0xa9400a889f0fee 0x7ec4c888a70546 0x15411b80e7115a 0x30453a881e8097)) (q (w 0x27d45bc80e10192 0x12e02a82370096 0xa1c2df84911475 0x27d402a857f0df6) (w 0x1840478d21042a 0x14ec06a40b5947a 0x15405a881e8183 0x21205ac9f50202))) (q (q (w 0x317c0fd80b50472 0x1bac06085bc810b 0x10fc4b481110e76 0x31f412b8a18816b) (w 0x320c14d82191cae 0x2140fd8055114e 0x1842df857c8183 0x210c14c81db004e)) (q (w 0x229c4df81a5082a 0xf7404281fb00aa 0x32651e804b0182 0x22cc0bf85e30d29) (w 0x36c3c5818d1162 0x9c04787b3081a 0x1fdc0748c3901fe 0xafc15e8bd30052)))))) (q (q (q (q (q (w 0x229c42182990586 0x54042828903f6 0x1fc02a804b0182 0x1e2c05a889e8053) (w 0xa41358269115a 0x28451e80c909fa 0x12c06083dd00aa 0xa642298bd28053)) (q (w 0xf7401482391cae 0x12c0fd8055114e 0x15442680c1010a 0x154130884c8053) (w 0x7ec245830c8097 0x2134014850508d2 0x6340e3408580aa 0x263c3fb87b3016b))) (q (q (w 0x1e2c44f864f01fe 0x3a40428cd304ee 0x90472b800d17a6 0x229c0508dff0096) (w 0x2134014850503f6 0x3adc681404b80aa 0x1414453804b0452 0x12e02a884d0052)) (q (w 0x193c4c780b50fed 0xc4c3c587b3113e 0x2840688e5704ee 0x34845ac80e9114e) (w 0xa4282804b13ea 0x21602a884d03f6 0x2d6445383151cad 0xa4282804b1a42)))) (q (q (q (w 0x12e0428055109a 0x1fdc08980ff1d35 0x1e2c07480a1113e 0x14143338cd304ee) (w 0x15442681fb0052 0x1e2c06b8130810b 0x207c04780b5913e 0x21430789c10202)) (q (w 0x14ec28f80a105a6 0x119423483c1137e 0x28f403f80290a0a 0x21602a884d0096) (w 0x43c13480b51159 0x30fc4fa82bd18fa 0x28f4333807f010a 0x11a429d83c10096))) (q (q (w 0x229c0508505137e 0x1c02a8029109a 0x12e2f186228053 0xcfa042c6a91941) (w 0x2fa425640b586aa 0x13244ff40c186ba 0x34243c340c9898e 0x1e8404388d681ab)) (q (w 0x38628e8e1281af 0x39e71a865f1ab5 0x39a082c37f0d11 0x44e050832b064a) (w 0x28400c827514a9 0x1e00380148233 0x9b4082826701cd 0x28408c8d4f0032))))) (q (q (q (q (w 0x4646a78112820b 0x9b407341138142 0x284073cd4f0032 0x49e5fd8a388237) (w 0x46c30086470b42 0x44c0828a030232 0x416050801904ce 0x4141bf838301cd)) (q (w 0x9d411240e78142 0x286050801901ce 0x22cc455804b1159 0x11e0238e9a81cf) (w 0x9a41378e2b0085 0x9bc13484728087 0x203c3af87f4820b 0x2844cb41138fee))) (q (q (w 0x46e050876c8233 0xaba096c97d1019 0x171428241318b8a 0x5062e284628267) (w 0x186a0a3c0a109f1 0x2842dd41498142 0x53605085b88297 0xe5a0aac0a109ed)) (q (w 0x28452941578142 0x56e0508a4682b3 0x2a1a0aec5c50a15 0x2842f2415f8b8a) (w 0x58e0508aee82c3 0x25a20b2c0a11331 0x284327416d8142 0x5ce050877282df)))) (q (q (q (w 0x4420bac0a10df9 0x28459141118142 0x5fe2e28bd282ef 0x2c720c0c0a112e1) (w 0x171423d41858b8a 0x6360508c228313 0x2daa0c7c0a11745 0x2843b241998142)) (q (w 0x6760508a408337 0x2f620cfc0a11c01 0x28470641a18142 0x6ae2e28c1e8347) (w 0x38a20d6c0a11cc1 0x17143a241b18142 0x6d60508ea48367 0x18f20dbc0a10ad1))) (q (q (w 0x28459041bb8b8a 0x7162e28ee68387 0x1dba0edc0a108d9 0x171403741dd8142) (w 0x7a6050838a80df 0x12ea0f6c5c507b9 0x2845d341f18b8a 0x7de2e282ac83e7)) (q (w 0x1c420fec5c50f59 0x2847ab41ff8142 0x80e050853e8403 0x15c209fc0a1027d) (w 0x28430442058142 0xbe050802e840f 0xc5a104c5c505d1 0x171441b420b8142)))))))) (q (q (q (q (q (w 0x85e2e2870e841b 0xdf210dc0a10b61 0x2845e542218b8a 0x89e0508d3c844b) (w 0x122016c0a10059 0x28479140498142 0x1d605080748457 0x30a085c0a10215)) (q (w 0x28405e40c38b8a 0x2ee05080ba817b 0x21204dc0a10135 0x28406040858142) (w 0x5634580148143 0x18da060cddd0f15 0xbe4336823186b2 0x1d8a119c6d105fa))) (q (q (w 0x10f40cc423b82da 0x2cf40f9423d913e 0x19242d38604847f 0x21b2120c1e70c96) (w 0x52a103c879040e 0x91640487ff12ea 0x316062815102e1 0x19420a8c53d197d)) (q (w 0x5b4386417183be 0x1e1c5f288708493 0x9e47378df4849b 0x5b4363424f84fe) (w 0x93640b824c84a3 0x44212ac07f02b1 0x745ae42598dd6 0x96e4b28018803b)))) (q (q (q (w 0x31ba12ec0fd13d1 0x96c39a426184da 0x98e1aa8a0284b7 0x9e643d82770f0d) (w 0xb7213dc21908e5 0x7fc1c9821f186a 0x1aec0b986751526 0x5ca13fc28f02ea)) (q (w 0xe409242818e92 0x2d5416480d2850f 0xa2e138826b1c0e 0x55a146c6ad11f1) (w 0x8ec55142938602 0x82e17b820a8477 0x9dc3c181a70f2d 0x146c28c85c30866))) (q (q (w 0x78442388ef18fa 0x6446f81e703ca 0xa664e985fe852b 0x9dc3cb81a70339) (w 0x79c0f08c7d0032 0xa5413188ef03ca 0x27c42628ca484c7 0x7940f081e71a8e)) (q (w 0x1c34131890711de 0x2faa14ac47502da 0x31f414a884708ea 0x79c0f081e5111e) (w 0x241c35788ee8537 0xa5442388cd04c6 0x146c28b8cf91206 0xa6c0f281e703c2))))) (q (q (q (q (w 0xe1427142638032 0xef413189f11406 0x329446642958776 0x98a14dc16d0e1a) (w 0x654401429f9e5a 0x132c14d829f0f2e 0x7940f08295108e 0x78648388df03ce)) (q (w 0xedc2e18285089d 0x78428d85190776 0x5320f0c8ef04c6 0x2774261414d8b0a) (w 0xefa0f2c13d1526 0x78400841e783c2 0x2e0f0800a8023 0xc22131c1e117f5))) (q (q (w 0x78425c428583c2 0xa6e0f08dda852b 0x156214fc1e11bf1 0x7846a142a183c2) (w 0xa960f08de08547 0x25aa153c1e11dbd 0x78419742a983c2 0xab60f086c08557)) (q (w 0x1872157c1e11cad 0x78468942b183c2 0xaee0f08c028573 0x2a2163c1e10cc1) (w 0x78408740a983c2 0x2960f080a4821f 0x34a034c1e100d1 0x78408240d383c2)))) (q (w 0x49e0f08126820b 0x16a127c1e1049d 0x78413d405b83c2 0x7860f0828a84f7) (w 0x9861338c1304c1 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(3,114),(5,98967590600839),(7,129204697268392),(8,98967590600851),(9,477896845173195353846318374943),(10,1139540460714762354),(12,174),(14,12147884065),(15,7261360160768999016160686343028808),(16,1058470170803470504),(17,824258249356419210),(18,96218610008097),(19,594282250333222840224126910603),(20,15503646784),(22,8276094665860160089353458796740640),(23,2028481148238286038349670804348957),(24,6789108968389117878408),(26,9335174029561080512725),(27,1139543212648267957),(29,1116976274834137118),(30,65289410679054060817121415),(33,7084360468454393520161),(35,11745296417),(36,96723216208178772049739808),(37,4612231017211802509372),(40,1134986277444780110),(42,1581239),(43,7969808679346279465096),(45,7526992244335807979656),(46,138544975421518),(47,86443509197128211359801366),(50,14832722063),(51,1139547611097399374),(52,1139543212648317108),(53,8523229028602338467990),(55,1135043453391888462),(56,102265050619931),(57,132506990543017),(58,436899746691670033),(60,12282306713),(61,4612208498113751294043),(62,66497856892333821558685842),(65,9298275989426595807264),(66,481935193277063238),(70,193138594659002634868287946758),(73,1121499123901980838),(74,7084387473004291162143),(75,864774697379110967),(76,139102986379445),(77,436899197003243549),(79,15503769769),(80,7708108006276379231926934898696224),(82,57128497273344510236213390),(84,6899906538517992513686),(86,1630361895557537869),(87,1612345298024603689),(88,9866182799),(90,111230510555992018222112829),(91,1139543212648317149),(93,409868250168680467),(94,436897547668365329),(95,1139531664017686696),(96,9150449851753615007760),(97,6863013050369096867955),(98,66497856892333821558620298),(100,117269494288334069109948482),(101,55315034689386229911437448),(102,116010826260627),(103,12282200097),(104,9150666051479267647654),(105,9187564043223227007144),(106,819734300642762767),(107,1116971880478400527),(108,1630431714076123171),(109,1139544862318485692),(112,134702188298408),(113,508960090381549647),(114,74962293205195963123900509),(115,623994323982949520452337795132),(122,14462490561363849658374),(123,100617461899411),(125,828762948495417479),(130,98967791739022),(133,1010189298781438891347935494169),(134,12482887707),(135,132503232209071),(136,424),(137,11807051219845809373214),(138,277330306792439746886575341625),(139,136352327729185),(140,428),(141,7584153680),(143,75264524660127113913163943),(147,1139547608614109365),(150,1116976276981882910),(152,837768498751094899),(153,15705333875),(156,842269349196906635),(159,409845160357371918),(160,116562393710707),(161,38883813485617791311710777597212483598),(162,14955417426364607916704153666395979791),(163,1585320401054597152),(164,1693419988130136120),(165,202317723697232),(166,202326045237352),(167,3383607),(168,108203325485551235583762470),(170,1585320401323032608),(171,1441187618913452064),(172,17594266599438),(173,2398328948755641057294),(174,15436898419),(175,1117027412326383731),(176,13872496542212319518776),(177,53332488683552),(178,30790016974870),(179,1116998272918429726),(180,1974445),(181,56826413324833400558870668),(182,413),(183,432),(184,9335174029561080242357),(185,420),(186,416),(187,17594266632214),(191,6863013045421294633075),(192,53332220182560),(194,6899902034917157068915),(195,1134975280180633631),(196,623997044287575753677314777203),(198,63779392733266),(199,35738087587869),(204,53332488618016),(205,32989308665882),(206,4362567712),(207,206716307021912),(208,517249969260297448407461202620828797698114),(209,436899196801646618),(210,127008761045127),(213,6936818044912748806259),(214,3579078221848289452046),(216,517946946456313882),(217,6973707030560253460595),(218,106394770402076797124223008),(219,1032479775976032704315389599826),(221,70730646814484068185931814),(224,91819019944070),(225,409860003831472150),(226,7785363769252576936051),(227,10551893412126692392977),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,3579082724898160984081),(238,50583642456090),(240,1121528813870317743),(242,284753715123633023490623725599),(243,14228750536),(244,12986944727088460570656),(246,837770147750289523),(248,6936818046562150465651),(249,4362534944),(250,8670987631525918793884),(251,1103481976277581939),(254,76472675504797274000932979),(255,517946396431958042),(256,3357573164031870754841),(257,4464621021529241034784),(258,58830449360938),(259,8633895941007986835498),(260,1121512318041210995),(261,55310570122401846132989978),(262,6899902032168378056819),(267,70730646814484620961529886),(269,63779392602162),(272,9334894774494520754291),(273,921139219441970303187357958226),(274,35738154893344),(275,409860003831472142),(277,1053895095537590298),(279,102815948316811),(280,1441187618846253088),(281,8783244030077202581501510924124192),(285,563012083009683516),(286,7083986624050152865809),(287,1116992773347090464),(288,9335137989766931775669),(290,1657456613932236830),(291,57491443542417847953778846112267059206),(292,353),(294,12214255649),(295,7121285473553605664913),(296,321),(298,78617229123606),(300,335),(301,1245217),(302,689133765914607712),(304,869290945887281182),(305,16711885004),(316,819751346965495824),(317,1049437680969285774),(319,433321934859523318918655778842),(320,371),(322,76473745650166570851860680),(323,65288783381669163635449991),(326,138555109081181),(329,11806461178467179749408),(330,139103053611165),(332,194068164837408),(333,1062978716756705448),(335,6899906536868456636566),(336,9335137998013805789329),(337,98967590625448),(338,828762948831117480),(339,6899915548466227757198),(340,842272097640358027),(341,1121498023584948377),(342,869298094256513184),(343,12080996520),(344,626470202548869288847622922411),(345,136904701657289),(346,1134992873239355453),(347,2515266406971510306941989988876316),(348,6899906535768945041547),(349,98967590600871),(355,869298093652418713),(374,68723839066141),(390,1121515066753458342),(397,131957033328807),(413,101167352160403),(417,2028436574841048498591739681177631),(421,563013732679901276),(429,16173482000),(454,12282306710),(472,132503231479824),(487,1116998272918601785),(495,7416487435122425118868),(497,9298023790046486437952),(498,1139547609688113333),(499,127008760971415),(509,262466865186225991416331452422),(523,1121528813870252205),(527,122407908650555156986470466),(557,1522266157712302098),(567,921139219441970303187357696050),(568,16912195614),(574,824258249557745814),(592,297135835857880420980431011864),(594,15052993570294320398402),(606,9298240006267967234221),(616,12987016787981905428497),(621,12987016787981637378080),(626,9150449830856921186320),(627,119309361143986),(631,1103484725190959131),(640,194620672491619),(660,1139543211641249949),(663,1058470169796796589),(699,139104060145757),(709,563016481593196636),(712,819718359335002163),(715,1441214007528095776),(716,7383693401798483610300883088785451),(722,53330676482080),(729,94018513068170),(736,819738701105192983),(742,11437499272096421175334),(757,842259452384034894),(760,139102986346675),(767,175926222979104),(773,596758433233301089616807788576),(786,1080966172666748955),(795,175926223011872),(800,136904768463029),(806,9335151509361906786461),(811,508960090113040416),(818,14351864145614343323654),(820,14499438098204019736582),(823,14942159955973048975366),(824,15089733908562725388294),(828,3514655),(829,3547451),(832,138548935098401),(844,136905573728409),(847,14499591248083033849922),(848,30225396254380090508771338),(850,14647165200672710262850),(851,1139540460647653546),(853,837755294678491163),(858,1139516820946133145),(859,3547447),(860,3383611),(865,100616925012106),(866,80273610948675),(872,3547457),(874,1139516820946133137),(875,14942313105852063088706),(876,80273610948638),(880,10551947467966604615705),(885,3481935),(886,3514703),(887,16107307089),(898,3514715),(901,1080944184179867760),(910,53330676473881),(912,3449191),(916,127008761258150),(917,3416427),(922,12886147105),(932,3449203),(934,35063091961364546388115530),(936,199027308986435),(956,563003285842886688),(961,563003285842821152),(981,810742502202212376),(1033,1121528814205984976),(1042,80273610948686),(1053,563016481458978920),(1070,1121523315305160857),(1165,12886179873),(1176,12322934001327489499206),(1179,3383583),(1193,3088705),(1213,3481959),(1223,3547423),(1226,1080949679992873053),(1231,108205613165563492789141574),(1232,10551947470165694996494),(1238,11437526296992653131814),(1241,10551974489564368805902),(1247,1044962122311065775),(1249,136904768422041),(1253,10552240221736747139086),(1255,851266649557827614),(1256,3514721),(1259,102816753819802),(1268,80273610948704),(1271,114856808354456192248676430),(1274,1040432131183337622),(1279,14315123807345938333762),(1282,56826413437437686706446470),(1293,3383631),(1294,132502895935504),(1302,9298028294199628144764),(1309,1044962120432017583),(1310,1040432130981970062),(1314,842269348726947979),(1316,1139547609687883957),(1318,116560246309013),(1319,85768349671451),(1325,16912711773),(1332,13872496542762679066649),(1333,102816283836477),(1334,837722861367410721),(1338,129207784136843),(1341,96218408665131),(1342,96216797241383),(1343,139102985822269),(1348,3481963),(1350,139104597278893),(1353,11585073225236054728730),(1358,131951059804241),(1364,864795044787683484),(1366,71333707672649395509747776),(1367,1116992768381034528),(1369,8634112159971199967296),(1390,136905573990569),(1398,563016481593032760),(1411,869298094524833945),(1414,12987052816778052313120),(1416,134702725243050),(1417,475421870977296535680889659425),(1419,12765709902292852490266),(1427,869297544366366874),(1428,13577312604388730871887),(1432,57128644878783260614418486),(1435,1103484725191131290),(1439,869297544769020057),(1441,1121523865061089449),(1445,846779546028187787),(1448,1058449279075721355),(1454,12886081569),(1457,12765561280205473407007),(1465,10551893412126692425745),(1468,1058448728716075162),(1469,12952748048),(1477,123615100291544634567647238),(1481,102816485294234),(1484,123617277192009961460531234),(1494,131947905630289),(1500,68727060914256),(1505,1139539913106366621),(1506,132506655146185),(1507,563013731606028348),(1511,1058449279075868826),(1512,1139544860908806301),(1517,132504104632350),(1525,68723839295520),(1532,1012658830855501810954313785354),(1536,136905372663977),(1544,1441220604597854240),(1550,1139547609687875765),(1552,103366643761299),(1556,842273746773524627),(1557,118760544583763),(1558,842273747780214938),(1560,10551947455322220896270),(1561,977381181140508729),(1563,85771571437601),(1564,98416425255046),(1567,1040432681274695830),(1578,139101979648157),(1583,100617260753031),(1584,136905574195369),(1585,1103511113872875695),(1591,98967590600734),(1593,842269349062525062),(1594,6899915550115495256198),(1599,102816283992218),(1602,102816753819818),(1606,1139539913509036205),(1607,102815948423322),(1608,102816082665626),(1609,9335151511563211866284),(1612,1116976276981891161),(1615,846779546430816403),(1618,12987016787981905813536),(1622,1058470169796796554),(1631,13208386729564038815782),(1639,75264635363083714307678375),(1644,1121523862846480534),(1648,10470162465),(1651,13355924648408021327914),(1656,101167352135833),(1657,1139543211641364653),(1671,1012654900665982928595003260938),(1680,1040432681274720431),(1682,563016481593065532),(1686,11437499272096421175318),(1687,1121528813869793431),(1696,846779546028318867),(1699,98967590600782),(1705,1139544861982597307),(1706,544988887400448032),(1707,544988887400054809),(1709,98967590600800),(1710,544988887132012576),(1723,66524816007200),(1729,6863017558368784269427),(1731,117570471193471488694116358),(1739,117570471175457090184601610),(1742,1121528812863299737),(1748,139104060121269),(1751,12766142244557404200991),(1760,1103484724587069579),(1764,1139547609419391129),(1770,131947905556510),(1772,9335119933581074186256),(1775,828762946549137542),(1779,1134986277444886544),(1785,37480131907821365445066780),(1805,9335174016363987919017),(1806,76472675473257231524511897),(1809,842259452384034912),(1811,127008761127081),(1815,6973711527561803710492),(1816,1116992768381034553),(1821,27203930336646697224339496),(1822,594245071879327059109264850984),(1823,1135035756072149085),(1834,7084391982655930638369),(1846,96216999133274),(1847,869297544567718041),(1865,810742502202146832),(1877,124806851911818),(1901,102816686727315),(1902,6936818046012461826223),(1905,1080925489730166817),(1909,109412029908202684592807978),(1913,56825306493165181198278796),(1916,12885540897),(1918,7084207325725359611937),(1933,128108541304966),(1952,105559626563617),(1953,1974417),(1957,86441775126610894857117713),(1958,1134975282328379425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1968112 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x213a145c2d703e5 0x204c46142cb84ea 0x10cc04e85851aee 0x1cac21884290ea2) (w 0xe8c08c81750dda 0xb2c44e8567074a 0x22d400c82770f1a 0xb2e13a889c813b)) (q (w 0x9dc3c642d1832e 0x13143a688b685af 0x178414d864b002a 0x5a406d859b04e2) (w 0x561d383a9074a 0x21c21e8a1b0855 0x9dc31b878d0d8e 0x22d41ae83a50746))) (q (q (w 0x231413a889d05a2 0x36e04e88bd002a 0x1e340ed84cb116d 0x22145e782770252) (w 0x22f400a88c501b6 0x3a00ac8b5013a 0x9ac1b980db84e2 0xa6c0f288848537)) (q (w 0x22f41d383a5000e 0x22e400a8355013a 0x4bc0ee4015916e 0x543ec88b7099a) (w 0x5642788b9074e 0x1fe204ec3010bfd 0x64c3fc4015802a 0x9dc44e878d03e6)))) (q (q (q (w 0x270a0c9c84f04ea 0x5cc39085230a76 0xc0417f88c30f6a 0x5445d83a90746) (w 0x213c0c982cb05ee 0x64e14085ce802b 0xe8c45a89311171 0x1bb400a88bf074a)) (q (w 0x96449840158232 0xe9c1d4819283cb 0x21c16b4193800e 0x22743fc819702b2) (w 0x21ac02a88b51172 0x79445f4259802a 0xe941d188b504b2 0x1c844cf41e59172))) (q (q (w 0x3a40c981730512 0x21ac1d483a303ca 0x79642788bb002a 0x27d451e80e904a9) (w 0x64c1028289043e 0x1fe40cb83a9074a 0x544358055113a 0x64e42781e51172)) (q (w 0x3a413b81c70f19 0x22743fc8197187e 0x22e400a886b00aa 0xaf4087420583ca) (w 0xe8c49888bf040a 0x22d442788b9074a 0x1d3c3a5898f0dd6 0xe9c1d482890b9e))))) (q (q (q (q (w 0x1b442ff410f800e 0x28f403f815a840b 0x317c08086c50472 0x27d469080e905ee) (w 0x22743fc8197021e 0x5443588b900aa 0x64c45e81e5109e 0x18c02c8ef2802b)) (q (w 0x22409d817c80b3 0x540758d0e80c7 0x56409b8bf881d7 0x42c03180eb02f6) (w 0x207445287b30e6a 0x5bc4c787f71146 0x2e4c082410f802a 0xdcc64f413b80fe))) (q (q (w 0x22ac2f1807a82b7 0x1ee45888a11166 0x64e0d3829909a1 0x9440248197100d) (w 0x12603d85e30696 0x20ec24d85451c75 0xc04576836706ca 0x38fc437804b0b0e)) (q (w 0x12426984d50996 0x45c2ff404980f6 0x107c5dc404b85fa 0x179c368804b03aa) (w 0xd2c1b3836502de 0xa3443f89210476 0x1ec024890d1082 0x3d346bb4049802a)))) (q (q (q (w 0x1ec024892f1102 0x12e05b80368093 0x89203dc6790231 0x9ac74940b78416) (w 0x29220d3cd9d1b92 0x152c14180d30c82 0x365c06441e5882e 0x58c33c843700c6)) (q (w 0x82e00a81190302 0x8966568a750309 0x13a406483d50109 0x84c0494085802a) (w 0x1a211dc31f1686 0xb1c0f8404b8096 0xdbc02a8007167e 0x94613988ac80d3))) (q (q (w 0x9561fa859919cd 0x1bcc0318081088d 0x131c06486a51b2e 0x543374259802a) (w 0xa0e00a86708503 0x1b5a146c015056d 0x544ff429b802a 0xaf600a84a4856f)) (q (w 0x1992163c0150d3d 0x5433442cb802a 0xb5e00a8b8a85a3 0x361a16dc0151b2d) (w 0x540d042e5802a 0x51600a81448343 0x1282173c0150685 0x5401742e9802a)))))) (q (q (q (q (q (w 0x23600a808c805f 0x42a016c0150059 0x5408a410b802a 0x1600a8004822b) (w 0x2f1a00ac0150191 0x3b8c45640c986aa 0xbd60a986aa85d7 0xba08ac5110229)) (q (w 0xdc4158402f8316 0xac60708b368317 0x1e8c3e58a2d1165 0x6540c881970d02) (w 0xada0c8c8fb101e 0x25ec08841958596 0x61c40742f9997e 0x37401c870a830f))) (q (q (w 0x4960d48121024a 0x1bc40408089088d 0x132400a82c70596 0x9dc1284081898e) (w 0xbee0488b1284a3 0x11c217eca6d1105 0x1fca181c4c50c96 0xd6c6ea43058e3a)) (q (w 0x1fec1248155087a 0x95c18142498ffe 0x83c0d9430984a6 0xdec1c38c6f042a) (w 0xa245a882168367 0xbbc6c181d70a6e 0x86408081030922 0x1c637838d041e)))) (q (q (q (w 0x254c0a4410180aa 0xec096880d0bfe 0x4042f88a4919e2 0x19242f080550fee) (w 0x13343e683090366 0x131400387ff0ffa 0x31ba01dc24908e2 0xec080c2150592)) (q (w 0x131400381b30c92 0x1ff426687cd08e2 0xee12483090ffe 0x4b636a8bdb0489) (w 0xc140b389c30f4d 0x86409687f70bfe 0x1ff426687cd18de 0x192408085850ffe))) (q (q (w 0x1cec3638309098a 0x924238830302da 0x1ad43fb412d8076 0x20345348d770f4e) (w 0x5b43ac812d1492 0x131432485e10202 0x1ff426687cd08e2 0x1fcc12483090ffe)) (q (w 0x6744e7403b8076 0x13343e6803b06aa 0x1ffc3fe82490996 0x292426f81268077) (w 0xacc1424101870e 0x92c64741278266 0x14c408f8132825b 0x78424382630a6e))))) (q (q (q (q (w 0x30fa08fc54b000e 0x29f41a3406b80d6 0x35c06a828f135a 0x53c35c817d00fe) (w 0xc0444040d5926e 0x76c26280e5006e 0x30442ff8e310182 0x1aa060c0d50d8e)) (q (w 0xd3a06ac1fb07ce 0x35e71787db0bd6 0xf3c072c5ff113d 0x12a401e414984ce) (w 0x35c76e823f0b66 0x2c441678241183a 0x351c05f889f0132 0x2f44679827104ea))) (q (q (w 0x1741bd8b4b098a 0x232446384cd0fb6 0x307476e8aae807b 0x351c05f889f0132) (w 0x53e679827104ea 0xd541b8819d113d 0xfe4141414f829e 0x130400b8459057a)) (q (w 0x4fc0bb81dd0346 0x4fe08c8705025e 0x111c13a81f30479 0x7c16381150de2) (w 0x2f1446784ff015a 0x2a2409f87db052a 0x66424d84970e42 0x235c0b181730222)))) (q (q (q (w 0x232c463803b000e 0x7e2da88c91046 0x7c033849502c5 0x1c09988c9029e) (w 0x6da08ac03d11a2 0x2e642f082bd08ae 0x7cc17b80af0c4e 0x1c8454480ad033a)) (q (w 0x4440ba849507ae 0x13fc3c1816302e6 0x232c003811f119e 0xf446888c91046) (w 0x45446c8275113e 0x8c71840ad918e 0x2d2c039860b1a8e 0xd5415a858504d6))) (q (q (w 0x20c692858b0866 0x2b446b806f0f06 0x45446c8275113e 0x23244638007007a) (w 0x2f3c09481dc807b 0x2f1c0d0835508ae 0x1ce0b687630ace 0x31843138c85001d)) (q (w 0xf5c03985e100de 0x1743c18779092a 0x8dc2da88cb11b2 0x1a9c06d406f84d6) (w 0x1ce13582370b36 0x231c003803d00de 0x47c060403d9192 0x1ac13a8277113e))))))) (q (q (q (q (q (q (w 0x3a4464810d000e 0x221c01d88c70386 0x11641fd406f807a 0x17458b81dd009e) (w 0x464382882311b2 0x9c4037800e8107 0x5c041804b02ba 0x9ac11381c30346)) (q (w 0x231c01d80070ace 0xf408688871192 0xe1c14a824080df 0xbc42c885ca8107) (w 0x192405f80990bc2 0x129c03340999a8e 0x13fc04c84c5003e 0xe1c0418bc5119e))) (q (q (w 0x234400381331a8e 0x1f6c0b9874900de 0x208c46488cb005e 0xec46381c301d2) (w 0x65200fc03d110e 0xf5c1fc845708b2 0x1e0c3bc8b1703ba 0x208c46588d900ba)) (q (w 0x19e08c87050346 0x9c4033826b003d 0x1c11381c3002e 0x221c46488c70076) (w 0x1bc468803d021a 0x191c1bc8aa8803f 0xf612b80550c9a 0x30fc02e82f70325)))) (q (q (q (w 0x9a4755864b0f1e 0x15fc032806104a6 0x23241168257147a 0x27c01340618052) (w 0x15461f84911d56 0x1c0ae81fb0266 0x9c17b85a4804f 0x1c0ae813300c2)) (q (w 0x227c00f88d31192 0x2fac443402780aa 0xf450288d900c3 0x389c06886211a8e) (w 0xd5406a83e7187e 0x165c0d289bf0e52 0x5b436388d303f6 0x9c02a889f003e))) (q (q (w 0x19617b81f2807b 0x18a2033c055113e 0x172c29d828909ce 0x323446884ff05f2) (w 0x7ac66781890bc2 0x233c0b98749000e 0x24c6c1406f83c6 0x1be0f1800700de)) (q (w 0xbcc6c181390d85 0x12f204cc1e3000e 0x7ac0a888d1191a 0x19c03788d70132) (w 0x5cc39088d3000e 0xf44678027003e 0x8e40a6857a80cf 0x1be29e815111a2))))) (q (q (q (q (w 0x333c46c8dc100c1 0x209403788d702e2 0x7bc0fc82bb0676 0x1cec469800703d6) (w 0x7c0b9872102da 0x233c0138055113e 0x432013c067007a 0x5640bb807f148a)) (q (w 0xbbc07481031872 0x19401d802705e6 0x122013c055113e 0x321419182371926) (w 0x52415d82c9058a 0x39201ec21111a6 0x3bc3db803d065a 0xbdc2e682e1110e))) (q (q (w 0x236201ec1eb10da 0x8a411081ab0192 0x30ac10d404983c6 0x221c0e1828f01d2) (w 0x12ac18d85e10092 0x21b446389c30d32 0x5bc35b8027007a 0x232400f816d0d8e)) (q (w 0x31fa030c0070076 0x3bc44381770252 0xec03087b70402 0x196013886d118e) (w 0x4a417f8b27113d 0x1b840bb82e10fb6 0x1adc08c867901de 0x1744f7406782de)))) (q (q (q (w 0xaec6e48c6311b2 0x1a6425582130bc2 0x231c03387b71386 0xf40f5886d0ec6) (w 0x1b1c0b786b7004e 0xec464801f02da 0x227a02ec065000e 0x1341658b070466)) (q (w 0x1f6c07887b706aa 0x80454981ff002e 0x17344d0802f0386 0x208c4658887021a) (w 0x19ec35b81190cf2 0xf3c2d2401782de 0x13c046402f913e 0x1334026c4d10982))) (q (q (w 0x5f401780690fb6 0x19e438688d31046 0x1edc02e81190e0a 0x1adc01e801700ce) (w 0x23240b686c702de 0x231c00f81eb000e 0x21b401d80f101e6 0xa4c073402f804e)) (q (w 0x1f6c1aa837b167e 0x4a40978b79069e 0x13c0178176809f 0x19c02e87b711ae) (w 0x5bc35b803d002e 0x21b40f5816d0d8e 0x231c464801f004e 0x132017c0070076)))))) (q (q (q (q (q (w 0x1f6c4e584cd025e 0x84c070404d9046 0xf3c4e1869900c2 0x3bc3db804d167e) (w 0xb8c16e80f301e2 0xf400b802f0512 0x231c01d800703d6 0x1c3436388d31192)) (q (w 0x464382867902da 0x21b400f816f0d6e 0x8740184017804e 0x1246a3827b0162) (w 0x1a642f082c303ee 0x1c17b83cf1386 0xbe03488c9118e 0x134034889f03e6))) (q (q (w 0x9c43680f301e2 0x1c3408c86790e0a 0x232400f88d302da 0x35a018c03b118e) (w 0xbe446781a510ba 0x172c27e822511a2 0x12ac29d85e10092 0xb541e789c30d32)) (q (w 0xc414581f305ee 0x1340a98069113e 0xec00380f301e2 0x1c3446988c9118e) (w 0x464382867902da 0x21b400f81730e92 0xbc5354031804e 0x1a444f8205033a)))) (q (q (q (w 0x5dc094812f0fb6 0x5bc463803b0062 0x2a74028402f804e 0x227c1398b270316) (w 0x1f6c09482650e3a 0x26cc370817700fe 0xec01787b701de 0x46433c88c9118e)) (q (w 0x5c013886d003e 0x7fc03f8a7a803f 0x7c443810d1342 0x19e4013886d002e) (w 0x231c01d80070232 0x7e61682a8802f 0x42a00bc0170031 0x4dc14140278506))) (q (q (w 0x3ac0ac81770116 0x18c40a88730216 0x9a017c1190cf2 0x9cc013c7950f02) (w 0x5dc045810f026e 0x3bc7a589b305fe 0x41c0318019005e 0x25a018c1190cf2)) (q (w 0x170443781c716f6 0x46433c81070062 0x9c139810e8063 0x5940458291040a) (w 0x640778f4b1366 0x19e40838063005e 0x2282017c16f0232 0x643c8820504e6))))) (q (q (q (q (w 0xc401785c1038e 0x5bc08c8679020e 0x1542ff88a0805f 0x1b1c11881448063) (w 0xf601d8017104e 0xf417a82350275 0x90c152833b0382 0x209c46e828103aa)) (q (w 0x71c3c8826f0252 0xc4185830705ee 0x5dc0ac80890116 0x5b436381190cf2) (w 0x640fc80551142 0x1c01d8017005e 0x1f7400f8888807b 0x2cc09581350382))) (q (q (w 0x5dc09481f9007a 0x19e40e3879104de 0x5c01780190232 0xc3200fc0070076) (w 0xbcc01ecd830912 0xc3c474801f0126 0x5b4363803105ee 0x5c01780551142)) (q (w 0x37ca00fc0070076 0x35745868161086a 0x222417a835d1aae 0x275c0ab88e91932) (w 0x1b1c08382f7062a 0x22840b687590e1a 0xa32018c12900aa 0x2c345768161086a)))) (q (q (q (w 0x32641878d571aba 0x1d64386810711d2 0x23aa024c8dd02da 0x189c0808495005a) (w 0x1c417a82d70092 0xbc414b80e11112 0x1c340ef81e30062 0x228441388dd02da)) (q (w 0x1c00b802f00aa 0xec00f80ed01d2 0x10b42038198805b 0xc608c86ed086a) (w 0x2284024c1090bfd 0xec4472404d80aa 0xb402684db017a 0xbc0b6870d0d8e))) (q (q (w 0xec00f8007002e 0x12426d8e6c805b 0xb45b987910032 0x1c3436388a1003e) (w 0x15408c867902da 0x1c01d8017005e 0x22c09b82ca803f 0x18c075815902ee)) (q (w 0x3a016c1190cf2 0xc540138e3d04fa 0x2b743138075194a 0x172c23785e10996) (w 0x7240e6884101b2 0x6fc0e580010006 0xadc3a9802d037a 0x5cc3a4810b0536)))))))) (q (q (q (q (q (q (q (w 0x1c340f481111512 0x46433c806302da 0x127424c849f092a 0x70c04580048003) (w 0x46433c806302b2 0x172c0c684590092 0x145428781d3105e 0x1d240b686c70002)) (q (w 0x148a000c2d302e6 0x12d447e817d084e 0x1e540c6890d03ca 0x143c0cf8911120a) (w 0x5b43ac85150a22 0x5cc39081190cf2 0xa82001c433098a 0x211441c8781006e))) (q (q (w 0x42c15b802d01b2 0x131c21984370006 0x136c0a380bd098a 0x43c000877902c6) (w 0xbc02a801f03d2 0x5b4088870d1512 0x41c00b803b000e 0x20c0998bc48003)) (q (w 0x49a001c007006e 0x160038bc318aa 0x34bc66c838d01a5 0x91a007c54b082e) (w 0x4bc618801f8116 0x7e00f817c804f 0x7ec61f80930079 0xbe00c802d800e)))) (q (q (q (w 0xde00c83210059 0x192c262829902a9 0x3c12985a90866 0xc543d582f70052) (w 0xdc000802f063e 0x154451d8018801f 0x1eac00282950796 0x3c017831f062a)) (q (w 0x1dea002c0370002 0x76c03f8019020a 0x1e94266812f035a 0x3c3e2843b000a) (w 0xc543dc80170076 0x1601b8001005e 0x3e26582991949 0x1f2c00781690f89))) (q (q (w 0xc5418f87ab000a 0xdc3dc802f05ee 0x1600080170052 0x1ec413e8c2d0f55) (w 0x7c05087a50252 0x1dec3e28c01004e 0x1d46528437092a 0x1ecc26587830ef2)) (q (w 0x19e43d487bd00aa 0x10c2007c1190e0a 0x1ccc165808b078a 0xfd427f82550176) (w 0x1ea43e2804b0f86 0x18c0888a890dda 0x1f2c3dc81190cf2 0xde11d8e1a805f))))) (q (q (q (q (w 0xf4c0f38c550f55 0x1e941748035006e 0x5c404d84c7092a 0x16d421d8ca50cae) (w 0x7a400787cb005e 0x5b4363870d0ec6 0x1ee43d987bd0f82 0x3e0ae860f00aa)) (q (w 0x3c6c24980cd0411 0xc8407d89c30956 0x14007801901fe 0x400b803b000e) (w 0x48c0558044800b 0x5041da84770242 0x4c2007c0fb019a 0x29341608ddf0552))) (q (q (w 0xf441da83df018e 0x33c407d800f0926 0x1e407f8019000e 0x9a40f98094801f) (w 0x5fc01bc2bb006b 0x50c450403d80aa 0x2942ff83e300fe 0x28140ec822f06f2)) (q (w 0x15401e829f0a5e 0xc4c17b816d0d8e 0x17fc0f581ba807b 0xd41e080551852) (w 0x840b686c700aa 0xf4006801107fe 0x57400c83d10766 0xa9a010c31305ee)))) (q (q (q (w 0x8406181f90056 0x173a010c3130032 0xa2429785ff1566 0x15462f80c30016) (w 0x57403c80ff0032 0x1d240b686c7000e 0x31d414f400b82e6 0xac01b81c48057)) (q (w 0x8424984550016 0x1c00782f70626 0x6402a80170076 0xa2005c07901fe) (w 0x3fc61f82f703e6 0x379a005c00b0032 0x131400c8a8d04d2 0x4415d817e801f))) (q (q (w 0x640af800f0152 0x379c0d4807c801f 0xafc16085f114b6 0x3c07b847d052e) (w 0x6040b1843d098a 0x3fc03c800b092a 0x2e0028017000e 0x1ee432b8779005d)) (q (w 0x6d2007c7c102ba 0x1f14017862d04ee 0x1ee408c89d103d2 0x80a008c7c102ba) (w 0x7a400780110876 0x1f243dc811913a2 0x10ec1018656801f 0xc13887aa8023)))))) (q (q (q (q (q (w 0x13143e587a50a52 0x1f146aa87830136 0x1ecc3e4800f0022 0x5c00287b900aa) (w 0x2c00080070076 0x10f413b877a8007 0x5c00887c50006 0x2c3e480550f66)) (q (w 0xe00c8001000a 0x1dec21d8f430f89 0x96400f4005887a 0x412005c17702fa) (w 0xadc58687c907ca 0xb6c00c807f0ef6 0x1ef40bb817d16e6 0x5b438681e90f52))) (q (q (w 0x131408c867900c6 0x52007c49508d6 0x10b400d83d50596 0x4609b84b70852) (w 0x6640c087cb001e 0x1bb403180050f06 0x1ef43d481190cf2 0x42002c7af0f72)) (q (w 0x3874082400f80c6 0x135c47587dd0352 0x11ac26282b709aa 0x6a42d982868023) (w 0x1f740c28c7305ee 0x4ac444820d05be 0xb2c17280b30522 0x22c0bc87910022)))) (q (q (q (w 0x6403f80870112 0x5c0008003000a 0x5bc35b80070076 0xa0a008c129092a) (w 0x3cc07882bd00a6 0x440ac8031085a 0x19e4376800f08d6 0x5c0cc81810232)) (q (w 0xac413d40118076 0xaac4e186990432 0x222400dcc910276 0x1e4413988a105ce) (w 0x23a4217807f010e 0x3c0088b0d07aa 0xc00280190252 0x66401d80170002))) (q (q (w 0x19e40b6870d0302 0x6a008c1190dda 0x296a00dc01900fe 0xb3c6e481210352) (w 0x644e1869904f6 0x8417b85fe8043 0x23a2014c01904d2 0xc0028029013a)) (q (w 0x1b1c01d80170002 0x60424a819902da 0x1a40d7824e8053 0xc00280291142) (w 0xa601d80170002 0x18c42f0864911d5 0xa3c549821b06aa 0x1e4422d80291112))))) (q (q (q (q (w 0x13140b7867b000e 0x2dcc0c0819908d6 0x5dc07880e9002e 0x46433c817d00fe) (w 0x1e2a014c6f90076 0x379c6ec87891aa6 0x87c12885e103fe 0x99408d828b0436)) (q (w 0x140429381eb05b2 0xf6421484b30446 0x540428b0d07aa 0x1c7c3aa80290f06) (w 0x1fc04482830596 0x5f45b980f301e2 0x5c00c801102ee 0x5b438680070076))) (q (q (w 0x1c8408c86ed0cf2 0x66423581730e92 0x161410340118302 0x7f4325821f046e) (w 0x3d200ac4c51662 0x29fc10d402985a2 0xa405c84590336 0x5f4045801510ce)) (q (w 0x18c007888102ee 0x64008886f0f06 0xec00b80010006 0x1bb433c8181000e) (w 0x3e0cc84c50232 0x184c2f086991081 0x205416e85cb05ee 0x1c0de81b9037e)))) (q (q (q (w 0x223403989008023 0xa3c71e89110ad6 0x172c59487830966 0xeb443988dd0b92) (w 0xebc0e881cf03a6 0x1454288850f0a26 0x2a242358011001e 0x60439d86b70e92)) (q (w 0x5bc0b981110332 0xc002801902da 0x1c01d80170002 0xc13c8018801f) (w 0x5c007843d0876 0x5624b81628023 0x24143f28995004d 0x125c15b40279072))) (q (q (w 0x19e403182db0416 0x5415e40298232 0x22c09b82830102 0x20e4014815902ee) (w 0x10dc21d8927120a 0x46433c8063086a 0x9dc13a84e4802b 0x10f401d8019002a)) (q (w 0x560088017001e 0x1a643c484ef0ef9 0xc9c05082ed003e 0x3a4c3c58de70f46) (w 0x9d43ca8781034e 0x10dc00c826b04ee 0x1d8c363800f087a 0x464382867902da))))))) (q (q (q (q (q (q (w 0x1400a84ab1b3a 0xec00b80010006 0x10ec005401f800e 0x1c1433c8435086e) (w 0xbdc092400b8232 0x6c0ac80e903e6 0x2c0948625030a 0x20e40138273115a)) (q (w 0x12ac00f86ef120a 0xc0028019002a 0x10dc21d803b0002 0x1c1433c8017001e) (w 0x600380110232 0x10f40008a1d1759 0x600b8019001e 0xb9c3c982731145))) (q (q (w 0x20ac1138019010e 0x2d447c400391da 0xbc408088f101c2 0x1f7c47d82f700d6) (w 0x2fac0f9873b01d2 0x5b40e1818f016e 0x21c402a88a3027a 0xec00b88db0006)) (q (w 0x9a447a80011ab6 0xc43881ed04ee 0xec00b88db1116 0x89a001c001000e) (w 0x222c0018793010e 0x401d801711b6 0xc3c0f940038032 0x3bac479400591f2)))) (q (q (q (w 0x2a241aa86a103ea 0x27a4088819d0572 0x23c40f781f904be 0x3b6c016809302ba) (w 0x1c17b830b060e 0x64001833911da 0x1ec03180551146 0x446d803b002e)) (q (w 0x402a88a303e6 0x402a88a3000a 0x1e4c0948b72800b 0x3fc0548269025a) (w 0xec03d80050f76 0x640018001002e 0x1a64631822a800b 0x23e417b8c330042))) (q (q (w 0x4144518d7703e6 0x3a43c9827304d2 0x5f40bd8b7300fe 0xc46d80170076) (w 0x21c408c86790032 0xaba005c001000a 0xd3c34c82190586 0xd5417b89c306a2)) (q (w 0x35dc0ce81f311f2 0x4a452780691146 0x21c4001803b0016 0x7ca001c001000a) (w 0x17c13988a305fe 0x19e400187bb01de 0x6400288710232 0x601d80170002))))) (q (q (q (q (w 0x66c14a835d030d 0xa2415f807d0082 0x11f406f80cb027a 0xa7c6ad888b01ee) (w 0x1e44518b5d04d2 0x60c02a80cf01fe 0x236c12d80190ffe 0x12a414a40038002)) (q (w 0x23c47d8057018a 0x9fc1ae80a70146 0x7413988a31236 0xce412d80190306) (w 0xc12681b106aa 0x1ffc46d813d0002 0x99c5ae4005800e 0x9bc012400b84d2))) (q (q (w 0x3a41c98d2c801f 0x5bc0d886b7000a 0x9cc4518003049a 0x2c0078d5b003a) (w 0x4f400380010032 0x972002c7ff11b6 0x97c019401181f2 0x47402b81f1090e)) (q (w 0x60c0488039002b 0x2d2c00880df0006 0x246c002888b06e6 0x3c6ad801d04e6) (w 0x412d80190016 0x56c4f44003800e 0xdcc5a580031c46 0x9cc48d80051116)))) (q (q (q (w 0x2c0078d5b003a 0xd3a001c0010032 0x60c737829d1caa 0x1dc02d40058012) (w 0x2d7401f80dd02d6 0x1415682a31236 0x40c18c211a82 0x2d72002c0190006)) (q (w 0x6aa004c0190086 0x60c0048055055a 0xe401180148013 0x246c77e80df01fa) (w 0x2400e8e6f05f6 0xc0008183000e 0x3382002c0050032 0x145a5891b049e))) (q (q (w 0x1600c80010306 0x2c61b801304c1 0x15a004c26d04e6 0x44a005c0fd0072) (w 0x3e409082f71b52 0x38c24a800b0db2 0x1cec0a585850606 0x140c1816d0d8e)) (q (w 0x10ec48d804301be 0x3be45ae827705d6 0xc00080190012 0x48424a80e28017) (w 0x9fc3f980ff0626 0x1f477984c50252 0x2c006806d011e 0xbf40c180070fee)))))) (q (q (q (w 0x246c02180df000a 0x3be45ae827705d6 0x400180190012 0x1f45568dae8017) (w 0x642006c00d00b2 0x2ab458b8b630aee 0x8c12681ff043e 0x1c140a58585001a)) (q (w 0x4f40b681190e76 0x37c21d800b032e 0x1c13b804305d6 0x246c77c8f410306) (w 0x6400482fd16ba 0x1600080050006 0x3492004c0090031 0x1a640c881170996))) (q (w 0x10c1668387058a 0x246c7a083550032 0xc002800916ba 0x40238001000e) (w 0x32 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h55 h59 h61 h79 h88 h95 h97 h107 h112 h119 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have good : Claims4 f s1968112 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3973 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,Z964,(R (R (R Z1904 u97 97) u103 103) u109 109),Z3004⟩,⟨⟨Z302,Z4049,Z302,Z302⟩,(R u88 Z1226 88),Z2166,Z3385⟩,⟨⟨(R u107 Z554 107),Z4143,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1401,Z2511,Z3737⟩,⟨(R (R Z750 u31 31) u47 47),Z1540,(R Z2751 u125 125),Z3898⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,Z1955,Z3112⟩,⟨⟨(R Z378 u24 24),(R Z4069 u109 109),(R Z378 u24 24),(R Z378 u24 24)⟩,Z1271,(R Z2247 u43 43),Z3495⟩,⟨⟨Z614,Z4160,Z614,Z614⟩,Z1430,Z2597,Z3787⟩,⟨Z793,(R (R Z1655 u95 95) u128 128),Z2787,Z3916⟩⟩,⟨⟨⟨Z185,Z4013,Z185,Z185⟩,Z1074,Z2025,Z3222⟩,⟨⟨(R u1 Z426 1),Z4097,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨Z638,(R (R Z1469 u31 31) u61 61),Z2655,Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,(R u88 Z2901 88),Z3934⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4031 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1158 88),(R u107 Z2106 107),(R u63 Z3273 63)⟩,⟨⟨Z498,(R Z4127 u109 109),Z498,Z498⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2376 u109 109) u112 112),Z3644⟩,⟨Z707,Z1509,Z2696,Z3868⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),Z2965,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3977 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u34 Z1917 34),Z3015⟩,⟨⟨Z315,(R Z4055 u109 109),Z315,Z315⟩,Z1235,(R u111 (R u107 Z2203 107) 111),Z3445⟩,⟨⟨Z575,Z4147,Z575,Z575⟩,Z1407,(R Z2537 u97 97),Z3745⟩,⟨Z780,Z1546,Z2756,Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3998 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1051,(R (R Z1979 u47 47) u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u88 Z391 88),Z4073,(R u88 Z391 88),(R u88 Z391 88)⟩,Z1280,(R u107 Z2258 107),Z3525⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,Z1437,(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),Z2794,Z3920⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4017 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1094 18),Z2053,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),(R (R Z4105 u103 103) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),Z2331,Z3615⟩,⟨Z652,Z1478,Z2673,Z3837⟩,⟨(R u18 Z885 18),(R Z1770 u43 43),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨Z244,Z4035,Z244,Z244⟩,(R u88 Z1211 88),(R u34 Z2125 34),Z3319⟩,⟨⟨Z512,(R Z4131 u109 109),Z512,Z512⟩,Z1375,Z2446,Z3682⟩,⟨Z713,Z1516,Z2706,Z3877⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),Z2977,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3981 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R u98 Z1936 98),Z3085⟩,⟨⟨Z332,Z4059,Z332,Z332⟩,Z1251,(R u111 (R u107 Z2214 107) 111),Z3460⟩,⟨⟨Z596,Z4151,Z596,Z596⟩,Z1421,(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨Z784,Z1606,Z2767,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1058,(R (R Z1984 u47 47) u55 55),Z3196⟩,⟨⟨Z401,Z4077,Z401,Z401⟩,Z1288,(R Z2275 u112 112),Z3575⟩,⟨Z625,Z1441,(R (R Z2641 u119 119) u123 123),Z3809⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 (R Z1729 u2 2) 34),Z2804,Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4022 u23 23) u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),(R (R Z2061 u103 103) u112 112),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z450 65),(R Z4109 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1337,Z2339,Z3619⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1497 u95 95) u125 125),Z2681,Z3847⟩,⟨(R u18 Z896 18),(R (R Z1795 u97 97) u103 103),Z2946,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z281,(R Z4041 u112 112),Z281,Z281⟩,(R u88 Z1215 88),(R u98 Z2145 98),Z3327⟩,⟨⟨Z524,(R Z4135 u112 112),Z524,Z524⟩,(R (R Z1390 u95 95) u123 123),(R Z2456 u47 47),Z3690⟩,⟨Z721,Z1530,(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨Z949,Z1854,Z2991,(R (R Z3963 u23 23) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3985,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u88 (R u82 Z1009 82) 88),(R u98 Z1943 98),(R Z3093 u59 59)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4063,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1264,Z2236,Z3465⟩,⟨⟨Z605,Z4156,Z605,Z605⟩,Z1426,(R u98 (R u82 Z2583 82) 98),Z3764⟩,⟨Z789,(R (R Z1630 u24 24) u31 31),Z2779,Z3912⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,Z1065,Z2017,(R Z3200 u61 61)⟩,⟨⟨(R u1 Z420 1),(R Z4085 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),Z2294,Z3589⟩,⟨Z632,Z1447,(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),(R (R Z2881 u24 24) u55 55),(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4027 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1119 82),Z2083,(R u63 Z3269 63)⟩,⟨⟨Z460,(R Z4113 u103 103),Z460,Z460⟩,Z1355,Z2345,Z3635⟩,⟨Z695,Z1502,Z2691,Z3858⟩,⟨(R u82 Z902 82),(R u34 Z1813 34),(R (R Z2959 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨Z293,Z4045,Z293,Z293⟩,(R u88 Z1222 88),(R u98 Z2154 98),Z3337⟩,⟨⟨(R u107 Z542 107),(R Z4139 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1395,(R Z2460 u47 47),Z3706⟩,⟨Z735,Z1535,(R (R Z2747 u119 119) u125 125),Z3886⟩,⟨Z960,Z1872,Z2997,(R Z3967 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3974 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,Z965,Z1905,Z3007⟩,⟨⟨Z304,Z4050,Z304,Z304⟩,(R u88 Z1227 88),(R u111 (R u107 Z2197 107) 111),Z3392⟩,⟨⟨(R u107 Z558 107),Z4144,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1403,Z2512,Z3738⟩,⟨Z777,Z1541,(R (R Z2752 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3993 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,Z1959,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u88 Z382 88),(R Z4070 u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1273,(R u107 Z2252 107),Z3496⟩,⟨⟨Z615,Z4161,Z615,Z615⟩,Z1432,(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z795,(R u34 (R u1 Z1663 1) 34),Z2788,Z3917⟩⟩,⟨⟨⟨Z186,Z4014,Z186,Z186⟩,Z1076,Z2028,Z3223⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨Z639,(R (R Z1470 u31 31) u61 61),Z2664,Z3831⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,(R (R Z2906 u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4032 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 Z1161 88),(R (R Z2115 u97 97) u109 109),(R u63 Z3274 63)⟩,⟨⟨Z501,(R Z4128 u109 109),Z501,Z501⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2377 u109 109) u112 112),Z3651⟩,⟨Z708,Z1510,Z2697,Z3873⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2966,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3978 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R u34 Z1918 34),Z3016⟩,⟨⟨Z318,(R Z4056 u112 112),Z318,Z318⟩,Z1236,(R u107 Z2205 107),Z3451⟩,⟨⟨Z590,Z4148,Z590,Z590⟩,Z1411,(R Z2538 u97 97),Z3756⟩,⟨Z781,Z1547,Z2757,Z3903⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3999 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1052,(R Z1980 u47 47),(R Z3123 u128 128)⟩,⟨⟨(R u88 Z396 88),Z4074,(R u88 Z396 88),(R u88 Z396 88)⟩,Z1282,(R u107 Z2259 107),Z3559⟩,⟨⟨Z619,Z4165,Z619,Z619⟩,Z1438,Z2623,Z3803⟩,⟨Z815,(R u34 Z1720 34),Z2799,Z3921⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4018 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u88 (R u82 Z1103 82) 88),Z2056,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4106 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1331 82),Z2332,Z3616⟩,⟨(R (R Z666 u79 79) u109 109),Z1490,Z2678,Z3839⟩,⟨(R u18 Z886 18),(R u107 Z1780 107),(R (R Z2934 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨Z247,Z4036,Z247,Z247⟩,(R u88 Z1212 88),(R u34 Z2128 34),Z3321⟩,⟨⟨Z513,(R Z4132 u109 109),Z513,Z513⟩,Z1381,Z2448,Z3684⟩,⟨Z718,Z1527,(R (R Z2721 u55 55) u61 61),Z3878⟩,⟨Z917,(R u98 Z1841 98),Z2978,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3982 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),(R u98 Z1937 98),Z3087⟩,⟨⟨(R Z347 u79 79),Z4060,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1256,(R (R u107 Z2220 107) u123 123),Z3462⟩,⟨⟨Z597,Z4152,Z597,Z597⟩,Z1423,(R u34 (R u18 Z2560 18) 34),Z3761⟩,⟨Z785,Z1618,Z2768,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,Z1059,Z2011,Z3197⟩,⟨⟨Z406,Z4078,Z406,Z406⟩,(R u18 Z1293 18),Z2281,Z3577⟩,⟨Z628,Z1442,(R (R Z2642 u119 119) u123 123),Z3810⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1735 98),Z2805,Z3925⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4024 u23 23) u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 (R u82 Z1113 82) 88),(R (R Z2062 u103 103) u112 112),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z452 65),(R Z4110 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1341,Z2341,Z3620⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),Z2682,Z3848⟩,⟨(R u18 Z898 18),Z1799,Z2947,Z3944⟩⟩,⟨⟨⟨Z283,Z4042,Z283,Z283⟩,(R u88 Z1216 88),(R u98 Z2148 98),Z3328⟩,⟨⟨Z529,(R Z4136 u112 112),Z529,Z529⟩,(R (R Z1392 u95 95) u123 123),(R Z2457 u47 47),Z3691⟩,⟨Z722,Z1532,Z2732,Z3883⟩,⟨Z950,Z1860,Z2992,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3986,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),(R u98 Z1948 98),(R Z3094 u59 59)⟩,⟨⟨Z353,Z4064,Z353,Z353⟩,Z1265,Z2240,Z3467⟩,⟨⟨Z608,Z4157,Z608,Z608⟩,Z1427,(R u98 (R u82 Z2586 82) 98),Z3765⟩,⟨Z790,(R (R Z1631 u24 24) u31 31),Z2781,Z3913⟩⟩,⟨⟨⟨Z175,Z4010,Z175,Z175⟩,Z1069,Z2019,(R Z3201 u61 61)⟩,⟨⟨(R u1 Z421 1),Z4091,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨Z633,Z1452,Z2647,Z3826⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),(R (R Z2883 u24 24) u55 55),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4028 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1120 82),(R Z2086 u43 43),(R u63 Z3270 63)⟩,⟨⟨Z472,(R (R Z4124 u109 109) u112 112),Z472,Z472⟩,(R Z1362 u31 31),Z2354,Z3637⟩,⟨Z698,Z1503,Z2692,Z3860⟩,⟨(R u82 Z903 82),(R u34 Z1814 34),(R (R Z2960 u123 123) u125 125),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4046,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u88 Z1223 88),(R u98 Z2157 98),Z3339⟩,⟨⟨Z546,(R Z4140 u112 112),Z546,Z546⟩,Z1398,Z2461,Z3726⟩,⟨(R (R Z747 u31 31) u47 47),Z1536,(R (R Z2748 u119 119) u125 125),Z3895⟩,⟨Z961,Z1875,Z2998,(R (R Z3969 u79 79) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3975 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,(R u34 Z1906 34),Z3010⟩,⟨⟨Z307,Z4051,Z307,Z307⟩,(R u88 Z1228 88),(R u107 Z2200 107),Z3424⟩,⟨⟨(R Z559 u79 79),Z4145,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1404,Z2513,Z3739⟩,⟨Z778,Z1542,Z2753,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3994 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1044 u23 23),Z1962,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z384,Z4071,Z384,Z384⟩,Z1274,(R u107 Z2253 107),Z3517⟩,⟨⟨Z616,Z4162,Z616,Z616⟩,Z1433,(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨Z796,(R u34 (R u1 Z1666 1) 34),Z2789,Z3918⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4015,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),Z2031,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1325 82),Z2329,Z3613⟩,⟨Z643,(R (R Z1471 u31 31) u61 61),Z2665,Z3833⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,Z2912,Z3936⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4033 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3317⟩,⟨⟨(R Z509 u66 66),(R Z4129 u109 109),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1369,(R (R Z2378 u109 109) u112 112),Z3670⟩,⟨Z709,Z1513,Z2699,Z3874⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),Z2968,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3979 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u34 Z1922 34),Z3017⟩,⟨⟨(R Z323 u23 23),Z4057,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1247,(R u111 (R u107 Z2207 107) 111),Z3452⟩,⟨⟨Z592,Z4149,Z592,Z592⟩,Z1412,(R Z2539 u97 97),Z3758⟩,⟨Z782,Z1548,Z2761,Z3904⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4000 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1053,(R (R Z1982 u47 47) u55 55),Z3177⟩,⟨⟨Z397,Z4075,Z397,Z397⟩,Z1285,Z2265,Z3560⟩,⟨⟨Z621,Z4166,Z621,Z621⟩,Z1439,Z2630,Z3806⟩,⟨Z817,(R u34 Z1721 34),Z2801,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4019 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),(R (R Z2058 u103 103) u112 112),(R Z3229 u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4107 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1332 82),Z2333,Z3617⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1495 u95 95) u125 125),Z2679,Z3840⟩,⟨(R u18 Z887 18),(R u107 Z1781 107),(R (R Z2935 u59 59) u61 61),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z275,(R Z4038 u103 103),Z275,Z275⟩,(R u88 Z1213 88),(R u34 Z2131 34),Z3323⟩,⟨⟨Z517,(R Z4133 u112 112),Z517,Z517⟩,(R Z1388 u95 95),Z2450,Z3686⟩,⟨Z719,Z1528,(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨Z937,Z1850,Z2989,(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u88 (R u82 Z1007 82) 88),(R u98 Z1938 98),Z3091⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4061,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1260,Z2223,Z3463⟩,⟨⟨Z599,Z4153,Z599,Z599⟩,Z1424,(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨Z786,(R (R Z1628 u24 24) u31 31),Z2776,Z3910⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,Z1063,Z2013,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z408 1),(R Z4079 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1297 18),Z2283,Z3578⟩,⟨Z630,Z1444,(R Z2644 u123 123),Z3813⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1736 98),Z2859,Z3926⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4025 u23 23) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u88 (R u82 Z1114 82) 88),Z2064,(R u63 Z3267 63)⟩,⟨⟨Z455,(R Z4111 u103 103),Z455,Z455⟩,Z1344,Z2343,Z3632⟩,⟨Z681,Z1500,Z2683,Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),Z2948,Z3945⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,(R u88 Z1217 88),(R u98 Z2151 98),Z3333⟩,⟨⟨(R Z536 u43 43),(R Z4137 u112 112),(R Z536 u43 43),(R Z536 u43 43)⟩,(R (R Z1393 u95 95) u123 123),(R Z2458 u47 47),Z3697⟩,⟨Z723,Z1533,Z2733,Z3884⟩,⟨Z951,Z1866,Z2994,(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1012 82),(R u98 Z1949 98),(R Z3096 u59 59)⟩,⟨⟨Z362,Z4065,Z362,Z362⟩,Z1267,Z2241,Z3488⟩,⟨⟨Z612,Z4158,Z612,Z612⟩,Z1428,(R u98 (R u82 Z2587 82) 98),Z3773⟩,⟨Z791,(R u88 Z1643 88),Z2782,Z3914⟩⟩,⟨⟨⟨Z176,Z4011,Z176,Z176⟩,Z1070,Z2020,Z3220⟩,⟨⟨(R u1 Z423 1),Z4093,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),(R Z2298 u47 47),Z3593⟩,⟨Z634,Z1455,Z2652,Z3827⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),(R (R Z2884 u24 24) u55 55),Z3932⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4029 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1121 82),(R Z2088 u43 43),(R u63 Z3271 63)⟩,⟨⟨Z486,(R Z4125 u109 109),Z486,Z486⟩,(R (R Z1363 u31 31) u59 59),Z2374,Z3639⟩,⟨Z701,Z1504,Z2693,Z3861⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4047,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u88 Z1224 88),(R u98 Z2160 98),Z3341⟩,⟨⟨(R u107 Z547 107),Z4141,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1399,Z2488,Z3733⟩,⟨(R (R Z748 u31 31) u47 47),Z1538,(R Z2749 u119 119),Z3896⟩,⟨Z962,Z1888,Z3001,(R (R Z3971 u79 79) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3976 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,(R u34 Z1910 34),Z3013⟩,⟨⟨Z309,(R Z4053 u103 103),Z309,Z309⟩,(R u88 Z1234 88),(R u111 (R u107 Z2201 107) 111),Z3437⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,Z1406,Z2525,Z3741⟩,⟨Z779,Z1545,Z2755,Z3901⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3997 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1046 u23 23),Z1965,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u88 Z385 88),Z4072,(R u88 Z385 88),(R u88 Z385 88)⟩,Z1277,(R u107 Z2257 107),Z3524⟩,⟨⟨Z617,Z4163,Z617,Z617⟩,Z1436,(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨Z797,(R u34 (R u1 Z1668 1) 34),Z2793,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z194,Z4016,Z194,Z194⟩,(R u18 Z1083 18),Z2034,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z4104 u103 103) u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1328 82),Z2330,Z3614⟩,⟨Z650,(R (R Z1473 u31 31) u61 61),Z2670,Z3835⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1768 u43 43),Z2920,Z3937⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4034,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1210 88),(R u34 Z2119 34),Z3318⟩,⟨⟨(R Z510 u66 66),(R Z4130 u109 109),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1370,(R (R Z2379 u109 109) u112 112),Z3680⟩,⟨Z710,Z1515,Z2700,Z3875⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),Z2971,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3980 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u88 (R u82 Z997 82) 88),(R u98 Z1932 98),Z3071⟩,⟨⟨Z329,Z4058,Z329,Z329⟩,Z1248,(R u111 (R u107 Z2209 107) 111),Z3456⟩,⟨⟨Z594,Z4150,Z594,Z594⟩,Z1413,(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨Z783,Z1552,Z2762,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4001,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1057,(R (R Z1983 u47 47) u55 55),Z3194⟩,⟨⟨(R u88 Z398 88),Z4076,(R u88 Z398 88),(R u88 Z398 88)⟩,Z1286,Z2269,Z3572⟩,⟨⟨Z622,Z4167,Z622,Z622⟩,Z1440,Z2636,Z3808⟩,⟨Z820,(R u34 Z1724 34),Z2802,Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4020 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1108 82),(R (R Z2059 u103 103) u112 112),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4108 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1334 82),Z2335,Z3618⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1496 u95 95) u125 125),Z2680,Z3841⟩,⟨(R u18 Z893 18),(R u107 Z1792 107),(R (R Z2938 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨Z276,(R Z4040 u109 109),Z276,Z276⟩,(R u88 Z1214 88),(R u34 Z2137 34),Z3325⟩,⟨⟨Z518,(R Z4134 u112 112),Z518,Z518⟩,(R (R Z1389 u95 95) u123 123),Z2453,Z3688⟩,⟨Z720,Z1529,(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨Z948,Z1852,Z2990,(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 (R u82 Z1008 82) 88),(R u98 Z1942 98),(R Z3092 u59 59)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4062,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1262,Z2235,Z3464⟩,⟨⟨Z603,Z4154,Z603,Z603⟩,Z1425,(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨Z787,(R Z1629 u31 31),Z2778,Z3911⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4008,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1064,Z2016,(R Z3199 u61 61)⟩,⟨⟨(R u1 Z417 1),(R Z4083 u109 109),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),Z2285,Z3579⟩,⟨Z631,Z1446,(R (R Z2645 u119 119) u123 123),Z3816⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1737 98),(R Z2880 u55 55),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4026 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 (R u82 Z1115 82) 88),Z2070,(R u63 Z3268 63)⟩,⟨⟨Z459,(R Z4112 u103 103),Z459,Z459⟩,Z1349,Z2344,Z3633⟩,⟨Z694,Z1501,Z2690,Z3854⟩,⟨(R u82 Z901 82),(R u34 Z1810 34),Z2958,Z3946⟩⟩,⟨⟨⟨Z288,Z4044,Z288,Z288⟩,(R u88 Z1218 88),(R u98 Z2152 98),Z3335⟩,⟨⟨Z541,(R Z4138 u112 112),Z541,Z541⟩,Z1394,(R Z2459 u47 47),Z3703⟩,⟨Z726,Z1534,Z2736,Z3885⟩,⟨Z952,Z1867,Z2995,(R Z3966 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R u98 Z1950 98),Z3111⟩,⟨⟨(R Z377 u24 24),(R Z4067 u103 103),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1268,Z2242,Z3491⟩,⟨⟨Z613,Z4159,Z613,Z613⟩,Z1429,Z2594,Z3774⟩,⟨Z792,(R u88 Z1649 88),Z2783,Z3915⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,Z1072,Z2021,Z3221⟩,⟨⟨(R u1 Z424 1),Z4095,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3594⟩,⟨Z637,Z1464,Z2653,Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u88 Z2898 88),Z3933⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4030 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1156 88),(R u107 Z2093 107),(R u63 Z3272 63)⟩,⟨⟨Z497,(R Z4126 u109 109),Z497,Z497⟩,(R (R Z1364 u31 31) u59 59),Z2375,Z3641⟩,⟨Z702,Z1507,Z2695,Z3866⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z300,Z4048,Z300,Z300⟩,(R u88 Z1225 88),(R u98 Z2163 98),Z3359⟩,⟨⟨(R u107 Z548 107),Z4142,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1400,Z2499,Z3735⟩,⟨(R (R Z749 u31 31) u47 47),Z1539,(R (R Z2750 u119 119) u125 125),(R Z3897 u79 79)⟩,⟨Z963,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3003,(R (R Z3972 u79 79) u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
