import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (lf 56628540203047) (lf 58829979607051) (lf 68727060930667)) (node (node (lf 43433863536651) (lf 128653330300956) (lf 43433863536651) (lf 43433863536651)) (lf 15906218155) (lf 1728595) (lf 9298276040562678857908)) (node (node (lf 47830836371475) (lf 12214362166) (lf 47830836371475) (lf 47830836371475)) (lf 12416622771) (lf 66526426865689) (lf 3522847)) (node (node (lf 8043618171440365453450) (lf 917605) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 139100906021045) (lf 14832836817) (lf 3162451))) (node (node (node (lf 4765048839) (lf 9663963152) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 5436448843) (lf 62129722695761)) (node (node (lf 96217938911367) (lf 126454441230366) (lf 96217938911367) (lf 96217938911367)) (lf 792729753094504590) (lf 133605361344659) (lf 206716307144792)) (node (node (lf 6715326495144419672198) (lf 12483076154) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146124410372118) (lf 1794139) (lf 3359023)) (node (node (lf 52228882882575) (lf 138554169589866) (lf 52228882882575) (lf 52228882882575)) (lf 680003) (lf 860261) (lf 3539291))) (node (node (node (lf 756688309946753158) (lf 85772107743256) (lf 756688309946753158) (lf 756688309946753158)) (lf 25841543503883) (lf 52232104501263) (lf 16443662563)) (node (node (lf 1812127763) (lf 14362632278) (lf 1812127763) (lf 1812127763)) (lf 7583703081) (lf 16443449557) (lf 139104597278908)) (node (node (lf 7969822186296669536392) (lf 16643981379) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487963) (lf 120960977617050) (lf 3359035)) (node (lf 10537345169) (lf 98531217785703672605851654) (lf 15503777959) (lf 3441003))) (node (node (node (lf 13624369291) (lf 133051108442136) (lf 13624369291) (lf 13624369291)) (lf 129205167022219) (lf 62127843434573) (lf 68727597867093)) (node (node (lf 15944596496403) (lf 16912769148) (lf 15944596496403) (lf 15944596496403)) (lf 63225878437907) (lf 12617996333166656798742) (lf 3514795)) (node (node (lf 102815008792731) (lf 128657222615126) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 121510733455517) (lf 3227973)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 1117020815994978472) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 129206509478091) (lf 68727060930637)) (node (node (lf 43433863667727) (lf 138548935098396) (lf 43433863667727) (lf 43433863667727)) (lf 15906218125) (lf 63228026216531) (lf 2039991)) (node (node (lf 87421443301523) (lf 12214640694) (lf 87421443301523) (lf 87421443301523)) (lf 12685090997) (lf 14564384981) (lf 3260709)) (node (node (lf 51129237069837) (lf 16643981413) (lf 51129237069837) (lf 51129237069837)) (lf 851282596235411612) (lf 14765719760) (lf 3408215))) (node (node (node (lf 13355786375) (lf 102264245534736) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929608) (lf 7315529805) (lf 1657386792527921200)) (node (node (lf 6420178585566483398790) (lf 136350046027806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96768768655502) (lf 1089990970954113170) (lf 2072701)) (node (node (lf 7896026205551489900678) (lf 12483166266) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12282388631) (lf 50033349713947) (lf 3506479)) (node (node (lf 1288081172555022350) (lf 136355683172466) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 1745097) (lf 1908965) (lf 3162467))) (node (node (node (lf 2885787659) (lf 95667712540696) (lf 2885787659) (lf 2885787659)) (lf 58827831894059) (lf 12322848423588720590862) (lf 134706483585203)) (node (node (lf 5570256915) (lf 1876131) (lf 5570256915) (lf 5570256915)) (lf 97318524493969) (lf 1761367) (lf 3162371)) (node (node (lf 32437539397651) (lf 13825253454) (lf 32437539397651) (lf 32437539397651)) (lf 1414163272303001626) (lf 68725718605909) (lf 3522875)) (node (lf 86871888822416) (lf 113812943986823) (lf 62129454243913) (lf 3178861))) (node (node (node (lf 42333143965709) (lf 10469269532) (lf 42333143965709) (lf 42333143965709)) (lf 8633913990596238000266) (lf 62127843434513) (lf 112434676557187076642734132)) (node (node (lf 86321931657363) (lf 113261375242286) (lf 86321931657363) (lf 86321931657363)) (lf 133603213615283) (lf 14564384967) (lf 3457297)) (node (node (lf 102814874558603) (lf 138552827412566) (lf 102814874558603) (lf 102814874558603)) (lf 8389107771) (lf 14832803997) (lf 3162439)) (node (lf 1417385) (lf 14564335817) (lf 1630362445917470762) (lf 3277173)))) (node (node (node (node (lf 89070240874630) (lf 3408255) (lf 89070240874630) (lf 89070240874630)) (lf 127004935774343) (lf 120410416439435) (lf 110016824868412175078228012)) (node (node (lf 96216999387271) (lf 100066161770526) (lf 96216999387271) (lf 96216999387271)) (lf 26941189316623) (lf 102158438020455122562727954) (lf 1892567)) (node (node (lf 100615985504407) (lf 12214730806) (lf 100615985504407) (lf 100615985504407)) (lf 16443220149) (lf 14564384921) (lf 3211559)) (node (node (lf 12684861595) (lf 128658296356966) (lf 12684861595) (lf 12684861595)) (lf 21475328048) (lf 106994141352965631956762658) (lf 3539287))) (node (node (node (lf 11208417415) (lf 9664503824) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 15906480331) (lf 64329148555347)) (node (node (lf 10035244958226898321416) (lf 12214255651) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 3288719401) (lf 7852433491) (lf 1711436585663037500)) (node (node (lf 48929945346057) (lf 13825065027) (lf 48929945346057) (lf 48929945346057)) (lf 101717107875993) (lf 12765561280206010400794) (lf 3309875)) (node (lf 10671546511) (lf 1876181) (lf 57731273482279) (lf 3408231))) (node (node (node (lf 2885902347) (lf 113259898847256) (lf 2885902347) (lf 2885902347)) (lf 90068884478223274941366282) (lf 114912858267791) (lf 133605898215603)) (node (node (lf 10403111059) (lf 15704809578) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 52232775720983) (lf 3260675)) (node (node (lf 32437673615379) (lf 13825343566) (lf 32437673615379) (lf 32437673615379)) (lf 103916399648923) (lf 68725718605853) (lf 3408193)) (node (lf 417827) (lf 127007486173319) (lf 57731273269289) (lf 3285391))) (node (node (node (lf 17043571204107) (lf 102265050841116) (lf 17043571204107) (lf 17043571204107)) (lf 7315234859) (lf 14027448525) (lf 139104664576181)) (node (node (lf 17044108140563) (lf 15369355310) (lf 17044108140563) (lf 17044108140563)) (lf 6863008549520194945170) (lf 14430036119) (lf 3522841)) (node (node (lf 120407194820755) (lf 128657491050586) (lf 120407194820755) (lf 120407194820755)) (lf 8389107765) (lf 9298154428528259072156) (lf 3342667)) (node (lf 1876141) (lf 8560262142083443769480) (lf 130307900334251) (lf 3375481)))) (node (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (lf 8486322024707362447522) (lf 1053955576194228362) (lf 139104127393965)) (node (node (lf 113811198713999) (lf 117658348077086) (lf 113811198713999) (lf 113811198713999)) (lf 1360112928808026126) (lf 133605361361107) (lf 2039929)) (node (node (lf 118208171532435) (lf 12482797626) (lf 118208171532435) (lf 118208171532435)) (lf 30239992635415) (lf 16711885001) (lf 3244331)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 2621488) (lf 1089997568963535010) (lf 3359067))) (node (node (node (lf 13745036271623) (lf 9664593936) (lf 13745036271623) (lf 13745036271623)) (lf 15637749897) (lf 15906611405) (lf 1666395641519816786)) (node (node (lf 14027202705) (lf 1335363) (lf 14027202705) (lf 14027202705)) (lf 62125695688721) (lf 14832804051) (lf 139104664395965)) (node (node (lf 10268893321) (lf 15435874371) (lf 10268893321) (lf 10268893321)) (lf 1116994424628740248) (lf 121510733373595) (lf 3424567)) (node (lf 1302685) (lf 56630687948871) (lf 1612345848116068390) (lf 3539303))) (node (node (node (lf 10403045515) (lf 15369175064) (lf 10403045515) (lf 10403045515)) (lf 129205167038635) (lf 114363102478478) (lf 66528306159701)) (node (node (lf 14161240211) (lf 16241680498) (lf 14161240211) (lf 14161240211)) (lf 63225475784723) (lf 47834326425623) (lf 3350935)) (node (node (lf 50031738740763) (lf 119861129461846) (lf 50031738740763) (lf 50031738740763)) (lf 103366643826858) (lf 14832853197) (lf 3522881)) (node (lf 1466531) (lf 5973286983) (lf 128108608430249) (lf 3457393))) (node (node (node (lf 43432789811215) (lf 119857237147676) (lf 43432789811215) (lf 43432789811215)) (lf 7315234829) (lf 14027448465) (lf 139104664330421)) (node (node (lf 47830836387863) (lf 133052584837166) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 48934106603545) (lf 3408159)) (node (node (lf 120409073868947) (lf 138553095848026) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810909) (lf 6376054863) (lf 3457359)) (node (lf 30239724216359) (lf 58829979623499) (lf 129758144512170) (lf 3473785))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3391869) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003266567) (lf 99739700883462732043010058) (lf 62129722712141)) (node (node (lf 25840603750407) (lf 10469900316) (lf 25840603750407) (lf 25840603750407)) (lf 12685025453) (lf 50033618231379) (lf 2040051)) (node (node (lf 30238650327047) (lf 113261912113206) (lf 30238650327047) (lf 30238650327047)) (lf 12685058227) (lf 66526426767385) (lf 3178789)) (node (node (lf 8043618172539877081226) (lf 1876080) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 103916399599773) (lf 1810649) (lf 3277139))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (lf 7046766631) (lf 6241755211) (lf 62129722695729)) (node (node (lf 113810124955783) (lf 128653464518686) (lf 113810124955783) (lf 113810124955783)) (lf 96768768688294) (lf 981902380739747986) (lf 206716307046488)) (node (node (lf 7895918115861830975622) (lf 15369453626) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416639155) (lf 52233044189267) (lf 3408175)) (node (node (lf 1288046537603203086) (lf 16241279088) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 811075) (lf 893029) (lf 3211615))) (node (node (node (lf 900812294115631238) (lf 86871619387416) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827026571307) (lf 12322848423588720623686) (lf 16443662547)) (node (node (lf 3422740499) (lf 14630469667) (lf 3422740499) (lf 3422740499)) (lf 7583703057) (lf 16443482325) (lf 139104060407996)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 33539064422427) (lf 120960977551514) (lf 3391803)) (node (lf 1286297) (lf 98531217821732469624815622) (lf 1044962122311188646) (lf 3457387))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 6862972516324592599178) (lf 44535523155985) (lf 68727597867061)) (node (node (lf 46732801122323) (lf 100067235512366) (lf 46732801122323) (lf 46732801122323)) (lf 92487031319405306755432466) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 120407194837147) (lf 14362214486) (lf 120407194837147) (lf 120407194837147)) (lf 4094124085) (lf 139103053766861) (lf 3260741)) (node (lf 1384611) (lf 14564270279) (lf 1925227) (lf 3424627)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (lf 100617059377319) (lf 113813212455051) (lf 68727060930605)) (node (node (lf 81605370723237347941498886) (lf 10603487262) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1433647) (lf 50033618214931) (lf 1990887)) (node (node (lf 100615582834835) (lf 15369420854) (lf 100615582834835) (lf 100615582834835)) (lf 12416622741) (lf 119311441764505) (lf 3309861)) (node (node (lf 10478020865789331144716) (lf 16644874360) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1135011022429913244) (lf 1859683) (lf 3424599))) (node (node (node (lf 10134610055) (lf 113259361976336) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 7315628109) (lf 1657386792527724592)) (node (node (lf 7600842263877932630150) (lf 138549069316126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96218677297294) (lf 1744981) (lf 68727329366109)) (node (node (lf 7896026205551422750854) (lf 133053390143546) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282290327) (lf 12765570287955625001034) (lf 3522863)) (node (node (lf 10551960965571011592206) (lf 138554706460786) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1876169) (lf 1941733) (lf 3309923))) (node (node (node (lf 1812062219) (lf 100065759117336) (lf 1812062219) (lf 1812062219)) (lf 58827026554891) (lf 12322848423038629232654) (lf 16309313747)) (node (node (lf 5570453523) (lf 15435874339) (lf 5570453523) (lf 5570453523)) (lf 97318457409680) (lf 52232775721043) (lf 3187075)) (node (node (lf 32437539397643) (lf 15369617486) (lf 32437539397643) (lf 32437539397643)) (lf 1414163272302936090) (lf 51133398294557) (lf 3277117)) (node (lf 1335331) (lf 118210990497927) (lf 62129454243881) (lf 3244397))) (node (node (node (lf 918828891648401546) (lf 10940022812) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288703019) (lf 62127843418129) (lf 139104933028083)) (node (node (lf 117108257235091) (lf 117659421818926) (lf 117108257235091) (lf 117108257235091)) (lf 102816619585683) (lf 119311441649815) (lf 3522833)) (node (node (lf 120407060603019) (lf 14630559834) (lf 120407060603019) (lf 120407060603019)) (lf 68723570860085) (lf 16980353229) (lf 3211591)) (node (lf 1482921) (lf 15638077641) (lf 1630362445917274154) (lf 3309941)))) (node (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 129206509461643) (lf 110016824881924623227781164)) (node (node (lf 113809185431687) (lf 102265185058846) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899417126) (lf 120410953392339) (lf 1892535)) (node (node (lf 100615582834823) (lf 133053121708086) (lf 100615582834823) (lf 100615582834823)) (lf 16443154581) (lf 119311441666201) (lf 3309863)) (node (node (lf 14832345243) (lf 15435956326) (lf 14832345243) (lf 14832345243)) (lf 21475328048) (lf 106994141370980030466244642) (lf 3211609))) (node (node (node (lf 13355901063) (lf 15369109520) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 13758980237) (lf 64329148555315)) (node (node (lf 10035389073414974177288) (lf 12215148598) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 62125695688745) (lf 7852466261) (lf 1711436585662906428)) (node (node (lf 1261056275853262868) (lf 14362001475) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 136901614280857) (lf 12765570287405265141786) (lf 3391797)) (node (lf 87421577519247) (lf 125358554317000) (lf 57731273252903) (lf 3424615))) (node (node (node (lf 5033385995) (lf 117657945423896) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 113813078204559) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 917539) (lf 12013723795) (lf 12013723795)) (lf 63225610018867) (lf 48934106488855) (lf 3285391)) (node (node (lf 50029859659795) (lf 133054732320846) (lf 50029859659795) (lf 50029859659795)) (lf 103916399583387) (lf 68725718556701) (lf 3440961)) (node (lf 811043) (lf 1035941177416278150) (lf 66528037642313) (lf 3375473))) (node (node (node (lf 25839664226315) (lf 10469531676) (lf 25839664226315) (lf 25839664226315)) (lf 4094042157) (lf 114912858316945) (lf 134706483601589)) (node (node (lf 30238247673875) (lf 126455514972206) (lf 30238247673875) (lf 30238247673875)) (lf 8929061901273753084066) (lf 972895731106496662) (lf 3244315)) (node (node (lf 102815008776331) (lf 14630649946) (lf 102815008776331) (lf 102815008776331)) (lf 4094009373) (lf 6376087639) (lf 3359055)) (node (lf 1876149) (lf 1663051) (lf 130307900137643) (lf 3408249)))) (node (node (node (node (lf 4764852231) (lf 83572547584016) (lf 4764852231) (lf 4764852231)) (lf 8486322021408760414342) (lf 1053962173263995018) (lf 1135037413930598604)) (node (node (lf 96217938911371) (lf 119857371365406) (lf 96217938911371) (lf 96217938911371)) (lf 97318524510375) (lf 120410819158163) (lf 66528306077785)) (node (node (lf 100615985488007) (lf 113262180548666) (lf 100615985488007) (lf 100615985488007)) (lf 170427993702438) (lf 14564270233) (lf 3309867)) (node (node (lf 17044242358287) (lf 15704391786) (lf 17044242358287) (lf 17044242358287)) (lf 21475328048) (lf 1089999767986790562) (lf 3391835))) (node (node (node (lf 22541129293831) (lf 133050571571216) (lf 22541129293831) (lf 22541129293831)) (lf 8560118009301034123400) (lf 15906480269) (lf 1666395641519816754)) (node (node (lf 7674638247921714299016) (lf 13825064995) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288702993) (lf 16443416787) (lf 139104127525053)) (node (node (lf 12416393367) (lf 15704342595) (lf 12416393367) (lf 12416393367)) (lf 1116994424628641944) (lf 120410684874907) (lf 3473719)) (node (lf 10671562897) (lf 47834057990151) (lf 1612345298024710182) (lf 3309929))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 102816082649227) (lf 114363102445710) (lf 66528306159669)) (node (node (lf 14161436819) (lf 16643981347) (lf 14161436819) (lf 14161436819)) (lf 32439284424723) (lf 12617996333166656897094) (lf 3416479)) (node (node (lf 85232590957988797898440714) (lf 14362124374) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103366643826842) (lf 16980353243) (lf 3547567)) (node (lf 1859747) (lf 7047028807) (lf 1117020816129425608) (lf 3482023))) (node (node (node (lf 43433863553039) (lf 10469810204) (lf 43433863553039) (lf 43433863553039)) (lf 90673421238059478307651596) (lf 14027432081) (lf 9298276040563618513076)) (node (node (lf 30238247673863) (lf 136351119769646) (lf 30238247673863) (lf 30238247673863)) (lf 4094074931) (lf 66526426882121) (lf 3440927)) (node (node (lf 120409073868939) (lf 15435874405) (lf 120409073868939) (lf 120409073868939)) (lf 68723570745373) (lf 6376054815) (lf 3490127)) (node (lf 56628003282983) (lf 58829979639883) (lf 129758144315562) (lf 3539321))))) (node (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 99740291233316286277107722) (lf 62129722712109)) (node (node (lf 43432789794823) (lf 133051376877596) (lf 43432789794823) (lf 43432789794823)) (lf 15906250925) (lf 63228026200147) (lf 2040039)) (node (node (lf 47830836371463) (lf 117659958689846) (lf 47830836371463) (lf 47830836371463)) (lf 12148170901) (lf 12691760790363645214744) (lf 3195173)) (node (node (lf 1286173) (lf 16241279077) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 1810641) (lf 3342675))) (node (node (node (lf 10134560903) (lf 95667175669776) (lf 10134560903) (lf 10134560903)) (lf 3288670217) (lf 7315497035) (lf 62129722499121)) (node (node (lf 113811198697607) (lf 10604118046) (lf 113811198697607) (lf 113811198697607)) (lf 792729753094504590) (lf 1089988771796639890) (lf 16712114393)) (node (node (lf 7896026205551489900690) (lf 126456320278586) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 100617327796375) (lf 52232909905995) (lf 3440943)) (node (node (lf 1288081172555055126) (lf 16643981424) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 11953940565911115726914) (lf 958565) (lf 3318163))) (node (node (node (lf 900812294652559497) (lf 10200834072) (lf 900812294652559497) (lf 900812294652559497)) (lf 58827831877675) (lf 12322785372643846045710) (lf 16443662515)) (node (node (lf 5570224147) (lf 14631067738) (lf 5570224147) (lf 5570224147)) (lf 91882494582086001678942224) (lf 14832803989) (lf 1139544861982818492)) (node (node (lf 32437673631771) (lf 117661569302606) (lf 32437673631771) (lf 32437673631771)) (lf 32439015923739) (lf 120410617757850) (lf 3440955)) (node (lf 1286289) (lf 118211393167559) (lf 1908841) (lf 3506539))) (node (node (node (lf 15944059559947) (lf 138548666662936) (lf 15944059559947) (lf 15944059559947)) (lf 8633913991695816810658) (lf 62127843434569) (lf 66528305913909)) (node (node (lf 29139004497941) (lf 102266258800686) (lf 29139004497941) (lf 29139004497941)) (lf 102816619602099) (lf 119311441748167) (lf 3383707)) (node (node (lf 102814874558611) (lf 133055269191766) (lf 102814874558611) (lf 102814874558611)) (lf 4094124077) (lf 139103053766813) (lf 3293509)) (node (lf 1417379) (lf 15638012103) (lf 59930565173291) (lf 3473779)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (lf 96218610196615) (lf 129207314784459) (lf 62129722466349)) (node (node (lf 96216999387275) (lf 10940039198) (lf 96216999387275) (lf 96216999387275)) (lf 26941189349415) (lf 63228026183699) (lf 1990871)) (node (node (lf 118207768879251) (lf 126456051843126) (lf 118207768879251) (lf 118207768879251)) (lf 16443187381) (lf 14564384969) (lf 3326245)) (node (node (lf 10478164998020038606868) (lf 16912449637) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1135011022429847708) (lf 63229100089443) (lf 3473751))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 14027432139) (lf 1657386792259289136)) (node (node (lf 1187857) (lf 11677319203) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 5973385299) (lf 68727329366077)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3211569)) (node (node (lf 10671579287) (lf 138555109113976) (lf 10671579287) (lf 10671579287)) (lf 1745101) (lf 2007269) (lf 3342691))) (node (node (node (lf 2885804043) (lf 102264782405656) (lf 2885804043) (lf 2885804043)) (lf 58827831861259) (lf 114912858300615) (lf 16309313715)) (node (node (lf 10403094675) (lf 15436374118) (lf 10403094675) (lf 10403094675)) (lf 97318323159184) (lf 48934106587207) (lf 3195139)) (node (node (lf 50029725442059) (lf 126457662455886) (lf 50029725442059) (lf 50029725442059)) (lf 1414162721943142426) (lf 68725718605901) (lf 3350935)) (node (lf 319523) (lf 127008023109831) (lf 66527500755017) (lf 3309933))) (node (node (node (lf 918828892453707914) (lf 95667980976156) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 62127843385361) (lf 136905641320661)) (node (node (lf 117108525703317) (lf 119858445107246) (lf 117108525703317) (lf 117108525703317)) (lf 133603213631667) (lf 118211661586583) (lf 3424537)) (node (node (lf 120409073885339) (lf 15369715802) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 14832738461) (lf 3342663)) (node (lf 1876137) (lf 14027399305) (lf 1630361895557480490) (lf 3342709)))) (node (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (lf 127005875364007) (lf 129207314768011) (lf 139104127639757)) (node (node (lf 96217938927759) (lf 10603749406) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899417102) (lf 133605092925651) (lf 1761463)) (node (node (lf 118207768879239) (lf 136351656640566) (lf 118207768879239) (lf 118207768879239)) (lf 9002857885867424759956) (lf 16711885013) (lf 3424553)) (node (node (lf 14832607389) (lf 133056342933606) (lf 14832607389) (lf 14832607389)) (lf 2621500) (lf 133606435250403) (lf 3277145))) (node (node (node (lf 13356032135) (lf 126453501706256) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 14832771277) (lf 64329148424243)) (node (node (lf 10035389090457605734408) (lf 12482723875) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3288719377) (lf 7852499029) (lf 1711436585126035516)) (node (node (lf 1261056275853262856) (lf 14630469699) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 136901614182553) (lf 121510733439179) (lf 3359031)) (node (lf 87421510402190) (lf 1630279) (lf 1612345848116297798) (lf 3457383))) (node (node (node (lf 5033517067) (lf 119856968712216) (lf 5033517067) (lf 5033517067)) (lf 96218878664843) (lf 114363102478534) (lf 2007157)) (node (node (lf 14161207443) (lf 1335408) (lf 14161207443) (lf 14161207443)) (lf 32439150206995) (lf 52232641470535) (lf 3293443)) (node (node (lf 32437673615371) (lf 136353267253326) (lf 32437673615371) (lf 32437673615371)) (lf 102816351084699) (lf 68725718491165) (lf 3473729)) (node (lf 1368227) (lf 1035945575462789254) (lf 66528037642281) (lf 3408241))) (node (node (node (lf 17043571204103) (lf 113260167282716) (lf 17043571204103) (lf 17043571204103)) (lf 7315267629) (lf 14027448521) (lf 139104933028053)) (node (node (lf 17044108140551) (lf 128654538260526) (lf 17044108140551) (lf 17044108140551)) (lf 8929043885775664726162) (lf 1777753) (lf 3391773)) (node (node (lf 120407194820747) (lf 133055537627226) (lf 120407194820747) (lf 120407194820747)) (lf 8389107757) (lf 6376087631) (lf 3408207)) (node (lf 1026919682631073954) (lf 50033081294923) (lf 129207851638955) (lf 3424633)))) (node (node (node (node (lf 2617434119) (lf 85771570872336) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 1053962173398212746) (lf 1067481769849749676)) (node (node (lf 113810124955787) (lf 10604027934) (lf 113810124955787) (lf 113810124955787)) (lf 97318524510351) (lf 133605361377491) (lf 1693419988130267224)) (node (node (lf 118208171532423) (lf 117660227125306) (lf 118208171532423) (lf 118208171532423)) (lf 170427993702422) (lf 16711884953) (lf 3326251)) (node (node (lf 52228882915351) (lf 133056611369066) (lf 52228882915351) (lf 52228882915351)) (lf 581699) (lf 1876069) (lf 3473755))) (node (node (node (lf 22541666230281) (lf 136349106503696) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 1695823) (lf 1666395641519685682)) (node (node (lf 1204243) (lf 13825761358) (lf 1204243) (lf 1204243)) (lf 7583703085) (lf 14295916693) (lf 139104597410012)) (node (node (lf 10268876937) (lf 917571) (lf 10268876937) (lf 10268876937)) (lf 1531963) (lf 120960977617098) (lf 3506487)) (node (lf 1302681) (lf 56630687883271) (lf 15504007367) (lf 3359083))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 129205167055019) (lf 113813011087502) (lf 68727329415253)) (node (node (lf 7748434236364146507923) (lf 16644333688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878470707) (lf 12617996333166656897046) (lf 3449251)) (node (node (lf 87421711769747) (lf 15369683030) (lf 87421711769747) (lf 87421711769747)) (lf 103366643761306) (lf 14832853149) (lf 3178821)) (node (lf 368681) (lf 5973352521) (lf 1117020816129425576) (lf 3539313))) (node (node (node (lf 25840603750411) (lf 15369207836) (lf 25840603750411) (lf 25840603750411)) (lf 11879686315) (lf 14027399313) (lf 9150688575524852891828)) (node (node (lf 47832447000599) (lf 138550143057966) (lf 47832447000599) (lf 47832447000599)) (lf 4094074901) (lf 48934106505241) (lf 3473695)) (node (node (lf 6862900449933387776138) (lf 15436914790) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 95509714816837451367415836) (lf 6375989279) (lf 3539279)) (node (lf 56628540153895) (lf 50033081278475) (lf 129207784521898) (lf 3187075))))) (node (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 120410416455883) (lf 68726792478765)) (node (node (lf 43433863536647) (lf 136349911810076) (lf 43433863536647) (lf 43433863536647)) (lf 15906349229) (lf 63227623530515) (lf 2040023)) (node (node (lf 47832447049751) (lf 119858981978166) (lf 47832447049751) (lf 47832447049751)) (lf 16443154611) (lf 12691900403601361141784) (lf 3227941)) (node (node (lf 51129237069845) (lf 16242221170) (lf 51129237069845) (lf 51129237069845)) (lf 139100906021021) (lf 1777873) (lf 3359063))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 6241787981) (lf 1657386792527921232)) (node (node (lf 113811198828687) (lf 133051511095326) (lf 113811198828687) (lf 113811198828687)) (lf 96768768688270) (lf 1089990970819895442) (lf 1121530463204868280)) (node (node (lf 7896026202252887867526) (lf 128655343566906) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12282388647) (lf 52232909905947) (lf 3457327)) (node (node (lf 1288081172555055118) (lf 16912449648) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 1679561) (lf 1876195) (lf 3514795))) (node (node (node (lf 1138699) (lf 10939990040) (lf 1138699) (lf 1138699)) (lf 32438747488267) (lf 12322848423588720623630) (lf 134706483716307)) (node (node (lf 3422773267) (lf 1876003) (lf 3422773267) (lf 3422773267)) (lf 97318524526737) (lf 9003002018649834406036) (lf 3129438)) (node (node (lf 50029859676187) (lf 119860592590926) (lf 50029859676187) (lf 50029859676187)) (lf 1414163272303001642) (lf 1810525) (lf 3506491)) (node (lf 1253521) (lf 127007486189767) (lf 66528037642343) (lf 3539307))) (node (node (node (lf 24740957921293) (lf 86871887822876) (lf 24740957921293) (lf 24740957921293)) (lf 8633859947400709554314) (lf 44535523123217) (lf 112434676543674628493180980)) (node (node (lf 46731190542357) (lf 11677491246) (lf 46731190542357) (lf 46731190542357)) (lf 102816485367955) (lf 14564384979) (lf 3244303)) (node (node (lf 120407060603027) (lf 136353804124246) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 16980353237) (lf 3342661)) (node (lf 1482915) (lf 13490512009) (lf 1630362445917470794) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 129207314800843) (lf 110016382146554406048989228)) (node (node (lf 113809185431691) (lf 95668115193886) (lf 113809185431691) (lf 113809185431691)) (lf 26941189349391) (lf 102157552558725185994768402) (lf 1990839)) (node (node (lf 87421443301511) (lf 128655075131446) (lf 87421443301511) (lf 87421443301511)) (lf 12685058197) (lf 16711885015) (lf 3162407)) (node (node (lf 10478164998020038606860) (lf 16913309820) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1135011022027194524) (lf 106993846205060452603936802) (lf 3490135))) (node (node (node (lf 13355835527) (lf 119856431841296) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 14832738507) (lf 1990771)) (node (node (lf 44531361898505) (lf 11678277678) (lf 44531361898505) (lf 44531361898505)) (lf 3288719405) (lf 6241820755) (lf 1711436585663037532)) (node (node (lf 13745439023113) (lf 138550948364346) (lf 13745439023113) (lf 13745439023113)) (lf 101717107974297) (lf 12765570287955624935450) (lf 3277107)) (node (lf 10671579279) (lf 1876173) (lf 1892455) (lf 3359079))) (node (node (node (lf 5033287691) (lf 10201096216) (lf 5033287691) (lf 5033287691)) (lf 90067113590792198824411146) (lf 114912858300559) (lf 16309182643)) (node (node (lf 12013707411) (lf 15704342563) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 52232775721031) (lf 3227907)) (node (node (lf 50031738724379) (lf 128656685744206) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648939) (lf 51133398229021) (lf 3375425)) (node (lf 352291) (lf 118211393151111) (lf 66527500754985) (lf 3342701))) (node (node (node (lf 1171471) (lf 100066027552796) (lf 1171471) (lf 1171471)) (lf 3020251149) (lf 12396576851988690042896) (lf 139104664576213)) (node (node (lf 1237015) (lf 11677769774) (lf 1237015) (lf 1237015)) (lf 133603213598867) (lf 14430134423) (lf 3490073)) (node (node (lf 102815008776339) (lf 126458467762266) (lf 102815008776339) (lf 102815008776339)) (lf 4094074909) (lf 16980353181) (lf 3244363)) (node (lf 1482925) (lf 15638143177) (lf 130307900334283) (lf 3252619)))) (node (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (lf 127005338427527) (lf 981897982156300426) (lf 139104127639725)) (node (node (lf 113810124972175) (lf 113260301500446) (lf 113810124972175) (lf 113810124972175)) (lf 1360113478899384334) (lf 118211795902611) (lf 1117025763931635894)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 14564368537) (lf 3162411)) (node (node (lf 8117414155484147122316) (lf 136354877866086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 21475328048) (lf 1053968771944571042) (lf 3342681))) (node (node (node (lf 7305658333200028598407) (lf 128652524994576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637815465) (lf 15906513101) (lf 63228563054643)) (node (node (lf 9731956873) (lf 12483584058) (lf 9731956873) (lf 9731956873)) (lf 7583703087) (lf 14564368595) (lf 139104664527037)) (node (node (lf 10268893333) (lf 1876035) (lf 10268893333) (lf 10268893333)) (lf 833265998702641304) (lf 121510733439131) (lf 3408183)) (node (lf 10671595673) (lf 47834058006599) (lf 1612345848116297766) (lf 3506535))) (node (node (node (lf 13624254603) (lf 10201374744) (lf 13624254603) (lf 13624254603)) (lf 129204361732267) (lf 936862535504150670) (lf 68727597867123)) (node (node (lf 12013756563) (lf 16241279011) (lf 12013756563) (lf 12013756563)) (lf 63225878454323) (lf 52232641470487) (lf 3326211)) (node (node (lf 50029859659787) (lf 138552290541646) (lf 50029859659787) (lf 50029859659787)) (lf 846779546229620890) (lf 14832853205) (lf 3506497)) (node (lf 1400995) (lf 1646665) (lf 108807751488355205353373736) (lf 3441009))) (node (node (node (lf 25840603766799) (lf 117658213859356) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 114912858284177) (lf 139104933028021)) (node (node (lf 30238650343447) (lf 11677859886) (lf 30238650343447) (lf 30238650343447)) (lf 8929061900174174208146) (lf 66526426882133) (lf 3359007)) (node (node (lf 120409073901723) (lf 136354072559706) (lf 120409073901723) (lf 120409073901723)) (lf 8389107741) (lf 6376087583) (lf 3440975)) (node (lf 1368103) (lf 58829174317131) (lf 129758144512202) (lf 3449251)))) (node (node (node (node (lf 4764917767) (lf 86871082516496) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 1679437) (lf 1135037413527748780)) (node (node (lf 113811198697611) (lf 15369224222) (lf 113811198697611) (lf 113811198697611)) (lf 96218744414351) (lf 120410953375891) (lf 206716307144808)) (node (node (lf 118209782210711) (lf 119859250413626) (lf 118209782210711) (lf 118209782210711)) (lf 170427993604118) (lf 9150562459341049888920) (lf 3391789)) (node (node (lf 52228882915343) (lf 136355146301546) (lf 52228882915343) (lf 52228882915343)) (lf 614467) (lf 827491) (lf 3490139))) (node (node (node (lf 40133852274697) (lf 138548129792016) (lf 40133852274697) (lf 40133852274697)) (lf 32438747504683) (lf 43435743043599) (lf 1666395090623021106)) (node (node (lf 1812111379) (lf 14362001443) (lf 1812111379) (lf 1812111379)) (lf 3288670225) (lf 14832836821) (lf 139104597409980)) (node (node (lf 12416393365) (lf 16241279043) (lf 12416393365) (lf 12416393365)) (lf 33539064487979) (lf 990912328639266970) (lf 3522871)) (node (lf 1302673) (lf 98530627489893313900199942) (lf 15504007335) (lf 3391851))) (node (node (node (lf 11476885643) (lf 10201464856) (lf 11476885643) (lf 11476885643)) (lf 129204361715851) (lf 1712209) (lf 68727329415221)) (node (node (lf 1220629) (lf 16912449571) (lf 1220629) (lf 1220629)) (lf 63225610002451) (lf 12617969311018801217558) (lf 3482023)) (node (node (lf 87421711769739) (lf 126458199326806) (lf 87421711769739) (lf 87421711769739)) (lf 102816283967642) (lf 139103053766869) (lf 3195205)) (node (lf 434221) (lf 7047028745) (lf 1049465172316979368) (lf 3359091))) (node (node (node (lf 43432789794827) (lf 126454307012636) (lf 43432789794827) (lf 43432789794827)) (lf 12684992683) (lf 941365585509941392) (lf 9298262528114529304756)) (node (node (lf 30238650327059) (lf 102266795671606) (lf 30238650327059) (lf 30238650327059)) (lf 11363716799950764785684) (lf 66526426882073) (lf 3490079)) (node (node (lf 8043492070650799079562) (lf 15705350250) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 103916399665309) (lf 12913148743045081579550) (lf 3244369)) (node (lf 30239724199943) (lf 58829174300683) (lf 1941613) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2092308c5a30c21 0x16d24d7c2c3056e 0x16da4d8c39d0746 0xeca4d9c1cd03a6) (w 0xf8422c43e987d2 0x26bc31649b588ba 0x26e640787ae936f 0x203c37b49bb8e9e)) (q (w 0x6944dfc74f137b 0x270e407874e9383 0x6924e2c9bf072d 0x1b8c3ac49c782b2) (w 0x1d5a4e4c3990eb3 0x1d5e37f83990dc2 0x1d4c4e5c7f70fe9 0x1f5a4e7c69f139b))) (q (q (w 0x274e3fa89d18fee 0xeca4eac2c30731 0x203c39045138a26 0x2766161862c93af) (w 0x1b1a4edc5c70d39 0x277e37089dd902e 0x278e0d489e18dfe 0x2796372880d0d8d)) (q (w 0x203c3f849e78fe2 0x27ae4dc87f093d3 0x27b62e389db0b6a 0x1c2a4f7c80f0e81) (w 0xe940f087650f4a 0x27ce4f386a093e3 0x16ec4fac6df0f69 0x279e4f389da93ef)))) (q (q (q (w 0x1c824fcc7f10d3d 0x27a439a47219386 0x27ee207853c93d3 0xfa622d842d07d1) (w 0xeca4fec80f0fa5 0x1c02239c47308ee 0x97415544778dc6 0x27fe10082928e03)) (q (w 0xe62500c23d06b9 0x1b8c40c4a03856e 0xd9c4414a058d8e 0x28261da845a940f) (w 0x282e1ca836710f1 0x1172506c159034d 0x171c4db43e987d2 0x28461248294941f))) (q (q (w 0x284e0ec82ef0021 0x6d250ac47908b5 0xda41c94a17823e 0x1a8c4e986289433) (w 0x287630085c71437 0x287e13f82810d7d 0x2202510c9ef0e9d 0x288e43c8875081e)) (q (w 0x6a2512c7ef0ec1 0x42513c397137e 0x29c4814a299182 0x26c0084a2b91c6) (w 0x2002516c8e111fa 0x1f6c3bc4a2f8dca 0x1dee3d3877a9463 0x1d42519c6dd0e71))))) (q (q (q (q (w 0xe5c51ac803100a 0x28e62b9889a946f 0x1d1a3ccc80f0f31 0x20143a147478dc2) (w 0x1e7a51dc6f90e87 0x231400847478e8e 0x25e42b98968918b 0x28fe4708010947b)) (q (w 0xeca45bc8b70021 0xf3422a4a4188ea 0x29062ac8a409487 0x1cfa522c8130d8d) (w 0x159c1d94a05940a 0x101c2a14a478ad6 0x142c2894a498ac6 0x23b405389468a17))) (q (q (w 0x15d42bc89588a27 0x293636f87269497 0x2002527c755052e 0x13c422e4a5193ae) (w 0x295623883b294a7 0x295e455857b12d1 0x296644b857b1289 0x29642be85791131)) (q (w 0x24142b9890694b3 0x25742b9896c94b7 0xecc464801094bb 0x5c40ba80109193) (w 0x2986407873494bf 0x1d3a531c9cd0d41 0x299e18f8a6594c2 0xe943c987ff0ebd)))) (q (q (q (w 0x1cf2534c5050f27 0x1bfc18f8a6b8dc2 0x16ac2d686bc94db 0x29c63fb878a94df) (w 0x29d62708a738df6 0x1fc453bc80f0f0d 0x1bde4fe86f694f3 0x68a53dca330df5)) (q (w 0x22cc0084a7d94da 0x29fe3ed88149167 0xa5c393c6c70e4e 0x1cae371872a9503) (w 0x2a0e2708a710eed 0x200a542c5630765 0x1b8437f4a87900a 0x2a2e4e187869513))) (q (q (w 0xa9a546c0a70369 0x1b843944a8f814e 0x1cba370c6ff052e 0x1b4e38482e30da6) (w 0x1bfe4ae88c103e9 0x7d2394c75d0749 0x1c32397c98f11c2 0x150a36cc1e10db2)) (q (w 0x3542a0470d8822 0x23860bb81b49183 0x5dc0b9816f1189 0x2a4e12e82a29523) (w 0x2a560b9809b0369 0x2a5e0b9816f0021 0xe5a54cc25d0bf5 0x203c3b94a9b949e)))))) (q (q (q (q (q (w 0x2a7e402879a953b 0x28c437e4aa18f12 0x68a552c4491547 0x2a940d446e18dc2) (w 0x23aa552c88f11d2 0x2a2553c88f0af6 0x2a622d845500ba 0x2aa644f857b12b9)) (q (w 0x23ac53aca750351 0x15f44474aab911e 0x28e444c4aad91d2 0x15ec2bb89589473) (w 0x104429e4a399472 0x2ac610a82aa955f 0x2ace4ca848912dd 0x2ad61b483671111))) (q (q (w 0x1b1c1cb89c31019 0x21fa55cc377156f 0x24aa55dc92506ce 0x23f255ec88506ce) (w 0x25da55fc86d06ee 0x16e2560c8a90aee 0x15f44aa4ac38b8e 0x15ec4b34ac59152)) (q (w 0x1d5c0d44ac79152 0x2b2e45780109593 0x228a45ec8bd0021 0x2b3e4538acd8b1a) (w 0x27c568c25b054d 0x22840a2887e95a7 0x1e9c40b4ad5924a 0x2b5e36f87d8902f)))) (q (q (q (w 0x2b6613f82870bf5 0x2b6e2d584370c3d 0x1fc456ec80f0f79 0x189c4e986a295bf) (w 0x2b8e1e8845a95c3 0x2b9637287410695 0xce619d81eb0671 0x1ac219dc2b50731)) (q (w 0x293c1cc4ae78bca 0x2ba61008a4f856a 0x2bae1f984810a89 0x1f8a576c48109e5) (w 0x1d163a28aef8fee 0x2bc622e842d0835 0x27f43de4af388b6 0x17a457bc62915eb))) (q (q (w 0x2bee40787de95f3 0x270c3de4afd8e9e 0x10bc20c49c3872a 0x29c57fc5410a8a) (w 0x2c0e175835a9603 0xe52582c3cf006d 0x2c263598b07946a 0x179c585cadd1001)) (q (w 0x2c3e57d87d2961b 0x2c463f088050e6d 0x18ec3598a2f0fbd 0x1172517c2dd06da) (w 0x1fc43514b13879e 0x2c5e57a85ea962b 0x1fd435986dd100d 0x258c34689a29633))))) (q (q (q (q (w 0x20ec346882c9637 0x1a443468994963b 0x257c3458964963f 0x171c5704b21963e) (w 0xc241ad4ae18c02 0x2a1c3f94b238602 0x2c9e34f86af164b 0xe54594ca210691)) (q (w 0x99a596c2dd1657 0x2cbe1ad835f04fe 0x2a5e04e80a3152e 0x1c0c598c7fd0d91) (w 0x92c599c1e10006 0x171434f424b8486 0x2cde32c86a0966b 0x1f8259cc6571151))) (q (q (w 0x127c57f4b3b900a 0x18ec588831c967b 0x1a84268831c9623 0x1b9436d87f10e6e) (w 0x1a8236dc7df0fc2 0x135c265831d13d2 0x259a26bc6db0c7a 0x25a44af86570d0a)) (q (w 0xab41cc46db9642 0x2cfe3a7833a93d3 0x1ec254bc2eb152d 0x259a3d8c7e1100a) (w 0x257a3f0c9970d22 0x1f863f086850d0e 0x259259ccb391155 0x259a5a0c6830d0e)))) (q (q (q (w 0x2d0e5a089a90d1a 0x2d16482868f12c9 0x2d1434a868d1225 0xa543908396968b) (w 0x92415a8369168f 0x1b2c36480029693 0x1b2e16e8b208d93 0x1a4c5a5c3e107a9)) (q (w 0x1044093845d08b2 0x17aa5a6c0050016 0x2a1c3ea47bd8f7a 0x2d365a681b4969f) (w 0x116a3dec6e50f79 0x23040da4b518066 0x5d45a648c182e2 0x2d4e32b863c969b))) (q (q (w 0x2d2e22e8b4b08b1 0xaac154827d04d1 0x2d5e1b0839496ab 0x1b941ad8b598e9e) (w 0xc7c093873501a6 0x2d6e07781f70062 0x2d760ea81d70555 0x28841a54b5596aa)) (q (w 0xda45b0c39516bf 0x8660ea821896c7 0x86458283ed0089 0x24b412488fa808b) (w 0xfb60bb85408433 0x17b2582c0630a89 0x101c22e4b0b9616 0x2d9e16e834c96cb))))))) (q (q (q (q (q (q (w 0x1d225b4c2010531 0x195c35946e38dc6 0x2514343895496d7 0x2dbe07781b496db) (w 0x2dc60ed85a70b31 0x2dce02f80610bf9 0x2dd611e85ff0bf1 0xaac3a0823d0695)) (q (w 0x103c22e47418dca 0x16c02e85fc96ef 0xb7432b84d696f3 0x2df62e38b1496f7) (w 0x1dca5bfc5c70d45 0x1b7c3aa477393fa 0x2e0632a86bc93fb 0x2e0e0fb823d0555))) (q (q (w 0x2caa5c2c0350551 0x9741534b8786ce 0x27f64fe87d89713 0xd843604b8b8732) (w 0x2e1a5c7c655171b 0x246c43a8b9185ba 0x2e563a783989727 0x2e5e34486871209)) (q (w 0x18fa5ccc6bb0bed 0x1a0c2cc4b9b85ba 0x1a4c2cc4b9d8d0a 0x157c5424b9f8d1e) (w 0x6d25d0c53d150b 0x15125d1c53709de 0x19f25d2c179093e 0x299418e4ba78982)))) (q (q (q (w 0x4342794ba9872a 0x17141f8450b8a16 0x2e062ff8b809757 0x19543604bad8c72) (w 0x15025d8c547175f 0x1f6c3e14bb382f2 0x1b0c18886bc8f87 0xa0414282a6976b)) (q (w 0x9fc14182a6976f 0x2eee5db86c31773 0x86a5dec22b054d 0xa9c155822b0062) (w 0x2f0602f82aa977f 0xb741a44bc396aa 0x445ae8aca978b 0x2f262ff86bc978f))) (q (q (w 0x15123dfc8050f7d 0x12925e5c1b509de 0x16345a14bcd8976 0x17fc3614bcf8fc2) (w 0x1fdc3e04bd186c2 0x1f8e31c85ed0fc6 0xd7a5e9c6e3068d 0x130c3614bd582ee)) (q (w 0x1e063fe878097af 0x2f661d2848f0eba 0x29025edc65712ad 0x29c5654a418aae) (w 0x103c2a24bdd8146 0xd7c0eb8b2e97bf 0x23dc15a8838965f 0x2f8e27f86a297c3))))) (q (q (q (q (w 0x2f9614582b717c1 0x1ad25f0c9af17c1 0x8f41af4be78c02 0x28c01881b497d3) (w 0x2fb6300862a97d7 0x11725f7c7f70f65 0x16422c4bf1879a 0x2fd62ac83b297e7)) (q (w 0x11625fbc4bf0765 0x156429e4bf9814e 0x2ff61e2845497f7 0xb325ffc1710369) (w 0x17943144c0183de 0xeca2f2c2930b6e 0xeca601c5090a1a 0x300c2794c058a32))) (q (q (w 0x30262178535180f 0x163437287df0c71 0x302e25c83b28fbf 0x1a82606c55717e9) (w 0x304632b8c0f89fe 0x179a228c4510369 0x29843e94bad975a 0x1c943da85e49827)) (q (w 0x1b9436e86df0fa6 0xc7c39a87390e76 0x179615c82010b8e 0xaaa36ec6550d3d) (w 0x10542a246df84be 0x1ce658686b48e4b 0x295239dc7c30bd5 0x294435a4a5588ea)))) (q (q (q (w 0x29461248601052a 0x28a2586c0a708b9 0x4260ac8c50ae6 0x15d44b64847908e) (w 0x2cc43ae4c179296 0xe4598c3a50006 0x39c070803f807e 0x2cca073c133026a)) (q (w 0x1a0260cc2d105b6 0x25da340c6b90622 0x4260dc9550aea 0x15d448141e383c6) (w 0x15d442a4c1d920e 0x15cc4a24c1f90a2 0x252a610ca4b128e 0x28a2611c95d0af2))) (q (q (w 0xd7a612c8bd0af2 0x130435e4c2785da 0x253c2bc89609853 0x20b42bc882a9857) (w 0x23a42bc88ea985b 0x258c2bc8950985f 0x24742b9891e9863 0x25640a788769867)) (q (w 0x265410088f8986b 0x1cd418e831f05ba 0x1b961cc874f0dca 0x1cd64af857312dd) (w 0x30de475857311d9 0x30e6429857310a9 0x30ee30085510d69 0x30f64b1857312e5)))))) (q (q (q (q (q (w 0xe5a2cbc5a70b2d 0x103c22a4b299652 0x31062ad86c0987f 0xc74532ca650731) (w 0x1b4e36981e09887 0x31162a2842f0a81 0x311e06b835102f9 0x31262bd80f90349)) (q (w 0x2042625c65713e5 0x1b1c2958c4d953e 0x1a343488598989f 0xfd41fe8b308b33) (w 0x314614386bc87eb 0x150429e80610831 0xc7453d81a898a7 0x315e1bb839498ab))) (q (q (w 0x192618386490cf9 0x11fa531ca630729 0xeb41d48589038a 0x316e0bb835a98b3) (w 0xd162f683450c7d 0x179a62ec5f506bd 0x28943bf4c5f8c02 0x2cc2237c46f074a)) (q (w 0xeca3bfc48b0906 0x3012512c51b0a2e 0x51c2974c058a2a 0xc441ac4c6187f6) (w 0x5140d24c63860e 0x2ef65de82aa98cb 0x1b1a5f9c06117e5 0x277c3cf4c679022)))) (q (q (q (w 0x31a630a85f693bf 0x1e3a502ca050639 0x1b1a535c31d14d6 0x31b63ed8c6b902a) (w 0x31c62258c6f8ef2 0x692076c0ed10d9 0x29ec18e4c7393c2 0x278a63bc1a518eb)) (q (w 0x29cc0d44c7980f2 0xd7c4724c7b89ba 0x1b1c40b878e98fb 0x271a63fc4e1102f) (w 0x20146334c8193c2 0x32163578c839006 0x200e40188051021 0x1ed23b3c7670749))) (q (q (w 0x171c2da86c714fe 0x27ac35147b591ee 0x23cc47b85c70b6a 0x29fe04e81b493d7) (w 0x1f62643ca350d69 0x32263138c6d98da 0x1a0c47d88f70b8e 0x30dc1ea845508be)) (q (w 0x322e47985ff0d1a 0x31fa646c7a70f1d 0x200c35a4c7f820e 0x71c41248038d8e) (w 0x203c3e9862708d2 0x323e2e385b50f5e 0x151c2a880ed098d 0xbc4005826281db))))) (q (q (q (q (w 0x291c3608303069e 0x194c2fe82810c3e 0x32442c589ea9923 0x27ae1d688f1115e) (w 0x6d4649c1bd024d 0x325e0de8848992b 0x1e9c3c784e101fa 0xee463f888f13ba)) (q (w 0x23a434688eb0aea 0x238c47988ed1916 0x41c5524c998d1e 0x117c412888f00f2) (w 0x23a42c481c7037a 0x32442c58c8e954b 0x17fc47888af11ee 0x1b8c40c4c8f875a))) (q (q (w 0x323a64dc6c7069a 0x13fc4248aa50986 0x1a3c4718c9909ea 0x23ac1dc868311f6) (w 0x322c47485750d1a 0x14f2645c8f311da 0x322e6458c998aae 0x32764ed89d30c4d)) (q (w 0x117c47988f70b8e 0x1a0c47d85ff0b12 0x327e26184c10caa 0x2afc62b8551190d) (w 0x13fc42481c310da 0x17fc33788fd193e 0x1a0c47d868d11d6 0x1d6462b4c9f91da)))) (q (q (q (w 0x1cfe3ad873e9943 0x31fc2708b6f111d 0x104c02e88e90772 0x3f45024b6f96e6) (w 0x1ad41b6886c9947 0x329626385470ad2 0x239465188490a2e 0x2dbc0088a13019e)) (q (w 0x203c3fb88010f16 0x22bc363880d1026 0xb3c34688eb11c6 0x2dbe479868f0ca6) (w 0x1624653c45f0c4d 0x212440785170fa6 0x238c3638ca3101a 0x23f452388f70b8e))) (q (q (w 0x23cc2ff88f116de 0x1a0c47d88eb0d1e 0x194c167868d186e 0x2dbe64585ef193e) (w 0x21b40de8147111d 0x2a942a385690a5e 0x2392654c8e90772 0x4450980cf194a)) (q (w 0x20043cd8ca90826 0x2034408880f100a 0x32961f988af0d8e 0x71c0fa82cb0475) (w 0x176c181813d027e 0x291c30b86c1098e 0x13fc4248ca511fa 0x327c3298b6f09ea)))))))) (q (q (q (q (q (q (q (w 0x17fc47888ed186e 0x238c64585ef11e6 0x23ac457868f043a 0x4f634188fb0d1a) (w 0x22bc52f8c7f111d 0x23941b68802827f 0x130c43686531426 0x212210ec5470ac2)) (q (w 0xb2e27a84ff154a 0x23ac10e8541027e 0x194a09fcc2f11f6 0x157c337854101ae) (w 0x441dc813f11fa 0x4f4207841511d2 0x1a3434188e311d6 0x22bc64585ef0d1e))) (q (q (w 0x115209ec8f30bfe 0x2812017c459005e 0x3f4541413f820e 0x117c424844309fe) (w 0x30bc1dc8589154a 0x14f41f9840f11d2 0x23cc26084c3193e 0x1a34475868f11c6)) (q (w 0x322210ec68311f6 0xee4474802f08be 0x17fc47b89eb0b8e 0x23ec475868f11e6) (w 0x30dc09e821d0d06 0x328c64b45618d1a 0x50c0ac8c7c8bb7 0x1bc051888f0356)))) (q (q (q (w 0x16d41da84d308ba 0x1f6c40786fd0f5e 0x117c31387d90fa6 0x323a37ec5c7005e) (w 0x17c437e88e90772 0x23dc648858b0c9a 0xeb42ff88f1115e 0x4f410e868f11e6)) (q (w 0x13fc4248c3711da 0x23ec34688eb0ac2 0x6f444745618d06 0x1bf64078b148be3) (w 0x223a09fc13f11c5 0x1a3c471813f0bb6 0x30dc167868d11d6 0x15842f786530d1a))) (q (q (w 0x158664c813f843a 0x223c0838a6b09c1 0x176e16788e302ee 0x328c26385171091) (w 0xb2c2ed82f1060a 0xb3c1dc85570a82 0x103c32988e9185e 0x87409f85610bde)) (q (w 0x1a0c47188eb11f6 0x4f4003868f0d1a 0x4f634588af11e6 0x4fe22a802f07a9) (w 0x203210ec50f0b11 0x17c2178c6c70dfa 0x1624165851f18fe 0x4fc47d88e90772))))) (q (q (q (q (w 0x14f447188eb186e 0x23cc347868d0d06 0xecc21b84390862 0x4f634588f1027a) (w 0x16222b0c1070349 0x136a2edc439086e 0x1ff43ae46fd902e 0x19842c983a50f52)) (q (w 0x189c4ed85b508ca 0x1e9c3e987f10f6e 0x136c3c3878f101e 0x21223aec3b90b8e) (w 0x171c2da45f18be2 0x1e2c4e886268f0f 0xee43ae84db08c2 0x1d841d2475d8b8e))) (q (q (w 0x189c5a786ae8ec3 0xee4165875c8f1f 0x4fc47e88e9185e 0x10c430a8439086e) (w 0x178c47788ad11ce 0x23ec47588f30bfe 0x71c4d7475d91ee 0x1a8c27f88490732)) (q (w 0x1f643ed87550ff2 0x12e42c4845f0c4e 0x171c3ae83b3096e 0x17fc31788f111ee) (w 0x1a2c479813d0902 0x1a34475868f11c6 0xe5209ec68311f6 0x102409f475d957e)))) (q (q (q (w 0x2fea3d7c3b314aa 0x6fc4db47b7881a 0x120c00b83f50b92 0x1f4c26d84e10916) (w 0x1fdc3c5880d101e 0x1de422484431026 0x1de61dc88150fb6 0xe923ecc1590a5d)) (q (w 0x15dc36347658eca 0x22be6368a0e902b 0x16d42dd82230bad 0x1e7e3d3879e8baf) (w 0xc724dbc17b0a89 0x279c47b49d1820e 0x1ed63da88f293d7 0x23ca4f5c9eb11e5))) (q (q (w 0x11e447b88af915e 0x13fc55f8a6294bf 0x316423f81c71092 0x105a535c589075a) (w 0x2a0e2fc85f700c6 0x30dc5b7c55713f5 0x31f62b386bc97f7 0x1af447e4c8b8cde)) (q (w 0x32462c587b4991f 0xee41d685211506 0x31fa64cc8f311d2 0xb3c1a34c9f8772) (w 0x17e43298749047a 0x1ed440c858b0eb6 0x21b4472836d0d8e 0x327c447816302ee)))))) (q (q (q (q (q (w 0x23b42ab85410596 0x23ec34788e31932 0x4f463e88fd0d06 0x1a3447588e90772) (w 0x55c001474991e6 0xfcc3d2852f0daa 0x21242fb87ab01da 0x162c2c9848b040a)) (q (w 0x138c2dc84f509fe 0x22b44738c7f0f6a 0x23dc2e385e311de 0x20143cd810711e6) (w 0x1fdc3d9878b1022 0x21b23c5c8151026 0x3b429681470386 0x13d427f84cd1092))) (q (q (w 0x1e6c3c586a311d6 0x204440788050fe2 0x23ac4718815101a 0x3b647988f70b8e) (w 0x14b2266c4ff192d 0xbc23c5c6c7189a 0x18bc076888f099a 0x23f434688eb0d1e)) (q (w 0x23dc2e3813d18fa 0x23b4479868311f6 0x131a076c74916de 0x32442fb40df81be) (w 0x23a41dc82cb085e 0x119439444cd91e6 0x223c3d487790ffa 0x1ed463f86610b26)))) (q (q (q (w 0x22b447386c713d6 0x23dc47983b911de 0x1de652386bc8e93 0x238c2f184cd0e91) (w 0x1edc47688e9083e 0x18bc3d7877911fa 0x1a34475868f027a 0x3b41d9868311f6)) (q (w 0x2fec3d740ed91e2 0x283a3cdc8f1185e 0x23dc47987b388f2 0xee422147b588be) (w 0x1f5c3da88e9101b 0x1a7c3fa87f70eee 0x1304261858908be 0x23cc47b85c70caa))) (q (q (w 0x1ebc26689e68f6b 0x23c447b87b50766 0x23ac34788e311e6 0xfcc32a868311f6) (w 0x1e6c07686410bee 0x3b6345813d0d1a 0x1eca266c079034d 0x76c2cb464188be)) (q (w 0xbde0ec82f68b2f 0x19fa33ec5ad0cf9 0x76c2cd467f8b5a 0xbd60ec82f48b37) (w 0x992131c1d704c5 0x75c134426583ae 0x99e0eb826684d3 0x19ea10dc1d50435))))) (q (q (q (q (w 0x764179467b8b5a 0x18762d5861c85e7 0x177a2eec5a90bb9 0x16a42f045df8b52) (w 0x187e2d5861e8bc3 0x2f7230dc5ab0c35 0x16b45d3479b813a 0x1ed60ed8b9c8f67)) (q (w 0x19223fac1db173d 0x130c34046498b5a 0x16660ed85988d03 0x199a128c1cf04a1) (w 0xe741e146678b4a 0x10161cf84048787 0x19a2201c39f0805 0x74417146698b4a))) (q (q (w 0x81e0e6820685c7 0x183a309c5a30c25 0xe84248460f8b46 0x123e1d0848e8923) (w 0x822127c1cf049d 0xe741e04209839a 0xefe1ce83be8783 0x163a2c8c1d30b21)) (q (w 0x74c2c9458f83a6 0x203e2bb89c68b27 0x2efa36fc09b0dbd 0x2745a6481196ba) (w 0x20562b48c589027 0xfd2125c1cf0495 0xe843bf43f5873e 0x271e0078a968eff)))) (q (q (q (w 0x2d6a4f5caa71555 0x1b540014a978656 0x1b5e36b80028dab 0xa366c6cd0005) (w 0x1b4400146cf8d9e 0x1b4638181e08007 0x782381c70503c1 0x1c240f047058e0e)) (q (w 0x78638581e08e0f 0x9ea114c7150451 0x1ccc17f427b8e3e 0x1c263af83a485ff) (w 0x15fa1d2c7630749 0x2064363457f8f46 0x1bd640286f48d8f 0xbfa13dc80504f5))) (q (q (w 0x1fdc37642ff900a 0x8a63fb82288ddb 0x1bba374c7db0dd1 0x1d6c37546ef8f4e) (w 0x1bc63ad86f08dd7 0x1da2385c7fd0f51 0x1ff438747158ffa 0x1c5e3fe87168e1f)) (q (w 0x1c0a366c7ff0d99 0x1ffc38447038ffe 0x1b3e3f786ce8e13 0x1d82382c7ef0e09) (w 0x1f44001471f8fde 0x1c1e3e887068007 0x1b521d2c7d10749 0x1e943b246d58f4a))))))) (q (q (q (q (q (q (w 0x1c763a6871c8e67 0x4236bc74d0dad 0x79c00841d583aa 0x76e0ed801083cf) (w 0x420e5c1cb0021 0x76400841d783ae 0x7960f2801083b3 0x423a6c8b90021)) (q (w 0x2334008475b911a 0x1d8646c80108ebf 0x423b1c8d50021 0x2374008476590d6) (w 0x1e8e46880108ed3 0x7d2008c8230021 0x340fa40098012 0x3e00781f4801b))) (q (q (w 0x163a0fac3a30b21 0xe8c2c9458f8746 0x7d62cf81f48b23 0x16422c7c59f0b1d) (w 0x169c2cd45918b3e 0x166e25d86488b27 0x1872324c5ad0d01 0x15ec2b04681886e)) (q (w 0x1e9605389c68ac3 0x23ec541845f14bd 0x30dc341864b0b12 0x126425c8495096e) (w 0x3b409e88f10766 0x1ea61da84548f4f 0x14cc271819b0895 0x31ac54f8a711462)))) (q (q (q (w 0x1d223e8cc67148a 0x10bc1dc88ed0596 0x23f461788e9081a 0x23ac3d788fb0bee) (w 0x1a0c32588e30ef2 0x107c34786430d1a 0x23c447987a7075a 0x3b409e85e30c5e)) (q (w 0x4f601a81d481db 0x2032076c68b01d9 0x23f2165c8e907f6 0x189c2ff86010ef2) (w 0x3b447a88f10b8e 0x1de654f87748e93 0x23ac61b8a5f14d5 0x27e23d3c58908be))) (q (q (w 0x240ec47db93ca 0x1d2447b47ef801a 0xd9c1ca474988be 0x117c23882ca8fef) (w 0x1ff615683968597 0x27c23ffcb2513b5 0x99a2e6c5cd0b9e 0x9fc1c7480580be)) (q (w 0x2c06c8b2e901b 0x208e4f2874e9033 0x26bc435cc6d0c55 0x22e603c89ea911b) (w 0x1372398c6d50e61 0x147a466c6a114f2 0x23562c488d1837a 0x23ea46cc407027d))))) (q (q (q (q (w 0x315a46ec6830e92 0x23f443689e50e9e 0x23c41d985670ad2 0x27ae3468c37138f) (w 0x1954260866f0f4d 0x1e9e34188fb0d1a 0x194c42482cf1945 0x23742c484b70a2e)) (q (w 0x27ac4f287d30f4e 0x1a3c47188f30b2e 0x30dc47883b311d6 0x2e2a3d3c0ed0d1a) (w 0x27ae50788dd935e 0x23cc22f847911ee 0x23da4fcc68311f6 0x29843f886a30b8e))) (q (q (w 0x194c07e82cf063a 0x13d428b84c11092 0x165c47989f90b12 0x1a0c47d868d11d6) (w 0x155c24c80ed18a6 0x238c3d388f10766 0x12c3bf45178d1e 0x14bc295820508ca)) (q (w 0x1e7c2dc86270896 0x27745f787d31462 0xee452289e518d6 0x23a430085c707f6) (w 0x10d409f88fd11ee 0x23c42a3842f148e 0x238c47988ad11de 0x1a0c47d88eb0d1e)))) (q (q (q (w 0x1a3461b8517083e 0x1dfe07688f511da 0x223c3d3c1470ac1 0x147c0e181bd10da) (w 0x11dc51882cb0b12 0x23cc3bf86c718d6 0x1a0c475868f11c6 0x1a3461b8517075a)) (q (w 0x3b607688f511da 0x30bc3218c6d0e91 0x1a3421684710a7a 0xb2e2ac868311f6) (w 0x223c41281071171 0x147c1dc81bd038e 0x23642c488e909ea 0xeb407685590596))) (q (q (w 0x1a0c47188eb0a2e 0x3b6479868f0d1a 0x112c165caa3034d 0x1d260d3888e8a2f) (w 0x11543bfc05d0835 0x1f0c63548b988b6 0x27e647a88f718be 0x297e36082870c39)) (q (w 0x26bc3154a6b98fa 0xe5a551c45f08f2 0x3182555c36913fa 0x2b5c3154b4d8aa2) (w 0x2d76411839896b7 0x111a5cecc87072d 0x27343514b9f98de 0x1e125dfc399174f)))))) (q (q (q (q (q (w 0x2f845ae4bdd8dae 0x11a41658446989b 0x180440142cb80f2 0x21aa401c8f511ee) (w 0x2f8455b486b8c02 0x17a402a840298b3 0xda40b688e498c3 0x31b662b839510da)) (q (w 0x6fc0dc8abf18b1 0x31fe240854098df 0x10b429e4c918286 0x32664f08c48992f) (w 0xfd2076c68b01d9 0x320c3594c9f891a 0x1d643ae4c83957e 0x171c34f87fb194b))) (q (q (w 0x23e432b856911ee 0xecc2b388fd01da 0x1372654c8f311e2 0x13fc07c852d1542) (w 0x32a447d4cab8912 0x28d651a8c569953 0x195c2b485471905 0x23f407688f911f6)) (q (w 0x320e47883b30ace 0x2332656c691186d 0x31cc44748cd81fa 0x32a46568c82995f) (w 0x320e47883b30aae 0x271c654c687186d 0x320c47883b30aae 0x320e4118394938f)))) (q (q (q (w 0x116a658c7590735 0x106c02e800507aa 0x137454583989967 0x212444784ff01f2) (w 0x7140e181b9135e 0x21240a38caa9517 0x32ae0df81c7111e 0x223c42481471931)) (q (w 0x32d623f81bf038e 0x10fc1fa84fb09b5 0x31cc0d38101020a 0x14cc4ee8c8d1512) (w 0x1b0265bcc67153e 0xb7463b4cb98976 0xddc51b86b298ef 0x1b0265dc6570aa2))) (q (q (w 0xa0430f4cbd870e 0x17dc660c5fd197f 0xddc51a86b29987 0x331e32b8551198b) (w 0x1f4c1cb8bd11545 0x11e44d789e50e9e 0x21b465a8cc711fa 0x23dc4e384891516)) (q (w 0x2afa5e8c0ed11f2 0xd8440a85ff0d86 0x1f4c1ca86410c4e 0x23cc2e389e50e9e) (w 0x117c5e888eb0d22 0x271c47883b30b12 0x7525e8c8f711f6 0x2c643504cb5805a))))) (q (q (q (q (w 0x2c6632b855106ee 0x1b04664c3611905 0xe6a663ccc711fa 0x21b2665c75906c2) (w 0x23ac2448a8b198e 0x23dc5e885090982 0x23ec4e388f10766 0x31ea545c0ed11f2)) (q (w 0x1a825e8c4ff01f2 0x1d643f88395171e 0x1f32663c79114ee 0x1e32307c60f0e66) (w 0x2b7c62f4ccd8f86 0x2b7e32b858d13b6 0x2822667c1770a85 0x71c6264a0980de))) (q (q (w 0x31b2668c4ff1092 0x3dc63948239046 0x223c424869511c6 0x162423f81bf038e) (w 0x6b46574c6d938e 0x31b42268c0701de 0x124c29e85410286 0x271c2c488f10766)) (q (w 0x1e446638ca4980f 0x50c2a0848109ba 0x223c42480f91932 0x11fc40a81bf038e) (w 0x23ac66888f10766 0x301e4e38589180e 0x162460384791899 0xbc5654c07938e)))) (q (q (q (w 0x23ea565c53b17e6 0x301e54588ed180e 0x13325e8c07917a1 0x33246204c4d93c2) (w 0x13042a0882311fa 0x2a2c4768c07096e 0x208e4e388f10766 0x16240df88dd0c81)) (q (w 0x23a447b8577111e 0x23b465688f30aea 0x1a545c888e291bb 0x6e40bb886d11ca) (w 0x2a2e0a18aad185e 0x7dc47182d30635 0x1d9c2e186930db2 0x180c2e285d30baa))) (q (q (w 0x2a8c31688f30c0a 0x1d545308ad70c82 0x164c4d789d50e9e 0x113447b882511ea) (w 0x1504545847913f6 0x22b447388ef0a7a 0x117c47c88dd0956 0x17fc64746418b12)) (q (w 0x2b5c3508aa30cae 0x27543a987551396 0x212441288f709fe 0x2a9c61781bd037e) (w 0x190425d849311d6 0x190647c88dd0b12 0x2b7447e8bc90bcd 0x298c319874f0cae))))))))) (q (q (q (q (q (q (q (q (w 0x23ec1b38b87072a 0x21b41f980ed11f2 0x5dc0b188f511ca 0x14f42a08bfb0286) (w 0x130461b8aa7185e 0x190427a8509096e 0x23c41d980ed1046 0xe52320c8fb138e)) (q (w 0x195c47e482386d2 0x182c30489f091bb 0x2f26156862c9517 0x298a5fdc36914c5) (w 0x3f42714c0786ee 0x1224522884914e2 0x238c47583b9154a 0x1a14344868711e6))) (q (q (w 0x190428a89c711d2 0x23e447688f10766 0x1db41e04c6d81da 0x297e52f86bc8783) (w 0x26bc5ae4c8f8cea 0x31b42c488f708f2 0xecc3208515138e 0x50c2a04c6d91e2)) (q (w 0xfcc0a185429933 0x32b633a86bc994b 0x1204657c3f30a79 0x1dec2718443198f) (w 0x3f452289dd14e2 0x23a41dc8aa51092 0x23cc28a858908be 0x23ac34488e30d0a)))) (q (q (q (w 0x103c6614aa58d0e 0x23d43008aa29987 0x1aa44f287d31986 0xd4c1314aa391ee) (w 0x103c2a185fd16e6 0x1b0435e82870c3a 0x2a9455188fd0cea 0x271c63685890f6a)) (q (w 0x23c41d986410a2a 0x2a961b48ab69547 0xe64636c9fd0c59 0x33463438c2e9993) (w 0x28de1bb8a371875 0x2cba61dcc6d072d 0xc742a182cf081e 0x1d3c4728a6102ee))) (q (q (w 0x26bc07e89d50dca 0x2a9c0de88131092 0x1a2434388e311d6 0x23dc4128ca90d0a) (w 0x2a8c2c48cd108f2 0xecc4e386410a2a 0x14b2320c0ed11e2 0xe62472c1470aa2)) (q (w 0x2f4442449c7935e 0x2a8e0e281c3104a 0x32dc54f854b0a59 0x19f25e8c14718ce) (w 0x7144e34c6d8622 0x32de167835a9953 0xfec6274cd18286 0x1af463686c2989f))))) (q (q (q (q (w 0xf0e00d83c298db 0x30a2669c6d90f9d 0x179a614cc6d097e 0x180435749c39386) (w 0x111c1e1844299ab 0x138400b844a8787 0x16542fb4cd78776 0x336e34588f299b3)) (q (w 0x337621384230885 0x123a66fc4310831 0x338631d86390196 0x338e21584230bcd) (w 0x150a66ac65719a9 0x19f2672c17b082a 0xe141334ce7860e 0xc0c17a4ce986be))) (q (q (w 0x33b61af835d19d7 0x33be2a180d90949 0xeb42ac840d0f6e 0x6e4551888e99e3) (w 0x33ce08283f49547 0x206267ac3b909b5 0x171c66d481981b6 0x272c47d84f50d46)) (q (w 0x78266dc8f7148a 0xb041c94cf7857a 0x1acc33186611516 0x96430f4cf98d6a) (w 0x32a6654875c84b3 0x9662fe82590bed 0x1b1c3ac8ca911ed 0x33ee240863c9953)))) (q (q (q (w 0xe64399865b19ed 0x17542e98b3713e6 0x22b447388ef162a 0x1d6452289cb13ca) (w 0x162458ac4f50d8e 0x32a4636843711ee 0x107c1d688fb11f2 0x11f44464cf78c82)) (q (w 0x17fc2c488f708be 0x33dc1d48ca918da 0x33fe20c854299fb 0x314c252800b01b2) (w 0x19541b08c409a03 0x1d644f983951a07 0x32a447d8d058d8e 0x271a67eccfd09ea))) (q (q (w 0x1b1c4478759037e 0x21b447b8bd11a0f 0x33f447684891546 0x23e445688ef11d6) (w 0x1a444574aa391f6 0x162447b845f08fa 0x23ec67b8aa30a1a 0x1d6465589c6915f)) (q (w 0x2a8e47d89c78d8e 0x121424680f507e9 0x51c296852f034a 0x6fc0e3888f1092) (w 0x2762246c8ad11de 0x123441289d988d2 0x23ac34888f30b8e 0x2a243cf8ad71546)))))) (q (q (q (q (q (w 0x23b447b89dd18d6 0x15bc2ad83d710da 0x23c44578547148e 0x123647d88f91952) (w 0x27cc457cb8f0729 0x3162551c6c70eb2 0x22342ff86c306c2 0x32a42c4845f08fa)) (q (w 0x223647b848d01da 0x2a8a5c7c68d11d5 0x32a447d888d09ea 0x6fc5f08398911b) (w 0x14ba655c6c70eb2 0x120c2458c7319e6 0x32ac4478bd1028e 0x22b44778c67153e))) (q (q (w 0x21b42a383d711f6 0x22342ad88ed0ade 0x2e3c654848d01da 0x1a144794483891a) (w 0x17f421c8cbe891b 0x1a1c475488d8bee 0x2f463428482971f 0x150c24083f31759)) (q (w 0x33bc29e4bad8a82 0x185c56c86c2997f 0x33be0b3854095b3 0x93c32f82d70c75) (w 0x22b4477871d0db2 0x175e3dd85d68e3b 0x1b0a206c40d18d1 0x1b023ddc617070a)))) (q (q (q (w 0xbd233bc6770702 0x31a61ac835d01ae 0x110c1d483f3197d 0x23ac67883b90c82) (w 0x27743bd868719e7 0x162422f8bd111e6 0x18e267bc8ed0906 0x1c7424087670cba)) (q (w 0x14f42e485cb04d6 0xfdc31586270bd2 0x2bbc3df83f307fe 0x291463389f90fa6) (w 0x2f44479858d13ca 0x117c47c88e711de 0x33dc47a86010b12 0x1c7647688f711fa))) (q (q (w 0xddc55c86250d69 0xfcc22189e51002 0x23ac1dc88f7111a 0x21b42a388fd0d0e) (w 0x27743bd8b710aba 0x23b438e868511e6 0x1c5c12746258906 0xffc2f487178da2)) (q (w 0x18041bc836d06f6 0x88c47b880313f2 0x23bc1dc85b50b76 0x21b42a388fd115a) (w 0x1efc5228bef0aba 0x23e447a858d18ce 0x23b438e868511e6 0x18942418b8f0906))))) (q (q (q (q (w 0x1dec679848c8447 0x156c2c4845f13ba 0x1a1c47684830446 0x1a1c65f43798906) (w 0x120c2c483ad085a 0xdee47682230ab6 0x12365228aef0c71 0x19041d486871a01)) (q (w 0x88c2ad837906f6 0x88e4768483087a 0x31121bcc0791591 0x69426e81430902) (w 0x31bc1bdc88f01f2 0x2a2428e884909ea 0x23c460289dd191a 0x88c28788eb11da))) (q (q (w 0x6fc62c46258906 0x10c4361836106f6 0x2a246468625197e 0x1564475884913ba) (w 0x301428a850f0a3a 0x23c4476822309ea 0xc4433f42238906 0xea41d6864086f7)) (q (w 0x41c07e85f08c4b 0xee44ee8c8d09c6 0x1a1434488f311c6 0x120c47c82230912) (w 0x17c6555862c8447 0x88e2418223171d 0x33d238ec485193d 0x2cc2401c8170912)))) (q (q (q (w 0x69240bc14d0a96 0x10c429e48ad81ee 0x10d41d948ef8872 0x120c341822293f3) (w 0x120e1f987a88447 0x330c44683ad197d 0x27ec25b8cbe8f53 0x11541f1813e9557)) (q (w 0x2f4625b89fa971f 0x1d26037879b0e91 0x98a62cc407197d 0x1c0c3964c6f8502) (w 0x12ec4fd42c5858a 0x323c1d9472d8986 0x327e1d68c58991f 0x32b65428cad0765))) (q (q (w 0x31b23d4c40f0f51 0x116230ac3b30c2a 0x12fc5e84cf380b6 0x33d61e3845497a3) (w 0x27ec2a180d91595 0x1c243b54acb881e 0xaf416086d88ed7 0x173c0fe85b699ef)) (q (w 0x342631a831c99fb 0x2fda685c1070351 0xed437e4bf7885e 0x31866308c5e8dfb) (w 0x1512686c41308b1 0x1152687c4a102f2 0x1dfc22d4d118812 0x203a3bfc3cd1486))))))) (q (q (q (q (q (q (w 0xf1445c4a43820e 0x3456177835e9a27 0x1502605c42f1815 0x8f42f64d1786a2) (w 0x346e1e8845c9a33 0x33ba68ec49b0a81 0x19ec2634d1f8902 0x93612685ec9a43)) (q (w 0x223a677c4a119dd 0x50c3a481a702e2 0x10dc1d9474980de 0x34961d6861c9a47) (w 0x116a3a4c9e10e91 0x122426e49e18792 0x116c24486fc9a4f 0x34a624484da8dfb))) (q (q (w 0x31ea695c65714c5 0x2df263dc0f90912 0x2a842714b7d93ca 0x1d1c1a54d2d8a56) (w 0x31662ac8c588e8f 0x30142878559197d 0x341e63d8d069a5f 0x212447b86fd00de)) (q (w 0x23c43128a5511d6 0x143c28e822311d2 0x291c30a46fd89ea 0x23dc27a8d068c2b) (w 0x1434475851b1092 0x29541f1845b00de 0x23c411188e90c4a 0x32a447886250c2a)))) (q (q (q (w 0x23ea683c8f90dfa 0x23dc320841f162a 0xf8c45c46fd8dfa 0x295468386fd074e) (w 0x23c411188e90c4a 0x223a37ec8f911da 0x12243c581471956 0x151c476868711d6)) (q (w 0x16242b7886d11f2 0x23c43128a550dfa 0x2c56654822311d2 0x26bc0a381bf111d) (w 0x1d643cf83990a5e 0x11541f986c713ba 0x291c2a388ed078a 0x1bf42c4856f10da))) (q (q (w 0x23a4478862514aa 0x32ae47b8ca90446 0x23ec65589c711d5 0x23e42a388ed162a) (w 0x1bf42c4856f10da 0x23a4478862514aa 0x1bf647b8ca90446 0x1bf4076851919b5)) (q (w 0x223c0df89ae938f 0x1a3c47187a70732 0x23b4363875908ee 0x16242b7886d11ee) (w 0x271c34688eb1952 0x23c43128a550dfa 0x310237ec22311d2 0x18740f782870cfa))))) (q (q (q (q (w 0x271e2ad8c0518da 0x14f4272874908ad 0x271c2038a49197e 0x1bf42ad8acb0b12) (w 0x23c43128a551952 0x34123a4c22311d2 0x3b428c88fb09ea 0x1bf42ad85890e92)) (q (w 0x23a4478862514aa 0x3152076cca90446 0x19c435f422381ee 0x1bf639f831e8ce3) (w 0x30123a4c4b718a5 0xa1435f48e988e2 0x2b2e260867e938f 0x2c5633186611515))) (q (q (w 0x752035c43300d5 0xd7262ac03101aa 0x5744594ca984b6 0x32ae11e829482bb) (w 0xd7a66dc367156d 0xddc48b4d0584ba 0x2be63008af89a0f 0x2a2a698c23d054d)) (q (w 0x572699c5d30baa 0x27f45f6415d82be 0x5440aa86d682bf 0x34de1b883949a6b) (w 0x34e615782b10da1 0x34ee1b48b5f1431 0x34f60a981570da9 0x16242b685690765)))) (q (q (q (w 0x35061b183949a7f 0x350e15782b103c1 0xd7a6a2c1770a89 0x22ca6a3c35d0606) (w 0x24485800f001a 0x352e1c386c29a93 0xd726a6c0910551 0x4240da4d4f84ba)) (q (w 0x27c22e4d5182e2 0x2ef410d82aa9aa7 0x355e18186c09aab 0x2aaa6acc0350555) (w 0x12fc5fa4d5b881e 0x150c06c853c97eb 0x29d607c8a749abb 0x12fe25f84b70a81))) (q (q (w 0x1a5a6afc0a708b5 0x357a6b0c5970ca6 0x2a8426d4af195e2 0x13044684aa18a66) (w 0x22ca6b1c6830ca6 0x105a6b2c17302de 0x359e2fe85f90862 0xd6a6a4c90b1a91)) (q (w 0x26415442ef85de 0x2efe2e38bbe9ad3 0x170410d4d6b856e 0xcc27881269adb) (w 0x33642ca8cc09adf 0xd7406b83588b2b 0x51c2bb81a69983 0x190c25d867c99b3)))))) (q (q (q (q (q (w 0x35ce54285409ae3 0x2eb63df8b3b1759 0x18ea6bac37710cd 0x2c3c3134d7785ba) (w 0x1ec63d88638961f 0x18b26bcc30705e9 0x17a26bdc5ed15ea 0x1f0c31485b7051a)) (q (w 0x2ffa6becad713ea 0xc0c1c74bff8232 0x2ea26c0c2831aff 0x299c1cc4d8386ce) (w 0x361e06981d89b0b 0x15142a184b913f1 0x86c0f4826893f3 0x355402f8b551aaa))) (q (q (w 0x299e53383949b13 0x272c34f4d8b86ce 0x363e12d8cec9b1b 0x3646161815f1431) (w 0x364e0eb81d50555 0x11641e680631aa9 0xd9c1cb43cd88b6 0x365e16e8ba89b2b)) (q (w 0x362a6ccc0a315c5 0x91c36a4d9b81fa 0x10e430f4d9d9a86 0x368610082969b3f) (w 0x31be2fe8c6f0bed 0x27e26d1c3b50b75 0x369622e845907c2 0x2cca6d3c4810c7d)))) (q (q (q (w 0x18e20fdc20303f6 0xb7431e4da98b1a 0x36b62ff85fa9b57 0x1dae1ce876b077d) (w 0xc6a6d7cb3b0c79 0x1c841494db185ba 0x1d3c530831a8e43 0x36d6592869e9b67)) (q (w 0x18fa1bdc6b906f5 0x1efc59d85ed15d6 0x1ae62c68b690e46 0x1ae2575c2870c3d) (w 0xd845a346b98492 0xb7435c4db7847a 0x36e615a8a188d73 0x23dc4cd8b49134d))) (q (q (w 0x6d26ddc9291072 0x28a26dec17101aa 0xd6a6dfc11b022e 0x8f46d64ce999d2) (w 0x275c655835e9b5b 0x280c621874f059e 0x36dc1af4cab856e 0x12e42a14db786b6)) (q (w 0x370e4db8dc1894a 0x3716002800b024d 0x35ca6e3cb250d61 0x32e61d4855f1972) (w 0xdae168836b068d 0xad46e4c0fd1b09 0x6fc0de882f1872 0x1b0a6e5c5731472))))) (q (q (q (q (w 0x35ac61e4dcd8c32 0x1a4c4bb873509fe 0x6f461c8dcf8d12 0x37a6e8c5731472) (w 0x13fc35081330caa 0x12a452a85850b0e 0x36644e586ed12ee 0x1cd43a986850d16)) (q (w 0x372c07e82010732 0x29740038dd114b6 0xad40de8c391842 0x15cc51c81bf105e) (w 0x1b5c1e084de81bf 0x4d4039863507be 0x13fc14a8a630d46 0x25dc4ba823d06c2))) (q (q (w 0x275c53b89cb0dda 0x1a14345835f06b6 0x1cd4167874f0ea6 0x8040ff8c430732) (w 0x230c5258dcb01fa 0xad40de8c39126a 0x15cc51c81bf105e 0x1bc0fb8a4e80e7)) (q (w 0x45c17581b5065a 0x20bc5488073120e 0x2f451c8573037e 0xf062b98dce80e7) (w 0x1cd416e868b12e9 0x372c07e82011886 0x1cc61983c114b6 0x30e415a80df182a)))) (q (q (q (w 0x28e40df81bd105e 0x45c60a40738ae6 0x25e206fca390236 0x291a1e0c9750cae) (w 0xb746c143df878e 0x1cd41008dca89bf 0x360e344868514b6 0x35ac39a86930671)) (q (w 0x360c4bb84ff187a 0x28e403981bd1872 0x183436840738ae6 0x394070862b0d92) (w 0x4d4099846b0072 0x104c5a5460d81ce 0x181413d4dcb800a 0x90e1b9824300ce))) (q (q (w 0x241a13dc68912ed 0x1cd430680fd0d26 0x2f8c61e8d6b0baa 0x1d544e586ed15ae) (w 0x25dc27f83990ea6 0x20bc61c82b51b06 0x6e40df81bd10f2 0x15cc49a88c312d6)) (q (w 0x1ce51c8073008e 0x18363ee875913a9 0x35826c1c5c10555 0x195434586530bea) (w 0x13fc6958a6312ea 0x6f461c83770d32 0x15cc51c81b910f2 0x14642b885889b9f)))))))) (q (q (q (q (q (q (q (w 0x1a141ea83a70752 0x116c22c8dcf12ee 0x292c03985131842 0x1aa42b98a390372) (w 0x298418f81f70556 0x296c0778c570e9e 0x361c60a80d501be 0x308461b845b0066)) (q (w 0x21e452580730a26 0x373e2b98a390372 0x10c41ea868518d9 0x106c1d383ad0ad6) (w 0x137c619835f04ba 0x28f40d6845912ea 0x37c52d80ef1b9e 0x144c22d80331b0e))) (q (q (w 0x28e40dc88791496 0x30840398c370ae6 0xd9c32a8a629b9f 0x9742fa8c330ca6) (w 0xf5427f83a70836 0x1a0c34589771022 0x30546c380d51b9e 0x6e443c803301be)) (q (w 0x116c22c81bd1872 0x1cc2898c21186e 0x37e52585731472 0xe540fb87410e9d) (w 0x25d23a0c3671b36 0x17b42c48d630b1a 0x10bc3a784a315ba 0x106c2cb8399075a)))) (q (q (q (w 0xd5412e82ad12e2 0x1cd415582a9047a 0x5bc6cc83c9006a 0x21e43a08c331522) (w 0x116c0de8c390372 0x50c610845907e6 0x15cc28980df036a 0x28e40398c371496)) (q (w 0xcb411982cc8e83 0xaac154835504a6 0x6d422d8a91006a 0x21e43fb8c329ac7) (w 0x6fc3a089071ac6 0x144c06f81b91842 0x1cc61b8a4b0ae6 0x2edc2fc4d9b9472))) (q (q (w 0x162c20d82a7059a 0x1cd41ea85bb074e 0xaac5de81f7042a 0x27bc4dc834b047a) (w 0xd9c0038d9b0e9e 0x241c6b18c330302 0x37c0da81430e82 0x11640dc8879037e)) (q (w 0x308461b845b076a 0x15cc51c80730a26 0xcac6e240df9496 0x18403181b50556) (w 0x292c289845901be 0x15cc6108073186e 0x2efa06fca39037a 0x1cd413d874189fe))))) (q (q (q (q (w 0x7dc6e48907042a 0x6f461c8073186e 0x6fc4178c3d0586 0x25c213dca390ae6) (w 0x30cc56b825d17da 0x25e41cc84df0eaa 0x19b433a80fd12ea 0x21e434486a714b6)) (q (w 0x117c0de8c390372 0xb0c2c38a5d14aa 0x8dc119882f187a 0x6fc155827d059a) (w 0x30dc13d82a901be 0x28e403985131842 0x28f2336ca4b0ae6 0x17fc58a8bbf8d7a))) (q (q (w 0x1a8431585d30caa 0x1d544e58ad717c6 0x25dc27f83990ea6 0x9f4166821f0cda) (w 0xb0c13d82ab0552 0x37c22f8585187a 0x6fc0de882f1872 0x24d40398c370a26)) (q (w 0x28e42b9896b1186 0x19c59940739496 0x163431d406580ca 0x17e421885fc81bf) (w 0x1ec044881e84f7 0x225c03b882a8a27 0x2ab407645138a26 0x292e1dc84488cdb)))) (q (q (q (w 0xa62619c4690c59 0x41c26e47278e4e 0x22940a288829ac7 0x64c2b84d9b9252) (w 0x2bac1ae41938b12 0x1b1a575c27b0bf2 0x1c6a5e9c36917a6 0x1d82127c24f0daa)) (q (w 0x373e4c3800d0012 0x248c0068009116d 0x374e23489109ba3 0x32d23bcc779088d) (w 0x32d615382a300b2 0x245a6e8c00f1ba1 0x37562a385510d86 0x375e1ae8cc11969))) (q (q (w 0x343ad4dd984a6 0x227c007889f0012 0x1afc261867c9bb7 0xd626efc6c31bbb) (w 0x371c34f43238646 0x378e2e38d8c9bc3 0x5bc0da4de5900e 0x2840f34de78212)) (q (w 0x1a3c2524de98136 0x37b63fa8d669bd7 0x8b6119822d0545 0xe1430b8ddd0f75) (w 0x37761c28c688467 0x2d525ebcbd70cf9 0x17e26f7c2ab04ae 0x6d26f8c2570c2e)))))) (q (q (q (q (q (w 0x2ee41ae4df38142 0x2f5c33d4df584a6 0x39e07d80e697af 0x111a6fbc3fb0885) (w 0x4746f94df987f6 0x127c5808bfe9be7 0x96c0bb8df303ae 0x5dc1ae4b0184ba)) (q (w 0x361c05581b49bf7 0x37fe5ed89529bfb 0x20ea700c6571339 0x25d2701c83f0cae) (w 0xee44814e058cae 0x38262c6890c9c0f 0x359a705c4390c39 0x9742fe4e0d84ba))) (q (q (w 0x38463458d609c1f 0x15c2709c5c30d2d 0x165a70ac3a70752 0x18044514e178d16) (w 0x1afc70586c09c33 0xaa270dc30d1c17 0x8346a64e1d842e 0x36ce6d983929c3f)) (q (w 0x11ee23d847d0765 0x11f601580310551 0x388604780930eb5 0xadc711c5c70c51) (w 0x389e52386c29c4b 0x2e7e2ba83fb173d 0x14ba714c06f054d 0x5b42a04e2b87f6)))) (q (q (q (w 0x1ec63d885b49c5b 0xd2a644c6011911 0x275c4f782950096 0x9242f44e2f8492) (w 0x233627f88cc9c63 0x1162719c40f08b1 0xe3271ac4790132 0x31aa1c5c38b03de)) (q (w 0x34b21c6c58d13ee 0x13fc42649f78912 0x13fc4754d2d925a 0x2124344869511f6) (w 0x1a544294e3791c6 0x13fc4254e399096 0xfac2f04e3b922a 0x211c27f87689c7b))) (q (q (w 0xea41d6847e9c7f 0x390e2168d009c83 0x39160b8817503a9 0xa8a723c3fb1341) (w 0x27c1e6405b80b6 0x16e02d82a8879b 0xaa2724c68b114d 0x26d2118c2370462)) (q (w 0xd7a725c3a70836 0xbac0da8e4d853e 0x96c6c34e4f822e 0x1b2728c35b06ba) (w 0x43c459406d80ae 0x169c3da41098212 0x1fd62d387f48f6b 0x1ca2ccc5a70b31))))) (q (q (q (q (w 0xa1434040738992 0xdee261837a8d03 0x36fa02bc05700d5 0xd46b6406b823e) (w 0x36fe04b8e209adb 0x1f62084c1110211 0x3c3f747d98aee 0x358e2bd8d628fdf)) (q (w 0x2392693c5731a4d 0x15f426648e58aee 0x2d362ba8b4c899b 0x342a506c5771419) (w 0x7bc1194d0b8af6 0x200e2ba88028467 0x93a1e6c0050799 0xec465c424f839e))) (q (q (w 0x335e2bc8cd69973 0xb2a46cc3a711b1 0x168c54542cb8afa 0x2a862b98aa09517) (w 0x2c52699c5a11a65 0x15dc63d4b158b46 0x7ee0e681fa98f7 0x29d22e6c5a10b99)) (q (w 0x14546974a758af6 0x1f462be87d09a5f 0x49609280070251 0x363a094c5731a51) (w 0x15d46274d298016 0x2bc60538af0989f 0x27da51bc2c3146d 0xa0430e49f78ae6)))) (q (q (q (w 0x1b3c373808a9b1f 0x16fc3268b708117 0x339e3228ce68dcf 0x388603085390835) (w 0x5f26e8c9231ba1 0x38d2729c005000e 0x33144974e55881e 0x39662c685b69caf)) (q (w 0x27c272dc40f1b49 0xaa272ec6050c06 0x164272fc06f03ee 0xee44cc4e618f5a) (w 0x392c1ea4e6392ae 0x2d2a733caf11ccb 0x17c65a4e6980c6 0x26642e389ac9cd7))) (q (q (w 0x12e423f85889cdb 0x98a737c3a9075a 0x39c62fc85f700c6 0x39ce08b811b1b25) (w 0x1d6a550c4891541 0x2d4273ac0a5013e 0x9ec30f4e77814a 0x171c4d44e798bf2)) (q (w 0x171c4cf4e7b932a 0x3c6c94e7d9322 0x3400787689cff 0x25a2740c98b0012) (w 0x17b2741c9650cae 0x9746eb4e8587f6 0x3a26068817e9d0f 0xd6a05dc0990175))))))) (q (q (q (q (q (q (w 0x122431c4e8b81a2 0x3a3e2ad86c29d1b 0x1daa748c5c71865 0x195c4c7476b8a02) (w 0x373a749c98b130e 0x3c3b48a3f0cae 0x3a567498009001a 0x254a74bc2e50fdd)) (q (w 0x268a74cc83b08d2 0x1c5a74dc9a70cae 0x1c1c3a5426d84da 0x2945c2845c8e2f) (w 0x2e1632b89148e97 0x2ce44534e9d9226 0x385e70b86529d3f 0x33041ae806102fd))) (q (q (w 0x3a8e07c8d269d43 0x2e3a71dce3b1209 0x171c34f4ea58b0e 0x346e0528d1a9d4f) (w 0x17fc3008a99121d 0x38407280649533 0x2f9a070c18f031a 0x1a2474f418d86ee)) (q (w 0x10544db4e9f8d1e 0x2f9c5a78bec936f 0x3aa604882aa969f 0x2dc2755c2ed06b1) (w 0x1643ad4ead8d26 0x386e0f78e1a9d5f 0x1622758c4ff1a4d 0x349433e4eb38a3e)))) (q (q (q (w 0x3aba692ce0b1bbe 0xa146ef4eaf8056 0xa142fc4eb59a4a 0xae440f4eb79cf2) (w 0x3aee1f985449d73 0x225a75ec1791969 0x160c3534ebf8772 0xb7418e4ec186f6)) (q (w 0x3b161c0835a9d87 0xadc763c377072d 0x151c0c6880b0eb2 0x15ec34888529d93) (w 0x2fc45208c389d97 0x8f42f583f317f2 0x29c76382ad054e 0x2004424875915ba))) (q (q (w 0x21640c68ec91016 0x180476588430a8e 0x30e452a877e9d93 0x21042ae856d0ad2) (w 0x3b2642c885d1d92 0x216452086911871 0x30fc764885e9d97 0x156c1d98865078e)) (q (w 0x1a4461c85570ab2 0x2e72764c8591d96 0x206c30083770586 0x103c42e81bf10be) (w 0x21942ae88410a8e 0x214c2bd88430ab6 0x217c300885c973b 0x2a1c35a85ff0bf6))))) (q (q (q (q (w 0x2d1c1cb823d0ea2 0x25c40d8377056a 0x2fe422c884900de 0x15744208547173a) (w 0x15ec421855b10ca 0x2c2c5b54b9d90a6 0xd6c1af8361047a 0x218c32b8a2f109a)) (q (w 0xac6c38e390d0e 0xfcc60485390822 0x21042a3845508b6 0x13242ad88650aba) (w 0x216c34688610b1a 0xf1461f885d1d92 0x21642ab83b3173a 0x1a1c61c4a2f8ab2))) (q (q (w 0x33144204b0b945e 0x1a3443081b90cae 0x151c5858b9d90c6 0x21542bb88431872) (w 0x2ba471c4b0b945e 0x116c6af806f1092 0x291c1e281bf1036 0x15dc4218b0b10ca)) (q (w 0x28bc42a80731872 0x28be764885b10b2 0x2c2e1bb82c31875 0x1a1c42088630b8e) (w 0x15a440d8c3910ca 0x11e45208a4710be 0x28bc22f847514aa 0x15a642c8ec910b6)))) (q (q (q (w 0x219442986871739 0x15e42be855b1086 0x151c2b48851183e 0x28be62886c08ad3) (w 0x3c00680090f45 0x94c6604b9d92fe 0x3c00481d69813 0x3400488bc9877)) (q (w 0x21e2628c94b001e 0x69c5068ec9828a 0x3b362c6896e9d97 0x249a764c1591d91) (w 0x3dc4294ecf85ba 0x9244874ed1820e 0x9a41534ed391fe 0x219a76ac005005a))) (q (q (w 0x225a76bc14f02b2 0x21c276cc5750aee 0x3e44824edb828e 0x240a76eced11096) (w 0x426fcc90f1bf2 0x243af4edf801a 0x3b864be800d001e 0x265a6e7c00f1b9d)) (q (w 0x23fa771c9150402 0x1a34347891d020e 0x145e2be85169dcb 0x3892773c107063d) (w 0xe4a5c5c2b71716 0xee428b4ee98e42 0xd2402882508a2f 0x10ec30f4eeb868e)))))) (q (q (q (q (q (w 0x43408a81d68877 0xad403b8ac89ddb 0x36ae2448daa9ddf 0x111c1dc83fb1321) (w 0x321c50c4ef18892 0x3bce3008e30990f 0x31da3a3c7470a5d 0x170a63bc9051dba)) (q (w 0x8341544ef5842e 0x3be603b88989def 0x3bee35189cd0725 0x3bf651c87a914b1) (w 0x1a8c21083dd0e65 0x1f0c4e586610bd6 0x18046358a450fb6 0x3bfe20a85fc8fb7))) (q (q (w 0x822780c2e706b5 0x36c400e8eeb03ba 0x27bc5308ec305ba 0x3bae00e820883bb) (w 0x35de4b28e831aed 0x2f6629184af17b1 0x2b8a781c4a11765 0x109c3134f058126)) (q (w 0x33dc58a8cf90ece 0x1a8c331866107b2 0x2a1c4e587870d3e 0x291456b89f50eb2) (w 0xb0463586c718ce 0x2962213c5c706d2 0x2b4267cc099012a 0x1f0c2f44ad1811a)))) (q (q (q (w 0x3c2604f82a69e0f 0x1512785c40f1ab9 0x2945aa4f0d8942 0x29404f8a289e1f) (w 0x3c4e207802e9e23 0x2b741a58ca50bd9 0x5543644ca593de 0x33dc73084269e2b)) (q (w 0x12643d74427954a 0x257452c8a39136a 0x1d3c0a28ae49e2f 0x3c660e1839510ee) (w 0x320a78dc74f0729 0x157443b4f1d86d2 0x2d8c0a181450a86 0x3c7452c8a39081e))) (q (q (w 0x3c7e4b0823d1132 0xd1c4f7874f1045 0x31aa790c96505ba 0x782791c6011e0e) (w 0x322416082bd0fb6 0xda46f08663154a 0x10843b347db8c02 0x2b5c69a85eb0c4e)) (q (w 0x1d3c3aa820515ba 0x3b741ca8a6716c6 0x23641d98f1907ae 0x296451c849914aa) (w 0x171c6f086610fb6 0x256c49989630c02 0x226448288bf12ba 0x171c6f047db86d2))))) (q (q (q (q (w 0x194c32a89630c02 0x2c845a185970fb6 0x8f41b4862f0d16 0x3c8448e8f1f0bc6) (w 0x24741b48905047a 0x2d8e0528a288fb7 0x103c2508f111e2d 0x1a7a644ca591472)) (q (w 0x279421387f10cc6 0xb0c64344278b8e 0x38d42a385ff105a 0x322420789fb0bf6) (w 0x258c2138a591472 0x24cc3458b211686 0x25841b488bf12b6 0x123c31f44278c5e))) (q (q (w 0x1c4c38d81dc9913 0xd220eec0510daa 0x279469acec3033a 0xb741b48a6113de) (w 0x103c51c4f1192ca 0x3c4478d4f1794b2 0x3c46482889906d2 0x10445b14427884e)) (q (w 0xecc1f18b8f07d2 0x20b278cc95d11b2 0x14d46438e350586 0x295478c85890a8e) (w 0x195470b84a10932 0x258c30085c71bc2 0x178c1b4895d12ce 0x28e43418c8792be)))) (q (q (q (w 0x1a2c1b48c8314b2 0x27bc69a4427884e 0x320c78d82dd14c2 0x1f6c2138f109a6b) (w 0x6e461a4427923a 0xaac5de8d6c8fb7 0x37863ed834b047a 0x3bc70bc1431519)) (q (w 0x29844f78ec30692 0x740ee4f1f85ba 0x36c41a483470182 0x1d3c53089ef1d86) (w 0x37820eec2dd072a 0x37860538d5f1c66 0x258c2e382c30be1 0x378422f8479105a))) (q (q (w 0xda41ca874f13de 0xd457845f192be 0x8f41558d55000a 0x321c6f0c7db0696) (w 0x1a0c053836913de 0x18bc5a185f112c2 0x247421383691e36 0x321e0df882c8be3)) (q (w 0x2b5c4b185c713b2 0x24741b483950eaa 0x2d0c2f8894512be 0x17c6345862f084e) (w 0x369a790c6a91d6d 0x369e4b08aff0b1a 0x26c6d38f210545 0x7dc0a1823d036a)))))))))) (q (w 0xd241a38c2101de 0x279478f8ec31b62 0x1d3c53089ef15f6 0x259416e8369072a) (w 0x24745b8895f120a 0x1b4f 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(23,114363102478471),(31,16617053857904989653505839888341221385),(34,2564878375396853967686837950728964239877324935),(43,111611974123661),(45,96768768655499),(50,16616688715103144019930474951534026758),(53,824246153117778006),(54,918845935957803149),(57,14630510679),(69,1582191371073917348503010435743750),(84,62871780463815627174445190),(93,62871780364736984255660168),(111,13651113095330943262770),(112,3166841946425577600608726120151796729356886022),(115,3122240455364105195389047207106953556619509767),(118,11677712430),(132,716156463526002742),(146,963870386419859607),(148,12618090910408166268998),(158,109412615340170),(159,8486466158589753508040),(174,6715331001493094449206),(175,11843372707404541722672),(198,14020088508102268911645),(201,76170370389031857075880091),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,2332739578538314240011403054661666),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,194621209362531),(253,2089335797133173826439968242941962),(259,10846928735012546469894),(260,10847144907794660253702),(268,9150422825756194070571),(269,1035927981128999046),(270,136903963369680),(273,3468235611326772355086),(276,15532626910815719833608),(278,101716571013289),(280,128104850071694),(281,9335169527061300076717),(289,1032476148866230692937556271121),(293,2170465435547780508135207559380998),(294,13355924648406880313355),(295,163425616307353245215308726278),(296,10994736874783114616842),(300,9298217483320551882939),(305,837765199746654346),(306,1053944579064430763),(307,1053937981860438154),(308,1053944578930204810),(310,2028392006581302911773276692037642),(317,129207784546474),(354,2271877479334687806636249575604240),(357,4169319985712931749905),(369,11289920815357093109778),(375,1094478076094660755),(376,66527433572440),(377,1089973376620331187),(378,1089971177462849682),(379,1089973376486105234),(383,15385107008019447037972),(401,846779546699489450),(412,136351858475160),(413,21475221521),(418,7505387856700126030729720984199195),(437,11585118260682304167978),(444,3468343696618317594641),(445,134706416558269),(453,138551150198940),(454,4243233078744483151910),(466,14794739153262386675778),(479,12027664488512367419398),(480,9298249004114326233178),(481,6775131975356348764950071230414920),(486,7933036814229268979851),(495,9335092958170114023623),(500,8412692695292820635790),(502,990912328639144095),(506,2028466290842674116885172300431366),(513,12175256455500821782538),(514,12175328519691929477130),(518,1139539913509396685),(531,529894558580171417695269396566),(541,138554371309709),(552,7711671377345536802966),(567,247613398288011824690650169360),(569,1026937277300465809),(571,3547423),(573,125358554357905),(574,96768768532615),(577,114363101438023),(582,522480785271013458),(583,12470404365078758055954),(584,12470512453668838203410),(607,120411087610010),(614,1288072926217846801),(619,36574286205933822939684914),(623,517946396431851542),(645,68916704763853643288092819),(649,927828394320977935),(651,31133049944370581283749902),(688,1288077325875011610),(692,121506236194840),(703,14462675245236683915294),(711,194620672491619),(712,194621209395299),(713,16242262243),(714,9298253517067185127626),(715,15705358563),(716,1859799),(717,136355885244595),(742,2454431560583041301546289728946210),(747,8194979881215310306588647251050566),(749,15906570445),(750,136355080093864),(751,128108541313192),(752,136355079848104),(754,299615645609533272574960779281),(760,601703543487052744682235732054),(774,24764096529),(775,2271899778577775247328590166507564),(776,13429788191944845393964),(777,13429788193594314162220),(778,76473708765686172980248776),(781,138554371817676),(782,130307833036972),(783,138554371571884),(786,14295613486),(800,112163609231406),(804,136355885326525),(819,13724936101522781667380),(820,13724936103172250435636),(822,113261375897646),(824,1139544312226742453),(827,1139547609687875765),(829,1135043461982863540),(830,1117027414004367540),(831,1135041812513849524),(832,130307833077937),(860,4442229023492381101024680482299918),(867,3539038),(868,14351864145614343323654),(869,459414444951658547),(870,14499438098204019736582),(871,14647012050793696149510),(872,14315123789751604543522),(873,2312442300355490579888528234397714),(874,14942159955973048975366),(875,15089733908562725388294),(876,15089887040847405711394),(877,1135024761694109782),(878,206724628684904),(879,1058442130840871051),(880,14508844000472308809646094),(881,3547451),(882,73148498372617745910333462),(883,15235178663),(884,3481873),(885,3547409),(886,3449113),(887,3514649),(888,3547417),(890,3416349),(891,3023135),(894,238047958712342),(895,963869287847886934),(896,1058448728514674830),(897,14499591230488700059682),(898,14647165183078376472610),(899,14794739135668052885538),(900,14499591248083033849922),(901,3187043),(902,990912328437547147),(903,3186983),(906,3187015),(907,11695686131284848214050),(910,2332724719933924086383570313297926),(911,14647165200672710262850),(912,1445681871819456550),(914,1058466323049431179),(915,423364206314962958),(916,14315123807345938333762),(917,3547439),(918,1103511116020621519),(919,1135006073687965820),(920,11326598117525976858630),(921,14942313105852063088706),(922,1035947775424774239),(924,37782916841616125345742908),(925,1914089222441615402),(927,3547447),(928,4464621029226292051993),(929,3416379),(930,3039547),(931,232760536037143348928926007322),(932,70730278001255868624650444),(933,932356185352691847),(934,80273610948675),(939,2351152),(940,3547457),(941,711649014735487006),(942,1441290430901878830),(943,1035908187906162790),(944,1089951383434608754),(945,80273610948720),(946,702641815480746012),(947,15052993570294320398402),(948,1116972981198831736),(949,20106601897586539520666268628722851846),(953,3023183),(956,12802463769505168965646),(957,3514703),(959,70730683825120790760251596),(960,3187027),(963,13208413754460270772294),(965,423388948615282714),(967,37783212016548400826384464),(969,12728703817006916894786),(972,3383643),(973,932332543839166510),(975,3514715),(977,1053922586415644778),(978,70729798241776068778418319),(979,10551947485560401289245),(980,76171255918323485374070991),(983,71032878431571747421151432),(984,35063091988392191936053318),(985,1117027414004408500),(986,2040035),(987,129207314825421),(989,1139539913106481325),(990,1860046026913169450),(991,3416427),(993,3481963),(1000,27506272499040244306853919),(1004,12765561280205473407007),(1005,8043744273874568044571),(1007,15237533085669964701778),(1008,8053899350),(1009,35063092001900240965287978),(1015,1026919683100868776),(1018,1859767),(1019,21475319837),(1022,21476286524),(1023,14056963983500848717912),(1025,4243215057748501389391),(1026,1053937981860438171),(1030,1135011022027186332),(1031,1288079525166702614),(1032,8486322025257252348046),(1033,8080637788415165923467),(1034,118761551675549),(1035,136128400889713847613745612530154444308486),(1036,1053958323832209555),(1041,21475860539),(1059,684627416971264024),(1077,4612194984015461744688),(1094,1135036313882042570),(1110,10551960978765486702617),(1111,175938840789109),(1113,819735405792378934),(1115,837749804301860922),(1116,8634058125577939419334),(1118,927821796849270862),(1120,990912325216264334),(1122,981864992377716826),(1124,7822338331537795268742),(1126,36574286111353832382849049),(1128,9150562459341049888927),(1130,74961518347386323484606623),(1132,8486488679886492393677),(1134,9297942706013082640430),(1136,986391133402873998),(1138,12765709898993713274909),(1140,1121521666105155791),(1143,130306826453197),(1239,95667176218673),(1240,196819561537603),(1241,196819561537571),(1242,113813011112078),(1243,1058466323049701515),(1244,3383655),(1245,2941249),(1246,3383583),(1247,2629919),(1248,1445707159513022486),(1249,486447590205374524),(1250,19260735536),(1251,1139544858761240749),(1252,3547184),(1253,3449209),(1254,3088705),(1255,176479737380968),(1256,1396163716932059167),(1257,3088753),(1258,21475762193),(1259,3383599),(1260,1657386792259280913),(1261,13872496542763753201752),(1262,3506270),(1263,2842718),(1264,936862535436583047),(1265,51679127060494),(1266,3383390),(1267,4464634545523806421080),(1268,2621617),(1269,6420115522525302939728),(1270,36574286196931022469922886),(1271,3383611),(1272,2028448957264014187371642338213922),(1273,66528238878808),(1274,3481959),(1275,34760011924705551143452694),(1276,8412701700842472407194),(1277,1058466873409683663),(1278,3023169),(1279,11142297321521979711530),(1280,103366643630123),(1281,21475762223),(1282,51680737902614),(1283,85769423659067),(1284,114363101405199),(1285,1441271737995706427),(1286,1288079525166702606),(1287,111227595520068409375907920),(1288,11142315338119512449038),(1289,1094477525801844870),(1290,113812742217870),(1291,968374535870169230),(1292,175930249535536),(1293,4464621031976212299824),(1294,37783396483988588098945072),(1295,139104596893867),(1296,2629947),(1297,7490080713748104462364),(1298,125358889861273),(1299,3468258128225397555214),(1300,963850593868234838),(1301,6715330993791345016878),(1302,76168193357941247314985006),(1303,139104597278893),(1304,3481935),(1305,3449143),(1306,25569501213),(1307,4612194984015260000273),(1308,119861130018911),(1309,2580767),(1310,1135026967227105375),(1311,1134987379708313724),(1312,1026942225773895887),(1313,10551947485560669921311),(1314,3440734),(1315,139103523545288),(1316,1139531116141191322),(1317,100949106390486919353589774),(1318,3481903),(1319,25841073528846),(1320,2535581007247497444784843050573838),(1321,968387732895359118),(1322,125358554357967),(1323,1135024764445753439),(1324,117661569892447),(1325,981902378725531702),(1326,125908712865887),(1327,1139544861848600780),(1328,3383607),(1329,66528238829628),(1330,2547760),(1331,32989040132118),(1332,247614909629780805311978291224),(1333,9335151508263737663692),(1334,157783609884694),(1335,16980418780),(1336,3449175),(1337,2810143),(1338,3247018808625449869326),(1339,3383639),(1340,3088727),(1341,2547999),(1342,2029313001938065997838),(1343,932332544376094859),(1344,423364756406321166),(1345,8707921672962785788108),(1346,1139536064883155144),(1347,3416445),(1348,3514655),(1349,2535581007851665260734022372622370),(1350,932341340804694166),(1351,932341891634380959),(1352,842260551895662682),(1353,1058448728581857446),(1354,842269348257251467),(1355,64684431183852038587080759),(1356,500184299868763656465291255862),(1357,270242369075724302),(1358,3383631),(1359,3416411),(1360,34759975017706604842237978),(1361,1139531660124733528),(1362,68725785452592),(1363,963865988372881454),(1364,125908443971679),(1365,599234011523580212577161568458),(1366,927837191353917486),(1367,990912328639307915),(1368,1040432130981970062),(1369,8929260079443331440723),(1370,138548934582331),(1371,6308724784),(1372,68725785362461),(1373,1035930179346415677),(1374,1089973374874959933),(1375,1135002774078464046),(1376,1117012564959494239),(1377,13208413754460270542886),(1378,1117005967889727583),(1379,1117010365936238687),(1380,423364755332448270),(1381,1135041812513890484),(1382,8633787858466026315806),(1383,8929278060856559296542),(1384,842269899086766219),(1385,932347939015483531),(1386,8486340030308973068315),(1387,3481969),(1388,1139539913106604205),(1389,138554371612844),(1390,3383659),(1391,309521584070648513799190675530),(1392,37783396483988588098945104),(1393,1040445877024571527),(1394,1860019635412615194),(1395,114852565071884586276323371),(1396,463901001343180814),(1397,9298217483319410770074),(1398,972895730300797011),(1399,3449203),(1400,70730204160225930347012234),(1401,8634058125027579117706),(1402,3023211),(1403,1634868794391068720),(1404,37783101309060161378582570),(1405,3383667),(1406,3039553),(1407,8634062630277010899082),(1408,8080642281020750913695),(1409,846779546565034131),(1410,986403778591932555),(1411,3121212),(1412,68727262117948),(1413,4612194982365254361105),(1414,932356186829086879),(1415,1670897591410032720),(1416,4280162592937524740118),(1417,968387732895285383),(1418,2535600817311215543840439949131810),(1419,1661887643308867626),(1420,4612231017210325958685),(1421,7651328086),(1422,79172488314896),(1423,14429339750),(1424,7651246166),(1425,102816753819802),(1426,3121529),(1427,4612231017761222754396),(1428,270248416591085594),(1429,32989308665882),(1430,517946946456313882),(1431,8633918497494601515146),(1432,2028448957264014187361744988487686),(1433,2028404384168011861222355525255174),(1434,206723823378548),(1435,1693419988063027285),(1436,9298275992726473170974),(1437,3416435),(1438,70730241089747271422206090),(1439,27649237009),(1440,16711041110),(1441,8053997654),(1442,7651115062),(1443,270242369075757070),(1444,4612167936026263822350),(1445,8486466158039661658246),(1446,104576695564619044209549341),(1447,37783101309053563100954672),(1448,936862532081139847),(1449,13651153631026661179442),(1450,8633913992245169733770),(1451,2621629),(1452,3375293),(1453,1914091971287842864),(1454,770096),(1455,1445688469694529562),(1456,32989308600346),(1457,64685169089639385337512022),(1458,986402131606552718),(1459,11585073224686030372890),(1460,11142297321521912561678),(1461,14020088512500852293692),(1462,113257751429198),(1463,1058466323251216591),(1464,16242229475),(1465,129207784136843),(1466,129207783759915),(1467,1058466322848465038),(1468,129207784038539),(1469,37783396492989189209940023),(1470,544997684231782488),(1471,1693419987928932440),(1472,139102985822317),(1473,96216797241383),(1474,9150404784419448447030),(1475,32438948700186),(1476,1058448728581857422),(1477,544997684567400495),(1478,139104597278781),(1479,8486479672687237652682),(1480,517946396431851546),(1481,62266542601573591473905690),(1482,3375152),(1483,16710811702),(1484,9335110971469111836861),(1485,13651108582383788974135),(1486,1053941280395296874),(1487,481935193277063182),(1488,9335079442422691348680),(1489,8154447287109677211790),(1490,986406529451647123),(1491,176479737282648),(1492,32989040230422),(1493,7969930299079226622057),(1494,1032518465439651539981880352866),(1495,139102986403957),(1496,139100838338653),(1497,990912328639144083),(1498,139104060407989),(1499,130303873360014),(1500,103915594293390),(1501,1139531663749259406),(1502,96218677321870),(1503,73753182850606949716688991),(1504,788221204657979531),(1505,8633913992245169840270),(1506,11585073225236054728730),(1507,657603620183785518),(1508,1657421977235554384),(1509,8080642289266014240910),(1510,1103514963975757970),(1511,65977879126102),(1512,1058466323519676623),(1513,563001634427650090),(1514,986391134678106271),(1515,9150688575525389566132),(1516,2028476197083329784508317662986258),(1517,9298086821201158496334),(1518,12507189738243388162054),(1519,1058466323049865370),(1520,11678122033),(1521,1693419987324821529),(1522,9664077871),(1523,14020088508102268911676),(1524,102816283836459),(1525,932336942758183047),(1526,13577366650333239574576),(1527,3449191),(1528,1040449725315760270),(1529,114363102093451),(1530,1026942225773961416),(1531,1026942225639629000),(1532,936862535503962271),(1533,563016481660141627),(1534,968388282987135177),(1535,986406526565638286),(1536,99517681959056),(1537,125358889951436),(1538,136904500256972),(1539,563016481660141597),(1540,846779546028318867),(1541,1026942225236975816),(1542,125359158419656),(1543,1693419988130127897),(1544,13872514559911175839769),(1545,3023159),(1546,8043744266731232739423),(1547,125908712800351),(1548,16616688732438838669006218255830958086),(1549,1117012568180719711),(1550,981897980679020598),(1551,981897978665754648),(1552,119861130412127),(1553,125908444364895),(1554,7896134285344537362527),(1555,1094477526070542490),(1556,9335169527061367455961),(1557,1053959974374162527),(1558,963883579619401744),(1559,963883581632667694),(1560,117661569515615),(1561,13577312602188029493265),(1562,8043744272225300602907),(1563,981902378188660782),(1564,981902376712265752),(1565,8412526040113959207050),(1566,119861129642079),(1567,1058466322915647686),(1568,139104597270716),(1569,30239925600278),(1570,120410617782426),(1571,6973675491067398676618),(1572,1288077324264357913),(1573,563016481593081944),(1574,423381797762711569),(1575,481935743771099215),(1576,927840490828922958),(1577,8634067138824709456076),(1578,116009685147786),(1579,21475860509),(1580,8929210537655790067917),(1581,986391685037965471),(1582,8670992143371883397274),(1583,13356005721448725102666),(1584,60154260313955814260865013033078472780),(1585,134702725243050),(1586,10551960980964509982742),(1587,3407966),(1588,8929070911221921120426),(1589,3473502),(1590,9335169527061367455956),(1591,8670987639222433071242),(1592,423381800648753166),(1593,51679127093270),(1594,157783609982998),(1595,4340886311299181669023284824629274),(1596,423381797762678801),(1597,34759975017706601956188174),(1598,139104597410005),(1599,120960977158227),(1600,423388396711567382),(1601,770108),(1602,563013732344250460),(1603,117658415185936),(1604,7505328435577908255056601729613842),(1605,139104530301141),(1606,3514711),(1607,76473745623141674552754376),(1608,120960976576539),(1609,7896026206101178564742),(1610,64684246680382504069873798),(1611,990912328639324365),(1612,120960977616923),(1613,423370803921633306),(1614,299616552525281457371286798416),(1615,8929215044004330725581),(1616,29059162141),(1617,423386197420032025),(1618,1022604971449958754996294475818),(1619,1657439569421631592),(1620,846779546028163211),(1621,56522964173095614076338190),(1622,76473745632148873740386504),(1623,120960977616971),(1624,29058629680),(1625,4746653365566915466453483746058440),(1626,792729753094414482),(1627,103366643630131),(1628,1139531116543705242),(1629,4612231017210325631005),(1630,1139544860908806301),(1631,8929215044004330766538),(1632,103366643761299),(1633,9298217483321558556876),(1634,68727262117917),(1635,120960976576587),(1636,62129386946608),(1637,29059686448),(1638,2974039),(1639,990912328102273183),(1640,103366642786331),(1641,13466573562360965169186),(1642,114852565094406983399596124),(1643,103375480398456633684475911),(1644,1288079523287638030),(1645,51681006321693),(1646,12322848430735546228806),(1647,1067481768373346442),(1648,916177787583101432530488442964),(1649,1630361895557636173),(1650,1058466873409495179),(1651,136355885252787),(1652,76473192009122789901680778),(1653,1089975025887764626),(1654,8929066404872709161106),(1655,1094495670428213395),(1656,1090000317138518221),(1657,936862535503929483),(1658,1040445877025063113),(1659,15089945614031377539106),(1660,963866537256673375),(1661,1666447868389384242),(1662,13208413748962376736809),(1663,70730278001249820706291850),(1664,599233709292125307270466224332),(1665,139102918713405),(1666,1058448728716075162),(1667,1135007165749575709),(1668,11437508310083813433366),(1669,1288077325875011598),(1670,1058460275534053515),(1671,1094495119531794579),(1672,1058460275534569670),(1673,70730204196260227071967433),(1674,1094477525197996179),(1675,8117553796212002873523),(1676,1630397080533745738),(1677,1040445326933483655),(1678,990912328840200339),(1679,990912325082046547),(1680,5111781311527836122423186156847252),(1681,1067478470241165512),(1682,76473708765685620539818156),(1683,12618090910408166268950),(1684,8929066404873044705419),(1685,563016481593032764),(1686,9150422813659485626426),(1687,9187568545176204550346),(1688,96768768458795),(1689,2535600816102142132265419658395682),(1690,517946946456313887),(1691,21475860533),(1692,14315123789751940145186),(1693,562982392235900954),(1694,122407096840658888262115334),(1695,1026939476256555165),(1696,21475319861),(1697,14905419600110645796898),(1698,986403780672577695),(1699,102816485294234),(1700,819754099772031030),(1701,1139540462862295197),(1702,792729752825897095),(1703,1058449279075868826),(1704,986375739837407374),(1705,932356186829086859),(1706,8486322025257252274310),(1707,1139544860908757171),(1708,896312544523829383),(1709,73148683047312037668110543),(1710,120960977551507),(1711,936862535235526815),(1712,614092012594657280801826586802),(1713,12617969311018801094687),(1714,6899902026121131114550),(1715,8670987648019868237962),(1716,932341891634348177),(1717,544997684231733295),(1718,109413622153383),(1719,896316391606640786),(1720,136355885244596),(1721,9335079442422691332250),(1722,711654511420612638),(1723,7505115548278825726657081645686839),(1724,1103514961828012178),(1725,279806791481534797538126069802),(1726,1052283189531956009201350492207),(1727,1135011021960085660),(1728,1135011021960126620),(1729,1040440927074992270),(1730,30239791300630),(1731,98416425255046),(1732,579425458483194356600140841094),(1733,265742617134997526),(1734,231455318769768),(1735,130307833036971),(1736,4612194984014522048529),(1737,788210208669253766),(1738,175925820260381),(1739,517946946456313878),(1740,1040445877024710791),(1741,837756402579406875),(1742,16616688732437931900868043437261340678),(1743,138554371711148),(1744,11142297321521979711502),(1745,1612398074918617126),(1746,8412701699742960402574),(1747,4908912641186169875451119328534614),(1748,13651113095330943262802),(1749,111829918476942290041921591),(1750,129206173147179),(1751,1878064824006098994),(1752,1396179110363324454),(1753,270246217567830054),(1754,209465086214248),(1755,6899884008966661201934),(1756,1441220604195102737),(1757,76170960549713331943768078),(1758,986404327542382734),(1759,932325396946477086),(1760,73148092724475682144600210),(1761,599229175598864247485581377675),(1762,963870386017198219),(1763,1697925786780926012),(1764,391843407372533785),(1765,8671005660219421343883),(1766,1139531665762648237),(1767,8929251051358054056050),(1768,837768498281513018),(1769,819699667704397841),(1770,71333560152741101678542877),(1771,846779546095444138),(1772,846779546095444141),(1773,810742502202261534),(1774,76473487157030168680571050),(1775,9335169527061367193780),(1776,28684579132903201223751617235239708899020923961403),(1777,1896081971362013287),(1778,1715937986267193447),(1779,842260551761551502),(1780,815247750492995727),(1781,963886882651299986),(1782,71032804599555056316268682),(1783,6862977020473640075402),(1784,1139539913509036205),(1785,968370137823658119),(1786,842269349196808334),(1787,100949253964441708053258310),(1788,6774904225824438227951665614864398),(1789,986391685037899935),(1790,510085402036187522577743298694),(1791,9298248997517256466510),(1792,8929278042715825545322),(1793,9298248963432396005392),(1794,8929205985121787617370),(1795,7600878270131204579382),(1796,8486321992267675230262),(1797,1139544861848338604),(1798,71032730812578761746538634),(1799,1058470170803527855),(1800,614092012926716688527107997874),(1801,614091408057942482793086238886),(1802,1135028616763613340),(1803,932341340804661275),(1804,8633787863964255625246),(1805,1139539361203167413),(1806,1040428282691043463),(1807,792729753027223687),(1808,1053963822531436699),(1809,13577348635934797389872),(1810,13577348635934797389871),(1811,1139540463399272636),(1812,96768768688143),(1813,104576031423286146071388186),(1814,990912328639144093),(1815,124825538748690652589318155),(1816,13355929156955920621615),(1817,1058466322915647630),(1818,113813010899089),(1819,783709904019308590),(1820,83568655515672),(1821,9150548930945954291766),(1822,136355079921832),(1823,74959009283906837427200087),(1824,117112015798416),(1825,4908922546521090517159659511070923),(1826,986380138286637190),(1827,9298212923638247186507),(1828,127004197142558),(1829,8634058125027780444298),(1830,6899884020519520125071),(1831,56524034363536646295732371),(1832,6936818041062713122950),(1833,837756402579759239),(1834,1058466322848276625),(1835,9297996746458153828381),(1836,13208386729564038815782),(1837,8670996655768945770638),(1838,18777556488058129388781529378379333666),(1839,96768767614991),(1840,224308023345251),(1841,9298194954321929101383),(1842,4746653365566915461945481910894726),(1843,38884584370724171464149310769110007942),(1844,69521130766643865874161798),(1845,792729752087707787),(1846,9298276032309361516649),(1847,972894631662043280),(1848,8707921672960638042284),(1849,6752296548333794738314),(1850,7637740263321761865758),(1851,936862533691826311),(1852,1135036313881641130),(1853,9150675058121249792105),(1854,9150639029324163661929),(1855,564555066033151200969620537478),(1856,1116991675178483832),(1857,9298249001915302977622),(1858,13355924648408021327914),(1859,1058449279075877039),(1860,8043492070650799120522),(1861,846779546229465235),(1862,13651113095330339184727),(1863,139104060399804),(1864,111225640025575109828149265),(1865,1135043461781430389),(1866,76171477310752275358351477),(1867,8412557571359201657000),(1868,8929151952371149840465),(1869,1135040155125457008),(1870,9150675031733708955702),(1871,1135007722015465502),(1872,65893947393870761792094364),(1873,103367400738063698075312153),(1874,1035947225669820618),(1875,1693419988130340967),(1876,788223404419457159),(1877,1094478076094898346),(1878,16242204855),(1879,5829869268257387700254),(1880,103367622207080622914215958),(1881,74961518347386323484606616),(1882,76473708765685620539818161),(1883,1135036313881682090),(1884,5829819707764255350814),(1885,120410617364555),(1886,8080516174183870578843),(1887,7600770183740147687454),(1888,9187568547375361794232),(1889,1396179110363324438),(1890,1139513522210095258),(1891,175930249445405),(1892,981870484633411611),(1893,86446239585475346231975950),(1894,8486484121854260568154),(1895,8633913959255793655859),(1896,963853886832238615),(1897,8633913996085943459883),(1898,70729023428980979902242951),(1899,711654509138894875),(1900,113260301639771),(1901,6862891406993494630427),(1902,963870386016215063),(1903,564555065922452710034360025104),(1904,1035926881885814886),(1905,9150620988537844391975),(1906,1094476967924981783),(1907,1396163716931960863),(1908,270242369075757094),(1909,10847144907794660253719),(1910,968367938397724810),(1911,423364205576634385),(1912,6774904233074746505169469876854798),(1913,109412398870107956040917039),(1914,8560329705973257461895),(1915,792729753027199111),(1916,7895918079570966880271),(1917,544992735422545968),(1918,76171255918323485038067807),(1919,1058470171944239243),(1920,846779546430816403),(1921,1094495670428459155),(1922,1040445877024596103),(1923,1914089222441812010),(1924,932341891634380939),(1925,1058466873409659027),(1926,1094495119531524243),(1927,70729798237268071574225031),(1928,73147908112890614747152443),(1929,1058466322915647623),(1930,963137300016918435382201303046),(1931,1058463573800632415),(1932,38219747263850193465368069184699908182),(1933,3375164),(1934,8389378107),(1937,4612194984015730294826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1c1a38ae71aed 0x1d3c3a889ef15f6 0x22fc49981dd072a 0x1b6c4b282dd06d2) (w 0x16bc14587e10d52 0x247448285f11b4e 0x29c6f041dd884e 0x109e4f789e51842)) (q (w 0x34c22f8cc2113c9 0x2b9e0d3834b00de 0xa8a46cc47111b1 0x1b8c5734d3183ee) (w 0xeb462c4ae788ee 0xa860fb82a098b3 0x24146d3cedd1751 0x3c7e08186c89bc3))) (q (q (w 0x3c6a6f0c3691bc1 0x5145954f2193de 0x70c793c8771e4b 0xda40ee82cf1bc2) (w 0x9426f0c91d1132 0x151c2f186b504e2 0x28a406d854115fe 0x2a3438c80a10136)) (q (w 0x7407786cf036a 0x30d40a4831b063a 0xa2c45f893310ee 0x6e40288143059e) (w 0x27bc5438349068e 0xe543a7875114c2 0xda40ee82cf120a 0x257a0a4cde1123a)))) (q (q (q (w 0x2b9c36341dd8d16 0x10a41ee8a6895cf 0x3bec314862d0966 0x257c5a185c70d3e) (w 0x1d544e58ad70d16 0x20b416183970ea6 0x256c4998963038e 0x21dc1b3812d0c5e)) (q (w 0x18a21eec91d0386 0x29a62e3869f1702 0x2b5c4b3868b12be 0x1d544b186831396) (w 0xab41b083910ea6 0x117c2c44de18ade 0x2b5c350862b09ea 0xe643a987551396))) (q (q (w 0x1954335896712c6 0x378436186c10bfe 0x378615689690ade 0x36140378b830695) (w 0x1d3c4de89ef0346 0x21dc1b381450722 0x241444c82ad1bc2 0x16c5b182a89bc3)) (q (w 0xc7c0fb89e514b2 0x2984407895919de 0x3b741ca874f137a 0x259a5b1c9051132) (w 0xd845b14efb8d06 0x247444c8edd1bc2 0x3ca60a489690ade 0x3cae63983411409))))) (q (q (q (q (w 0x33bc52a8f190b11 0x3cac52c8a390d16 0x3ca4360866f16c6 0x24144b4895d0ade) (w 0xf7444c8edd1bc2 0x34c25b1c91d0292 0xd2c18f8cef847a 0x1be437d87431466)) (q (w 0x68c72f8d8a9a63 0x21dc1b381451a62 0xf7476e8de116c6 0x22640a48905123a) (w 0x2d8e52a858887bb 0x1b42258c4b10cd1 0x7dc18d46698e1e 0xb7479288989a63))) (q (q (w 0x21dc1b3890512ca 0x362e48e83dd0386 0x247416e83dd12c9 0x369c44c4de1920a) (w 0x195467d4da7920a 0x310a67dcc410a82 0x241444c8edd055a 0x257c10b82a49cbf)) (q (w 0x28a42c6806f047a 0x59c4b081a3069a 0x14f4208840f0286 0x203c4ac8a590a82) (w 0x326463b42a59132 0x18ec31e8481054a 0x203c4ac86c10caa 0x1cdc54487431676)))) (q (q (q (w 0xf744b28ec30e7a 0xd841b388771cbe 0x24746c58edd1b4e 0x22640a48969120a) (w 0x156c51c42a59bc2 0x22642b78f2687bb 0xd9c2b7887698ef 0x24746f082a518ee)) (q (w 0x6e4152c14912d2 0x17fc711896298ef 0x6fc1664c9992ce 0xa94141838903d6) (w 0x19ac64c4d8b98ee 0x1a2c36086c312be 0x33ec61a466b855a 0x259416e8bc50286))) (q (q (w 0x5244b48d8b0cd6 0x2b5c3a78afb13de 0xd9c48283910eaa 0xab448e8c7710ee) (w 0xb0c5348efa8cd7 0x257c4b181bf105a 0xa940a489690d16 0x1d5456b87531396)) (q (w 0x31dc43b8367072a 0x33bc1a34a69923a 0x29a44b282dd1b62 0xe543a78a6113de) (w 0x31dc43b8367120a 0x258a335c66b123a 0x326634f8a698b8e 0xa92677c27f0711)))))) (q (q (q (q (q (w 0x173c1144cfb837e 0x1c14367803b03fa 0x9442f184268077 0x257c4b3803b0e32) (w 0x124137868b0d06 0x63c4b282d105b6 0x1bd45e2834b0692 0x1d3c3a8875313de)) (q (w 0x33ec61a882d1b2a 0x256c49982ad0ab6 0x25a41458905117e 0x19ac2a382a50292) (w 0x247463b887706ce 0x8f454785f08077 0xe543a789ef0696 0x5244b4855b186a))) (q (q (w 0x21dc1b3866b054a 0xee01d891d18ee 0x2da2024c2b71549 0x40c0d082971b3a) (w 0xc6c18f82d105b6 0x257c4eb8a610402 0x3c741ca868b0e9e 0x22fc4ad89331e22)) (q (w 0x52644c8369120a 0x24720d0c2010fc1 0x25a401d88eb0292 0x1eac2c88cfc8293) (w 0x5c36486d50da2 0xa4c18f8247047e 0xb6c4eb8a611372 0x2a6c3a782dd05a2)))) (q (q (q (w 0x8041b48a191b66 0xa9615a8c8684df 0x3043d682470dad 0x2f142c7834703fe) (w 0x35dc16e8db11d86 0x77445f893312ca 0x1d3c53089ef15f6 0x524152826f1432)) (q (w 0x178c499895b117e 0x23ac4b4836912ce 0x77648e89050076 0xa94137c7211431) (w 0x258412489690402 0x181c0fa8e30884f 0x1b2436a86d10f56 0xd1c1b582dd05b6))) (q (q (w 0x7e44f78add1c5e 0x2864137874f03fe 0x109c152824906d2 0x256c49981dd12c2) (w 0x5244758905117e 0x77648e803b12d2 0x16ec2e88441077d 0x1eac3b685910b6e)) (q (w 0x1b2436a86d70da2 0x29844dc831f002e 0x8fc16e82d105b6 0x36cc54d874f048e) (w 0xda45528a1904de 0xb745a0426f8402 0xa4c3918743068e 0x256c499826e86d7))))) (q (q (q (q (w 0xa942f18969117e 0x9be34c89050fc2 0xa940d0836906d5 0x1a6413789610492) (w 0x23ac482814903ba 0x52648e89690076 0x1b440a8c1511e29 0x9be07f8f1e83bb)) (q (w 0x306436b8e6119f9 0x12c431f436b85b6 0x1fb42c784278c76 0x110636886d90e16) (w 0x8047128c130635 0x7c53485b88963 0x163c32d863a8b23 0x1b522e8c7ab03c2))) (q (q (w 0x258a041c08300fa 0x164418f45f1856e 0x8fc53089b906d6 0xe4c774874f048e) (w 0x22fc4ad89330be2 0x6fc44c436b8402 0x164645f89330106 0x16445b489d71e35)) (q (w 0x3ba415a8d43105a 0xb4416d836b0492 0xb4610088bf12b6 0xb421b5c5f11b65) (w 0xb46100836b05ba 0x164615a81c51059 0x19ae14989d71729 0x21dc100833f0b22)))) (q (q (q (w 0x258a382c2d106ce 0x1c1436185ff0962 0xd841b388770ade 0x259c36582d185a2) (w 0x241401d88eb0292 0x174459044b1923a 0x304123823f0daa 0x2bec18e8349068e)) (q (w 0xe4c3a78a6113de 0x22fc4ad89330be2 0xdac0fc81ff05a2 0x924790834685a3) (w 0x259c25882d106d7 0x241401d88eb0292 0x3b7444c4149923a 0xc740dc81c305a3))) (q (q (w 0x12c42c8890514ca 0x24740a4836710ee 0x16220a4c03b11d6 0x1644621439389ea) (w 0xd9c43b81c31dba 0x241416e88991a6a 0x23ac48e868312ca 0x522258c1490076)) (q (w 0x6e443b45918d06 0x6846d846cb86ce 0x1a641c8874f14c2 0x1b2c48288eb054a) (w 0x2474258859112ca 0x369201dc1490076 0x5262fe8b7900be 0x18fa0d0c249068d))))))) (q (q (q (q (q (q (w 0x9a415142a58b1a 0x12cc333439180b6 0x184a258c69f0d46 0x1094309459199a6) (w 0x319c3df85ec8e0b 0x3c744b447198b1a 0x171c4e74721923a 0x273e1618c868e47)) (q (w 0x258c77e87231432 0x25a43478e8316e2 0x1c8401d8967123a 0xf6434e472392be) (w 0x181c2e68bd90b6a 0x12bc06582d719c6 0x36a406f8b6b0d62 0x2b7457d8a871396))) (q (q (w 0x1d3c3a887531372 0x259474183950b1a 0x22fc4ad89330d1e 0x259c48e896906d2) (w 0x25844af87210076 0x32e01d86930e46 0x1622257c69312bd 0x1f6c48e4607944a)) (q (w 0xec34480ca8e43 0x1b0432a8c988197 0xd841b388770ade 0x1fc41cc82ad15ce) (w 0x1a4c4af89e50e9e 0x25640ac89670196 0x258a391c03b123a 0x27943a78399139e)))) (q (q (q (w 0x3102391c7231132 0x320c36ec3610dba 0x1fc44af89630b8e 0x1c8c4b380cb13ca) (w 0x2d72391c03b0d26 0x17c639188eb0be2 0x17c62f886890075 0x16da391c4bb18a5)) (q (w 0x27bc4dc834b1706 0x1a7c31983950e9e 0x1d4c4f789cb0692 0x29c36583950e9e) (w 0x247451c8c210e42 0x257c2e3868f12ca 0x17c44b1803b0d26 0x113c720472192ce))) (q (q (w 0x6441c48bbb19f2 0xc4425d85410a7a 0x1b0c35e8c6d0b12 0x1a3c390855b1852) (w 0xc462f880cb0076 0xe5c3a787db15c9 0x287a390c2491472 0x17e40f7827f17ae)) (q (w 0x1c844b087f51ce2 0x1a3c3658963056e 0x32c01d891d1472 0x1b2e18888eb0be2) (w 0x27ec2fb864718d9 0x296435e8f170e5a 0x28440cf834a8c8f 0x226432389610492))))) (q (q (q (q (w 0x283a0cfc6c306c2 0x16244af845f037e 0x67c3478c290d26 0x1d544eb89ef15ae) (w 0x258c15b83970e9e 0x1b2c2ad86c306c2 0xec48e831111d6 0x67e4b385f10196)) (q (w 0xb0c4ea89fd1c45 0x258c323cc870623 0x17fc01d869312be 0x259c2f88a39033e) (w 0x12be5c584ae8d97 0xc4672a83111059 0x1ecc6ae844f0b11 0x27c0528c411452))) (q (q (w 0x18740f78bb7050e 0x17fc4b38c590622 0x2962188c9630ab6 0x257c4b183110c8e) (w 0x17c401d868f0d26 0x1b2c0cf85ff12ce 0x12bc01d40cb8196 0x258c0cf85ff12ce)) (q (w 0xec34480cb11d6 0x67e2b78bae8197 0xc4644286571111 0xb8a257c48916a5) (w 0x1e468542e38e62 0x191e668831c8be3 0x1b2e1ad880d06bd 0x56e36786f302b5)))) (q (q (q (w 0x138a379c0a50551 0x3b2390c39d0742 0x1bc0fb82910552 0x31c1714731855a) (w 0x29470e42e383a2 0x203615f83988fb7 0x273e0838c750ac1 0x2ef21bec71706f9)) (q (w 0xddc43a4717813e 0x1fc042815a93fb 0x299612e8ea8943f 0x2072534c0a50555) (w 0x1e4c2834ae580ee 0x1e4e4f28b3e8a0f 0x132476e80fd1085 0x3e404481a895cf))) (q (q (w 0x2e0e15b8ab6967f 0x5fa5cac00d1875 0x20e25d7c00f001a 0x8045404bd780ee) (w 0x304e4c38dce9503 0x30d615a807b168d 0x30ee03185f319bd 0x31d64418377134d)) (q (w 0x31de441814712e5 0x321e3f78b9506bd 0x1a762d285a10d39 0x32664ac8107120d) (w 0x3362669c1531661 0x1c0bf4cdf9512 0x280c63a4cf9800a 0x3c76f4cfb872a)))))) (q (q (q (q (q (w 0x1c0c14d358012 0x56447f4183800a 0x362e15a88269aef 0x207210cc219133d) (w 0xadc5ae4d9d86ce 0x42e085875a9b4f 0x16ea500ca010bd5 0x18044a84db38772)) (q (w 0x3c3b14dcf929e 0x17b26f0c00d0012 0x18043c74e1d95ba 0x55c20085328f1f) (w 0x395613e8b949c5f 0xb2a72fc2011cb1 0x24b2165c3fb028e 0x398649289291d4e))) (q (q (w 0x266a754ceb91149 0x22aa75cc9290492 0x378276fc92f141a 0xee44c94de19306) (w 0x34d64198d349df7 0x255a77ec0771051 0x373c35a4f119b9e 0x103c6374f1592ae)) (q (w 0x3b7e76f89789e33 0x3c6e497815912f1 0x26944d38c4b1345 0x3c7e13085fc9e3b) (w 0x1c8a4e3c9c71c15 0x1b04361867d0c32 0x21c40a3891e8c33 0x266c74d80de8e47)))) (q (q (q (w 0x18047004f219346 0x319440788789c03 0x3c9e3008c849e4b 0x2552794c1d70bf9) (w 0x3882795c83d00f6 0xa2421d4e21885e 0x10ee0538e748513 0x2b9a0d9c1b31d5d)) (q (w 0x15e45254ae7862e 0x386e1848e1a9497 0x38ba6fbc5751bed 0x34c7454e2f8aee) (w 0x29ae2b38a6a9ceb 0x9b2737c4b71cdd 0x5bc727426d839e 0x183e2d1860e9c9f))) (q (q (w 0x2cfa5ecc3a117b1 0x168c2c84b3f8af2 0x15ce2b98ef08b23 0x31c260cc1d11831) (w 0x15f46264c718aea 0x6ce06881b2989b 0x29aa715c5751c55 0x1746e14a6b8cde)) (q (w 0x46c08b81d69d17 0x269479089929d5f 0x12e41d68cfe9de3 0x303a67fcaff094a) (w 0x217c4d289631d36 0x3cb60ec835e9e43 0x3a2a797ca8719a9 0x3afc4504e8b8016))))) (q (q (q (q (w 0x20f427f881a9d7f 0x3cce2ad85889e63 0x19f42c4872d1c81 0x3cd62ad8c410f66) (w 0x39b279bcd2d1239 0x25ba79cc2f11896 0x11a45254f3b8772 0x1c8639089329e7b)) (q (w 0x3cfe4b084ff10b9 0x3d0643f814f12dd 0x274e71189d313b5 0x195c3008dc713b5) (w 0x23d447e88f31c6e 0x371e47c88f711f6 0x274a71bc2eb03b1 0x2fb27a1c6010cae))) (q (q (w 0x3ce473d4b17962e 0x13fc42d4f3985e2 0x13fc7a14f4592be 0x24bc4958929124a) (w 0x3d0e493884d123a 0x1ad435885510621 0x29d2702c6b11c0a 0x21944ab8e6300f2)) (q (w 0x29d64b488ab107e 0x3c727a3c09f1b95 0x11b43994f399e72 0x3d2e6c687d69e93) (w 0xae441a4f4d9866 0x171c7704f4f9326 0x378474a8f518d3e 0x3d563b683be9ea7)))) (q (q (q (w 0x11627a4c46b1e91 0x5141a44f57853a 0xd1a7adc36d1eb3 0x17fc4e94f5d847a) (w 0x3b5c764889a9ebf 0x39607282fe9ec3 0xa4a7b1c1d71cf1 0x1d645014f65856e)) (q (w 0x45c727832c9ecf 0xa1456d4e4f85d6 0x27c15385fb08b2 0x1d8a7b4c25f0826) (w 0x2a2a727ce4f152a 0x32a7b5c8cf1276 0xbac0eb4f6d8d2a 0x42a7b7c35d06b6))) (q (q (w 0x5843b2410b8222 0x97c77f4f7182de 0x974175835e9dff 0x7640eb835e9ee7) (w 0x3dde2b285409eeb 0x285a007c20b001d 0x45c5464a178136 0x3dee2078b4a9ef3)) (q (w 0x3df60b781730ed1 0x3dfe0e881d30c7d 0xa92679c06319e5 0x97479642a58912) (w 0xad45084f2d9ee6 0x3dba508c85d1036 0x10546e14ca99952 0x7646744f738016)))))))) (q (q (q (q (q (q (q (w 0x355e1838d569f03 0x3e0e1f183e70281 0x2d2a6d1c9b91b45 0x105a7c2c06100b2) (w 0x101c29f4f87889e 0x3e2e2c68e849f13 0x60a7c6c49914a9 0x25827c7c1810372)) (q (w 0x30127c8c8a30af6 0x27e461f4f93880e 0x180457b4f95881e 0x1467f4af79de6) (w 0x15f44a34ef3800e 0x129276cced91136 0x133c2dc4f979cde 0x7ec0f085cf0d46))) (q (q (w 0xd2c123823f0daa 0xb844f789b91396 0x2ca43a7875305ae 0x7ee1b382b51b2a) (w 0x8f411fcb5f1b29 0x28415482ab055a 0xd9c0fd8c2f0426 0x22ec4a9894d10ea)) (q (w 0x25544a489311236 0x1a2400980cb0af2 0x50c0b181bf185a 0x30c2123c6930d1e) (w 0x214415a82d78e82 0x15e46178955129a 0x6d40de80cb0142 0x30b408d8689048e)))) (q (q (q (w 0x2142123c693037e 0x15e44aa894d05ae 0x388c61842d7856a 0xa5411e85f90bfe) (w 0x1d3c3aa89d715ae 0xb5c4b3895f0676 0x2840de8c2f056a 0x5dc4708ef300de)) (q (w 0x1fd43478693048e 0x6fc08d8689185a 0x21743a0899a848f 0x213216bc99f1322) (w 0x24a449285b98e82 0x3e663a088f69de7 0x3e6e4d6874110c9 0x36542c68ca50e9d))) (q (q (w 0x329644389a906ce 0x206c42081fb10c1 0x1d04427884510ae 0x34ec7cd855b194a) (w 0x7ec4d14f9d8492 0x26044d288831072 0x7ee7ce88d3127a 0x7ec49685b91251)) (q (w 0x2aec124823e83f7 0x7ee0fd892510fe 0x23ec4798f991091 0x3c645f082d703f6) (w 0x6fc3448013000a 0x32c0a181b9037a 0x46c05181b502ee 0x91c34786930fea))))) (q (q (q (q (w 0x16e61c48f3483f7 0x2d543d482cd03d6 0x7ec10982a91bde 0x6e40bb87f50d1e) (w 0x6fc12380a3036a 0x7ee34480050236 0x15ec0e187411085 0x31bc1e88b70848f)) (q (w 0x37be002840f16ee 0x1b0436186551ebd 0xd9c3a883969ebf 0x224c7298867175a) (w 0x2bdc45583dd048e 0x2b1c45282b70b8e 0x15ec453858d1126 0x32c2bd88a11f22))) (q (q (w 0x1fd434480051e32 0x2a9c52c868f0d26 0x644620424783f6 0x295472987a90e5a) (w 0x2945aa8e331cb6 0x1fd434782470426 0x7ec52c8aa9000a 0x132c26787b0848f)) (q (w 0x18043d8c9d30997 0x2bde27a8d6a93a7 0x1e1c1b084cf1ebd 0x1f4c3ac89b9072e) (w 0x162422f8a0f0fba 0x1d0442181c7144a 0x2b1c55483dd0af6 0x2b3c55388a5056e)))) (q (q (q (w 0x274c52b44cf8af6 0x171c56784cf1d3e 0x229445088a7056e 0x3e443448ac70af6) (w 0x296434988d90d1e 0x33224e9c1fb154e 0xadc57b858908be 0x257c2e38aa707ba)) (q (w 0x1a240fd8ac70d26 0x1a7a57bc9d312c6 0x3a0c3008d7d0ff2 0x16342e38af714ae) (w 0x274c5a2895f12c6 0x3e443448ac7062e 0x7ec55386930d1e 0x35c41d48d7293a7))) (q (q (w 0x1af463683530702 0x2bde55483dd0d86 0x18042e38acf0f61 0x229445088a71d3e) (w 0x1ec6349868f0af6 0x258c2c685c715f1 0x295c3d88b4512be 0x2b1c18b8d8f15ee)) (q (w 0x23643478f910d12 0xab4534823d0d26 0x29412382130552 0x1ec60fd8a5913a6) (w 0x17f466183531881 0x1cb43fa89d3881e 0x11d42388a5513f2 0x91c3d8840f005e)))))) (q (q (q (q (q (w 0x7ee0fd8aa914b2 0x252a123c2131e1d 0x25323d8c89f0afa 0x254257cc8a10afa) (w 0x34aa6b8c8a50afa 0xad46524f0f86ee 0x265c4cf821911f6 0x34aa10cc83d125a)) (q (w 0x329647c88fd157e 0x7ea594cab51651 0x1dac35141fb8d2a 0x1d4c4dc89cb0b6a) (w 0x2754235846d0e9e 0x1dae2e382c31992 0x1a7c3148a471701 0x116c4e58ad70792))) (q (q (w 0x117c3a9875512d2 0xb0c66489d51976 0x2d1439a8c3d0b8e 0x20b40dc88770d26) (w 0x25644b381bf0146 0xc5c51c8a5d1842 0x7ee0fd80730d12 0x2e064b785771141)) (q (w 0x3c664bc85771155 0x227e44f857712d9 0x3d7e4b785751299 0x3e664b9857512a1) (w 0xf027cec575105d 0x7ea1e0cdff0aea 0x2ad40d041fb8d2a 0x395e72b88708343)))) (q (q (q (w 0x24b46dc8a210341 0x364a0d0c83d135a 0x96c1af4a21814e 0x22ac2be89569f3f) (w 0x395c55a8b089f43 0x25cc2bb88a49f47 0x23b42bb888e9f4b 0x23b62e38cc8911f)) (q (w 0x20a27d3ca470b11 0x36761ca89d51b3a 0x22844538adf1149 0x3eae56f89649f53) (w 0x3eb6514857b0eb5 0x3ebe4af857b1141 0x3ec64b1857b1149 0x27b43f884d50fbd))) (q (q (w 0x2ce426ac4cb13b6 0x15ec2e388a7159e 0x316426747df958e 0x33a2267ca3914b2) (w 0x133c065817905d6 0x1a240fd8fad1472 0x132c3fc89da899f 0x229c5678e9f1afa)) (q (w 0x32a674c5c70af6 0x335424085471766 0x35f43f288091b52 0x33a44b28e830b1a) (w 0x2a9c2678a570c02 0x171c7c88a390d1e 0x7ec7d68689158e 0x2f8a267cfaf1f62))))) (q (q (q (q (w 0x15ec4538bad0fe6 0x1d643fb48098d1e 0x2f8c0b387fb10ce 0x3a404c57b1012) (w 0x131c5aa8bbb0cf2 0x2954227849b01d6 0x20244218a250b12 0x296462c8aa91126)) (q (w 0x1a2456385c71f22 0x28e41ee8d5d1f62 0x1a3c7d7857b159e 0x3e0fd8fad099e) (w 0xbac1af8d8f15ed 0x28e452c8c5902f2 0x3c06540eb8d12 0x7ec7d6868f01d6))) (q (q (w 0x2b3c74f84d4801f 0x3ae2e3857b114e 0x133e62f8d8d0f81 0x1e1a26ac58d0b8e) (w 0x115440083b51372 0x35742a38a4119aa 0xfcc26747c18b1a 0x2594741858d0f82)) (q (w 0x171c0078a5701d6 0x2aa47c88689158e 0x3ebc51c868f14b2 0x3e0fd8fad1f62) (w 0x103c3d483dd1ab9 0x2dc40fd8fad001e 0x3e52c8a390d1e 0xf745578bcd14bd)))) (q (q (q (w 0x2c51c8a5918b2 0x2c0bd8dc281d7 0x133e3ef8f9087bb 0x3e143e0cdc10a89) (w 0x1a3c51c800b0822 0x3e52c81fb001e 0x2b7c7d4857712e9 0x228a3efcfa51702)) (q (w 0x187a404c9710aee 0xa1c30c4af78ab6 0x124c636861d03de 0xfc230cc55b18a6) (w 0x254a020c5dd0082 0x2b3c2c68bad8afa 0x189c3e98add18be 0x15f44a74ce98c02))) (q (q (w 0x2eb44534d7d9146 0x2bec2408da8975b 0x189c1f987d30a7a 0x18042e3865719d2) (w 0x380a674cbad1afa 0x171c476869f0586 0x25d42bb88a69b1b 0x3e34a800e9b83)) (q (w 0x1fe45c78ad7194d 0x13d456f89db07e6 0x27b24edc5c70c02 0x163456f84838906) (w 0x27b64c3897f1d26 0x263c74986011939 0x189a5c7c5c712fe 0x36a257ac5e715ea))))))) (q (q (q (q (q (q (w 0x3102587c601161e 0x30a40f782870f66 0x356c30e4c9d8ab6 0x31642ad8c29193a) (w 0x21343ac8d94994f 0x283c3a087dd1082 0x23046c94d5b935e 0x32c4098d5b014e)) (q (w 0x6fc0dc81bd03f6 0x329c2c4845f001e 0x3e026adc55b0d1e 0x10442278dbd1b26) (w 0x16240bb85430a82 0x5c468e4dc38ab6 0x356c409875e9a3b 0x34740de81fb1b86))) (q (q (w 0x1a3c653858914aa 0x356e007855b14de 0x356c7bd81af1f29 0x329c2c4847507aa) (w 0x29bc007868f03f6 0x5d43864d5b8ab6 0x1da46ad87629b87 0x329c2c48a551a3a)) (q (w 0x1a54537868f03f6 0x1a24007855b1b86 0xeb42188cbe9ab7 0x1f040ba8c249d3f) (w 0x1d044284f7b9aba 0x32c2bc894d1f03 0x2ac6168f2d0586 0x30940b888c1037e)))) (q (q (q (w 0x3a7c512861d082a 0x30c45378c29193a 0x3c2ad8d5b1ef6 0x2142612c1fb0d1e) (w 0x18343154c9d8af2 0xb0c63685ff1ef7 0x117c0df8c2d1c82 0x356c6188c250b12)) (q (w 0x3096347800f0ab6 0x259c7cac57912a9 0x1a246ad8c251f67 0x195c4ed4c258d2a) (w 0x1da43d1875f0ec2 0x2d1a6adca3f0ec6 0x2ad46e38fb58492 0x32c10c8f4305ae))) (q (q (w 0x1bc3d28dbb135e 0x3de40de81b9037e 0xc5c6ad81711182 0x2dc461287a903f6) (w 0x8660078dc30d1e 0x1e8c3af8e3f15c1 0x28fc3b18a290ed2 0x357422788c09ab7)) (q (w 0x162422f81bd1ab6 0x3c0fd8dc30432 0x1a3c5b88c250f52 0x163426587fe8433) (w 0x195c30086af0b8e 0x1da43d1875f0ec2 0x132e51f87631452 0x3d0c6528ab51f69))))) (q (q (q (q (w 0xddc52847ff89fe 0x26b447d8887125a 0x32c6dd82d70ffe 0x1bc2b48be10f4a) (w 0x3de40da81bd037e 0x1ea4007811702e2 0x151c3478b71184a 0x1f023d2c2190aba)) (q (w 0x1e9426581750822 0x30943d4800f03f6 0x8642a3868f16e2 0x3e044aa42198d2a) (w 0x3d32265c579129a 0x259c4a285c71d06 0x30b416184cb12be 0x3c34781bd037e))) (q (q (w 0x1a5410c8c31184a 0xd7c06542198d12 0x2d2c0da80630652 0x86403981fb1f0a) (w 0x36da3d2c00f013a 0x30dc4d780cb05d6 0x6d47bc806f012e 0x5bc06547ff80e6)) (q (w 0x7ec5148c3d0ffe 0x3c3d2807300d6 0x2aec695400f8432 0x3a0fdc999132a) (w 0x1a54610400f8d2a 0x3e8a007c219001e 0x75c1af82198cae 0x7643b48a3f0ec2)))) (q (q (q (w 0x1ffe58c88768f4b 0x255c4aa8f0f10e9 0x6e4065857912a6 0x13fc7ca4a5194b2) (w 0x3274528ca510196 0x2c6652c81bd0196 0x36e41248e1d0e9d 0x32761f283d2984b)) (q (w 0x356e48d8575123d 0x36e64bc857512ad 0x14fe2088bf30a7d 0x371e2088bf30a85) (w 0x3182686c09d1a19 0x1c7c3d5876f03ea 0x3c545f685551e92 0x198456e8a8715ae))) (q (q (w 0x1d3c3a887550ba6 0x27546958a1b14c6 0x30b427f83770586 0x6e40df885110ea) (w 0x30c46108521037a 0x373c61589311292 0x2eca0fac57912ae 0x15f444947ab893e)) (q (w 0x11a44174c619236 0x3e744154dcf8aea 0x21d42ba88789c3b 0x20ac2be881e9e2b) (w 0x300c21b8c289e87 0x15ec4164f4d8a1e 0x3de67d882b91d52 0x247648e857b1125)))))) (q (q (q (q (q (w 0x240a007c693001d 0x15f600788910afa 0x19b2583cb070d61 0x325c6294f8184ba) (w 0x31b42ed8618992f 0x3e561618c428c33 0x139c6b88caf15bd 0x2b145d6858909ea)) (q (w 0x29643488af90d0e 0x33a46b84caf9afa 0x1a1c5628caf08be 0x32be52c869115f2) (w 0x300c61484e711dd 0x124c30c4ce98d0e 0x3e846748589192e 0x296434387b1195e))) (q (q (w 0x300c27387b6995f 0x3ed61008f649f3b 0x2d9c630825d155a 0x189c2ff85f9047a) (w 0x1fe439586e315ae 0x35c42e3869f0ff6 0x2be42be85410286 0x2ab632b858908be)) (q (w 0xae46308f810bf1 0x189c31682dd0bfe 0x1fe457d8ad716a6 0x3d0c2e3869f0fe2) (w 0x1204249847b1ae2 0x1ec452c8657155a 0x162422f8af90afa 0x272c36e8bc4955b)))) (q (q (q (w 0x1b763ee87d70dc6 0x2054677c67919dd 0x31b42fc86bd0d86 0xcf436e86270bfe) (w 0x1a7a36ec58908be 0x1f5c3ac89cb115e 0xd4c36148af8fba 0x17fc7dbc5f91f03)) (q (w 0x1b7463088af0c4e 0x15040a18d710b8e 0x162422f8af90afa 0x1ec47ce8aad1f42) (w 0x2eb43488687158a 0x1b766578a590b32 0x18362e3860d0c4d 0x31b46b88f430bfe))) (q (q (w 0x3e8436e849308f6 0x3e742c4845f155a 0x1a445628af9195e 0x1ec45d685990d0e) (w 0x101c60146dd94b2 0x15ec5bd88908f63 0x2e3c4c14aad801e 0x8046c24b8f92fa)) (q (w 0x263c4f6898a995f 0x13d43d8897d1306 0x139422a49ed8d22 0x8744f68f438a7a) (w 0x1ec47a14f9d8dba 0x3d0e36e8f9d14de 0x3d0c61f84e513f5 0x24127a1c5890dba))))) (q (q (q (q (w 0x3e7600788910af6 0x2c847dcc57b114d 0x3de42e28a1a9f77 0x2940168aa70b86) (w 0x164c5718f0507a2 0x3c167c88fb10c02 0x3c147d784cf1f55 0x2b1c27a8fad1f62)) (q (w 0x295c5548c59180a 0x1b745578f431f22 0x229a782c53d07e6 0xec48e857b155a) (w 0x2ecc7824aad801e 0x30145638a57155a 0x3d0c55486dd18b2 0x116c72688189e0b))) (q (q (w 0xfbc06c80db0b86 0x15ec7d54e4d87c6 0x39347d78fa91f62 0x129465f851f07e6) (w 0x13d45568f05096e 0x31646028ac7144a 0x164c52b8aa90dba 0x2aaa726cf431f22)) (q (w 0x3932555c6dd1e2e 0x2aa46028aab194e 0x162436e8f4318b2 0x330c3488b8e9557) (w 0x143c60185a71316 0x23b44864c5989ea 0x2492726c00f1222 0x2f847268caf0dca)))) (q (q (q (w 0x4840188b550c82 0x3bc007817d0386 0x13544864f0581a2 0x243c48b89131d3a) (w 0x29f226ac00f1222 0x68a53ec20100ee 0x1e0c23b800300e2 0x1f8c2f6848f0f8e)) (q (w 0x29f447b82ab047a 0x20e42c68b1105be 0x266c45288d3127a 0x1bdc0d140039326) (w 0x20d47a7807717da 0x8f41568b16891f 0x123c32082ab0552 0x123e45089910c02))) (q (q (w 0x1bde300858d15e9 0x1fe41548ad71791 0x20dc53e869f0c82 0x123c2e386f71146) (w 0x12ac52a448f8cae 0x195c24789830006 0x11c423a847908be 0x8f41568d7a8007)) (q (w 0x179432082ab0552 0x269c41f858d0b8e 0x117c00189a11332 0xe238847508f2) (w 0xaac3e9823d0f79 0x179430086410c4e 0x2c7473d899d1356 0x135400189a3132a))))))))) (q (q (q (q (q (q (q (q (w 0x3c09080130062 0x11c423a847908be 0x3484464400381de 0x4de08a813703ce) (w 0x1dc15682a90c81 0x11dc3e981a317da 0x20f462f87c715ba 0x22a44d6899f179e)) (q (w 0x4840018031134a 0x13cc07780d1026e 0x50c1f9844f089a 0x3c55785410a7a) (w 0x132423a84790a42 0x1a4422f847118b2 0x2c3a001c6dd1556 0x3a4c4bf897d0b8e))) (q (q (w 0x260c4c789871316 0xc240849314aa 0x1b74555845f0d22 0x124c2d38a548007) (w 0x48623889fb1986 0x2aac09086870005 0x35544f540038dba 0x45477687630ebe)) (q (w 0x3c7828e2d0392 0x2abc348847908be 0x113c238847516de 0x14f422684f301a2) (w 0x295424985411e9a 0x1b74555800314de 0xae403b86e08243 0x72209bc00f1dc6)))) (q (q (q (w 0x4dc3208b551c5a 0x20f43b481150062 0x34409089a51152 0x113c22684f301de) (w 0x150429e8c8f0286 0x124c5b78691155e 0xc5378f4d14aa 0x2aac238847508f2)) (q (w 0x2dec45340038dba 0x45601d891d0af6 0x4863eb89cb0d41 0x3de42e28ef5154d) (w 0x3ec43008bed0c4e 0x3a0c32b8fb8826f 0x48409b41a394ae 0x2592090c4f5158e))) (q (q (w 0x4847d784cf13b6 0x11345568bb31f5a 0x117c25b8aaf0a7a 0x2aa452a8fb108f2) (w 0x68c52b86dd1556 0xc7c88593158e 0x318c18284c68243 0x8f41b0835905ea)) (q (w 0x2b7454385eb0d62 0x3eb409b87d30faa 0x14f45d983f3089a 0x11e422f800f155e) (w 0x18042c98aa914aa 0x2aac0018fb11f22 0xf747d642b98dba 0xf72182c3d1089a))))) (q (q (q (q (w 0x7ac17a43dd8822 0x170c11e8e3d06b2 0x1bc0168f79052a 0x3c68d845d154e) (w 0x14ec500448f88f2 0x1ac41b0848f07e6 0x1f543958add150e 0x3eb409b87dd0fa6)) (q (w 0x117c15c849b060a 0x164c5548a5508f2 0x2aac7d88f910c02 0x4de36e800307ba) (w 0x259437b8cc7161d 0x3ec422f84cf0b8e 0x2b1c0d18a571556 0x45215cc0031f22))) (q (q (w 0xae47d78121026e 0x68c52b8f9d001e 0x18aa08ac003158e 0x1cac56b82951b5a) (w 0x3eea090c7e70fca 0x2a9c7bc81210c72 0x76c5bb806f014a 0x117c5568ce5060a)) (q (w 0x35745558fb108f2 0x27ec24080031e2e 0x2dc42d7858b0dba 0x2b1c0d181150f52) (w 0x4560018a570dba 0x486416857b103d 0x247209bc6850229 0xb0c5f642b99b22)))) (q (q (q (w 0x163462f8add0fa6 0x123e7dc8b40860b 0x117c29e83f3060a 0x295c23c81211f62) (w 0x3e4408a86dd1556 0xc1600181371f5e 0xab47bc874b154d 0x2d3c6718402899f)) (q (w 0xd6436b83610ee2 0x8f402a82cf05be 0x17a431f839f039e 0x1f4c56e8afb18be) (w 0x4c161860117da 0x163415c83dd1f5a 0xc14240849b091e 0x14847c881371f5e))) (q (q (w 0x3ec47ce845f087a 0x295c23c812114aa 0xc55486dd1556 0x1ed43d44137822a) (w 0x1b740018115026e 0x70c5738f94822b 0x131c32a84d6826f 0xb7409b817d019a)) (q (w 0xec48e857b114e 0x29547d88f9d001e 0x329c56384790242 0xc55481151556) (w 0x376a09bc5410dba 0x293c33c838500ee 0x17fc55386bd0d86 0x18ac0fb8211042e)))))) (q (q (q (q (q (w 0x1d542e28ad70b86 0x3eb416189d51992 0x14f422681371766 0x48452a8fb108be) (w 0x3ac2c98aa908f2 0x1b7455581150006 0x3c52f84bb0d2e 0x4545558a5508e2)) (q (w 0x3ae36e80031552 0xb745e287450c7d 0x15ec5b988a70b16 0x3c01d891d02fa) (w 0x3dea09bc1431f3a 0x4dc6728fad099e 0x1b042ff83610322 0x35742a184810d7a))) (q (q (w 0x3ac78b89fb0e5a 0x2aa452a8fb108be 0x2aac23c80030242 0x274a075c1150dba) (w 0xd840c881370f6a 0x1b046ae85430902 0x323c33a8f1713f6 0x2aa452a811501d6)) (q (w 0x2aac23a84710006 0x15dc48340038dba 0x1f7a075c00f1122 0x3e9432b8ed90906) (w 0xe4c6e08b810b1a 0x20245608a390d22 0x3d2c31341158006 0x1a443008b810b8e)))) (q (q (q (w 0x202408a845f1f4a 0x370456086571472 0x102460141158006 0x4dc2748454826f) (w 0x247c2bb889282fb 0xd841b48e870423 0x280c1ca82ad111e 0x1a7c3fd87590732)) (q (w 0x3e943488b810b8e 0x370456086571472 0x4560018f19022a 0xae600186911471) (w 0xc51c86870229 0x8f44f482a2822b 0x223c22a83f30bda 0x1e1c0fb8201076a))) (q (q (w 0x1d644dc8add0b6e 0x2dfc2e387fb0fe2 0x1a445c0858d1f4a 0x370451c858909ea) (w 0x2b0440480eb1db2 0xc51c821d0006 0xa8c77681c8860b 0x13cc1088ad31a96)) (q (w 0xb742ff82ad111e 0x18b40fb8201076a 0x16dc3c380df0c4e 0x1fe44dc8afb15ae) (w 0x195425d869f0fe2 0x11e422f80eb14be 0x4542388c0314aa 0x3704404858d113e))))) (q (q (q (q (w 0x28e43488b810b8e 0x3b641828fa51582 0xc51c86870006 0x14242868614860b) (w 0x189a1c9c21d0b12 0x17dc204c5ff115e 0x2e042e38b7108be 0xe4c7d28ac10572)) (q (w 0x28e444f8115060a 0x102435e44838006 0x2b0415c8b810b8e 0x227c1c9845f1f4a) (w 0xc51c8115060a 0xab45c4888e8813 0xc7c31682110402 0x3bc39f8ad71d86))) (q (q (w 0x1a7c27987fb0ff2 0x113420486550976 0x2e042e38483089e 0x3ac6e08ac10572) (w 0x3d347d28a5508be 0x45451c83050726 0x1a1c0018ed9113e 0x1a34001c0031472)) (q (w 0xae65c58fb0822b 0x371c6ae802f1f59 0x2b9c01d430594b2 0x7dc7d6831f1e06) (w 0x8f415382a3014a 0x2a9c39f8add0bd6 0xab415c87fb0fe2 0x28943008a1d16fe)))) (q (q (q (w 0x3ebc46c83f31f62 0x3c3458dc7060a 0x3e745548a590006 0x45452b8ac71f22) (w 0x2b847d742b989ea 0xae422f8fb10d16 0x2b1c7c8800309ea 0x3eba15cc11514ae)) (q (w 0x11e4090868b0c1a 0x2b1c001858908be 0x296415c8fb10c02 0xae608a8f9114ae) (w 0xb421c9cd6b154d 0x64462342d195ce 0x19bc25f86c11ac2 0x4820c8c68b0932))) (q (q (w 0x2dfc3fd875913aa 0x2641c941219f62 0xf8c7d883e90242 0x3ebc46c81910766) (w 0x162427a868b1b8e 0xae40018a6f001e 0x48608a8ac714b2 0x6462388a6b14a9)) (q (w 0x29bc08a8a590242 0x280a090c0030572 0x48215cca610e9e 0xc12090c0030d06) (w 0x2aa478b89fb1f1a 0xc090811514b2 0x4543468a38822b 0x1a1c56240038006))))))) (q (q (q (q (q (q (w 0x35c46f28cd4822b 0x151c32b869115f2 0xc6be855b1f42 0x15f2090cbad022a) (w 0x67443343059f6a 0x31847618b6706da 0x8f4182866d04ba 0x1acc35785ff0bf2)) (q (w 0x1cac39f86e3150e 0x171c34f87fb0fe6 0x16643488af91ae2 0x2eb42ae85470cae) (w 0x4842ad8fa10afa 0x135208ac1150006 0x262c1d941218d32 0xc16287850d033b))) (q (q (w 0x23ec1bb8ee31535 0xe4e00789ad110e 0x330c27489ed08a9 0x156c287869116e2) (w 0x102600181150ab2 0x265447c820114cd 0x3e8c188865706ee 0x3d4c5928cd48907)) (q (w 0x263c4c3898b12fe 0x7cc0f681f11306 0x266435c88fc891f 0x120c49789ab1342) (w 0x7a41c7826706ba 0x2dc1f885dd03d6 0xecc2ae81c90132 0x15642a3855b091e)))) (q (q (q (w 0x1bc00185390aae 0x1154208845b01de 0x78c2ee83f0816f 0x4e6279850b0272) (w 0x4e41f980b70241 0x104422d84f30056 0xecc1e284550a6a 0x1664661848f0aae)) (q (w 0x1a1c34885470ab6 0xc2ac8409022a 0xdb41ad892c816f 0x1634300873906c2) (w 0x221c4cb89a5133e 0x361c05b89a9135a 0x14e420884f30056 0x115422d83f30a6a))) (q (q (w 0x330c24783b3078a 0x10242cc86870d22 0x15642ad8547022a 0x1a34001855d0aae) (w 0x25fc2e3878e816f 0x263c4c58e9312fa 0x1a446618a411306 0x151c08a85990d0e)) (q (w 0x117c00185590ab6 0x219a05bc68d016e 0xc2ae88770af6 0xb3c6984115816e) (w 0x2ab42e2835f0b86 0x272c2f5823d0d3e 0x2004403873f15ba 0x3ec430086af1016))))) (q (q (q (q (w 0x164c7c883f30a72 0x68c1e38c3f08aa 0x151c0078ac70d2e 0x29042ad8a571f3a) (w 0x156455483b314b2 0x48605b80030aae 0x156c52b8a350229 0x4e60c680b70006)) (q (w 0x3ec43da87a91f22 0x156c52b81150242 0xc2a380b714b2 0x3e4409c8fb08243) (w 0xc2ad8a570a8e 0x1ee209cc0b7022a 0x171c2c585b51942 0x30fc1da8fb11986))) (q (q (w 0x2b1c3458faf0272 0x29042ad8a570ab2 0x2dc52c80031552 0x4843418121022a) (w 0x195c6da8cd4816f 0x4562e380030a8e 0x3c64523856b1a25 0x3b6451c8003022a)) (q (w 0x161405b8809113e 0x370456080031f4a 0x2dc51c86911702 0xdb476b8878822b) (w 0x2b0a090c2dd069a 0x223c1008b691412 0x8f4090821104ba 0x2dac35785ff0bf2)))) (q (q (q (w 0x1cac37189b9150e 0x1a7c3fd87f10fe6 0x223432b8bf71a7e 0xc2a38a471e32) (w 0x171c075889f1db2 0x2f82090c0b71f4a 0x8441cc8aeb04ba 0x1fec58483690eb2)) (q (w 0x64c32b81c50d3e 0xc2a38f191c2a 0x28e428683a9074e 0x3bc5764139816e) (w 0x28e416e8ec30c7a 0x3a820c9c0b701d6 0x68e12e85f90d76 0x3d9c44781930422))) (q (q (w 0x1fec3f8873f15f6 0x171c05b8dc10d3e 0x36c20c9c0030ade 0x3e9407582010572) (w 0x10a4316434d816e 0x1e5c1d28cf70c52 0x72409685050f2a 0x1fec4d989b116fe)) (q (w 0xf5c03987b90fba 0x19642d280030ade 0x171c09c81930cb6 0x223c04c8fa508aa) (w 0xf1422d850d069a 0x1a445c081150242 0x28e45608dc10b32 0x36721d2c0b71db2)))))) (q (q (q (q (q (w 0x223c04c83a50eb2 0xf1422d8211069a 0x48409c856f1db2 0x1a445c08fa50b8e) (w 0x370451c8599022a 0x84600180b71582 0x16dc31982b90635 0x3ac1008f670f72)) (q (w 0x223a075c0b71f4a 0x64c10880eb0346 0xf1422a81390ade 0x3b6400181210a1a) (w 0x3e942e385991b82 0x28e43488b81022a 0xc2c280b71582 0x1a1c05b8a390d1a))) (q (q (w 0x23fa001c0b71472 0x7ec4cb40b79692 0x209c05b88e281d7 0x6fc0078917121e) (w 0x3c3c4cc40b78006 0x364208ac99510fe 0x243c41388ff08d2 0x48648889171206)) (q (w 0x6e474d8c7514c5 0x27346ce41398006 0x6fc0dc813916fe 0x2e4449641938006) (w 0x64c0d1c9a9110e 0x50c0bb812101d6 0xc0df81b9001e 0xb0c23488ec81d7)))) (q (q (q (w 0x245448688270243 0x6fc00789111206 0x2e4449441fb8006 0xc0dc89a31106) (w 0x21fc5c889248423 0xae600181b9132a 0xd366dc83c1180d 0x39a1d2c2010635)) (q (w 0xb0c5ad40018002 0x37fc701875508d2 0x452073ca63072a 0x12743db44098326) (w 0x142453786151806 0xebc67480ea8907 0x1a4434684f518a6 0x1022075c4e70a82))) (q (q (w 0xc1400181b909ea 0x5dc07584830f6e 0x1a4434685090a82 0x286a075c00309ce) (w 0x3e642ff85c70586 0x3c5470e834d1852 0x6fc0758c1b1ebe 0xc34686910372)) (q (w 0x301c43e40eb89ea 0x2fd4204c98f1d26 0x1a342ae855b09ea 0x123e2848559060a) (w 0x12fe4a7857512e1 0x15b478a868d0699 0x305c60d8a471806 0x3ae27a80eb091e))))) (q (q (q (q (w 0xddc5318e0101cd 0x3972267c003037e 0x1a8459b862b0cb6 0x272c56b85d50ba6) (w 0x11a43a987551992 0x20fc4ab82c313aa 0x268446f8943131a 0x6fc09c84cf1356)) (q (w 0x33844ce44d58006 0x1c2c3c086010b1e 0x1a6c2e38729160e 0x3a6431344e78b42) (w 0x142e34f8e010cae 0x57a273c93b09cd 0x220416189d508d2 0x220c4448875103a))) (q (q (w 0x37fc4ec8e028aef 0x6fc0738b070d36 0x3ac2c440e78006 0x21f47498cc48af7) (w 0x157434683b3131e 0x15f62a385590aae 0x16860758f330af6 0x2a2c2f2c2d301c9)) (q (w 0x175449a88c312ea 0x1a7c28085030aa2 0xddc1e0834d0d66 0x1d4c4e58751150e) (w 0x36e40078c1d18ae 0x2c2434683c08c2b 0x306c69f8f1506ee 0x305c0758fa71b72)))) (q (q (q (w 0x3ae2bd85470b42 0x15ee1d6849918a5 0x308460688d50005 0x1d022d0c0eb1846) (w 0x214461686298586 0xc0de81bf03ea 0x132a0fac5791862 0x5dc01d8c310586)) (q (w 0x12643458c2d0a82 0x3c2d081bd037e 0x30846118c0d0006 0x15e44ab463381d6) (w 0x16841d687488cdb 0x308c6108c0d0b12 0x2e4c48145a181d6 0x5dc01d857912a6))) (q (q (w 0x12dc0dc85410286 0x3084001800f0b12 0x1b7627f88508d73 0x168467886b90765) (w 0x308c6108c0d0c66 0xe944c940eb81d6 0x28dc4ba43a59222 0x195c7018e9b133a)) (q (w 0x171c59345a18622 0x31d4440887f0c02 0x16862d08b0906ee 0x1dac4dc82050b6d) (w 0x2754736858d0e9e 0x268441f89a71332 0x16844d5898d122e 0x10f42a385690d22)))))))) (q (q (q (q (q (w 0x6f40df81b90992 0x20ea319c00f0006 0xfcc41b883f15be 0x32943ac8bf913aa) (w 0x4e45bf8d6b0ff6 0x162427a8691022a 0xc0dc81bf0c66 0x269208ac68d01d6)) (q (w 0x6fc443883d146e 0x26b44bb80030372 0x115a08ac115133e 0xcec037874f1b46) (w 0x2fe447b820115d2 0x18ce00789110006 0x163431984311851 0x268c4cd88391326))) (q (q (w 0x782319c003037e 0x2cdc32d87330486 0x265447985d30baa 0x21fc49c88cb106a) (w 0x1a845bf869d0d46 0xe643a887531396 0x5bc6c4424397c2 0xf3c2758d93151a)) (q (w 0x3c0538d5f079a 0x35ac47a43cd8006 0x92a121c2431322 0x16dc07982d30b96) (w 0x16346c282930636 0x20f44cb8ee30002 0x267c4d48863110e 0x245446d89411312)))) (q (q (q (w 0x275c53089b90dda 0x1d3c3a9824311f6 0x18cc1e68be10732 0x6e40df8691083e) (w 0x3e9c27a85111806 0x3ac001800f148e 0x361208ac1150d1a 0xb0c3b5820501f6)) (q (w 0x6f40df88591066 0x3c485859d0006 0xf364c182438b1a 0x25fc4c3877f12fa) (w 0x1a3408a83af1316 0x45607584c9087a 0x269c4b985510b41 0xddc702441f9106))) (q (q (w 0x6d40b7892e89d7 0x2ba408c8db100de 0x26ac4cc8a3f0402 0x13ac18845b78006) (w 0x298454385b70d5e 0x13ae19d874f0ea2 0x380c41f8cc51039 0xf3c08e84f28c67)) (q (w 0x2ad449746b98006 0x8141888b1501c2 0x26c434f8e230b3e 0x2b5c3c38ac31366) (w 0x1d544dc86f51396 0x140c3a787510ea6 0x64c6ce85c70586 0x6fc31982b90422))))) (q (q (q (q (w 0x3e8a0c9c0030372 0x87c0c989171d3a 0x50c06b8315172a 0x95c12e81b50716) (w 0x35546c983b509e2 0x6e468680a71abe 0x3c00181bd0672 0x265465d887e8327)) (q (w 0xa4c100896f062b 0x16dc2ff85f9047a 0x29844eb8b7109d6 0x21ba1c5c3990e9e) (w 0x245c4838b451976 0x64c5f086410716 0x1ae41d984c50986 0x18cc4468c0b085e))) (q (q (w 0x6e42a38d0d0992 0x6f42b4800f037e 0x1a445b885890006 0x3ac7d381150d1a) (w 0x5bc69d892c8327 0x13cc22981b50286 0x8f435c87690232 0xb0c44685f91816)) (q (w 0x2a1c35a85ff134a 0x221c62b83770ea2 0x3e9c0c989ad107a 0x6e42c485471a1a) (w 0x1a445b88003037e 0x64e08a868d01d6 0x8f412e89ff11e1 0x1d3c2fc838913ae)))) (q (w 0x15c44ea82c30d7e 0x242c4be88331bc2 0x7c41d783b10b56 0x64c0f981ed0b5a) (w 0x6e40df869116e2 0x1a34001800f0b12 0x5f40754193822a 0xe2e0df800282fb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,381132868086438622484014551648798041579527),(1,1294431),(4,1026919682631073927),(6,1026919682631073931),(7,1499231),(8,657604719695413264),(23,114363102478471),(29,117660227911766),(31,16617053857904989653505839888341221385),(32,41210733358394200474602688936630419590),(34,2564878375396853967686837950728964239877324935),(36,563012082136997935),(43,111611974123661),(45,96768768655499),(50,16616688715103144019930474951534026758),(53,824246153117778006),(54,918845935957803149),(57,14630510679),(65,122406174417886809864421391),(69,1582191371073917348503010435743750),(84,62871780463815627174445190),(91,76170960549713328654958606),(93,62871780364736984255660168),(101,14362820694),(111,13651113095330943262770),(112,3166841946425577600608726120151796729356886022),(114,126034796609695310135140377),(115,61149599572551493680587182045848657980),(117,1117007070623236191),(118,11677712430),(132,716156463526002742),(133,6752197464743073595422),(138,74962034874236435128975455),(144,544997684231659537),(146,963870386419859607),(148,12618090910408166268998),(155,8670996654669971448011),(156,9298248950787408126040),(158,109412615340170),(159,8486466158589753508040),(164,71032804635591001771688075),(168,117570471193471488694116358),(173,1825580289944514897476308764278790),(174,6715331001493094449206),(175,11843372707404541722672),(190,614089292290143672756134805599),(193,981886983952621703),(198,14020088508102268911645),(200,9335147004664647131343),(201,74961444569418877168582751),(206,1117009269512274040),(207,139100838666357),(208,5111781294600513140266635513708591),(209,74962329877993984906158106),(217,85222285762590),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,16616688732437931716369072554770653190),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,76170960675831712152543319),(253,1117019165250281526),(259,10846928735012546469894),(260,10847144907794660253702),(264,8929061862785140842522),(268,76169189527147327427338332),(269,1035927981128999046),(270,136903963369680),(273,3468235611326772355086),(276,15532626910815719833608),(278,101716571013289),(280,128104850071694),(281,9335169527061300076717),(287,2213875027614258929690),(289,4644971415486526349133484617547854),(291,70729798237272470224715911),(293,2170465435547780508135207559380998),(294,13355924648406880313355),(295,163425616307353245215308726278),(296,10994736874783114616842),(300,9298217483320551882939),(305,837765199746654346),(306,1053944579064430763),(307,1053937981860438154),(308,1053944578930204810),(310,247606446115881703097323814922),(311,117570471175457090184601610),(317,129207784546474),(324,16913375373),(336,792729753094307879),(338,111829881547431942942285874),(348,73148498426684583623188506),(354,2271877479334687806636249575604240),(357,34156102417216046910119953),(360,7896026205551489114135),(363,74962034928244989195116592),(369,282270278373146871828672757766),(375,1094478076094660755),(376,66527433572440),(377,1089973376620331187),(378,1089971177462849682),(379,1089973376486105234),(383,15385107008019447037972),(386,977399330868134008),(392,9298248970029465772060),(394,599232498004699061706822475824),(401,846779546699489450),(412,136351858475160),(413,21475221521),(418,7505387856700126030729720984199195),(422,623994927855626567801660702749),(437,481918149437308975),(444,3468343696618317594641),(445,134706416558269),(446,2515266397298923014271456770277404),(453,1187935),(454,4243233078744483151910),(456,8633913992795529773222),(457,5111781307899361292857404702457870),(466,11438017253677291946031),(479,12027664488512367419398),(480,76171255841751290015031391),(481,6775131975356348764950071230414920),(486,567013112241980587180884148302),(494,8929210537655454359691),(495,9335092958170114023623),(500,8412692695292820635790),(502,990912328639144095),(506,2028466290842674116885172300431366),(513,12175256455500821782538),(514,12175328519691929477130),(516,76171477310779212319105112),(518,1139539913509396685),(527,5111766453829882002487961952657520),(531,921139219441970303187357696050),(541,932341339932188702),(544,4125806661722910743014263376384913609589063714),(552,7711671377345536802966),(567,247613398288011824690650169360),(569,1026937277300465809),(571,3547423),(573,125358554357905),(574,96768768532615),(577,626472621950179153080387035336),(582,522480785271013458),(583,9150580476488674107592),(584,12470512453668838203410),(599,111830250545370408986271794),(600,113652751979878864227467316),(607,1053962173397418079),(613,614087780320919625167989825584),(614,1288072926217846801),(615,41875590789767136378211655800012341277),(618,623994928445922378160366354461),(619,36574286205933822939684914),(623,517946396431851542),(627,2268274507756242765820337137593297983374601232428674121788),(643,297135835857880420980431011864),(645,62481180327858898616473598721820336232),(649,927828394320977935),(651,31133049944370581283749902),(671,8117553796213278105739),(688,1288077325875011610),(692,121506236194840),(697,827014676888993628745944915982),(699,9298212968722586533916),(701,8966171583096624423118),(702,9298276027367935369416),(703,14462675245236683915294),(711,194620672491619),(712,307042983687456028022492430370),(713,16242262243),(714,9298253517067185127626),(715,15705358563),(716,1859799),(717,136355885244595),(720,41875590789774393364381384316438913116),(732,42041866003513681581386122497939964048),(742,2454431560583041301546289728946210),(744,549957784193497929607120731413282958934050),(747,8194979881215310306588647251050566),(749,15906570445),(750,136355080093864),(751,128108541313192),(752,136355079848104),(754,1032477055855797356682901954585),(760,10551929466763845296145),(771,1026941675279843481),(774,4464621031976145125393),(775,277331515939597768003812868140),(776,13429788191944845393964),(777,13429788193594314162220),(778,41875590750153054973469503417521250329),(780,42041866003513379386973345569864057038),(781,138554371817676),(782,130307833036972),(783,138554371571884),(786,14295613486),(788,4464621029226291863569),(793,76171255562494028257394704),(800,112163609231406),(803,11437828105237896060950),(804,136355885326525),(819,13724936101522781667380),(820,10884029392041627942946),(821,26391433527334),(822,1135020364117303383),(824,1139544312226742453),(827,1139547609687875765),(829,1135043461982863540),(830,1117027414004367540),(831,1135041812513849524),(832,130307833077937),(846,206716307021912),(860,7969961829225024512095),(867,3539038),(868,14351864145614343323654),(869,9298001285247925452954),(870,14499438098204019736582),(871,14647012050793696149510),(872,14315123789751604543522),(873,2312442300355490579888528234397714),(874,14942159955973048975366),(875,15089733908562725388294),(876,15089887040847405711394),(877,1135024761694109782),(878,7600743172038122463310),(879,1058442130840871051),(881,3547451),(882,73148498372617745910333462),(883,15235178663),(884,3481873),(885,3547409),(886,3449113),(887,3514649),(888,3547417),(889,932341891634348167),(890,3416349),(894,238047958712342),(895,963869287847886934),(896,1058448728514674830),(897,14499591230488700059682),(898,13429788193594314154028),(899,14794739135668052885538),(900,14499591248083033849922),(901,3187043),(902,990912328437547147),(903,3186983),(906,3187015),(907,932341341543014539),(908,4243233078744483184682),(910,2332724719933924086383570313297926),(911,14647165200672710262850),(912,1540348726613663766),(913,8043618171433854951451),(914,1058466323049431179),(915,423364206314962958),(916,14315123807345938333762),(917,3547439),(918,1103511116020621519),(919,1135006073687965820),(920,51680335159311),(921,14942313105852063088706),(922,1035947775424774239),(925,1914089222441615402),(927,3547447),(929,3416379),(931,232760536037143348928926007322),(934,80273610948675),(939,2351152),(940,3547457),(941,711649014735487006),(942,1441290430901878830),(943,1035908187906162790),(944,1089951383434608754),(945,80273610948720),(946,702641815480746012),(947,15052993570294320398402),(948,1116972981198831736),(953,3023183),(956,12802463769505168965646),(957,3514703),(960,3187027),(963,13208413754460270772294),(965,423388948615282714),(969,6308618257),(972,3383643),(973,932332543839166510),(975,3514715),(977,1053922586415644778),(978,5111781311525474659921735965524060),(979,10551947485560401289245),(980,76171255918323485374070991),(981,990912328974688403),(983,71032878431571747421151432),(984,8412701705241391390923),(985,1117027414004408500),(986,2040035),(989,1139539913106481325),(991,3416427),(992,8929210537655118545042),(993,3481963),(1000,27506272499040244306853919),(1004,12765561280205473407007),(1005,1040445325188653191),(1008,8053899350),(1015,1026919683100868776),(1018,1859767),(1019,21475319837),(1022,21476286524),(1023,529885489533338745404964667478),(1025,4243215057748501389391),(1026,1053937981860438171),(1030,21475172369),(1031,1288079525166702614),(1032,8486322025257252348046),(1033,8080637788415165923467),(1034,118761551675549),(1035,136128400889713847613745612530154444308486),(1036,1053958323832209555),(1041,21475860539),(1059,684627416971264024),(1077,4612194984015461744688),(1094,1135036313882042570),(1110,10551960978765486702617),(1111,1661967365485568104),(1113,819735405792378934),(1115,837749804301860922),(1116,8634058125577939419334),(1118,927821796849270862),(1120,990912325216264334),(1122,981864992377716826),(1124,7822338331537795268742),(1126,36574286111353832382849049),(1128,9150562459341049888927),(1132,1035948325181448397),(1134,9297942706013082640430),(1136,986391133402873998),(1138,12765709898993713274909),(1140,1121521666105155791),(1142,544997684231667760),(1143,130306826453197),(1239,95667176218673),(1240,196819561537603),(1241,196819561537571),(1242,113813011112078),(1243,1058466323049701515),(1244,3383655),(1245,2941249),(1246,3383583),(1247,2629919),(1248,1445707159513022486),(1249,486447590205374524),(1250,19260735536),(1251,1139544861848338609),(1252,3547184),(1253,3449209),(1255,391843407506694170),(1256,1396163716932059167),(1258,21475762193),(1259,3383599),(1260,1657386792259280913),(1262,3506270),(1263,2842718),(1264,936862535436583047),(1265,51679127060494),(1266,3383390),(1267,4464634545523806421080),(1268,2621617),(1271,3383611),(1272,2028448957264014187371642338213922),(1273,66528238878808),(1274,3481959),(1275,34760011924705551143452694),(1276,8412701700842472407194),(1277,1058466873409683663),(1278,927827293534535741),(1281,21475762223),(1282,51680737902614),(1283,85769423659067),(1285,1441271737995706427),(1286,1288079525166702606),(1287,111227595520068409375907920),(1288,747786511497275891038583717902),(1289,1094477525801844870),(1290,113812742217870),(1291,7932924206644854997131),(1292,175930249535536),(1294,37783396483988588098945072),(1295,14955417426364607916704153666395979791),(1296,7637740263871517638790),(1297,7490080713748104462364),(1298,125358889861273),(1299,3468258128225397555214),(1300,963850593868234838),(1301,6715330993791345016878),(1302,76168193357941247314985006),(1303,139104597278893),(1304,3481935),(1305,3449143),(1307,4612194984015260000273),(1309,2580767),(1310,1135026967227105375),(1311,1134987379708313724),(1312,1026942225773895887),(1313,10551947485560669921311),(1314,3440734),(1315,139103523545288),(1316,1139531116141191322),(1317,12322888959833724805134),(1318,3481903),(1319,25841073528846),(1320,623996742129835780815851347993),(1321,968387732895359118),(1322,125358554357967),(1325,981902378725531702),(1326,125908712865887),(1327,1139544861848600780),(1328,3383607),(1329,66528238829628),(1330,8670811983992216232071),(1331,32989040132118),(1332,932341341542989959),(1333,1139544312092729548),(1334,157783609884694),(1335,16980418780),(1336,3449175),(1337,2810143),(1338,5111736737223424341354503776206936),(1339,3383639),(1340,3088727),(1341,2547999),(1343,932332544376094859),(1344,3800452647788931833870),(1345,8707921672962785788108),(1346,1139536064883155144),(1347,3416445),(1348,3514655),(1349,2535581007851665260734022372622370),(1350,932341340804694166),(1351,932341891634380959),(1352,842260551895662682),(1353,1058448728581857446),(1354,842269348257251467),(1355,64684431183852038587080759),(1356,500184299868763656465291255862),(1358,3383631),(1359,3416411),(1360,34759975017706604842237978),(1361,1139531660124733528),(1362,68725785452592),(1368,1040432130981970062),(1369,8929260079443331440723),(1370,138548934582331),(1371,6308724784),(1372,68725785362461),(1373,1035930179346415677),(1374,1089973374874959933),(1375,1135002774078464046),(1377,13208413754460270542886),(1380,423364755332448270),(1381,1135041812513890484),(1382,8633787858466026315806),(1383,8929278060856559296542),(1384,842269899086766219),(1386,8486340030308973068315),(1387,3481969),(1388,1139539913106604205),(1389,138554371612844),(1390,3383659),(1393,1040445877024571527),(1394,5756032695184325312527),(1395,711652309847171095),(1396,463901001343180814),(1397,9298217483319410770074),(1398,972895730300797011),(1399,3449203),(1400,70730204160225930347012234),(1401,8634058125027579117706),(1403,1067474622420189356),(1405,3383667),(1406,3039553),(1407,8634062630277010899082),(1408,8080642281020750913695),(1409,846779546565034131),(1410,986403778591932555),(1411,68727262249020),(1412,68727262117948),(1413,4612194982365254361105),(1414,932356186829086879),(1417,968387732895285383),(1418,2535600817311215543840439949131810),(1420,76171477310770969337872479),(1421,7651328086),(1422,79172488314896),(1423,14429339750),(1424,7651246166),(1425,102816753819802),(1428,9297861607130432667674),(1429,32989308665882),(1430,517946946456313882),(1431,8633918497494601515146),(1432,2028448957264014187361744988487686),(1433,2028404384168011861222355525255174),(1434,206723823378548),(1436,9298275992726473170974),(1437,3416435),(1438,70730241089747271422206090),(1439,10551929466763308425241),(1441,8053997654),(1442,7651115062),(1443,270242369075757070),(1445,8486466158039661658246),(1446,104576695564619044209549341),(1447,37783101309053563100954672),(1448,936862532081139847),(1449,13651153631026661179442),(1450,8633913992245169733770),(1451,2621629),(1452,3375293),(1454,770096),(1455,1445688469694529562),(1456,32989308600346),(1457,1026941675816779983),(1458,986402131606552718),(1459,11585073224686030372890),(1461,14020088512500852293692),(1462,113257751429198),(1463,1058466323251216591),(1464,16242229475),(1465,129207784136843),(1466,129207783759915),(1467,1058466322848465038),(1468,129207784038539),(1469,37783396492989189209940023),(1470,544997684231782488),(1471,1693419987928932440),(1473,62128715694127),(1474,9150404784419448447030),(1475,32438948700186),(1476,1058448728581857422),(1478,139104597278781),(1479,5111781311528352694316434927059024),(1480,517946396431851546),(1482,1026919682631098536),(1483,16710811702),(1484,9335110971469111836861),(1485,13651108582383788974135),(1486,1053941280395296874),(1487,481935193277063182),(1488,9335079442422691348680),(1489,8154447287109677211790),(1490,986406529451647123),(1491,176479737282648),(1492,32989040230422),(1493,7969930299079226622057),(1495,564566551012904980684949651611),(1496,139100838338653),(1497,990912328639144083),(1498,139104060407989),(1499,130303873360014),(1500,103915594293390),(1501,1139531663749259406),(1502,96218677321870),(1503,73753182850606949716688991),(1504,788221204657979531),(1505,8633913992245169840270),(1507,657603620183785518),(1509,8080642289266014240910),(1510,1103514963975757970),(1511,65977879126102),(1512,1058466323519676623),(1513,563001634427650090),(1514,986391134678106271),(1515,648579922146877455),(1516,247616723276773655335487995922),(1517,9298086821201158496334),(1518,12507189738243388162054),(1519,1058466323049865370),(1520,11678122033),(1521,1693419987324821529),(1522,9664077871),(1523,14020088508102268911676),(1524,102816283836459),(1525,932336942758183047),(1526,13577366650333239574576),(1527,3449191),(1528,1040449725315760270),(1529,114363102093451),(1530,1026942225773961416),(1532,936862535503962271),(1533,563016481660141627),(1534,968388282987135177),(1535,986406526565638286),(1536,99517681959056),(1537,125358889951436),(1538,136904500256972),(1540,846779546028318867),(1542,125359158419656),(1543,1693419988130127897),(1544,13872514559911175839769),(1545,1089970077414260850),(1546,8043744266731232739423),(1548,2028404386284037923462673126735878),(1549,1117012568180719711),(1550,981897980679020598),(1551,981897978665754648),(1552,119861130412127),(1553,125908444364895),(1554,37782879907582384925958161),(1555,1094477526070542490),(1556,9335169527061367455961),(1557,1053959974374162527),(1558,963883579619401744),(1559,963883581632667694),(1560,117661569515615),(1561,13577312602188029493265),(1562,355817359065563153),(1563,981902378188660782),(1564,981902376712265752),(1565,130305953980587),(1566,119861129642079),(1567,1058466322915647686),(1568,139104597270716),(1569,30239925600278),(1570,120410617782426),(1572,1288077324264357913),(1573,563016481593081944),(1574,43432789884945),(1575,481935743771099215),(1576,927840490828922958),(1577,8634067138824709456076),(1578,116009685147786),(1579,21475860509),(1581,986391685037965471),(1582,8670992143371883397274),(1583,13356005721448725102666),(1586,10551960980964509982742),(1587,3407966),(1588,8929070911221921120426),(1589,3473502),(1590,9335169527061367455956),(1591,8670987639222433071242),(1592,409871001766641678),(1593,51679127093270),(1594,138548935000125),(1595,981870488190181403),(1596,423381797762678801),(1597,34759975017706601956188174),(1598,139104597410005),(1599,120960977158227),(1600,423388396711567382),(1601,770108),(1602,563013732344250460),(1603,8412557569709464420506),(1604,7505328435577908255056601729613842),(1605,139104530301141),(1606,3514711),(1607,76473745623141674552754376),(1608,120960976576539),(1609,7896026206101178564742),(1610,64684246680382504069873798),(1611,8634067138824709480654),(1612,8043744286519219970071),(1613,423370803921633306),(1614,1049465170840576134),(1615,8929215044004330725581),(1617,423386197420032025),(1619,76473708765677376149045455),(1620,6936818045462168944774),(1621,56522964173095614076338190),(1622,76473745632148873740386504),(1623,463901001410535446),(1624,29058629680),(1625,4746653365566915466453483746058440),(1626,792729753094414482),(1627,103366643630131),(1628,1139531116543705242),(1629,4612231017210325631005),(1630,1139544860908806301),(1631,8929215044004330766538),(1632,103366643761299),(1633,9298217483321558556876),(1636,62129386946608),(1637,29059686448),(1638,2974039),(1639,990912328102273183),(1640,103366642786331),(1641,136128068440738034159215693611858126782470),(1643,103375480398456633684475911),(1644,1288079523287638030),(1645,51681006321693),(1646,12322848430735546228806),(1647,1932094270001618958),(1648,916177787583101432530488442964),(1649,1630361895557636173),(1650,1058466873409495179),(1651,136355885252787),(1652,76473487341698646741295319),(1653,1089975025887764626),(1654,8929066404872709161106),(1655,76473597954592049942847644),(1656,1090000317138518221),(1657,114363102224523),(1658,1040445877025063113),(1659,15089945614031377539106),(1660,981871590655615111),(1661,175938773155887),(1662,13208413748962376736809),(1663,599233709255209296722970951818),(1664,599233709292125307270466224332),(1665,139102918713405),(1666,1058448728716075162),(1667,1135007165749575709),(1668,11437508310083813433366),(1669,1288077325875011598),(1670,1058460275534192779),(1671,1094495119531794579),(1672,1058460275534569670),(1674,1094477525197996179),(1675,8117553796212002873523),(1676,1630397080533745738),(1677,1040445326933483655),(1678,990912328840241299),(1679,990912325082046547),(1681,1067478470241165512),(1682,76473708765685620539818156),(1683,12618090910408166268950),(1684,8929066404873044705419),(1685,563016481593032764),(1686,9150422813659485626426),(1687,9187568545176204550346),(1689,2535600816102142132265419658395682),(1690,810742502202146832),(1691,21475860533),(1692,14315123789751940145186),(1694,122407096840658888262115334),(1696,21475319861),(1697,14905419600110645796898),(1698,986403780672577695),(1699,102816485294234),(1700,819754099772031030),(1702,792729752825897095),(1703,1058449279075868826),(1704,986375739837407374),(1705,932356186829086859),(1706,8486322025257252274310),(1707,139102986346675),(1708,896312544523829383),(1709,981897980947456058),(1710,120960977551507),(1711,936862535235526815),(1712,614092012594657280801826586802),(1713,12617969311018801094687),(1714,6899902026121131114550),(1715,8670987648019868237962),(1716,932341891634348177),(1717,544997684231733295),(1718,109413622153383),(1719,896316391606640786),(1721,9335079442422691332250),(1722,711654511420612638),(1723,6863008500583537827867),(1724,1103514961828012178),(1727,1135011021960085660),(1728,1135011021960126620),(1729,1040440927074992270),(1730,30239791300630),(1731,98416425255046),(1732,579425458483194356600140841094),(1733,819734300642910255),(1734,931007080798114404911949865040),(1735,130307833036971),(1736,4612194984014522048529),(1737,788210208669253766),(1738,175925820260381),(1739,517946946456313878),(1740,1040445877024710791),(1741,837756402579406875),(1742,1441254145810104433),(1743,138554371711148),(1744,11142297321521979711502),(1746,8412701699742960402574),(1747,7584071727),(1748,13651113095330943262802),(1749,111829918476942290041921591),(1751,1878064824006098994),(1752,1396179110363324454),(1753,13208332681419566997542),(1755,6899884008966661201934),(1756,1135026966690234463),(1757,76170960549713331943768078),(1758,986404327542382734),(1759,932325396946477086),(1761,990912328437588107),(1762,963870386017198219),(1764,391843407372533785),(1765,8671005660219421343883),(1766,1139531665762648237),(1767,8043428996612488831055),(1768,837768498281513018),(1769,819699667704397841),(1770,71333560152741101678542877),(1771,846779546095444138),(1772,846779546095444141),(1773,810742502202261534),(1774,76473487157030168680571050),(1775,9335169527061367193780),(1776,98967590600816),(1777,1896081971362013287),(1779,842260551761551502),(1780,815247750492995727),(1781,963886882651299986),(1782,71032804599555056316268682),(1783,599234011486632664189098901639),(1784,1139539913509036205),(1785,968370137823658119),(1786,842269349196808334),(1787,12322906976431257542726),(1788,6774904225824438227951665614864398),(1789,986391685037899935),(1790,510085402036187522577743298694),(1791,9298248997517256466510),(1792,73148645725928042867335277),(1795,7600878270131204579382),(1796,8486321992267675230262),(1797,1139544861848338604),(1798,71032730812578761746538634),(1799,1058470170803527855),(1800,614092012926716688527107997874),(1801,614091408057942482793086238886),(1802,1135028616763613340),(1803,932341340804661275),(1804,8633787863964255625246),(1805,139103925903541),(1806,981897978128883728),(1807,792729753027223687),(1808,128657693171867),(1809,13577348635934797389872),(1810,13577348635934797389871),(1811,1139540463399272636),(1812,96768768688143),(1813,12765628834750780792858),(1814,990912328639144093),(1815,12765628834200420605963),(1816,13355929156955920621615),(1817,1058466322915647630),(1818,113813010899089),(1819,842273747645841542),(1820,83568655515672),(1821,9150548930945954291766),(1822,136355079921832),(1823,74959009283906837427200087),(1824,117112015798416),(1825,4908922546521090517159659511070923),(1826,986380138286637190),(1827,9298212923638247186507),(1828,127004197142558),(1829,8634058125027780444298),(1830,8486047261693477044272),(1831,463045192032731044088036507760),(1832,6936818041062713122950),(1833,837756402579759239),(1834,1026919682966642856),(1835,9297996768449997275194),(1836,13208386729564038815782),(1837,8670996655768945770638),(1839,108203104088588605979025455),(1840,13873068562593491091514),(1841,9298194954321929101383),(1842,4746653365566915461945481910894726),(1843,38884584370724171464149310769110007942),(1844,69521130766643865874161798),(1845,792729752087707787),(1846,9298276032309361516649),(1847,117112150016144),(1848,8707921672960638042284),(1849,6752296548333794738314),(1850,103366643605651),(1851,936862533691826311),(1852,1135036313881641130),(1853,9150675058121249792105),(1854,9150639029324163661929),(1855,564555066033151200969620537478),(1856,1116991675178483832),(1857,9298249001915302977622),(1858,13355924648408021327914),(1859,1058449279075877039),(1860,8043492070650799120522),(1861,73148092724462484783751307),(1862,13651113095330339184727),(1863,139104060399804),(1864,111225640025575109828149265),(1865,1135043461781430389),(1866,76171477310752275358351477),(1867,8412557571359201657000),(1869,1135040155125457008),(1870,9150675031733708955702),(1871,8929291605748087439565),(1873,103367400738063698075312153),(1874,1035947225669820618),(1875,1693419988130340967),(1876,711647909250457630),(1877,1094478076094898346),(1878,16242204855),(1879,824252750724522122),(1880,103367622207080622914215958),(1881,74961518347386323484606616),(1882,76473708765685620539818161),(1883,1135036313881682090),(1884,1053944574902657067),(1885,120410617364555),(1886,8080516174183870578843),(1887,8486430102296889712670),(1888,9187568547375361794232),(1889,1396179110363324438),(1890,1139513522210095258),(1891,175930249445405),(1892,981870484633411611),(1893,86446239585475346231975950),(1894,8486484121854260568154),(1895,8633913959255793655859),(1896,963853886832238615),(1897,8633913996085943459883),(1898,70729023428980979902242951),(1899,711654509138894875),(1901,6862891406993494630427),(1902,963870386016215063),(1903,86447494243346119557873678),(1904,1035926881885814886),(1905,9150620988537844391975),(1906,1094476967924981783),(1907,1396163716931960863),(1908,270242369075757094),(1909,10847144907794660253719),(1911,423364205576634385),(1912,916151800548492185391416082482),(1913,69520097501250267151548464),(1915,792729753027199111),(1916,7895918079570966880271),(1917,1035889492785487943),(1918,6862837345655286128655),(1919,1058470171944280203),(1920,846779546430816403),(1923,1914089222441812010),(1924,932341891634380939),(1925,1058466873409659027),(1926,1094495119531524243),(1928,1135035762783133774),(1929,1058466322915647623),(1930,981897978934190108),(1933,9298140900131283918875),(1934,9298276038905625821272),(1935,1058470170803527819),(1936,113648325319814054893781104),(1937,4612194984015730294826),(1938,86446239585475346231975958),(1939,4612208498113751269468),(1940,8670987639219748421766),(1941,9150512881256066572303),(1942,71031291808897980798419078),(1943,126035128925842303265628252),(1944,9150269686874108518416),(1945,139102919524560),(1946,626472622208501124104784871568),(1947,9150548933144977547322),(1948,76171477310779759725887576),(1949,8486484108109022879815),(1950,100949475365900790123339790),(1951,8634040080387332194393),(1952,8486484144393913065499),(1954,8486466127797655748697),(1955,8671005660219421614219),(1956,122407908650548009959440401),(1958,76473487341698646607061201),(1960,931000429418836385940131184753),(1962,15052930516600733884422),(1963,7674777890848593273003),(1964,11584825526706189361181),(1965,11585118260681968443421),(1966,1414224295265525810),(1967,1035947774887903327),(1968,981871590654828571),(1969,76170997623344365080494214),(1970,1360149213027319846),(1971,29059063855),(1972,1135036312606597259),(1973,4746393366420488496021469271588904),(1974,12483747926),(1975,6936818045460759527558),(1976,6899798441129537486876),(1977,73148683042805687247913099),(1978,842257802512646278),(1979,1139531116342124698),(1982,9150427321111833264248),(1983,203417369329699),(1984,9335115471767922368667),(1985,7416487435122425118868),(1986,8486466158036507517062),(1987,8043721780623295242378),(1988,8117553796213210980506),(1989,109412029908202684592807978),(1991,8043618170890005594247),(1993,9187505489833484738763),(1995,8929188018007982620816),(1996,119860592771167),(1997,623996738809016472448807919664),(1999,842270998598467723),(2001,9297996768450601451612),(2003,1139536064547520712),(2009,1117010369157464159),(2011,76473266012298258220015771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d641c589d51065 0x1a444be8b7f0ff6 0x7b40f8898b1bc2 0x64c27a817d03e6) (w 0x7947b14115822a 0x3ccc2be858882fb 0x6bc22b4193822a 0xc29e854309ca)) (q (w 0x45407587b117ea 0xf344bf438b8326 0x1a444be84c9087a 0x261c0dc84090906) (w 0xe2c4c5868d091e 0x3ac001819309ea 0x7f41144115822a 0xb0c2818a8b007a))) (q (q (w 0x1cd461e8b7f0b8e 0x198c33086b50d16 0x2c2454389cb1d06 0x315c1bb87510ea6) (w 0x259c4168fa712d2 0x297445f893310ee 0x151c08a807314b6 0x15a400781bf0372)) (q (w 0xf62c48003037a 0x194c29a868b027d 0xddc5d48409059e 0x263c43e80fd09fe) (w 0x16b44ae898b1216 0xf47998c0d0b4e 0x16240dc81bd0ad2 0x4540758003001e)))) (q (q (q (w 0x272c5bf8c3c807b 0x21dc62b81938ea6 0xf427a80030372 0x45439a807312ce) (w 0x8a608a868b147a 0x1b041b081930729 0x291c0de851f0cde 0x13d434587350452)) (q (w 0x1cc4b38a5d007a 0x1ffa0c9c003022a 0x8a64b380030372 0x1164017809d1451) (w 0x13d4114438b8006 0x64c4b28959007a 0x25821e6c11500e6 0x8f40ff85fd0496))) (q (q (w 0x16f415a8b47149e 0x115461b80bd00de 0xc5fc838b08b2 0x256c499800f14b6) (w 0x37140da440980e6 0x22e420d845317e6 0x2d1a229c003001e 0x824364806f0482)) (q (w 0x1c4c0f0831b036a 0xb3c06980010e52 0x18ac1af846b1e92 0x2f40b785d30586) (w 0x34342f98c15187a 0x16bc6cc840908a6 0x24cc45f80eb0d2e 0x12ac1d68c3912b6))))) (q (q (q (q (w 0x6e443b8c290bfe 0x298c32d81bf105a 0x1bfc10f819312ca 0x1d3c53083850702) (w 0x1a8c3aa8ad70dda 0xd841ca87531396 0x6f428f84c10d82 0xf3451e8a470076)) (q (w 0xc0078a5b14ba 0x13d408a807312ce 0x3bcc0d04001807a 0x19045f082d71652) (w 0xf5401a82cf1786 0xec22d868b1ac2 0x15040a18177035e 0xeb40df81b9001e))) (q (q (w 0x12dc075800117a2 0xc0de851f0982 0x245a0c9c03d022a 0x2dec6e841a19d3a) (w 0x78c51f81e702ee 0x1d8445981e51452 0x3c6cc8d1d0a82 0x6f428f84b70a7e)) (q (w 0x64c01e81150006 0x1a5c00080eb181a 0x30340c9800f022a 0xfb449642418002) (w 0x218c44380fd09be 0x9044b389151352 0x6f428f84b70326 0xc0078c0d0372)))) (q (q (q (w 0x64e000803d022a 0xeb45e884c114bd 0x64c2ad81bd0a3e 0xf408a80eb0006) (w 0xec446840018002 0x4001803d022a 0xf60d784588003 0x3ae4a9857512e9)) (q (w 0x16343028cfd03c1 0x17fc7a48a83097e 0x388c4a485010cb6 0x26cc4d88b7f0d3e) (w 0x26e44e58ad71b9e 0x1d3c3a9875511da 0x3e644ea82c30b8e 0x3d7c2cc868d01d6))) (q (q (w 0x307c0df8e1d0d22 0x30741d38003037a 0x46108c1b001e 0x36dc7a08924822b) (w 0x64e4b788f30a62 0x3c4888ae911ed 0x2c401c86c88483 0x14c44368279029a)) (q (w 0x1f342bf8db70c22 0x3d2438487291ce2 0x11ac28085ff0b46 0x2dfc71189b31362) (w 0x66412085c711da 0x26e43cc85e30006 0x2b5c3a989cb0e9e 0xe61cc87550dd2)))))) (q (q (q (q (q (w 0x3c4138da11049 0x245457488fa8163 0x1e640c980b10072 0xe640f4874f13ae) (w 0x36c05e8be10082 0x1a342cc8481094e 0x6bc70a84f30d52 0xfcc03780a30362)) (q (w 0x15a40dc81bf0d22 0x22e422a845b0a8e 0x14341e285891abe 0xf5c1d483a7001e) (w 0x6f408a843d00e6 0x38201cc0010006 0x162c1b0863f0a4e 0x176411e85c31982))) (q (q (w 0xb3c17387ef052a 0x7fc4eb8afb0dea 0x1d446db81f703f2 0xad45278c150e9e) (w 0x8cc03781af0676 0x22e422d8c371a1a 0x36643458b211abe 0xeac1d385af078e)) (q (w 0x24cc45f8959022a 0x296c0de8c3912b6 0x38540df882d10ee 0xec2a380010372) (w 0xc00780730072 0x30dc0378ae88083 0x3c52d8bf9136a 0xc03981bf105a)))) (q (q (q (w 0x18440ef86668163 0x12cc7a487cd0fd6 0x2b5c34f8b7f1c46 0x1d4c3aa846b1396) (w 0xb0c4ea85c711da 0x2c422985e3187a 0x10439a86970c5e 0x4541d38e150d52)) (q (w 0x40de895b1266 0x20b40dc8967001e 0xc0398039037e 0x8a42f78bbe8083) (w 0x257c5908ce70b86 0x293c5748db703ee 0x30dc03781af056a 0x357c45c845508b6))) (q (q (w 0x162427a83ef07c6 0xe9c0df882d0082 0xec4ac81150752 0x3c52d80010006) (w 0x361201cc0730072 0x3c48a88fb1dc6 0x4561618b4e8083 0x269c63a8e9b0d65)) (q (w 0x268c26f89288327 0x11a41bb8b4e83bf 0x7fe319883c83f3 0xddc114c6571611) (w 0x21fc58f899905af 0x23e21e6c4c90fc2 0x32bc0d0440991ba 0x1d4c4e5869f0812))))) (q (q (q (q (w 0x2c22235c00f0732 0xad447e8abf0812 0x1514031881108d6 0x13bc0d681b10f4a) (w 0xf340778119023a 0x6e40df800f0c66 0x2843d2446b8006 0xc2a381b90136)) (q (w 0x102457481a08907 0xcec3ae41a1801e 0x68434f87fb0eb2 0x14dc5d1806f0906) (w 0x18cc23584f3093e 0x6e42a383cd037e 0x2c143d241a18006 0x13bc0d681b11022))) (q (q (w 0x6e40078119023a 0x752204c68d0006 0x13cc0ba8bc30796 0x23845ff8ba3036a) (w 0x120a235c50d0006 0x11ac0d7809b167a 0x1a3400185470812 0x171c4ec8f108813)) (q (w 0x2a1c31981931c46 0xe643aa8ad70ea2 0x23ec795839288d7 0xf342048be108d6) (w 0x6fc0dc8f330d1a 0x162434885470006 0x102600080390a1a 0x13bc0d687250f49)))) (q (q (q (w 0xc0dc8119023a 0xf2c279446b8d1a 0x5c40d785371b26 0xc42247c50d0006) (w 0xc4635a86af06ee 0x5dc0ba853918dd 0x8c5d581a08967 0x6d45bc80ab0796)) (q (w 0x166434881bf0966 0xc204846b0d1a 0x143479985890a8e 0x23b2011c0010072) (w 0x48474d41a18586 0x2c041ae43cb9bfe 0xc5848fa306c2 0x255c09089a68967))) (q (q (w 0x3bfc24783cb0966 0x16640df86330046 0x6e434883cd0d1a 0x151c001840908d6) (w 0xe42868f330b12 0x11a44d240238002 0xed40378445079b 0x14d429c84f3036a)) (q (w 0x1ad42ff85f707e6 0x1d3c3a88a9d150e 0x20f4443837718ae 0x11ac0118955135a) (w 0x16242a384090b32 0x428680391e66 0x8e00181bf0372 0x25a20bec1db02f9))))))) (q (q (q (q (q (q (w 0x15dc161894503f2 0x30b40dc8c3103ea 0x3ecc6158003037e 0x30ba0fac5470046) (w 0xec5908701195e 0x1d4c4e58be3120a 0x30ba0fcc00f0732 0x7e415682b50552)) (q (w 0xc401283f10b8a 0x3bc00781271ade 0x25147488b2083f3 0x18bc7d9868b0996) (w 0x27543aa8ad70586 0xc0de81bf185a 0x8c222cc310813 0x123e336896888d7))) (q (q (w 0x9432b8b3507e1 0x3c0938d6f03f2 0x2c2461a8dfe804b 0x8f412e8361185e) (w 0x7e6247835f06b6 0x6f40d880d30049 0x9600181bf185a 0xc0c14a823d1bf5)) (q (w 0x3c24182f5185e 0x1bc0018b1902ee 0x16fc6c08a928907 0x37f412e8aeb06ba) (w 0x944708483000e 0x1d4c4eb89cb03f2 0x30c416189d50e9e 0x2c640bb8f730d2e)))) (q (q (q (w 0x160c2b481f508d6 0x6e47d980010a8e 0xc0de81bf185a 0x8c2478039001e) (w 0x21dc2bc8874804b 0x36c68280aa83eb 0x12940038dbd03f3 0x340420a81770a82)) (q (w 0xe9c2358cbf1632 0xc0df80010752 0x9601280390046 0x240c4288dc91289) (w 0x1d5456b862b08d2 0x30c40fb82c313aa 0x1a5c2ff85ef0b86 0x111465f8c291a02))) (q (q (w 0x6fc61683a9074e 0x156c0078003037a 0x9479983e307de 0x8e01180390002) (w 0x272c35a8d330d45 0x198c3a88753150e 0x13fc5318c570cc2 0x25942bc8952804b)) (q (w 0x120e265895e88d7 0x6c427985350b11 0xe4001845508b6 0x401183c50a1a) (w 0x35840698a8c8967 0x104429a85391b26 0x29c6af8bf90792 0xe40008003001e))))) (q (q (q (q (w 0x6d225fc4b30046 0x14e41e48d611b0e 0x3c4da845b0a6a 0x8c01c80010006) (w 0x3f401d44c58966 0x3c1678a131886 0x1d9401287628997 0x14d41c5874d0396)) (q (w 0x28c26586530942 0x195425f8be1098a 0x151c0df81b91612 0x1a2c2cb88130ad2) (w 0x6f401c80230966 0x18a443f41cb8006 0x6e41bb8c7510ee 0x94488438b8006))) (q (q (w 0x241448088b110de 0x3c0dc84b30396 0xc0de85690a8e 0xddc1c5881c804b) (w 0x72e00181bf0372 0xbc0d78f0d03b5 0x103c7198cc31a1a 0x8c00083a70006)) (q (w 0x72c012402f8072 0x6f42b4868b0966 0xe42ad802f0006 0x269c1618f9a804b) (w 0x944b4883f1332 0xc0df81bd0966 0x9601c855b0d16 0x23ec0538e33097d)))) (q (q (q (w 0x299c58482010caa 0x221c4cb80fd06ee 0x944b38915135a 0x8c2a3855b0ad2) (w 0xc0de81b90966 0x963458039001e 0x444598ae90ebd 0x6bc2a084a10f36)) (q (w 0xf8c1f4806f0146 0x1a2c0128dc30b12 0xe400083ab0752 0x3c00181bf0046) (w 0x180479f86a0804b 0x24ba017c3111c02 0x23f407e84df1956 0x245c4b488891356))) (q (q (w 0x72e00181b9001e 0xbc443818d133d 0x2a1c4e58f210396 0x2f841cc87510ea6) (w 0x115422d853900de 0x41e38c3f1abe 0x6fc0dc84b30046 0x15a401c855b0a8e)) (q (w 0x3c34b8003037a 0x2132017c0250966 0x3f44eb88491422 0x2dc1cc8d850e9e) (w 0x20646538be10076 0x170c0fb81d50a82 0xfbc00781bd037e 0x274051806f0b26)))))) (q (q (q (q (q (w 0xea41f183e9035e 0x357c34b80030756 0xbc2c483e3187e 0x8c01c8001004a) (w 0x600780030966 0x23da011c377160d 0x3f46214025874a 0x24142bc8902805f)) (q (w 0x15e44294039801e 0x1a0c000431190a2 0xe963438c208717 0x37221f4c9d9106d) (w 0x30c21f7ca8b03fa 0x123c2a38c2b17ce 0x2db41f7894c8967 0xfbe16189311176))) (q (q (w 0x30d401d825d185d 0x8f461883ef0af2 0x1ad42ff84b30bf2 0x197432f8751150e) (w 0xddc1eb8b09072a 0x123c01c846b181a 0x1a1461181f5185a 0xe942ad86870f6a)) (q (w 0x1a6400785470ad2 0x6fc0de81b90002 0x246a1f7c38b0006 0xec2bc80fd09be) (w 0x17aa259c039001e 0x1af456e848f0c02 0xe543528c310e9e 0xd6c1af8361047a)))) (q (q (q (w 0x3a7c1f984a501b6 0x12cc0bb85430a82 0x14546028cf11856 0x30840fa831108d6) (w 0xfbc10e85891846 0xc0de81b90002 0x10bc22943ef8716 0x1a1c1f78003037a)) (q (w 0x2c409f44538002 0x80477440b187de 0x17e411e825d11d6 0xec1bb86b50bfe) (w 0xc0dc8877001e 0x9741e48d54897f 0xc00780a71abe 0x17e435d8358898b))) (q (q (w 0xa4c18d823d059e 0x291c26288eb0402 0x298454384bf12d2 0x27543a7875113ae) (w 0x2c42298c3d0586 0x1f8452e803b105a 0x1a1c3da8685172e 0x434c800f00e6)) (q (w 0xc2a383ef037e 0x9a40f48d6c8163 0xc24760445396aa 0x114c1ad8df5071e) (w 0x35546c98a8d01a6 0x2fe41e483e50a72 0x6e400780a71abe 0x1a1c409855b0716))))) (q (q (q (q (w 0x1a1400181bd0162 0x249a069c3ef0002 0x3f43728871031a 0x6bc6dd80b70396) (w 0x1d4454381b900de 0xc0df8be10732 0x24ba05bc00f0076 0x21c44938929031a)) (q (w 0x238c2c68c248397 0x243c489890d104e 0x3bc0e586e5122e 0x11641f98539036a) (w 0xe2c0dc800f016e 0x1a1c0de85690a8e 0xe643a88a870d0a 0xfbc058855b17c2))) (q (q (w 0x2de00181bf0002 0x25844b1818d12d1 0x63448841cb90ee 0xbc48b890f10de) (w 0x5dc59782cf0396 0xe643a88a87016e 0x15a42a381b9001e 0x2f840de86871026)) (q (w 0x41f780b10ab6 0x2a3205bc003037e 0x34c1ea85390066 0xc05b8d5f17f2) (w 0x1a1434380b107de 0x15643da8cc30002 0xfbc00080b10ab6 0x256451b8c3c8163)))) (q (q (q (w 0x1cc41681b910ee 0x4058821d037e 0x10c475240b78006 0x25a435286850d7a) (w 0x29744b08c05016e 0x162410e83ef00e6 0x270a05bc0010162 0x34e1bb86010b1a)) (q (w 0x29bc4be89830e5e 0x7c443e897f130e 0xfcc7c981f303da 0x6e405b8685197e) (w 0x8741f7838b0006 0x405885890a2a 0x297434287ae816f 0x72c2078cbe8397))) (q (q (w 0x162428a8519016e 0xe2c1f780b1043a 0x117c0d040018002 0x161400040b18002) (w 0xb0c0af89d4816f 0xa0afc00108be 0x2bec64441cb837a 0x230c36b874f0f0a)) (q (w 0x53c0a58395126a 0x2e441b380f301f6 0x87603982dd09be 0x3e621c5c49709e5) (w 0x3d7c0df8e1d0162 0x30840018c1b0d22 0x26421e4cc210d0e 0x107c4d243ef8162)))))))) (q (q (q (q (q (q (q (w 0x107e00083c908f2 0x39b40af85a1133d 0x107c0ff82c31992 0x41e4847908be) (w 0x57c1f7899e83ff 0x117c1618cc91cda 0x154440e43ef8002 0x7fc1f7882f107e)) (q (w 0x11e400181b9083e 0xc120ffc0010792 0x13d42848c03171e 0x4348847108be) (w 0x29ac5378a54860b 0x87220fc00108e2 0x220c494821d8b1a 0x268c488899b1326))) (q (q (w 0x131600181b9001e 0x21fc492814f0571 0xae600181b912de 0x267c443821d1259) (w 0xc0dc8e7b0b8e 0x20a2265c2b9098a 0x20dc41d881d043a 0xae42658cc90586)) (q (w 0x41e4847908be 0x87626280030372 0x245448680b1104d 0x11e400784c5043a) (w 0x2e4210ec0010792 0x2c441944c5829e 0x1a4434681fe8997 0x5bc0b9876283ff)))) (q (q (q (w 0xb3c5f485ec89cb 0x2bec6d480df0a4a 0x2a32275c58d15ba 0xe5431283611ca2) (w 0x1394275874f0676 0x12ac25d821d0d72 0x1954537858714aa 0x11c42c281ff14be)) (q (w 0x20e44cd868d1346 0x1a444c9897308f2 0xf2400181bd10be 0x17940f045098002) (w 0x1b0c28ac73306c2 0x18ac2ff86050c06 0x232c2e985d515ae 0x2c7c4bd89911272))) (q (q (w 0x33243a8875510fe 0xb0c4ea80b11c9a 0x1466348800108be 0x29c1538f8109d5) (w 0xab45f087f10bfe 0x23b4457869f0c4e 0x2c7441788350b8e 0x117c0018519106e)) (q (w 0x1954348847900e6 0x41e4847114be 0x2754275874e8a33 0x20f44cb89a91efa) (w 0x87428c899f12ee 0x6e4348868d08f2 0x12ac28486550006 0x29bc52a84bb0d72))))) (q (q (q (q (w 0x11c42c281ff14be 0x7fe1e480010b0e 0x218c42d81a11035 0xc0de850903fe) (w 0x41e4847908be 0x8c43b41a18d22 0x28f430080030372 0x1cc0d08961187a)) (q (w 0x18340d080730db6 0x259c22f8a3d0c02 0x11e44168c3d12c2 0x403981a10792) (w 0x180c28a8e2683ff 0x175431585ff0c0a 0x1d546648ad70ba6 0x275416188770ea2))) (q (q (w 0x297c61c86550372 0x29ac52381bd12ca 0x20b452a84ab03fe 0x24cc4ad8961187a) (w 0x259c52e8a5b117e 0x117c001800f0342 0x11d423c847100e6 0x35520d0c0010792)) (q (w 0x1a1c0d041ff84b6 0x13ae0dc8002843b 0x2562284c68318d1 0x20b461e8961146e) (w 0x13ac43b800108f2 0x145610e80730792 0x14544b48a47191d 0x11d40d0821d14ba)))) (q (q (q (w 0x403983c908e2 0x36a457e8c568343 0x268c4c988831d36 0x325c24089a51336) (w 0x400185850372 0x269c348868d0342 0x26746c8892a843b 0x154c27345159076)) (q (w 0x2dac2e986090c02 0x148428584cf01ce 0x6e42bb83770342 0x20f2267c003037e) (w 0x142e4cf84e782be 0x422f8515099e 0x1d44543874f15f6 0x1d5456b87531396))) (q (q (w 0x6fc0dc857718ae 0x33ac1af44cf8006 0x106403185199bf6 0x150c2a0842d093e) (w 0x3c2c284cf02ee 0x13240d080010006 0x57c4ce44cf843a 0xb0c414451f9076)) (q (w 0x2b5c3588bed06d2 0x1a843f987f9150e 0x1804000845f0cae 0x10b420c44e789ce) (w 0xb4c1b780e48a4b 0x181430187670db2 0x2b5c2ea869b0c56 0x14043a887551992)))))) (q (q (q (q (q (w 0x13544ea85030586 0x6fc4448865107e 0x117c00181b9037a 0x250c46f89a10002) (w 0x3c48b89ab131a 0x133e34684ce81cb 0x26b434680e50439 0x3d3430c40e5899e)) (q (w 0x29bc64b849d0926 0x68400080e50ab6 0x876520800081cb 0x1ae46e18d1d0ec5) (w 0xc1d98c030926 0x874000847508e2 0x1e8c0af8010899f 0x11e418286b9147e))) (q (q (w 0x124c6e1868d099e 0x11d423883b31a3a 0x684072821d0002 0x6b427943058006) (w 0x1504226830519d2 0x1a341d984930a7a 0x11c40d08003043a 0x87600080e508ea)) (q (w 0x304c348824312f9 0x262c4bf89830d1a 0x8740f981ed03e2 0x39626480e5087a) (w 0x20a410ec3691b2d 0x39634380e48487 0x30b408ac3770229 0x308c247847b1862)))) (q (q (q (w 0x39422f81f51856 0x155c2ad80010a8e 0xeca182c1a10aba 0x45443e44cf9306) (w 0x29044bf8833131e 0x15742ad854708be 0xc1423a84cf08f2 0x421a81a10aae)) (q (w 0x10d602e81b4860b 0xc0df815f1859 0x13560728c311856 0xd84531868b1e89) (w 0x31b435e86c30caa 0x1d5456b862b0bfe 0x39044ea80b10586 0xc0de81bf185a))) (q (q (w 0x123c6188fb308be 0xc14072800109aa 0x126432a8e1089ab 0x2ea409c8a63059e) (w 0x217c07e84ff06ee 0xc0dc81bd1106 0x269407289630342 0x11d4267800f1222)) (q (w 0x135400089a708e2 0xb740bb89288a63 0x195425d84d71ae6 0x14c420f8a5f1346) (w 0x260c4d28911099e 0x684001800f12c6 0x11d4238830501ca 0x249a267c00109aa))))) (q (q (q (q (w 0x11e428f84e716f6 0xec267800109aa 0x20d226bc00f01ca 0x57c31385c70d16) (w 0x14c6000845f0c02 0x14c441b868b07dd 0x6e46ce875515ae 0x426a84790006)) (q (w 0x57c40d4531899e 0x243c0af88268a6f 0x11e4298850a8a7f 0x142e267800109aa) (w 0x135c6968b7b0a3d 0x133c00084d508f2 0x135e00780e50076 0x147c71d84e7121d))) (q (q (w 0x11e4072800f09ae 0x142c267800109aa 0x133a26bc003037a 0x135c41e899f02be) (w 0x135e00084d508f2 0x310c16e868b1355 0x20fc26782c307de 0x1354000892f08f2)) (q (w 0x245c072803b01fa 0x135c432800f09ae 0x25f21f7c003037a 0x126434583b30996) (w 0x8dc77b8be08997 0x117c2e28e3d1992 0x132c0ce44d78002 0x164c709419d8932)))) (q (q (q (w 0x49c62a84d7033a 0x11340da8dbd037a 0x5dc2a08543089e 0xc0078dc307de) (w 0x11c418280e50342 0x426a847508f2 0x1344761419d899e 0x1a844258861109a)) (q (w 0x24521f7c00f181e 0x29844e583ef0346 0x367401d874f0ea6 0x6e40de814302ee) (w 0x107c32a84bb1ae6 0x6745378a5f14aa 0x11c423c8475099e 0xc007830509aa))) (q (q (w 0x67607281a10002 0x31d44d180fd1b2d 0x3c488885f1252 0x21720d1c0030372) (w 0x3b3c01743058a6e 0x3f412182c302be 0x3c072803b060a 0x209c6c888fe8487)) (q (w 0x3c28a8243121e 0x137a121c00108be 0x24bc4d5888901fa 0x68c121891710ca) (w 0x39401d80030372 0x155c2bd41a3801e 0x30c40af8c2d08f6 0x308c61581a10002))))))) (q (q (q (q (q (q (w 0x365c235424381ca 0x246c07e83690486 0x15e401c8311091e 0xe600780e50076) (w 0x68a121c6830339 0xe4121800108f2 0x16a419b86a68073 0x68e0f981ed0b5a)) (q (w 0x10b420c8dc50869 0x400785850a86 0x684001817701ca 0xd7c56e8d188487) (w 0xe5419bc2cf0e9e 0x31d44c98ba90b1a 0x3c488899b1346 0x6d407781b907e6))) (q (q (w 0x150c22786850d06 0x6840bb8001016e 0x67401c82430006 0x2074069883487df) (w 0x3dac31540d382be 0xbc3aa82d315ae 0xb0c4ea85cb0b92 0x258444089911616)) (q (w 0xc1428f80d3106e 0x6e41f9847908be 0x1a0c25284ab0d0a 0x150c2278dbd033a) (w 0x90c05b85410002 0xc0d0803902ee 0x3c29f83ef01ca 0xe4121800108f2)))) (q (q (q (w 0xcdc01740d387de 0x266416189d50b1a 0x25a441f88651356 0xfbc06989171342) (w 0x150c1f986830d0a 0x5dc1218479016e 0x4001800f0072 0xbe0ce80e50342)) (q (w 0x7d4259868308d5 0xc440ce80030372 0x11d4647403981ca 0x674537800108e2) (w 0xe2069c1a10ab6 0x6f401780d30486 0x1a34610402f8006 0x7d4259846a8073))) (q (q (w 0x2bec5ec8b5281a7 0x3cc28185a30aaa 0xd340118fa30e9e 0x1cc78a8c5709be) (w 0x3ac16e83c11b72 0x6e46ad800f183a 0x307c01c8c1b0006 0x1112072cc210d0e)) (q (w 0x3ec59840eb8d1a 0x52c2a985550a06 0x4e444181df0182 0x24f44c082110326) (w 0x2a1c00181b911a6 0x4e61b483950ea2 0x2c7c2fc82dd1eb9 0x4e40738d8d0bfe))))) (q (q (q (q (w 0x6fc017800108be 0x272c3a789ef0006 0xe543aa8ad70ea6 0xd1a073c59906d2) (w 0xb0c16e862b16ea 0x39c41e89a9134a 0xbc000845f03f6 0x1d3c4f78003037e)) (q (w 0xda41ca875515ae 0x3ac52885990d22 0x9e409880b481cf 0x16c4307831f0576) (w 0x1e04670858f1b1a 0x10ac394869f0e16 0x298457d89cb0dd2 0x395c58385010a06))) (q (q (w 0x34ac3a787530eaa 0x24ac1bb8c570cae 0x248448c882910e2 0x117c073892d11fe) (w 0x148401785e30002 0x3ac52884c901ca 0xc0df81b9001e 0x18fc1e5858e81cf)) (q (w 0x2bec24087ad0c7a 0x52c3a785410dae 0xe5407980fb0286 0xd9c16e8d971722) (w 0x20fc444892f1356 0x26b448b88df1286 0xc0dc81bf01ce 0x2dc072802f0bc6)))) (q (q (q (w 0x1b5a073c00f01d6 0x3ec5c387670296 0x1404281842b01e6 0x2c245838d9710fa) (w 0x167400181b917f6 0xb741b48937118e 0x3ee4c3800f1216 0x2bec0a18c7f16a5)) (q (w 0xe54420874f170e 0x218c00183690372 0x2184007884b05ba 0x3ac0738865109a) (w 0x1a0c072c0b701ca 0x1a1c0dc80d281cf 0x39c34383110006 0x2c424140d381ca))) (q (q (w 0x30c461682c30d16 0x308c7d9849908f6 0x5dc05b868d0a82 0x34c00080030072) (w 0x8c30a8f988073 0x36e400181b91e2a 0xe460f8c1b0782 0xd7c13081d68047)) (q (w 0x396017800f19d6 0x23ca055c25d0155 0xa5441288f70162 0xe641c9874f13ae) (w 0x8f412e806f17c2 0x16642778aeb11c2 0xbc00181770d22 0x150400181b9037e)))))) (q (q (q (q (q (w 0x30ba073c00302ee 0xd7c11e825d186a 0x2bec4a28b53059e 0x315c531874f09fe) (w 0x6fc0fa8c2d06ee 0x195c01780030372 0xc44247846b1f66 0x2dc2a0848101ce)) (q (w 0xc01c802302ee 0xe6341802381a6 0x2bac00380ab1181 0x15040df86871f2e) (w 0xe940bb80b719ca 0x8c342803916e2 0x8e017800301a6 0x169c3d7849916dd))) (q (q (w 0x1cc2078cc30b2a 0xbc007868d0076 0x4011847508e2 0x18ac10889108073) (w 0x17fc1cc875515ae 0x2fc46aa85fb17c2 0x6040d7805f0826 0x11e4017845f0286)) (q (w 0x3c039803b0002 0x862055c0030372 0x1da451f87650aa2 0xae2069c8c50ec2) (w 0x3bc0208e4d195e 0x3da40da864117c2 0x11c4017845f013a 0x4011847508f2)))) (q (q (q (w 0x2ac06980030072 0xc0dc80390046 0x248c07d88588083 0x2ae4c5898f1d26) (w 0x19ec2fb81ef15b5 0x36427984c7089a 0xbc0c081ad019a 0x161400780730076)) (q (w 0x42c380030372 0x47405181b481a7 0x125c22884f281cf 0xc07380410232) (w 0x3c039803b0046 0x34a020c0010b0e 0xbc011804116e6 0x2ac1d940418072))) (q (q (w 0x11c434885990082 0xe4000802308ea 0x10600780730076 0x1d8445984c50ec9) (w 0x2ae00788c5116e 0x1cc01d86870081 0xf445bb4041801e 0x370c6ae817d0146)) (q (w 0x330c2d38b71181a 0xc01c8041081e 0x8c23a8471005e 0x2c45a140398002) (w 0x1a3461e882d1642 0x8c020c4790c5e 0xe2a069c0730002 0x2e22075c0030232))))) (q (q (q (q (w 0x266207dc25d1d6e 0x3934100896f062a 0x34c22f800f1dc6 0x190434886870372) (w 0x113c07d8be108ea 0xe42cc847104b2 0x40118479005e 0x1140f241318006)) (q (w 0x39e40b781ad03d2 0x4c4149823d15d6 0x2f841cc874f13ae 0x113c20980fb0c82) (w 0x3c2cc869104b2 0x423a847908e2 0xc01c802f0046 0x2a1c3da84be808b))) (q (q (w 0x15443a887e112ce 0x21dc16189d51976 0x256451e8c3d105a 0x6e40228965120a) (w 0x40118479001e 0x34c039802f0006 0x330c2d389f8808b 0xe40228177081e)) (q (w 0xc011847108ea 0xc0de802f0002 0xe621b85f68047 0x1a3461886830811) (w 0x6b42778540808b 0x34e011855b0006 0xb0c73d8b671051 0x17f43158627047a)))) (q (q (q (w 0x1d5429d89ef15ae 0x50c1088d9d0e9e 0x6fc017800108be 0xba098c0030372) (w 0x264a09cc0230b72 0x2b5c31588390482 0x37a45f083990eaa 0x127c0da806f0272)) (q (w 0x17fc30b84f30262 0x7ec23f8c6d07c2 0x47a6845f1c82 0x103434881bf0372) (w 0x34c00186870b32 0x8c017855b14de 0x1462069c3c9008a 0x124c24f8c6d0be6))) (q (q (w 0x34c0bb85430a82 0xbc001800f0d0e 0x11401183c90ab6 0x1c0fc88c081a7) (w 0x5dc67285411f2e 0x6e40df81f50966 0xf242ad802f0006 0x34c188846b0046)) (q (w 0x11600181bd008a 0x10603980010082 0x39843138b671cf5 0x1d544f789cb15ae) (w 0x8446ce874f0ea6 0x4022847908be 0x2432069c0030372 0x245441389110162))))))))) (q (q (q (q (q (q (q (q (w 0x40228479001e 0x8f42ff80d28163 0x131c2fe85f70caa 0x125c07580cd089a) (w 0x16640a18b730302 0x2c400181b914aa 0x29bc00080411e9a 0x1a1c3488045005e)) (q (w 0x17e2066c023016e 0x8c35e86c319de 0x3ac05540d3805e 0x6e452a844d0826) (w 0x29bc7a68003008a 0x8c000802f0082 0x6c452940ab816e 0x98a098c0450006))) (q (q (w 0x4c40da8a8d013a 0x34c30b80ab0bfa 0x29542cc80cd01ce 0x2dc53780010372) (w 0xc0228023005e 0xbc7db80228157 0x13946c98a0e819b 0x11e422f875f1efa)) (q (w 0xc0b78001008a 0x62c097885e81a7 0xb7c1698065016a 0x268c4c98025195e) (w 0x24f44c088391106 0x19045f0862b11a6 0x4c004821f177a 0x1bd456b86e901a6)))) (q (q (q (w 0x1d3c3a8875514c2 0x1b041b08381072a 0x17f422684f30976 0x295423a847908be) (w 0x3d34058800f0372 0x1eec0e586870d22 0x6b40d78b730286 0xc537800108e2)) (q (w 0x8c2cc80cd0bfe 0x75a032c02f008a 0x33403285f31626 0xc5b981af02de) (w 0x196022802f0b32 0x17f4072844d01d5 0xbc2cc800106ba 0x2c6001804501ce))) (q (q (w 0x75c08c845101d5 0x19407380b104c2 0xc7a68a550156 0x29bc02080450002) (w 0x196011802f016e 0x4c31c852301c1 0x5bc06681e30b16 0x24cc45f814302e6)) (q (w 0x21dc020896512b6 0x1bd43a78afb0372 0x1b0c1b086550ea2 0xec3dd86790dfe) (w 0x1af433a89670baa 0x1d5456b862b0bfe 0x332452a802f13aa 0x25640de8853001e))))) (q (q (q (q (w 0x20b4161845f0006 0x25745238c3d08f2 0x11d4011807300ca 0x27c2055c001008a) (w 0xb4c0c7806700d2 0x18e431d85270a46 0x25944ad8933117e 0x6e443b84ab0082)) (q (w 0x1d4437a874f15f6 0x174c36183610caa 0x1af433a89670baa 0x1d5456b862b0bfe) (w 0x24146648a5513aa 0x117c0018959001e 0x30f423c882d0586 0x1cc032895d148e))) (q (q (w 0x402284750046 0x6d454b85c280cf 0x162c2fb844f089a 0x19d434b80ab00ce) (w 0x2b5c31585ff0d7a 0xb0c66487550b8a 0x2414020845f13aa 0x295423c882d187a)) (q (w 0x423a895d148e 0x3c01d802f008a 0x1940018023037a 0xaa46f7400f80e6) (w 0x7ac0f38035059a 0x31040d7838916ee 0x5dc52a872d0932 0x14f456c8dc314de)))) (q (q (q (w 0x156c2758d5d0a86 0x11423c800f081e 0xc000802f0046 0x320a001c9e50003) (w 0x1e441f400f8002 0xb0c07b83788047 0x70c0e2884d1052 0x4552402f8002)) (q (w 0x11600089de8083 0x40a7836d0e8d 0xe5407b89c080cb 0x80439340678002) (w 0x7f418f40698002 0x2ae70c88a480e7 0x2f4a058ca9f1c55 0x171c4ec40b58002))) (q (q (w 0x453681a4816f 0x34e3c388a0819b 0x291a070ced70691 0x455b40e58a1a) (w 0x3ae6ba88aa81cf 0x452097c9fd12ad 0x804413413188d2 0x85c6a64139906a)) (q (w 0x57e0b08df28297 0x375a0bec25b03ad 0x62e1ca82ad06c2 0x63e4c982011221) (w 0x2b220c9c0011489 0x67600080790586 0xe620d0c00116b9 0x43c5418b8316)))))) (q (q (q (q (q (w 0xfec3bc852a8397 0x40d241df8002 0x6a600081a8834b 0x69a0f1c00109b5) (w 0x40d541a78002 0x79e000852e8357 0x14aa0fac0010a59 0x427041f98002)) (q (w 0x84600084e283f7 0x14ca10cc00109b9 0x422342418002 0x96600084488487) (w 0x112a130c0010885 0x451342638002 0xa4e00089e284f3 0x312a15cc0011571))) (q (q (w 0x463242bb8002 0xc460008a04860b 0x27ca18ac0011945 0x436343378002) (w 0xde60008c66869b 0x31aa1c4c00113b9 0x41e1438b8002 0xe9600088cc8727)) (q (w 0x31ca1e0c0011935 0x466e43c38002 0x3b600080ec8793 0x12321c6c0010719) (w 0x466d43cb8002 0xfbe00089e687c3 0x37e2204c0011159 0x4642440d8002)))) (q (q (q (w 0x10d60008eca883f 0x21aa221c0011e45 0x402444458002 0x111e00087188093) (w 0x1cc2224c0011501 0x4777444b8002 0x11460008c78889b 0x88a235c0011b4d)) (q (w 0x45c142238002 0x120e0008f3888f7 0x3c72246c00116f9 0x4793448f8002) (w 0x12ce0008f24892f 0x1c82178c00105e1 0x43c944bf8002 0x132e0008c80898f))) (q (q (w 0xaaa000c0011545 0xbac19281d90056 0x134666f8388899f 0x7ea26ac2a701d9) (w 0xb4444844d7991a 0x154403242d19dba 0x2be057826280cb 0x84226dca730421)) (q (w 0xb410d44dd8772 0x15cc4b044df854e 0x203c76d44e187f6 0x3be441644e3834a) (w 0x13ae5d78c8689cf 0x6a2285c0790351 0x23c22d450d80ee 0x146605c82cc8a2b))))) (q (q (q (q (w 0x69a28fc2c31075 0x2c0914523828a 0x2fc0d24527800a 0x6aa05fc0f10266) (w 0x11dc1a6452b8286 0x14be001874e8a5b 0x39aa298ca8706f1 0x8f45b045338016)) (q (w 0x14fe15680e68a6f 0x39a2a9c2490781 0x10b47c3455586c2 0x29a404f81d88ab3) (w 0x15ce1da8af28ad3 0x195c2baca79181d 0x9746aa45779d62 0x15ee2c2845a8af3))) (q (q (w 0x9022bec4890395 0x16344cf457f8912 0x163e07e831e8b0f 0x3b22cac42f082d) (w 0x2473f4297852e 0x3d5c133400d801a 0x99e13e8cf30836 0x9a4002809f1cd1)) (q (w 0xf7c45c426584ca 0xcd41998b9487bf 0xcd60de885e8667 0x17e226fc4df0545) (w 0x2a3c5f0459d8f6a 0xb7449445a1855a 0x16a615580ec8b47 0x184a2d8c79f1c55)))) (q (q (q (w 0x1a9435e45b78f92 0x194c3fa8e108b73 0x179638080ec8b97 0x98a302c67518f9) (w 0x12240fa460d87e6 0x184615681a08c1f 0xa4a30ac4890421 0xd84007461980de)) (q (w 0x12cc271891e8c4b 0x18a612e818a8967 0x255a319c2c3072d 0x17fc32a86ad0d7e) (w 0x8dc2ee465d86c2 0x13fc07c82188bbb 0x1986161862a8cbf 0xde2331c2c30341))) (q (q (w 0x163431f86679676 0x19be16e83108cdb 0xe2233acc8d0421 0x41c1e1467b991a) (w 0x138627082428d4b 0x334a357cdaf06f1 0x15342a482411c5e 0x313c1dd83b7153e)) (q (w 0xeee1fd87d106f2 0x15262d2859f0795 0x1ac60e781d30bd9 0x1f442a4839d0775) (w 0xde43df86b10912 0x10fc10843bb87f6 0xe2a0d5c2410356 0xb0c073443f9462))))))) (q (q (q (q (q (q (w 0x1ac631480ec8a93 0x1cec1c5433b8676 0x1b1e50189628d73 0x2c1a36dc7c30715) (w 0xa1474346e18c02 0x11ac47546e5850e 0x1bb606d82f48dd3 0xc7c17d80c30da5)) (q (w 0x1d6439f83950636 0x6841a682c1057a 0x1bde17d86d28deb 0x90237fc1bf05a1) (w 0x1c2e1fd8e850c6e 0x28cc18f81c70dfd 0xe64161882d0326 0x1bfe00189050e9e))) (q (q (w 0x275238cc21714d1 0x25415447218e9e 0x1ba637f81f70dd2 0x226416886470811) (w 0xab401d89050dd2 0x20b40d081c710a6 0x2a2439f8b590e42 0x3a9a01dc389069a)) (q (w 0xc01d44098caa 0xfec35c403b92c6 0xd6c40283588c8f 0x1ba629681a68d73) (w 0x1bfe24483fb0481 0x1c864838903121e 0x1bfc45347259226 0x1bfe44b889b1146)))) (q (q (q (w 0x23fa298c5310d69 0x10bc659472787c2 0x1a0c67f4731827e 0x1cd600380050d0e) (w 0x1c002843d19fd 0x10642188c6c8e73 0x156c57f85430926 0x24545bf890c8e77)) (q (w 0x119423087668e83 0x245c797891088c3 0xf1c0fd8a850f12 0x244c2a3890b076a) (w 0xec34289150d16 0x38ec2bd890f0d22 0x14e40da80ef0212 0x10bc20c86850d22))) (q (q (w 0x245c5f282b888cb 0x28ac0dc855b10de 0x106421e8465012e 0x6f46e24419885e) (w 0x106402e81b5085f 0x361a20cc6910a72 0x11963808d050062 0x29dc2ad8d27120d)) (q (w 0x1fdc695874f122e 0x24540dc886f06ce 0x1a444898e3b0076 0x22ca3a2c68b0d0a) (w 0x1a3408e81191a52 0x34a434588108e8f 0x19241f6474984b6 0x1a2c34185cb1cce))))) (q (q (q (q (w 0x156c48b45cb814e 0x21bc4008911031a 0x17b42a3819515ba 0x2d2c2c683ed07e6) (w 0xd7c11e890d1cce 0x22cc06a85cb1226 0x243c3a38e511b0e 0x2a34053874908ca)) (q (w 0x10646d2474b9aca 0x291c48b474d9216 0x1d344838e4b0aee 0x15de34289151216) (w 0xaa43aac7590ff9 0x2bc469385c10f22 0x38ec2bb83ed120e 0x172c489874b0d0a))) (q (q (w 0x361c1b0884b01aa 0xec23281091166 0x3bc3a387491ca2 0x4260538d65151a) (w 0x170a2bbc2310599 0x32b22e5c68b0b26 0x2fb4488474788ea 0x2b743e98747122e)) (q (w 0x244c34b858d0bda 0x1d1e486845f1216 0x287448b8c8b14a9 0x1a0c48a8e3b1222) (w 0x15dc2e5890d0e8e 0x11944878af30d02 0x10b41568a8d1216 0x29c05c845d07e6)))) (q (q (q (w 0x38ec24689108e8f 0x19448b474b922a 0x6e452a886f0c0a 0x196483890b0e96) (w 0x15dc03285c31219 0x2d545bb85f50be6 0x8f41f9874711fe 0x29a422e827d0172)) (q (w 0x43c019847d1cee 0x29c5468beb023a 0x6e40c04065800a 0x1940038005021f) (w 0x8fa0c0c0a70e02 0x58c437823f86ce 0x8f415688ff0302 0x50c53482a90e02))) (q (q (w 0xd620c0c0a700ca 0x2ee463480fb0c9a 0x161416681ef0f76 0x83412e8b890172) (w 0x29c0c080351abe 0x60401a8b77021e 0x29c0328007000a 0x3b543408bb481f7)) (q (w 0x2d541068bbb1a92 0x3644488410f800a 0x43c48b81bf104e 0x357c579853908be) (w 0x23fc5aa803508ba 0x243c0538065000a 0x454488410f81f6 0x389c6ea891708be)))))) (q (q (q (q (q (w 0x242c05c8681104e 0x241c0b0886f1c96 0xd4c48780a70552 0x5dc578803514d2) (w 0x19408780fb000a 0x17ac3008910822b 0x79c48b879d0f86 0x10c41f986c31baa)) (q (w 0x45413384590e62 0x29a4154823d06a6 0x21bc1e783d1006a 0x5844838af11c96) (w 0x3ec487810f02ee 0x29c00280650286 0x29c6c18d5480cb 0x3ec031845281f7))) (q (q (w 0x43e053845b08b2 0x17c53f81bd1add 0x29c07d84530016 0x86a08ac0650212) (w 0x7a472288c10e9a 0x9a44598b550836 0x45422e842d00c6 0x194084810f014e)) (q (w 0x106c20c88c08303 0x10bc53f42699166 0x3554348826900c2 0x45422e842d0302) (w 0x19408480a7021e 0x2edc5de8518821f 0xaac6aa85bf0bf2 0x29c07d8a8f1abe)))) (q (q (q (w 0x8fa07dc065021e 0x6fc41389110586 0x23fc0a1815d10de 0x19407d823d0212) (w 0x36540a78b5e822b 0x244448382c306ce 0x1614413886f13f6 0x35447f81bf0372)) (q (w 0x8f40848115151a 0x43c07d825f1166 0xd9c5b0411580ca 0x6e4437814f02bb) (w 0x8f408a8e33120e 0x42447f810f01f6 0x1c92032c0a700ca 0x16fc01d8d67008a))) (q (q (w 0x2ef410d868b0d22 0x53c29b80650556 0x241c00588ff06ce 0x1c940c381f881f7) (w 0x1e243788a9f0266 0x38ec2448eb10f22 0x1a2c3428913122a 0x240c1fd803b1096)) (q (w 0x15d2084c907121e 0x38ec6b081fb0caa 0x43e01d884b122a 0x16341088ccd1d09) (w 0x45634189130912 0x42448683b9021e 0xd7c01d890f047a 0x361c08c80d508ca))))) (q (q (q (q (w 0x35940de81b501de 0x194481890701f6 0x374c13040fb8016 0x1d1448683b9087e) (w 0x3bc232882711fe 0xec57f83f3037e 0x35446de8545036a 0x3ec0b888c117fe)) (q (w 0x3ee03289030016 0x20446e280631795 0x43e0ba81b5037a 0x53c5b0823d1aa9) (w 0x3ec459810f120e 0x14ca087c8ff06ce 0x43c3488c950a7e 0x23fc07d88b306ce))) (q (q (w 0x35943a48a94821f 0x3ee07d88b3021e 0x240c34587390211 0xd6c66587908213) (w 0x2bfc71d864f03f6 0x1c0028cff0e6a 0x2bc6fb410f8076 0x1e343788a31026a)) (q (w 0x212c71d81fb0f22 0x241c08a83fb0076 0x42448683b9021e 0x144818465121e) (w 0x11f4156803b01de 0xaac156823d0e4e 0x474018847d104e 0x1940da81bd037e)))) (q (q (q (w 0x8fc47f40af81f6 0x16c2084c14310de 0x191c2ff83891baa 0x5dc1a9890f120e) (w 0x19448181090e02 0x11f415680af0286 0x3ec01882ab047a 0xd9c2a4410990de)) (q (w 0x209c437891111fe 0x4c4488410f837e 0x243c48b8551022b 0x17ac2ff8dd4823b) (w 0xfec3cc8add1c56 0x53e2e6869e8263 0x19dc36089150caa 0x24042a3854b0a9e))) (q (q (w 0x244a0c0c2f91162 0x17ac2c685ff0ce2 0x47436d81878bda 0x94c1a983fb1a92) (w 0x2e24153890f047a 0x160c1f8411d921a 0x14242ee8585148e 0xb340f78bb91776)) (q (w 0x1e8210dc29b1216 0x15441bb8e2b1962 0xab4487821b122e 0x16ec4dd839a8437) (w 0xec1ac83b906c2 0x38342c585990dce 0x474156829b0436 0x8340138035121a)))))))) (q (q (q (q (w 0x1448181f7042e 0x9e48388270286 0xdcc3e281810b61 0x1d3c1fd839b030e) (w 0x172a08ec1310fe2 0x2a8435183b50b8a 0x244c48a8e3b0076 0x60634586850d22)) (q (w 0x17fc3ba8dd50161 0x11a431583b51bee 0x395411a8911006e 0x245c0c0890d023a) (w 0x1d3c3e987f11d8e 0xab448783fb0262 0xaa4380823d06a6 0x5dc48380270556))) (q (q (w 0x6fc0de8827021e 0x3ec05781430212 0x21bc03289031216 0xe2201bc1af004f) (w 0x2c61dc80af89ae 0x241a07dc52f0fed 0x8f4580858d1d0a 0x1d3c19d818b121e)) (q (w 0x2d141c580030f86 0x240c348890d0992 0x209c07d88ff00ca 0x4264378027012a) (w 0x151c2ad8115122d 0x390c2c4410f921e 0x2bfc24d810f199e 0x28404d88b31206)))) (w 0x209c01b80fb11fe 0x1944378027012a 0x10f8212 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102985855064),(1,413),(4,1026919682631073927),(6,8412526041763293757582),(7,60),(8,657604719695413264),(17,9297807599670978142223),(18,11438017253681453203506),(19,6715403060186711179318),(23,56220843398669593917972511),(27,6715403060186711285814),(28,1058470171273437386),(29,14362787926),(30,936862535503831195),(31,16617053857904989653505839888341221385),(32,8389091376),(34,347),(36,68727060521007),(43,111611974123661),(45,96768768655499),(50,932345190169174070),(51,270246216292581401),(52,463901001343385614),(53,824246153117778006),(54,918845935957803149),(57,1396172513025007638),(65,122406174417886809864421391),(69,1582191371073917348503010435743750),(84,62871780463815627174445190),(85,1053929182612791326),(87,48384350666774),(88,463919145969901590),(90,68723436568618),(91,13577348635934461648913),(93,62871780364736984255660168),(95,10552798666438119464979),(101,14362820694),(102,247718872306892822),(105,886434587192676242981432901662),(111,13651113095330943262770),(112,94906506713487256108621874),(114,1139536064883138775),(115,491568),(117,1134993977985441822),(118,1425454),(125,483357),(132,7932919703045227642934),(133,6752197464743073595422),(135,4908922546218748237656027563262006),(144,544997684231659537),(146,963870386419859607),(148,12618090910408166268998),(151,1135020366264647741),(155,8670996654669971448011),(156,8486322008206566809616),(158,109412615340170),(159,8486466158589753508040),(164,71032804635591001771688075),(165,1040428282691068039),(167,62476170260686309932058844170685874210),(168,117570471193471488694116358),(173,1825580289944514897476308764278790),(174,32438411829274),(175,7932942221043364503687),(190,842269349062525062),(193,981886983952621703),(197,175934411235498),(198,14020088508102268911645),(199,1035927977369919527),(200,9335147004664647131343),(201,420),(206,508950190682718225),(207,139100838666357),(208,48),(209,1121522215793639576),(210,157232243359766),(211,157232243359758),(212,157232243326990),(213,57496048109911269118111202800784588822),(217,85222285762590),(229,50583642456090),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,16616688732437931716369072554770653190),(239,32342160285473544417697806),(240,14905419600110310195234),(241,1540279456911474758),(242,95117554827398),(243,1558296054712582170),(250,1558296054712647706),(252,1558296054712647754),(253,1540279456911376406),(255,69520134529876093897367686),(259,10846928735012546469894),(260,10847144907794660253702),(264,1540278906820018198),(268,1540279456911474710),(270,563013179299782678),(273,247725469376651278),(276,563016481593065532),(278,101716571013289),(280,128104850071694),(281,9335169527061300076717),(288,1558295504352788506),(289,1504246261309063182),(291,70729798237272470224715911),(293,2170465435547780508135207559380998),(294,13355924648406880313355),(295,163425616307353245215308726278),(296,10994736874783114616842),(300,1504246261309030414),(304,1504246261309063238),(305,1504245711217672206),(306,70730646913613845308473515),(307,70730204164734479723012267),(310,247606446115881703097323814922),(311,117570471175457090184601610),(316,270242368001851406),(317,129207784546474),(324,16913375373),(329,2080555022),(331,1360182748199043086),(336,792729753094307879),(338,111829881547431942942285874),(348,8389001245),(349,68727597850712),(354,2271877479334687806636249575604240),(357,34156102417216046910119953),(360,963870386419859479),(363,563016481593065501),(369,282270278373146871828672757766),(375,1094478076094660755),(376,8121024600),(377,1089973376620331187),(378,1089971177462849682),(379,1089973376486105234),(383,15385107008019447037972),(386,1288061931101593622),(392,3691397142),(394,47832447205401),(401,846779546699489450),(409,9187505471138766872729),(410,10671226904),(411,8121122904),(412,136351858475160),(418,7505387856700126030729720984199195),(422,432),(437,481918149437308975),(444,416),(445,134706416558269),(446,2515266397298923014271456770277404),(452,428),(453,424),(454,517972787932479526),(456,8633913992795529773222),(457,827042477460455760500823244872),(466,4464634531228745654297),(477,37783175096029308653264927),(479,12027664488512367419398),(480,32438948806682),(481,2080587798),(484,1504253408134668358),(485,63779392733266),(486,1116958683722014737),(494,8929210537655454359691),(495,5132029055486136968685132136964300),(496,3959816221),(500,111229809129352856005836879),(502,990912328639144095),(503,544999334170386520),(506,2028466290842674116885172300431366),(513,12175256455500821782538),(514,12175328519691929477130),(516,1693488158186807399),(518,827014676003959742973000204302),(527,68727262249052),(531,921139219441970303187357696050),(535,963870386486960267),(538,10552519480646496935950),(541,932341339932188702),(543,335),(544,4125806661722910743014263376384913609589063714),(545,563012083009732650),(546,563012083009585200),(547,517972787932512298),(548,463901001410535438),(549,3288653839),(550,25840603807761),(552,43432789852177),(560,123314603015258981840576578),(565,925743),(567,247613398288011824690650169360),(569,1026937277300465809),(571,3547423),(573,7583793199),(577,9298276038913544888408),(582,66528037625944),(583,1135043461780471896),(584,12470512453668838203410),(587,563013732679901276),(599,111830250545370408986271794),(600,113652751979878864227467316),(601,10552519497145680912406),(607,188030850195478),(610,517963988886544413),(611,385041),(613,50031738740758),(614,1288072926217846801),(615,56524034381555443589898378),(616,50029859676174),(618,96768432914478),(621,1292580927314640918),(622,12618036865013211848726),(623,8486322025807343861928),(624,827014676889547573699134742542),(625,10552375365460568563734),(626,842260551895662704),(627,7895918111459421577231),(629,564566551271195428713596698780),(643,297135835857880420980431011864),(645,1288072926217814033),(646,1288055334031769617),(649,927828394320977935),(650,936862535235281035),(651,31133049944370581283749902),(652,114910844780712),(655,1089950282312196145),(657,1288061931101593614),(658,1053957225595887754),(659,963857191877664907),(661,1288114707659669518),(662,287),(664,68726725247036),(671,1450044),(676,7583793169),(681,481917599077490714),(682,1548336),(684,981899631356141706),(688,1288077325875011610),(692,62568515887658852229988495),(697,8634058125023820988487),(700,71032878246906568029356166),(701,121509928026254),(702,517964540790104090),(703,12765664862997775466522),(707,9150638968851158327395),(711,1396163716931960857),(712,307042983687456028022492430370),(713,16242262243),(714,995415378242396298),(715,15705358563),(716,1859799),(717,136355885244595),(718,136905037275306),(720,932338592025542705),(721,837732760126152755),(724,93469629595694),(731,14315231909132372639788),(732,1139547610761887961),(741,1053969871657287846),(742,2454431560583041301546289728946210),(744,549957784193497929607120731413282958934050),(747,8194979881215310306588647251050566),(749,15906570445),(751,128108541313192),(752,136355079848104),(754,1058448727910498350),(760,10551929466763845296145),(771,1026941675279843481),(774,1504313881274138638),(775,12765664863547799822362),(776,177),(777,13429788193594314162220),(778,12618090910408099020822),(780,9596821526),(781,138554371817676),(782,130307833036972),(783,138554371571884),(786,189),(788,175937632559279),(793,175929444237329),(800,112163609231406),(803,486447589735653418),(804,136355885326525),(814,927805851984052285),(815,12618117929806504124441),(816,1657386792527724561),(817,925713),(819,371),(820,10884029392041627942946),(821,26391433527334),(822,517972787932577842),(823,63225878470678),(826,1932092074401251350),(829,343),(830,1117027414004367540),(831,1135041812513849524),(832,130307833077937),(846,206716307021912),(850,47832447049754),(855,63779392602162),(856,175937632559150),(860,8633923006042299809964),(867,175936222445615),(868,14351864145614343323654),(869,9298001285247925452954),(870,14499438098204019736582),(871,14647012050793696149510),(872,14315123789751604543522),(873,2312442300355490579888528234397714),(874,14942159955973048975366),(875,15089733908562725388294),(876,15089887040847405711394),(877,363),(878,7600743172038122463310),(879,1058442130840871051),(880,563013732679901244),(881,3547451),(882,1067482316853862573),(883,15235178663),(884,2080587790),(885,3547409),(886,1089987120515678387),(887,3514649),(888,3547417),(889,932341891634348167),(890,34458555273569442103345186),(891,2312442301262406305528384630046738),(894,238047958712342),(895,7018312956572696246439134701535258),(896,1058448728514674830),(897,14499591230488700059682),(898,13429788193594314154028),(899,14794739135668052885538),(900,14499591248083033849922),(901,7343088965789655503642497999257626),(902,990912328437547147),(903,3186983),(906,3187015),(907,932341341543014539),(908,1040445325121503367),(910,2332724719933924086383570313297926),(911,14647165200672710262850),(912,7018293144695921571928420030791706),(913,8043618171433854951451),(914,7018312956572696246452328841265178),(916,14315123807345938333762),(917,3547439),(918,1103511116020621519),(919,1135006073687965820),(920,579425459774628592790428836040),(921,14942313105852063088706),(925,5132063721132004315193095400669322),(927,3547447),(928,113648177664763679797346358),(929,3416379),(932,56523997470041351514079371),(938,29059588156),(939,2351152),(940,3547457),(941,711649014735487006),(943,1035908187906162790),(945,80273610948720),(947,15052993570294320398402),(948,1116972981198831736),(953,3023183),(957,3514703),(960,3187027),(963,13208413754460270772294),(975,3514715),(977,1053922586415644778),(979,10551947485560401289245),(980,76171255918323485374070991),(981,990912328974688403),(983,71032878431571747421151432),(984,8412701705241391390923),(985,1117027414004408500),(986,2040035),(989,1139539913106481325),(991,3416427),(992,8929210537655118545042),(993,3481963),(1004,12765561280205473407007),(1005,1040445325188653191),(1015,1026919683100868776),(1018,1859767),(1019,21475319837),(1022,21476286524),(1025,4243215057748501389391),(1030,21475172369),(1034,118761551675549),(1035,136128400889713847613745612530154444308486),(1036,1053958323832209555),(1041,21475860539),(1059,684627416971264024),(1094,1135036313882042570),(1113,819735405792378934),(1115,837749804301860922),(1118,927821796849270862),(1120,990912325216264334),(1122,981864992377716826),(1124,7822338331537795268742),(1132,1035948325181448397),(1136,986391133402873998),(1138,12765709898993713274909),(1140,1121521666105155791),(1142,544997684231667760),(1143,130306826453197),(1239,95667176218673),(1240,196819561537603),(1241,196819561537571),(1242,113813011112078),(1243,1058466323049701515),(1246,3383583),(1247,2629919),(1250,19260735536),(1251,1139544861848338609),(1252,3547184),(1253,3449209),(1255,391843407506694170),(1256,1396163716932059167),(1258,21475762193),(1260,1657386792259280913),(1264,936862535436583047),(1268,2621617),(1274,3481959),(1275,34760011924705551143452694),(1281,21475762223),(1283,85769423659067),(1285,1441271737995706427),(1286,1288079525166702606),(1289,1094477525801844870),(1290,113812742217870),(1291,7932924206644854997131),(1292,175930249535536),(1295,14955417426364607916704153666395979791),(1296,7637740263871517638790),(1297,7490080713748104462364),(1298,125358889861273),(1300,963850593868234838),(1302,76168193357941247314985006),(1303,139104597278893),(1304,3481935),(1305,3449143),(1309,2580767),(1312,1026942225773895887),(1313,10551947485560669921311),(1315,139103523545288),(1316,1139531116141191322),(1317,12322888959833724805134),(1318,3481903),(1322,125358554357967),(1327,1139544861848600780),(1328,3383607),(1330,8670811983992216232071),(1332,932341341542989959),(1333,1139544312092729548),(1335,16980418780),(1336,3449175),(1337,2810143),(1338,5111736737223424341354503776206936),(1339,3383639),(1341,2547999),(1345,8707921672962785788108),(1346,1139536064883155144),(1347,3416445),(1348,3514655),(1350,932341340804694166),(1352,842260551895662682),(1353,1058448728581857446),(1354,842269348257251467),(1356,500184299868763656465291255862),(1358,3383631),(1359,3416411),(1368,1040432130981970062),(1369,8929260079443331440723),(1370,138548934582331),(1373,1035930179346415677),(1374,1089973374874959933),(1377,13208413754460270542886),(1381,1135041812513890484),(1382,8633787858466026315806),(1383,8929278060856559296542),(1384,842269899086766219),(1386,8486340030308973068315),(1387,3481969),(1393,1040445877024571527),(1394,5756032695184325312527),(1395,711652309847171095),(1397,9298217483319410770074),(1398,972895730300797011),(1399,3449203),(1400,70730204160225930347012234),(1401,8634058125027579117706),(1403,1067474622420189356),(1405,3383667),(1407,8634062630277010899082),(1409,846779546565034131),(1414,932356186829086879),(1418,2535600817311215543840439949131810),(1421,7651328086),(1425,102816753819802),(1429,32989308665882),(1430,517946946456313882),(1431,8633918497494601515146),(1432,2028448957264014187361744988487686),(1433,2028404384168011861222355525255174),(1436,9298275992726473170974),(1437,3416435),(1438,70730241089747271422206090),(1439,10551929466763308425241),(1445,8486466158039661658246),(1446,104576695564619044209549341),(1448,936862532081139847),(1449,13651153631026661179442),(1450,8633913992245169733770),(1451,2621629),(1456,32989308600346),(1457,1026941675816779983),(1458,986402131606552718),(1461,14020088512500852293692),(1462,113257751429198),(1463,1058466323251216591),(1464,16242229475),(1465,129207784136843),(1467,1058466322848465038),(1468,129207784038539),(1471,1693419987928932440),(1474,9150404784419448447030),(1476,1058448728581857422),(1478,139104597278781),(1480,517946396431851546),(1482,1026919682631098536),(1484,9335110971469111836861),(1485,13651108582383788974135),(1486,1053941280395296874),(1487,481935193277063182),(1488,9335079442422691348680),(1490,986406529451647123),(1491,176479737282648),(1495,564566551012904980684949651611),(1496,139100838338653),(1497,990912328639144083),(1499,130303873360014),(1500,103915594293390),(1501,1139531663749259406),(1502,96218677321870),(1504,788221204657979531),(1505,8633913992245169840270),(1507,657603620183785518),(1510,1103514963975757970),(1511,65977879126102),(1514,986391134678106271),(1515,648579922146877455),(1517,9298086821201158496334),(1518,12507189738243388162054),(1519,1058466323049865370),(1520,11678122033),(1522,9664077871),(1527,3449191),(1528,1040449725315760270),(1534,968388282987135177),(1535,986406526565638286),(1536,99517681959056),(1537,125358889951436),(1538,136904500256972),(1540,846779546028318867),(1542,125359158419656),(1543,1693419988130127897),(1544,13872514559911175839769),(1548,2028404386284037923462673126735878),(1555,1094477526070542490),(1556,9335169527061367455961),(1561,13577312602188029493265),(1565,130305953980587),(1567,1058466322915647686),(1568,139104597270716),(1570,120410617782426),(1572,1288077324264357913),(1574,43432789884945),(1575,481935743771099215),(1576,927840490828922958),(1577,8634067138824709456076),(1579,21475860509),(1581,986391685037965471),(1582,8670992143371883397274),(1583,13356005721448725102666),(1588,8929070911221921120426),(1590,9335169527061367455956),(1592,409871001766641678),(1595,981870488190181403),(1597,34759975017706601956188174),(1606,3514711),(1607,76473745623141674552754376),(1608,120960976576539),(1609,7896026206101178564742),(1612,8043744286519219970071),(1614,1049465170840576134),(1615,8929215044004330725581),(1620,6936818045462168944774),(1624,29058629680),(1626,792729753094414482),(1627,103366643630131),(1628,1139531116543705242),(1629,4612231017210325631005),(1630,1139544860908806301),(1631,8929215044004330766538),(1632,103366643761299),(1633,9298217483321558556876),(1637,29059686448),(1639,990912328102273183),(1640,103366642786331),(1643,103375480398456633684475911),(1644,1288079523287638030),(1649,1630361895557636173),(1653,1089975025887764626),(1654,8929066404872709161106),(1656,1090000317138518221),(1658,1040445877025063113),(1659,15089945614031377539106),(1660,981871590655615111),(1661,175938773155887),(1662,13208413748962376736809),(1663,599233709255209296722970951818),(1664,599233709292125307270466224332),(1665,139102918713405),(1666,1058448728716075162),(1667,1135007165749575709),(1668,11437508310083813433366),(1669,1288077325875011598),(1671,1094495119531794579),(1672,1058460275534569670),(1674,1094477525197996179),(1675,8117553796212002873523),(1677,1040445326933483655),(1679,990912325082046547),(1681,1067478470241165512),(1682,76473708765685620539818156),(1683,12618090910408166268950),(1684,8929066404873044705419),(1686,9150422813659485626426),(1687,9187568545176204550346),(1689,2535600816102142132265419658395682),(1690,810742502202146832),(1691,21475860533),(1692,14315123789751940145186),(1694,122407096840658888262115334),(1696,21475319861),(1697,14905419600110645796898),(1698,986403780672577695),(1699,102816485294234),(1703,1058449279075868826),(1705,932356186829086859),(1706,8486322025257252274310),(1707,139102986346675),(1708,896312544523829383),(1710,120960977551507),(1711,936862535235526815),(1713,12617969311018801094687),(1716,932341891634348177),(1717,544997684231733295),(1723,6863008500583537827867),(1724,1103514961828012178),(1727,1135011021960085660),(1728,1135011021960126620),(1731,98416425255046),(1732,579425458483194356600140841094),(1733,819734300642910255),(1735,130307833036971),(1737,788210208669253766),(1740,1040445877024710791),(1741,837756402579406875),(1743,138554371711148),(1746,8412701699742960402574),(1749,111829918476942290041921591),(1752,1396179110363324454),(1753,13208332681419566997542),(1759,932325396946477086),(1762,963870386017198219),(1765,8671005660219421343883),(1766,1139531665762648237),(1769,819699667704397841),(1771,846779546095444138),(1772,846779546095444141),(1773,810742502202261534),(1774,76473487157030168680571050),(1775,9335169527061367193780),(1776,98967590600816),(1777,1896081971362013287),(1779,842260551761551502),(1781,963886882651299986),(1782,71032804599555056316268682),(1784,1139539913509036205),(1785,968370137823658119),(1786,842269349196808334),(1789,986391685037899935),(1795,7600878270131204579382),(1796,8486321992267675230262),(1797,1139544861848338604),(1798,71032730812578761746538634),(1799,1058470170803527855),(1803,932341340804661275),(1805,139103925903541),(1807,792729753027223687),(1808,128657693171867),(1809,13577348635934797389872),(1810,13577348635934797389871),(1812,96768768688143),(1814,990912328639144093),(1816,13355929156955920621615),(1818,113813010899089),(1819,842273747645841542),(1820,83568655515672),(1821,9150548930945954291766),(1822,136355079921832),(1823,74959009283906837427200087),(1827,9298212923638247186507),(1828,127004197142558),(1829,8634058125027780444298),(1831,463045192032731044088036507760),(1832,6936818041062713122950),(1833,837756402579759239),(1836,13208386729564038815782),(1837,8670996655768945770638),(1839,108203104088588605979025455),(1840,13873068562593491091514),(1841,9298194954321929101383),(1842,4746653365566915461945481910894726),(1843,38884584370724171464149310769110007942),(1846,9298276032309361516649),(1847,117112150016144),(1849,6752296548333794738314),(1850,103366643605651),(1851,936862533691826311),(1852,1135036313881641130),(1854,9150639029324163661929),(1856,1116991675178483832),(1858,13355924648408021327914),(1860,8043492070650799120522),(1861,73148092724462484783751307),(1862,13651113095330339184727),(1863,139104060399804),(1866,76171477310752275358351477),(1867,8412557571359201657000),(1869,1135040155125457008),(1871,8929291605748087439565),(1873,103367400738063698075312153),(1875,1693419988130340967),(1876,711647909250457630),(1877,1094478076094898346),(1878,16242204855),(1879,824252750724522122),(1880,103367622207080622914215958),(1881,74961518347386323484606616),(1882,76473708765685620539818161),(1884,1053944574902657067),(1885,120410617364555),(1886,8080516174183870578843),(1887,8486430102296889712670),(1888,9187568547375361794232),(1889,1396179110363324438),(1890,1139513522210095258),(1891,175930249445405),(1892,981870484633411611),(1894,8486484121854260568154),(1896,963853886832238615),(1897,8633913996085943459883),(1898,70729023428980979902242951),(1899,711654509138894875),(1902,963870386016215063),(1903,86447494243346119557873678),(1904,1035926881885814886),(1906,1094476967924981783),(1907,1396163716931960863),(1909,10847144907794660253719),(1912,916151800548492185391416082482),(1915,792729753027199111),(1917,1035889492785487943),(1918,6862837345655286128655),(1919,1058470171944280203),(1920,846779546430816403),(1923,1914089222441812010),(1924,932341891634380939),(1925,1058466873409659027),(1928,1135035762783133774),(1929,1058466322915647623),(1933,9298140900131283918875),(1935,1058470170803527819),(1936,113648325319814054893781104),(1940,8670987639219748421766),(1942,71031291808897980798419078),(1944,9150269686874108518416),(1946,626472622208501124104784871568),(1947,9150548933144977547322),(1949,8486484108109022879815),(1950,100949475365900790123339790),(1955,8671005660219421614219),(1960,931000429418836385940131184753),(1962,15052930516600733884422),(1964,11584825526706189361181),(1965,11585118260681968443421),(1968,981871590654828571),(1970,1360149213027319846),(1971,29059063855),(1974,12483747926),(1975,6936818045460759527558),(1976,6899798441129537486876),(1978,842257802512646278),(1979,1139531116342124698),(1982,9150427321111833264248),(1983,203417369329699),(1985,7416487435122425118868),(1986,8486466158036507517062),(1988,8117553796213210980506),(1989,109412029908202684592807978),(1991,8043618170890005594247),(1999,842270998598467723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568015 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5340c4803f0165 0x153c3758a9f0482 0x77c3be87750a96 0x313a01fc3fb0486) (w 0xfc22f85890a8e 0x243c08789070912 0x240c45889011212 0x6f442580bd00de)) (q (w 0x25441381090076 0x26c05088b310de 0xfe3178065004e 0x18fc54987550fcd) (w 0x1224706858b0dce 0xa8a059c2cf0a42 0x156c6c08aeb0dce 0x36c05989070a82))) (q (q (w 0x9746a78d0506c2 0x23fc084803b007e 0x22cc01b886f01f6 0x194013809b0142) (w 0x43e2508afe807f 0x1ddc4e587411221 0x43c48383fb04c6 0x38ec12e83b9121e)) (q (w 0x1a2c3418d15121a 0x45601d806f1206 0x335c1db8463102d 0x4a42068725189e) (w 0x2424290848907f6 0x244c48188b11202 0xe243cf8c8d0ef6 0x374c121411d921e)))) (q (q (q (w 0x4744838ccf07e6 0x209c03780651206 0x26c45980bd012a 0x1dec27a803b0142) (w 0xfb4483411d8712 0x34141b080db0166 0xfc2c1811d1a9e 0x42401d81151226)) (q (w 0xdc0de80fb11fe 0x9c04d80a11166 0x102013c06510de 0x6e401340378586) (w 0x9cc17e8b32804f 0x2fc0998225002a 0x560d481350732 0x107a01fc3690a61))) (q (q (w 0x271c6eb40418cae 0x1634577863b0caa 0x1842fe899b0326 0x1d8c16789a316e2) (w 0x264c66083591d56 0x1961098ca9042a 0x1224059c58d0795 0x258c4d18973017f)) (q (w 0x1a54347865502f2 0x96c4cd8e0b0ec6 0x264c032825d04a6 0x1961098ca9042a) (w 0x1941c083851bc1 0x12041e540658416 0x266c3b1858d01ba 0x264c1af8d0504b6))))) (q (q (q (q (w 0xf0c26c83ca8213 0x39e44cd858d071a 0x2294084814306a6 0x26944d18e9b1c9e) (w 0x1a2434787f512c6 0x3784184830f0d2a 0x82c0fb89831d2e 0x8544c980650426)) (q (w 0x1bc26889728213 0x9fc1418bb91d7a 0x139445283831106 0xd7a08ac1090426) (w 0x42413f8115064e 0x4241098ca88213 0x5940b48762822b 0x94c1938358823b))) (q (q (w 0x17c1ac41318212 0x258c2be89a28267 0x25cc2a886950d1e 0x3a5c099876302f2) (w 0x269c10589830262 0x220c0a1810900ca 0x1961098115023a 0x16415685551951)) (q (w 0x1403282ab0546 0xa0c6f0410984b6 0x45618482a3045a 0x3bc208ec3230659) (w 0x64c692813195de 0xb3c54982a3069e 0x3ad409881928267 0x229428b89508263)))) (q (q (q (w 0x284052814307e6 0x9746a785fd00de 0x2dc44c981310e02 0x7a409982ad0aaa) (w 0x17e40984133859e 0x94c1518283050a 0x1a544b181331bc2 0x1a3c3498b710d12)) (q (w 0x1d8c17282cf00ca 0x472084c10905d6 0x194084832d022a 0xcbc1988de0822b) (w 0x4c670d8d24823b 0x47442f84ff091e 0x45412e82530c4a 0x1a2434a89a512c6))) (q (q (w 0x1943478109065a 0x5600a839480cb 0x12c3778a890e9e 0xa4c1c480030786) (w 0x2604469893d114a 0x1d8c2728f9e8213 0x45603281170236 0x229208bc69512c5)) (q (w 0x4541af81430786 0x229208ac06501de 0x1bc156809b04f2 0xc9415582a3099e) (w 0x1940778361022a 0x4541948358822b 0x14fc154411580ca 0x186403283610656)))))) (q (q (q (q (q (w 0x96c75788a501de 0x42208ec11500ca 0x1d8c089885f09fe 0xca41ad896301a2) (w 0x3abc4d280ef0d2a 0x45408e806504b6 0x199c31d40658d12 0x26842a888808213)) (q (w 0x47636d85ec822b 0x4a40fd8c991135 0x21e43ec88708267 0x282c48f413590ce) (w 0x4d40a381e6829b 0xde43ac8a9f029a 0x5644944135869a 0x19242a0414d92e6))) (q (q (w 0x1a0c322864306b6 0x6062698ac282d3 0x3d6a0c3c2dd0781 0x179c49d41899476) (w 0x12420efc39f0746 0x86e0fd8211095a 0x2832112c36303c1 0xd8c36842358a5a)) (q (w 0xc440cd826f0692 0x66e1a686e31832 0x8fe209825f0bf9 0x26d20a4c40f0291) (w 0x8ac3804243881e 0x1562115c25d054e 0x136c685426980ba 0x27142664279820e)))) (q (q (q (w 0x30cc40f427d8586 0xa944a2427f914a 0x251c4a9894f129a 0xbe61dc86148537) (w 0x3732036c43300d9 0x25c217ec56b070a 0x18f4244897501be 0xc8e5f080e6861f)) (q (w 0x422194c4bb094d 0x42645388a1159e 0x18b219dc25d0bf1 0x11a412c4349856e) (w 0xede07e81fa8707 0xfc652a89e10f5d 0x2ac2206c03515e5 0x47c7398f4704be))) (q (q (w 0x1a541ea4419814e 0x10ce0028f84883f 0x114e02f8ab11f09 0x10b622e842d08b5) (w 0x139a0c4c1890609 0x116a03bc0771e62 0x111445544658132 0x11f623589a2888b)) (q (w 0x3772247c563193d 0x363c30e84a783de 0x2941e78b64899f 0x135e73a81b489a7) (w 0x3b2054c5150151 0x44c08544e59406 0x139e0b98f708217 0x3a7a284c3ad14d5))))) (q (q (q (q (w 0x2c08744398872 0x1456372833a821f 0x1da229c05908a5 0x133c30d40778332) (w 0x2a600280a8899f 0x4ca28bc0a71ccd 0x25c22c41338992 0x14229452f88f2)) (q (w 0x14c60bd8e8a88a7 0x120a299c25d15d5 0x66409a44838d32 0x14de04480ec826b) (w 0x3bda0b4c1690ca5 0x41c26e4559814a 0x158e0c8858889bb 0x66025801905c5))) (q (q (w 0xb8e4da8d2308b1 0x138412c8f3b12b1 0x228475f8ac284b3 0x138644c88a9114a) (w 0x15d644d84af1151 0x20bc4b98f3d12dd 0x8c455457792b2 0x1ee03d88388047)) (q (w 0x2aca2c1c3b90c19 0xc3e3578b3b061e 0x1fba2c2cb790455 0x161470645b19aae) (w 0x177630f8a828b0b 0x17ce42a80f7120d 0x69a2fac44b0341 0x25e221ac4350e46)))) (q (q (q (w 0x3a9c45446059c8e 0xb0c40f460d9142 0x2244a84615914a 0x43406e461b914a) (w 0x21c41bb892e821b 0xee40f1461f956a 0x15a62b482aa8c7b 0x4f2321c62f1d59)) (q (w 0x254209ec70102de 0x41c45046499df6 0x3f442d464d921a 0x18f631e8219121a) (w 0x78c6b18e070c99 0x19360f18ebf0432 0x386433836701c1 0x226416884ff0161))) (q (q (w 0x19de10b82aa8ce3 0x210a36dc0ef0621 0x19ec69346718ce2 0x1bae30a80e68dcb) (w 0x1d021d2c4890749 0xb2c48746ef9c76 0xb2e488886f104e 0xe2a391c00515e5)) (q (w 0x16343c3472593ea 0x1742ca47278772 0x51c76b88708b2b 0x197a39acec9123e) (w 0x18a4272473994e6 0xd9c43a44e590be 0x240c26688268e83 0xf0c1c481071512))))))) (q (q (q (q (q (q (w 0x1d1e1248b608e8b 0x241a3a5c43f04b1 0x1c9c3af474d9aee 0xea433e8a5e8eab) (w 0x3afc06943a7874e 0x1982069c8a51152 0x18ac5eb466188d2 0xe2c5448ad7034e)) (q (w 0x3b45f081090712 0x314c34984791d7a 0x1eec32a82fd02ee 0x50c16782850bfe) (w 0xa041ac859b06ba 0x162422f83850d86 0x7bc51786890f66 0x266c15289928b37))) (q (q (w 0x1d764b189a312e6 0x2b5c3ae82b70c55 0x19040c9838b15de 0x17fc17e8dd90d26) (w 0xa041ac82cf050a 0xe1436187bb074e 0x1a243d9858908be 0x1a542cd81ef145e)) (q (w 0x18ac22f803c85fb 0x5fc3ae852f0b42 0xe2c2198aef15ae 0xb3c71086950326) (w 0xe14660835d06b2 0x156c34985ff0502 0x377a01ec2fd0ade 0x7bc01e83a78d12)))) (q (q (q (w 0x1a24119403d870a 0x7bc1d3403d807a 0x3d9c07641ef870a 0x15f44b94233869a) (w 0xa8c11989631346 0xd642a38695064e 0xa14140835d0286 0xe1417e855b03de)) (q (w 0x2564393896e83df 0x1aba140c97712e2 0xbf6244857d19a2 0x210a0f7c68f03dd) (w 0xc421c2c8a909fe 0x8621d3c3c319a2 0x14be53b8a611a12 0x166e21084290bcd))) (q (q (w 0x1906493858d1249 0x1c8a3aece09121d 0x29c1558d55006a 0x1d8615180ec8e47) (w 0x34123b2c5990bf9 0x11e45f2476b9426 0x1dde15682b88eeb 0xaa23bcc1590481)) (q (w 0x18044cc477d8c22 0x1e0e052877c8eff 0x84c3be47858426 0x1e2e5f281a08f13) (w 0x1e163c2878d81da 0x1b023c7c2b51391 0xb8c1a98a850e5a 0x17dc2fe87a90b56))))) (q (q (q (q (w 0x1a4c12187c116e2 0x90e049868f081e 0x3b41a6875919f5 0x1e140e280930f12) (w 0x26641bb887e8e5b 0x16c653785b08f13 0x29bc602861d1851 0x11e42ad81ef0b12)) (q (w 0x1cb424780070486 0x256a121c7850d1e 0x167c4b589851d1a 0x12bc41f472d8b4a) (w 0xde2257c82f107a 0xa9441b430f861e 0xa944514793906a 0x264a3cac8a11136))) (q (q (w 0x159c1f847999406 0xf432a80011c16 0x3c84350898306c2 0x1e140498d6b001e) (w 0x1d643cc80030fe2 0x3a8c454403d869a 0x259c4d4897710c6 0x6fc1c48c8d007a)) (q (w 0x11ba01ec2430f0a 0xadc4768e250852 0x213c42f84fb09ee 0x13fc36343f190a6) (w 0x280c4d243f187e2 0x2b43cc803d07e2 0xc3e9834d0eb2 0x10f41bc8b3b0e5a)))) (q (q (q (w 0x1a3c07687850486 0xf63498785038e 0x99c39883ad1d65 0x29a40028e4b08f2) (w 0x84c53286930552 0x90c3c28093007a 0xf63448785038e 0x15e02b82890bed)) (q (w 0x22940a68c4910bd 0x2b60158b508127 0x90e196868f05ed 0x280a123c005048d) (w 0x7fa133c4ff174e 0x353a0ffc005013e 0x3002144cd051afe 0x1bc13c42f783d6))) (q (q (w 0xbec2e84279876a 0x1a7c75385d51a66 0x1824399860b0cae 0x64c114804115de) (w 0x125c439886910f6 0xaec44343f18cae 0x11be2e9869e8853 0x1e3c30f833b10d9)) (q (w 0xf2c2c581c7103a 0xfc428084ad1082 0x1043f885ff08de 0x10a4001834d0452) (w 0x195c35484971102 0x198c40e4041910e 0xe4c43a43f1838e 0x1db43b384790846)))))) (q (q (q (q (q (w 0x198c69b8cf7103a 0x21cc434887b0732 0x14041c4877b0e9e 0xc3f88ea70a06) (w 0x13fc2c4845f0cae 0x13d402085471082 0x10644383f10576 0xbc21c9c5151cf1)) (q (w 0x171c03981fd0302 0x20da0c0c34d0e7e 0x1bc5c444298586 0x125e3b98c3288df) (w 0x208a280c6870075 0x32a281c34d0eb2 0x140c49645158d22 0x17460dc88868acf))) (q (q (w 0x1d40a845d387c2 0x1da22eac1a9034a 0x7144424609813e 0x147e0e2851e8c17) (w 0x8220eecd4103b9 0x9741c940218042 0x11f623e88f88727 0x54c1e180c50481)) (q (w 0xa9a363c3890f3e 0x71441d47318c22 0xe6431482c3157a 0x268c001874f08fa) (w 0xf0c1a0831c8c53 0x1cce1a6873f01ee 0x1d9e018802b0e01 0x6923b6c6251ca1)))) (q (q (q (w 0x6649f81a90032 0x148a3b9c55b0a81 0xeda3c2cf5b1476 0x11bc0d343b789fe) (w 0xd340738477055a 0x94c0f784a688df 0x1a2475389a88f1f 0x64c4e58693132a)) (q (w 0xc723ccce0b0caa 0x244c37a80f70032 0x6fc453878f0f32 0x221455e836706de) (w 0x20ec0e3851f10c2 0xe241618a331512 0x235c31481a10326 0x661b0847d130a))) (q (q (w 0x6ae24581010355 0xdbe22e806315e5 0xf545a580631c95 0x3c1a0831087ab) (w 0x315c305447d8786 0x1d3c00780191356 0x198c41d40198006 0x200cc9a30032)) (q (w 0x125c1c1448b89fe 0x150c1f98344892f 0x50c7bb85650902 0xb64243863e8a3f) (w 0x1f243e586c90e3e 0x89c31186130b22 0xf6c027801b04ea 0x1cac72c82990cd6))))) (q (q (q (q (w 0x2cec1c589f5069a 0x163408e842506f2 0xb661b682288037 0x621edc6570dc1) (w 0x198c40d44878d1a 0x182e42f81bf0acb 0x2104432819f1d4d 0xd841b383690fe2)) (q (w 0xe5a0cfcb2d0006 0x382c3cb836119ee 0x3b41ec878f0a0a 0x21742c68e5f0b6a) (w 0x12342e38857108a 0xd343ac838b13ea 0x219432c865b0caa 0x64c4e58ea70cae))) (q (q (w 0x1a4442d84c91c72 0x64343886310be 0xd343ac84e50d1a 0x3c6818864872f) (w 0x5644118ea710aa 0xc0cf874f0fe2 0x216c4318397109a 0x1a443438e390032)) (q (w 0x210c42f84c90d1a 0x1a2c00c419f8c16 0x13963418018872f 0xb740c38c910d5d) (w 0x209c03c89028a0b 0x217c07e89108c17 0xf7e2ad83de8c27 0x122442a84ff12ed)))) (q (q (q (w 0x35e20fdc1fb0422 0x3bf206bc0d70c8a 0x2b941e18293028a 0x3dc0cf46298526) (w 0x3e0c0148042833f 0x62014c4f30282 0x67c76840438b1a 0x191603c8f3c833f)) (q (w 0x267c34680430239 0xfcc4cb823d04ba 0x10e1e780a508ba 0x10c341c6111969) (w 0x1b144d64043800e 0x18ec2ff86ad0caa 0xe2c57787c30bce 0x163459683610326))) (q (q (w 0x1a3448a801905ba 0x265c4cf8e21048e 0x29422e83f30286 0x3e3a345c92d079e) (w 0x1c002868b16ee 0x10e02183cf014a 0x25dc268844b0731 0xed41c680030e9e)) (q (w 0x64268806f15e6 0x265c12e899f0d1a 0x5944438f7d1152 0x7fc3b4817912ee) (w 0xd84237468b8d22 0x107a237c8a91982 0x1bc6aa8af31c96 0x11bc1c48a89034e)))))))) (q (q (q (q (q (q (q (w 0x5e400580070286 0x107e2d7816f1152 0x259c237c6a51229 0x107c4cb86910d26) (w 0x107e0a1816f1152 0x24540fb81070199 0x27c22989670556 0x3df43b486911152)) (q (w 0x11ba066c1430e32 0x13242198769007a 0x267a229c0cd0286 0x645b8838d1c1e) (w 0x354c34781f7076a 0x27c03081ff0556 0x114c4b34061932e 0x33403087690086))) (q (q (w 0x33629f82a680c3 0x1bc05381a91151 0x29c14988a888a7 0x1b161b080cd00de) (w 0x1da420f82eb06ad 0x1b14398809f014a 0x1b86362835c86af 0xb3c190873f0699)) (q (w 0xd5c48a86c506b2 0x1824155435783ee 0x1b8420f835714d2 0xab42aa8cc086af) (w 0x1c5c05287690546 0x14440a04609977a 0x41c07b896710c6 0x2a2422946c5819e)))) (q (q (q (w 0x361c36283210e7a 0x22a4116835f059e 0x107c11781f7014e 0x1c5c5de80a50ed2) (w 0x8be304820b122a 0x1a441ab810712cd 0x2a3414188a909be 0xbac6c38e81122a)) (q (w 0x107c660835f1a8e 0x107e11780070016 0x2ee478480a503c9 0x351c1ae8e810506) (w 0x182117c41f045e 0x218a030c22f083e 0x24541ab80fd037a 0x1c64021821312ce))) (q (q (w 0x22a421d8f7d0556 0x10e20f822f00c2 0x25da030c62506b9 0xf2a117c99f173e) (w 0x1f0c2f38c4f0d56 0x1821abc3fb0716 0x2847be441f84ba 0x50c03786e888a7)) (q (w 0x107e20f84531152 0x36c57f83cd045d 0x1bc312895506b6 0x1da420f80a708a6) (w 0x25441e809b0142 0x114e312835a879b 0x5e457f860981b6 0x1da2355c41f0016))))) (q (q (q (q (w 0x56a046c091011a 0x4c1ff89ad18ae 0x96c0eb811d0e76 0x265c030858d047a) (w 0x13340a180c10d22 0xe24228874f1512 0xcf434680190006 0x22a44cf88db1282)) (q (w 0x20f4290841f12aa 0x56e1e686ab011a 0x50c298c53119fd 0x22a41c48a89099a) (w 0x23441e841f12aa 0x1b160ad83cd0d56 0x1144083868f1229 0x20f40ad89670d8a))) (q (q (w 0xf3445486ab011a 0x70c0cf408d92aa 0x265c25a80b282b7 0x642428693189e) (w 0x1ca40ad89150d1e 0x7c44381570d92 0x2a241318cd9099a 0x1b1c23384631462)) (q (w 0x8bc1c5838908a2 0xfec46d89891282 0x22a4037899f12ee 0x23420f8955079a) (w 0x56e68a80188167 0x3364117c1c5110d 0x20f44bb83891512 0x22a4037808d0166)))) (q (q (q (w 0x41c149408d879a 0x22a434789150167 0xf34037868d12ce 0xcc41978b9488a3) (w 0x245443182eb065a 0x3bc4c5810701f2 0xd6c1b08632865f 0x1a2c04c883d134a)) (q (w 0x259c001874f0d2a 0x27c0528769065e 0xa7c1e688a904a6 0x69a231c08d0086) (w 0x18fc2a289770a52 0xfcc23182cf01b6 0xe2408e8aef1512 0x1a444cb858d0326))) (q (q (w 0xcbc4b386950d16 0xf34454899f00de 0x10c14f8253047a 0x23404f80a50ed2) (w 0xa4c20f84510032 0x10e03783cd1152 0xf7a197c6150341 0x281c07343df8ad6)) (q (w 0x224374441f9252 0x22ac50c88928113 0x118e73e899a88a3 0xf2a233c68f0075) (w 0x6aa25ac4890cae 0x1ec4a8415382a6 0x6ae24e801880f7 0x6224ec68f0031)))))) (q (q (q (q (q (w 0x19cc00c42e985d2 0x15ae32980188a53 0x19fa319c62f0cf9 0x284c00c46538c5e) (w 0x164e31785928ce7 0x62328c6510031 0x18bc17a464b8c96 0x125624a801885eb)) (q (w 0x129224cc4990031 0x18bc25444a58c5e 0x128625080188953 0x1a5a327c64f0031) (w 0xbb400c467d8c5e 0xbce31782f285db 0x2dc233fc62f1799 0x18bc3d9468b8c5e))) (q (q (w 0x142628480188d1b 0x3402347c62f18d9 0x18bc65f46978c5e 0x1b1668780188d57) (w 0x30a2370c62f19e1 0x18bc69746e98c5e 0x1c5e31787a88deb 0xdea38fc62f1a51)) (q (w 0xbbc00c437b8c5e 0x1cc63178e9a85df 0x3b0239dc62f1d29 0x18bc692473d8c5e) (w 0x1e5e77280188ed3 0x120a3ccc62f1595 0x18bc79a44838c5e 0x1e763178ef08f37)))) (q (q (q (w 0xf7221cc62f0871 0x18bc67543dd8c5e 0x1e9661380188f43 0x31a23d4c62f19fd) (w 0x18bc6bc47ad8c5e 0x43e08780188f5f 0x133a37fc62f0dfd 0x158c00c44cf8c5e)) (q (w 0xa6e317829a8ac7 0x33b2247c62f091d 0x18bc08447b38c5e 0x5a60b480188213) (w 0x129a194c62f0651 0x18bc3e044a78c5e 0xc3e317830e8f6f 0x62396c62f0e59))) (q (q (w 0x18bc376476b8ed6 0x6460c880188ddb 0x4c23c7c62f0f1d 0x18bc29841318c5e) (w 0x6623380188a63 0x221a14bc9af052d 0x281c494446787c2 0x141e78af08c5f)) (q (w 0x1ef6050877c8f73 0x25dc5b68bcf1d09 0x153c2a585cc8f83 0x253449888751cb2) (w 0x17a22a5c1d10e16 0xb0c15f8ce30b22 0x25bc41783770b1a 0x9cc0e8854b10f2))))) (q (q (q (q (w 0x17a41fb85908a97 0x163416182bf0bda 0x25bc4a3882f06ee 0x53a15fc27310f2) (w 0x121431a894d07f2 0x72c38581e70742 0x1fc43e0854b057e 0x27d41c4879f0006)) (q (w 0x9cc0e8838b0f86 0xfde214899a829f 0x684007823d029e 0x1a1c0a184c90316) (w 0xc3a781f70d22 0x6fc18d82d3090e 0x28cc3de81f702be 0x121c34a80270326))) (q (q (w 0x53e6f981770f72 0xcec6af8bb70a31 0x8340a78b891c1a 0x142cc87bd006a) (w 0x53e0508df302ee 0x57e177817d06b9 0x53c0b7817d0d05 0x14660a78f75090b)) (q (w 0x152e28c86251981 0x1d3c1fbc3f70731 0x4640da80950006 0x152c12e8519090a) (w 0x153e32b869e8a97 0x1634742865d0bd1 0x61438782bf0412 0xaec32d837d0da2)))) (q (q (q (w 0xc3f8869d066e 0x734139838b0f86 0x6f419c42098442 0xeac1f387ef0476) (w 0x82427a84f307a6 0xb9c18e831b003a 0x302411e829f059e 0xd840c582ad06b6)) (q (w 0xa2c57f800f0342 0x53c04a8317067a 0x6d434383cd090e 0x64c51980030e9e) (w 0x146408c8a8d0d22 0x18242a585e3090a 0x1822104c4850a32 0x13d4178423b890a))) (q (q (w 0x1a1c64e83cd09e6 0x2a340da814f0d22 0x82411d85c5090a 0x9a08cc5190232) (w 0x1d2208cc1190d2a 0x46450b8a950136 0x97c6aa4119890a 0x240a0a7c0050136)) (q (w 0x163478342098c8e 0x25344a7823b8716 0x191c76685e884bf 0x243a15fc38b0f86) (w 0x171c72c42098412 0x249472f88fe8673 0x19bc488437d924e 0x121616e8552879b))))))) (q (q (q (q (q (q (w 0x146662484890e71 0x245a072c90b01c9 0x143c48a80e505ae 0xaea072c86f0a8e) (w 0x154e48a854b89ea 0x13d42a98001122d 0x396343891501ca 0x240a2a9c23d0239)) (q (w 0x10dc218866108aa 0x209c37489110bfe 0x146c51281c7148e 0xc3e9890b0a3a) (w 0xe246468129076a 0x394483803b09ea 0xe6416189108253 0xf2a21bc0030e9e))) (q (q (w 0x6fc41344558caa 0x349c09482d1086e 0xec27a8389191a 0x212a094c0e5120e) (w 0x1ba42458439144a 0x39401d890b122a 0x16e228dc1290ab6 0x156c4858c050872)) (q (w 0x39628d80e50252 0xc3a78c5710dd 0x240a072c0e5122e 0x312428581431f12) (w 0x241c24081c5104e 0x2a246468d270432 0x3b742b6884b0712 0x143c602851d0076)))) (q (q (q (w 0x13d4485854b122a 0x2bca094c89101ca 0x23a468884570816 0xed4037860b091e) (w 0x224427a80af0526 0x245c48581c5180a 0x143c01d80e50252 0x2be448850f1dba)) (q (w 0x24542b784f50001 0x3940948917015e 0x3940dc80e50386 0x39671480ec815f) (w 0x4a644882d10995 0x102e47f8503122d 0x10de0e28437104d 0x123e47180271121))) (q (q (w 0x224a28dc4890d5d 0x249a2a5cee71b62 0x13164b88881098a 0xc6a12ac2551e11) (w 0x2eca2c8c31d1dd6 0x1a4401d45b98d76 0xc0e18182f28b9b 0x19da2f6c1730e3d)) (q (w 0xa7c26b46098142 0x189431ac16f1982 0x1a4c10b85ed03aa 0x16142dc833a8cbb) (w 0x25cc1c1882e8b0b 0x18fc24484d9128e 0x298454e8afb063a 0x1bc6a2839b0e9e))))) (q (q (q (q (w 0x16541d6868e89b3 0x13642f78773082e 0x36c16685850b16 0x33046828361059e) (w 0x97415685ed02de 0x383220bc095014e 0x105c0ec81db17aa 0x9743808609014e)) (q (w 0x9c34285ed1526 0xd6a20bc65d0d26 0x382c3b48307035e 0x22f20d7c00f06c2) (w 0x2a442bf87a307f6 0x116022814302de 0x1df226cc7590729 0x19743428417035e))) (q (q (w 0x2bc20d7c6930076 0x105e0bb8f7d07a2 0xf442e182371c79 0x6bc07642379b32) (w 0x7ec26c8790835f 0x303a0fdcaf1076a 0x2dac43284ff0a5e 0x1d443a98a871396)) (q (w 0x23042a383950e9e 0x6d41b080ef03f6 0x29c0b78de709ae 0x8da0fdc5ed004e) (w 0x288411bc7db042e 0x17b4342859303f6 0x16fc1c941fb8d26 0x6d226cc0a70e02)))) (q (q (q (w 0x17b434284170eda 0x7ec11b80a70d26 0x1a1401d84d90b26 0x19d41c441fb8d26) (w 0x6f44ea885e846f 0xc545778759095e 0x1bb457f8193069a 0x284022809503d6)) (q (w 0xb3c349803b0136 0x25b42348b9e862b 0x34d45ce8aff1306 0x105e3768b9518a2) (w 0x14c446286570a35 0x105a26cc045145a 0xb3c26c82e7062a 0x9c046804506b6))) (q (q (w 0x974349803b0d0a 0x1bc0d781fb0546 0xc5604a809b0142 0x2a442738cbb1459) (w 0x1a141ae8cc1011a 0xc54156829d0142 0xc5631281af03f6 0x37845ce83db0e5d)) (q (w 0xd841c980451a8e 0xd747068044882f 0x16fc04684171bf6 0x83c04d80a10d0a) (w 0xc5410a803b053e 0x752022c1af03f6 0x2a52046c2170c6a 0x18943be808d085e)))))) (q (q (q (q (q (w 0x1160768693008a 0x2360b88175116d 0x6be0e18c5710f9 0x1d6439786890346) (w 0x7c40f681f3069a 0x68c31286be8347 0x25b20d1c5ab0b5a 0x156c53741fb8dca)) (q (w 0x14f42c0813e862b 0x18042c685e707e6 0x330c240898312fe 0x29c43df894b0432) (w 0x1cbc0c983790162 0x216407e81fb062a 0x242c0d184f50a3a 0x1a1c3448ee10076))) (q (q (w 0x169c0f984e50d0a 0xebc0f881ed0756 0x15741bb887c827f 0x4fc4c582290347) (w 0xd0449141fb8a8e 0x12242be82fd16a6 0xd8457781fb12da 0x262c39d82290326)) (q (w 0x7c40f6872f027e 0x21620fdc54703e6 0x4fc4c584ff0386 0xec41d78571066e) (w 0x1cbc0d1813f1316 0x68e0f981ed03e2 0xe9a0d7c1af10b1 0x21f40dc8ddb020e)))) (q (q (q (w 0x7c401f83771246 0xd8448581f303da 0x151c39781a30d5a 0x12740f981ed03e2) (w 0x12344c1403f83f6 0x7c41cb8ee11316 0x68e09f81f303da 0x24dc46381811629)) (q (w 0x1acc0d184fb1306 0x2fbc543803f0d6a 0x4fc4c5819306f2 0xe5c77085470e5e) (w 0x242c0f981ed03e2 0x262a01fc1fb093a 0x272c4c1813f1d4e 0x121c770873b0326))) (q (q (w 0x4fc01f895d0d22 0xfe0f981f103da 0x376c47281c310f9 0x36ac42c8923008a) (w 0x7b40f98489074a 0x132433e898b03e2 0x21f20c0c317027e 0xb741b686af1a3e)) (q (w 0x1c643d688c91246 0x18042f58361047a 0x1c5c4bf841107b6 0x1cbc1d783ab0b4e) (w 0x7cc1bc87bf062e 0x1aac1f981f103da 0x141449141a38762 0x1a5c2fc833b047a))))) (q (q (q (q (w 0xa2c0c0896d0346 0x16ac1d883af0b4e 0x1cec01f872f1316 0xde454f819315de) (w 0x19f40f881ed03e6 0x8cc18b813f0992 0x25743488f50807f 0x1cec0c989cb007e)) (q (w 0x262c0f881ed03e6 0x13fc0d7403f827e 0x262c1a68759091a 0x121c770803b027e) (w 0x1cbc18b803f072e 0xfe0f981f103da 0x3b840c0cde30325 0x242c24e86930e76))) (q (q (w 0x7b409f898b007e 0x3b201fc1f303e2 0xfc4c1413f8232 0x16b45ab86be807f) (w 0xfc1a687590b56 0x68e300823a807f 0x6ca0d7c55d1c59 0x6ce03780ef0a56)) (q (w 0xad41f081c310cd 0x10ec091881f01da 0x7b606a802b1b7e 0x7c608586890709) (w 0x8640f881c30a4d 0x64c1f08a7110ce 0x120407780ed056a 0x7ce40f88931132)))) (q (q (q (w 0x142445286150889 0x104422f8a550952 0xfc4518d5308b6 0x12741ee84a883f7) (w 0xed40fd81f28467 0x372c0c98a710422 0x8cc07784811132 0x7b408581c701aa)) (q (w 0x35408582331126 0x7c433d82188217 0x1204077810b0a4e 0x42e27786931132) (w 0x1da0f6c46b1251 0x64c538821908f2 0x2ddc12380ed0526 0xf401580ad0196))) (q (q (w 0x120407781230d12 0x1de277810b01aa 0x131c0378a150021 0x18646c941238526) (w 0x7c409180ec83e3 0x35407780770226 0x12a424e40778216 0x13bc03b80d50227)) (q (w 0x354277811280ef 0x3bc30c845c8247 0x1dc09184110216 0xed4240823680ef) (w 0x35407782330196 0x28a2085c07709da 0x42c1da8481046e 0x35403b84ed0066))))))))) (q (q (q (q (q (q (q (q (w 0x19f424c407781de 0x35409580ad14aa 0x181a085c03f00ee 0xfc22b8535080e) (w 0x3b436586288247 0x8c452f832f05ea 0x178433f81c303d6 0x11d452084790a76)) (q (w 0x117421685cb072e 0x494077810b15c6 0xac0198b770062 0xfc03b80d50256) (w 0x1b2c5f2841e8217 0x1f4c17a80ed0692 0x14ec00181eb0462 0x1a14647845d0bbe))) (q (q (w 0x70c09d86a70b8a 0x295423884bb0932 0x48c22f84751482 0x494085851d038e) (w 0x4ac015803316ee 0x42e01f807701aa 0x10ac2e385c90a0d 0x18ac316821903f2)) (q (w 0xe243e98c8d0f3e 0x229444d86150006 0x120444e88951142 0x1d9c0e184b28247) (w 0x4e418f413b81de 0x4ec076850d104e 0xe241a68a890e7e 0xe5c056845f0246)))) (q (q (q (w 0x11741f983ad0836 0x4ac019802b000a 0x35425484a30956 0xec092812d0216) (w 0x4940e380ef00ee 0x112203bc4ef00ee 0x27c6df80ed1d52 0xdbc15540ad80de)) (q (w 0x124c52a845a8217 0x11ac4524123807e 0x1af417a86ca824b 0x1bcc5aa868105ee) (w 0x49c6e28e5b0062 0x11e40de81b9035a 0x29c52a84b90976 0x35427784a900ee))) (q (q (w 0xc43c1412b807e 0x4ac24a81bd024e 0xfc52a807701aa 0x3b43ba81a08063) (w 0x35464940318062 0x49c0518b50824f 0xc6018807709de 0x3542c484b91bd5)) (q (w 0x28e03b8031023e 0x35405184b71bd5 0x28e03b8031023e 0x32e471f82330c3d) (w 0xc8c64683610432 0x6e408984810712 0x32c119806a8227 0x1ae03b811f01aa))))) (q (q (q (q (w 0x12a2089c6890225 0x49e01f849d1cb6 0xfc52a84790225 0x95410a82648227) (w 0x4ae15685a10552 0x12a4284861f01cd 0x49c0dc8b4b0822 0x4ac3498d930466)) (q (w 0x49c0898d930466 0x29540d881ad00d6 0x46c08f80a308f2 0x35407780310222) (w 0xeca018c03f00ee 0xfc523406b807e 0x28e01f8a8480ef 0x300a088c03f14a9))) (q (q (w 0xfc6024113807e 0x49e01f8a24823f 0x323a004c03f0011 0xfc37a412b807e) (w 0x4e601f8da4825b 0x290209dc03f1741 0xfc6f641ad807e 0x7c601f8e968363)) (q (w 0x2e520f9c03f175d 0xfc3d841fb807e 0x4de01f8136842b 0xcca119c03f1819) (w 0xfc0064255807e 0x99601f84ea801b 0x522155c03f08e5 0xfc2b14149807e)))) (q (q (q (w 0xb8e01f82e2856b 0x2d8a17ec03f1cb5 0xfc0c84315807e 0xfe01f83de8323) (w 0x12b40648bdd0921 0x2141dc80b1046e 0x32614983c30096 0x41c3fb89bf0609)) (q (w 0x16cc1cb88a08647 0x163c1db8eb105e2 0x1cfc18b884305a2 0xe141c48c8d069a) (w 0x213a178c6991132 0x41c07e8895037a 0x32343488933097e 0x41c11b43338712))) (q (q (w 0xe841d18b9a8693 0xe841cf8778874b 0xe9633383a4874f 0x98a1d5c4e51281) (w 0x385c44a43af887e 0xe841cf83a70482 0xec634384be874f 0xece2ad864f0a81)) (q (w 0xf7e473846b1279 0x7dc0a18a690ed5 0x2fbc3cf85bb0482 0xe7c1ce81930712) (w 0x105e12e83a10746 0x8dc3cf80ef074d 0xe9e1d0839d0712 0x105c49d85530e45)))))) (q (q (q (q (q (w 0x24640ff83a3073e 0x121c4998935074e 0xe9e1ef83171272 0xe7454680ef046d) (w 0xf7c24389330742 0x21cc07d8918882f 0xe9c20b816302ee 0xe9c1a48894874f)) (q (w 0xe841ce84871266 0x250418c83b08693 0x2bbc3c385bb0c7e 0xe740c98a7117de) (w 0xd2449e83a10746 0x1e1c1d543499272 0xe8c1ce819317de 0x246449e8939074a))) (q (q (w 0x188438081de874b 0x98c13081f700de 0x28c43e185b50b76 0xe740c9838b17de) (w 0x24e41ef83a3073e 0xe941a48931127a 0x127448041df8666 0x157c095426183be)) (q (w 0xfe01f85888667 0xd260ef86951201 0xe7e0ef86931201 0x26c21d2c3671eb1) (w 0x32345f781e30d36 0x25041c483cb0326 0x24e41a489330d12 0xe841d1839d073e)))) (q (q (q (w 0x77e13081df1202 0x78e03f8157034d 0xe52130c37f1e01 0x69a1a4c1a5137e) (w 0xed4576437f80de 0x69a1cec5b50c7e 0x194494439f8eae 0x103c01c8f128743)) (q (w 0x364c29b40399986 0xe8e03788bd0eb6 0x321d3cd5705e9 0x9741158df51a8e) (w 0xec639f8ee68757 0x8cc0d680a513c1 0x269c411892887bf 0x106e2358950882f))) (q (q (w 0x77c04380810d91 0xcfc1ac89288103 0x34e40408299047a 0x68416780c305f6) (w 0x24440c7831f0636 0x106c235898111a6 0xe2c52681931466 0x1e32040c00f06c2)) (q (w 0x69a043c28b037e 0x9bc041829900a2 0x34e46a18087024a 0x9418f80c305f6) (w 0x6845198a4d1512 0x64c1c58389001e 0x234c4c0828b031e 0x1732012c1df1222))))) (q (q (q (q (w 0xe2454489111a16 0x9bc17d86d08107 0xa4403e831f0636 0x28cc15782b10106) (w 0x26040c9800f0342 0x77c012891111a6 0x20e61d868e80fb 0x90402583c91661)) (q (w 0x13dc1fa8c7103f2 0x30e0ef848909f6 0x7340e98db31195 0x33042c6855283f3) (w 0x50c1d5424185de 0xbbe685856100de 0x69618e8a7b0349 0x3b403d8be10529))) (q (q (w 0xf26317800e80f7 0xfd6452862f00cd 0x2d84544828f0a45 0x24a44528389083e) (w 0xf2220dc62f1106 0x2cba0b3c16702f2 0x3ddc4d3441f80ca 0x1dca215c62f06d2)) (q (w 0x269a216c4a102ce 0x24a4216842f8a06 0x19cc62e8168885b 0x12842a2842d000e) (w 0x165a21dc00b02ce 0x19cc0b4843b072e 0x59c0058007085a 0x366c595442d8942)))) (q (q (q (w 0x269a21dc9290c5e 0x1e43c2843f8ee6 0x24a444181bd114a 0x59c0e1883912a2) (w 0x6260c48882888b 0x36c16781c70889 0x24a430983cc888b 0x11162228963085a)) (q (w 0x269c34482d91349 0x151c2ae87731106 0x59c16cc9290a82 0x1116222842d01b6) (w 0x217c5ff80f71149 0xf4c1318f8300de 0xc7408984f3076a 0x1a44622854507e6))) (q (q (w 0x24440b38951000e 0xe240c9877b1466 0x111434a82f30602 0x2c6c380cf059e) (w 0x33e21680db000e 0x17fc18186bf0f39 0xfcc2f386950d0e 0x16343e18b3b0a8a)) (q (w 0x1a444c9838b06f2 0x2f7c4cd842d059e 0x44e06d8167019e 0x2442180c7730f39) (w 0xb3c180868913a2 0x28cc1bc8b3b12c6 0x2a344528bdf0326 0x264c2238eb901da))))))) (q (q (q (q (q (q (w 0x266c003800b1b0e 0x15141f9842d17be 0xdaa180c16701b6 0xc0e4cd89290856) (w 0x24a42ae81891149 0x244445281070a82 0x2a3421f89630d26 0xb3c180830301da)) (q (w 0x2f7c003800b1b0e 0x44c06d8167019e 0x44e1208992819f 0x1eb40ca8773071d) (w 0xb5c0d788828313 0x269c5d98547085a 0x26943428112832b 0x6241a786bf032a))) (q (q (w 0xb9c2a283f31766 0xbac5ef84cf1336 0x33c0b3842d188a 0x1a144d2411381b6) (w 0x129c141819509be 0x44c0f48c0904a6 0x10b406d80cf05d6 0x64c51989d08227)) (q (w 0x25c26388388313 0x6260c488a511c2 0x6244b186910049 0x361c167811301da) (w 0xbac48880070016 0x1d3c3584025819e 0x1a4457f80030102 0x9417581670016)))) (q (q (q (w 0x1eb2040c0cf01b6 0x2ca089c42d0c4a 0x44a059c8a50c36 0x44e06782eb05ce) (w 0x293403d81bf0165 0x8f412e80ed0716 0x2bfc17589110226 0x59c06d800b004a)) (q (w 0x1ee0408963019e 0x20600582eb083d 0x1504040855d0791 0x116a040c16717be) (w 0x264a059c3c70222 0x14d409c41138b86 0x7dc1f581128313 0x18fc190845b0b1a))) (q (q (w 0x8dc59d8a33076a 0x120408383790326 0x2a34452849f12c6 0xbf42c9899b01aa) (w 0x264a089c42d02ce 0x44c48886930cda 0x59c17e899b0902 0x126c203806b085a)) (q (w 0x8f419f80cc8227 0x1a4c1d08993088e 0x10b40b382fd1336 0x336037811307e6) (w 0x8f422380b31325 0x244416e892906be 0x101c0358113019a 0x266c06d849b07e6))))) (q (q (q (q (w 0x10b40b3806f05fa 0x59c03781890a86 0x1a2439889a48167 0x1f0c59d81a70a3e) (w 0xde41e583c91512 0x22942c683890716 0x156c44640cd9326 0x3344cd8f0b081e)) (q (w 0x1a4c03283a10d16 0x59c5468481085a 0xa4a066c0b301aa 0x33448881070166) (w 0x3540b38a8d114a 0x1e34059c49f12c6 0xbf413c8c3e819b 0x2382089c4811032))) (q (q (w 0x2e644464097812e 0x3dbc2078f0b0fea 0x59c0058007083e 0x44c452418981b6) (w 0x3540b382ab012e 0x2cc24f89630936 0x25e06681891222 0x25c06681c50791)) (q (w 0x269a059c081012f 0x59c04b8f77016a 0x244416e836b0c5e 0x10b40768eb90166) (w 0x59c04b8bdf1336 0x1ff415340b39252 0x1d3c2158347047a 0xc8439b8a610e86)))) (q (q (q (w 0x29c0778b5503ee 0x25c5ef800b151a 0x24a416e80b302ce 0x19bc49440b3885a) (w 0x872066c42d01de 0xc1c17940d581ee 0x217a089c42d019e 0x33406e80e901aa)) (q (w 0x2cc4528929085a 0x3ddc4d383170226 0xfd2059c167012e 0x2cc1e440cd9b36) (w 0x2cc04089108167 0x59c2294081812e 0x111c4c940b38102 0x18cc1ae823d0d0a))) (q (q (w 0x94173837b0986 0x10b45ef899b0166 0x2042a283f31766 0x194a012c167012e) (w 0x59c5d984c30ee6 0xb9c03d80db085a 0x1ee312816706b6 0x3ddc32987991029)) (q (w 0x36c06783070876 0x1ec0128167059e 0x16344cd4081885a 0x1abc24082d8812f) (w 0x33e36a85d68167 0x27d40aa80850c6e 0xa4c11b84fd09fe 0x1924058838b0786)))))) (q (q (q (q (q (w 0x25444c088d31326 0x33a06ac1df01f2 0x27d40aa80850c62 0x8dc05984fd09fe) (w 0x2c41c583c30526 0x2f44c9864901aa 0x25440b3898111a6 0x10b403d8929004a)) (q (w 0x229442f896301f2 0xf22059c69303be 0x2ce059807b0386 0xc1437c87430749) (w 0x24a40e188a51106 0x1e411140cf80f6 0xb744a881c51072 0x33c42f80cd1222))) (q (q (w 0x2cc48882dd020e 0x10b403d8929004a 0x1a54012c963114a 0x217c07b83cc8167) (w 0xf22066c911114a 0x2cc066810d01d2 0x10b403d892902ce 0x96012849f0102)) (q (w 0x940dc807b0791 0x2060dc8882804b 0x2ce001874f0fee 0x2cc494816f08a5) (w 0x184c08c8962819b 0x6fc3c5831101da 0x3341678e371222 0x24a40de800b000e)))) (q (q (q (w 0xda403340b38166 0x57a066c929029a 0x3b400381650c4a 0x67c0e28839089a) (w 0x22940e1849d1222 0x1ccc03340cf8166 0x24440678929029a 0x940e1885f093a)) (q (w 0x217a033c0b3114a 0x1a244d285190386 0x53434a896300ce 0x944b980b3114a) (w 0x131c0e28838819f 0x33e067806501da 0x32da06ac4c701d9 0x3340b283110c4a))) (q (q (w 0x2cc4528911004a 0x353c2ed84ce819b 0x15bc0b283870d86 0x53416e81a481bb) (w 0x98434640e99252 0x15bc06e8cbd0a1e 0x3344d3410d82ca 0x20e422680ed021a)) (q (w 0x67c42f80e9038a 0x19c06789110386 0x33601280b3114a 0x1d6423b86f10029) (w 0x349c63d879100e2 0xfe44fb401583be 0x1b241da87290a9a 0x266c037807515e6))))) (q (q (q (q (w 0xbbc685815712a2 0x2f40058c490a16 0x944b9898111a6 0x14b40ef80b3114a) (w 0x13e4074844d01da 0x71441c801509fa 0x19c0678911033e 0x944b980b3114a)) (q (w 0x70c42f88d31302 0x269a03ac0cd12c6 0x5403a84f501ba 0x3b407480cd12c6) (w 0x67c0e28839089a 0x33c48881c310be 0x25cc4c088d300ce 0x5605988a5004a))) (q (q (w 0x229400a8c770785 0x67a033c0250166 0x2cc4528067038e 0x20e403c84d080eb) (w 0x220c4b9895100ea 0x2cc4528025002a 0xf24037857880eb 0x944b980d509a2)) (q (w 0x41c4b18691062e 0x2cc452800700ce 0xe32066c0151106 0x1bc57983b50bea) (w 0x20e4066899b09a2 0x9400a888312e6 0x2c03a86911326 0x2294033810712c6)))) (q (q (q (w 0x19c0cf81c70166 0xf22033c0b3114a 0x19406a4075802a 0x217c0e3883900ea) (w 0x19c48888a501f2 0x229463b83c30166 0x45c0598015004a 0x127403ac0671222)) (q (w 0x1d3c40686d2819b 0xd244de82fb06e6 0x41c3d38323034a 0x3344c088d31222) (w 0x25cc05e81c71072 0x944528c771106 0x5405980751636 0x24440cf83c2819f))) (q (q (w 0x229463b80cf019a 0x560598015004a 0x1b3a066c1df0495 0x77c36a40cf83be) (w 0x3a60ef86d681bb 0x1c22086c1df0e51 0x77c364411383be 0x4660ef86cc822f)) (q (w 0x93a0aac1df1a79 0x77c137415783be 0x6260ef8c1882cf 0x287a0a8c1df02a1) (w 0x77c0cd419583be 0x7a60ef84608337 0x772045c1df0115 0x77c2ea41dd83be)))))))) (q (q (q (q (q (q (w 0x6e0ef801a843b 0xd32064c1df0191 0x2444076818f0dfa 0x88e0cc873483bf) (w 0x14ca120ced50721 0x4f41d5424b9be2 0xe6c1a18294827b 0x2a243ac872b034e)) (q (w 0x2a2127c389069a 0x10cc3db40a9878e 0x1274208800b0992 0xf72130c6931eda) (w 0x98624e82610d2a 0x4e2137c14516c1 0x5246c442798822 0x2fc40ff85990272))) (q (q (w 0x27c1308411000a 0x17045e08138852b 0x27c14a8b4b1aa6 0x158204fc411000a) (w 0x209a14ac10709b6 0x6b405440d581aa 0x352054c09f0466 0x35601d8293020e)) (q (w 0x35444880ad1141 0x1bc04f82610016 0x27438680a9011e 0x8cc0d68bfd04f2) (w 0x372a047c4110e1a 0x16402f84110eca 0x121c219409d811e 0x180c20140a9811e)))) (q (q (q (w 0x3a4718811d0ee2 0x243c4888ed311fe 0x41c08088b10eba 0xd2a056c3790f7e) (w 0x3b4c43788ff06ce 0xd34371816b0286 0x274130808f02f6 0xe3206ac09f01da)) (q (w 0x80407485c91eaa 0x24a449288b506fa 0x2e4444040e9890a 0x35407f80e9124e) (w 0x2fbc0d38017015a 0xe240c983c31512 0x11c290843d0152 0x27c076816b0286))) (q (q (w 0x984047817b013a 0xef400b821a8153 0xec36881890f02 0xb6c1398c8d0566) (w 0x1a4335848705f6 0x12141e087470712 0x224c45282490402 0x227444588a31142)) (q (w 0x27405485211122 0x27c0768261008e 0x23c0ba817b0286 0x18fc2408b6e808f) (w 0x17ec2c582e30cce 0x121416e88a30292 0x17c0a1809f01da 0x16420882611122))))) (q (q (q (q (w 0x23c0bd81751126 0x23c02381751c92 0x1a61cb804680bf 0x3b4c47f8b8d16c1) (w 0x28c240867f052a 0x27c076800b0276 0x11741da89b50286 0x11c5f8803b00be)) (q (w 0x1a413080590822 0x2d82034c08f02f6 0x21bc47f891706da 0x1a435280ed1da6) (w 0x5ec0b58143013e 0x11c5f8803b00be 0x98404780590822 0x17c2de814880bf))) (q (q (w 0x23c02c804708ba 0x3c2c79440478822 0x357402381db008e 0x17e0d5854080b3) (w 0x55a034c1170219 0xfec74285e704e2 0x2763928e58811f 0x20a2051cd090d41)) (q (w 0x185422840a98cc6 0x143fa8e0c815b 0x38444d40d5814a 0x16c42b784351126) (w 0xd343718477059e 0x15bc21a832e81c3 0xcb4184830d0d82 0x3861a6847701c2)))) (q (q (q (w 0x2b421a856d032d 0xe82056c3090616 0x15d448d89250c8a 0xd3423b8edf016a) (w 0x2bbc25783890ef6 0x2b419682cf0326 0x2407085dd00ae 0x2840c1809100de)) (q (w 0x1a5406586890d16 0x140d88257047a 0xd3423b80030e9e 0xac10980a50d26) (w 0x3e440d405781aa 0x68419782c30526 0x7ac12183310126 0x1bc1a6847700ae))) (q (q (w 0x1a5406580a10122 0x354003802b0426 0x39bc2524057893a 0x21442c187b68127) (w 0x69c07c814310b6 0x1dec1a684770526 0x304453a40ad8712 0x210c45483850916)) (q (w 0x1c2ae81c3015a 0x69a056c0030fe2 0x98c75f83b915aa 0x225c2918874816b) (w 0x1edc1f980b51236 0x11dc3bd80ad1ca6 0x32c003834d0712 0x1a4c344869500ae)))))) (q (q (q (q (q (w 0x24405080a5093a 0x190c1c940ad80de 0x1274116800903de 0x974151809105ee) (w 0x1e6a004c213015a 0xe4c049855b1a2e 0xcb4344868b0d2a 0xa8c17b80090d26)) (q (w 0x15c056825d093a 0x1c0158091014a 0x26109877d0426 0x932015cd9b0835) (w 0xb5417f405787fe 0x1c0c1b1866501c6 0x81c38881190226 0x3cc0db885e8123))) (q (q (w 0x1b440b38117114a 0x2604494862f06c6 0x273c28a409391a6 0x53449482dd015b) (w 0x35608b86d0816b 0x386789840f00b1 0xeba00dc01b0475 0xf7c3b140e38772)) (q (w 0x244204fc015013e 0x3dc0d240e98b46 0x13c04540f385ba 0x8a42a88040809f) (w 0x10444140f78d32 0x7dc19040419112 0x3fe5aa80ec81f3 0x26b2086c61f1659)))) (q (q (q (w 0x19c3b141138ace 0x46604c80ec80cf 0x33e067876f0809 0x14602880530239) (w 0x3b209dc25301d9 0x8ac07641499bea 0x55e6938976829b 0x3b20b3c18b01d9)) (q (w 0xbc444d416b8756 0x29c405182188307 0x226a051c9cb1466 0x226445088971006) (w 0x2c607e80b08313 0x55a0c5ce0f01d9 0x1d8a051ca710146 0x17c441a4025804a))) (q (q (w 0xb3c1874157921a 0x12241ab41978caa 0x2b3444d88ab1146 0x10dc43741a59132) (w 0x8062b087208363 0x81e483832310f1 0x22aa10cc6690b21 0x187c007421b8a06)) (q (w 0x90e3fb886e8457 0x92649682bb125d 0x892126c1c31a59 0x3741ca880d06ca) (w 0x94e160819a844b 0x71c0cf81c509c5 0xe243318a891052 0x2b2130c8ff1252))))) (q (q (w 0x9840ac891101d2 0xd9412940ad8d26 0x3c41088310342 0x10dc12140e98c16) (w 0x21407481c7033e 0x8d4265875900fe 0x5640568c4d069a 0x2142056c69304c2)) (q (w 0x2cb407987410386 0x9840ac80ad1206 0x71c41740ad8d26 0x241c76186630be6) (w 0x25cc1a6873f0d26 0x56c0ad123e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139102985855064),(1,413),(4,129204898619527),(6,810744151738220686),(7,60),(8,657604719695413264),(10,1204336),(12,14362230870),(13,20605366676720917908702815054700265506),(16,10847144921538958262311),(17,9297870661063897899023),(18,120405785362544),(19,100067303481398),(20,4381532852081048213366829793575056),(21,837756402579406895),(23,56220843398669593917972511),(24,14161666199),(27,68727060520977),(28,9298217483321558556807),(29,14362787926),(30,963884132261617799),(31,9335106470617928040655),(32,1135043456009134108),(33,1116995523670302840),(34,69823362131476081516896302),(35,14698537099),(36,68727060521007),(39,193141315184890684246576979974),(40,58830448975883),(43,13355924648407215857675),(44,8670960626971927199878),(45,96768768655499),(47,990912328974418034),(48,12550750362),(50,102816619552880),(51,621570423574626359),(52,247613398103517339262421909510),(53,14228750536),(54,111611974221965),(57,1396172513025007638),(58,9865945200),(59,16980353224),(61,120409073803376),(62,100063074705439),(64,10671226908),(65,626472621396740794924316057715),(67,1302575),(68,43433863667738),(69,193132550029904561722414415878),(70,8080511661237051899962),(71,60149737269758787654810196241998233606),(72,312047499297970129331802322202770304161591971738107910),(73,3772805503286158713187344488415238),(75,1053905542240329827),(78,517972787999858726),(79,995415928065089648),(81,1042420474522404676952757035030),(84,102264245985338),(85,1053929182612791326),(86,8523377660034760466463),(87,119309226369078),(88,3800425643785434095641),(89,10671513712),(90,69823509700893732329938975),(91,13577348635934461648913),(93,62871780364736984255660168),(95,4280162597888548626519),(97,31608697296444705490859237808514012121835503763462),(100,282281462117727569246540783638),(101,14362820694),(102,264949393471234821048244518918),(103,262470491963684835303855570950),(105,886440030015578486134232768542),(106,247603725516224686323537100806),(107,134702389682331),(110,1823976541990764550),(111,13651113095330943262770),(112,1058466873409667279),(113,463918595677175822),(114,96768432128015),(115,491568),(117,1134993977985441822),(118,1425454),(123,47152719195987749615919164),(124,1396207697397170198),(125,483357),(127,8633913987295756763182),(132,70730646661362233630933022),(133,70730204160225930347069582),(134,76169189527141825707958298),(135,8634062628074497925234),(136,14228791503),(137,138555109621880),(138,9298212941231439978587),(139,1751918947952836614),(140,113809185431598),(142,58830449360938),(143,16711885004),(144,544997684231659537),(145,8080642294217038151822),(146,10603585566),(147,14564294809),(148,64684246675877801239207990),(149,9335174026261874442440),(150,1121516718302773363),(151,1135020366264647741),(152,76473708729631534552023155),(153,846816880043695580120248672326),(154,8043618171436137005087),(155,1058465223873781963),(156,986402131404865678),(157,102815948431406),(158,71031734548770148672716938),(159,118210050646062),(164,842268248410013742),(165,1040428282691068039),(166,1058448728111824942),(167,8671005642625087955083),(168,14351832620417824284678),(169,856757880895007686586643243027),(170,14942272545964605792262),(171,708171222421128775677394935839),(173,842266599142613106),(174,32438411829274),(175,6936818041062712983666),(179,175934411194414),(180,68312389427989571186147442),(181,1058448727105191982),(190,842269349062525062),(192,66528239034471),(193,65894353087113149838450718),(195,517946396431958042),(196,569518312424578215683681878046),(197,1058470170803527726),(198,14020088508102268911645),(199,1035927977369919527),(200,1139539362612633714),(201,420),(202,1825612476385536330874805383479311),(203,74055340563570306096980055),(205,16616546745664767841152857628687286278),(206,508950190682718225),(207,83566574952471),(208,48),(209,4612203994514123972650),(210,5111746641952959591896167779786782),(211,157232243359758),(212,157232243326990),(213,120410953375858),(214,121510733422799),(215,120410617634973),(216,12214255644),(217,157240565883023),(229,50583642456090),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,6490618679009670944675045876916230),(239,1035927981531201558),(240,14905419600110310195234),(241,1288079526508879883),(242,95117554827398),(243,1558296054712582170),(244,15053052125886106181711),(246,12482723887),(247,139100771770541),(248,842273747646120104),(249,65893098771575330949005467),(250,1558296054712647706),(252,1612415116274950179),(253,98967590625448),(255,8486434621845811880075),(256,57494912166266088324436146942078345242),(259,65893172486451146030276639),(260,70729761325728686972256298),(264,1540278906820018198),(266,986407629835854027),(268,51509653890049695051188111275354030114),(269,138549068783646),(270,117578587760863920896786449),(273,981886983817388059),(274,792311850465002674646610427910),(276,563016481593065532),(277,16912957596),(278,101716571013289),(279,136349173612572),(280,128104850071694),(281,14832853192),(283,47834259308566),(285,517973337956999210),(287,1058470171138973835),(288,8633913992795529773191),(291,8634008573885799587975),(292,9298276008119501520954),(293,8670987630975357657242),(294,9150422816408264695866),(295,265738769448296462),(296,10994736874783114616842),(298,1121498023584948377),(300,827014676889565655717609332750),(303,70730646877534465519370282),(305,1504245711217672206),(306,65893357062023359596052636),(307,4464621029776047857689),(308,119860794843279),(310,247606446115881703097323814922),(311,270248416054075421),(317,129207784546474),(318,4169319978016350355473),(319,111227005224248702539268126),(320,59487983428382150590640564383324520527),(324,76170997447705630625464474),(329,2080555022),(330,3210102802481504575514),(331,11142617126028152455182),(333,7505070978810781986970028349177906),(336,792729753094307879),(338,111829881547431942942285874),(346,9335106464570614079602),(348,8389001245),(351,69521277926230652866912298),(354,2271877479334687806636249575604240),(357,579410950266383153657041829919),(360,963870386419859479),(372,102816485367922),(374,102816619585650),(376,64683361205123622986244126),(378,819754100241612915),(380,103367400792108542871592982),(386,1288061931101593622),(391,70730646931578211273465906),(392,3691397142),(394,120960776306895),(404,1103501769634365555),(407,10604380190),(409,76473745623136726280667336),(410,10671226904),(411,8121122904),(412,108203325485551235583762470),(413,1062978719843836079),(418,7505387856700126030729720984199195),(422,432),(437,481918149437308975),(439,8634058125027579355278),(444,416),(447,157239759593498),(449,12322933991431280402446),(450,9150296712869919252510),(452,428),(453,424),(454,517972787932479526),(457,1135036313881764015),(459,1892466),(462,61484056442545548688442607980019204146),(463,26390359654414),(465,7600770207383070752783),(466,1414162721943052317),(467,9335043393282626437235),(472,1950106471098531871),(473,1139531114261725298),(475,12618117929805699014681),(477,37783175096029308653264927),(479,12027664488512367419398),(481,2080587798),(484,12483526768),(485,63779392733266),(490,4746653365566915461945483857084550),(493,4612231017211802509372),(496,3959816221),(500,111229809129352856005836879),(502,990912328639144095),(503,544999334170386520),(504,85772175548444),(507,175937565098090),(516,1693488158186807399),(517,138550948839478),(518,70730204160208885702017159),(523,175938773401712),(524,8670902060383414247575),(531,921139219441970303187357696050),(532,1053921485226065969),(535,16912351291),(537,1035945575932190859),(538,10552519497145680912398),(539,12215099446),(540,1067473522573025395),(544,4125806661722910743014263376384913609589063714),(545,563012083009732650),(547,517972787932512298),(549,3288653839),(554,134697892724818),(561,1117021365884239977),(562,936862535235526801),(563,1116978477548396592),(565,925743),(567,9150404781668655423514),(571,3547423),(573,7583793199),(574,32439284260886),(577,1135033558055673944),(579,1761394),(581,1139531660124676121),(582,66528037625944),(583,100059182383134),(587,34155991682703462462791694),(588,120410819158130),(590,1499250),(592,120410684416114),(599,7505115550092362133623752429551632),(600,113652751979878864227467316),(601,10552519497145680912406),(602,4612231017210795745367),(610,70730204065627244401082423),(614,1288072926217846801),(615,8744810645413869043827),(617,8080642292017880490119),(618,96768432914478),(619,6936818032266620067982),(622,103366957998188231465033759),(624,886440030015614541323556929566),(625,10552375365460568563734),(626,2039922),(640,16711598166),(641,1024059),(644,139103926132850),(649,927828394320977935),(651,4746653365566915461932288912212102),(657,1288061931101593614),(658,1053957225595887754),(660,134704470073458),(671,1450044),(676,7583793169),(677,93698613920561149874987046),(679,1693422187489157224),(682,1548336),(684,932341891634372743),(688,1288077325875011610),(690,83572548313112),(691,136351925117048),(692,7637758287067730985106),(693,1099002567986659442),(697,8634058125023820988487),(699,827013467521006130438660022286),(700,71032878246906568029356166),(701,121509928026254),(702,517964540790104090),(703,12765664862997775466522),(707,9150638968851158327395),(711,1396163716931960857),(712,93702598165046504173453352),(713,15705333875),(715,15705358563),(717,1630361895557537869),(718,136905037275306),(724,93469629595694),(731,14315231909132372639788),(732,76473302833720013427794067),(741,1053969871657287846),(742,15503638614),(744,136350113136668),(745,1116980126815838256),(749,15906570445),(751,128108541313192),(752,136355079848104),(754,1058448727910498350),(770,9298212975317508284491),(772,1040427732599824519),(774,113648177664750485859344414),(775,12765664863547799822362),(776,177),(777,819738702582046743),(778,86871082672158),(781,927828392173494287),(782,130307833036972),(783,138550948626493),(786,189),(791,102265051283517),(798,846820506821127387566534443087),(800,8634112156672665083962),(803,486447589735653418),(804,1035941171509780551),(805,15235440754),(806,846820507706706249576388157522),(807,14161436786),(808,124808731189362),(815,12618117929806504124441),(817,925713),(824,529893348768790964247219265566),(825,842271545871089778),(829,343),(830,1117019165787865203),(831,1103499570611110003),(837,15436898419),(839,9335169523761758765171),(850,47832447049754),(856,175937632559150),(860,8633923006042299809964),(866,986399381619105906),(867,50032745373715),(872,14315123789751604543522),(876,15089887040847405711394),(877,10133889074),(878,7600743172038122463310),(879,1058442130840871051),(880,1058466323318284403),(881,3547451),(883,15235178663),(885,86871082762270),(886,950359589014364275),(887,931005871429888218025383829558),(889,932341891634348167),(891,2312442301262406305528384630046738),(895,7018293144695921463842028973703194),(898,13429788193594314154028),(899,14794739135668052885538),(901,7343088965789655503642497999257626),(903,3186983),(906,3187015),(910,2332724719933924086383570313297926),(911,6899902034917157068915),(912,7018293144695921571928420030791706),(913,579425459663898571157869510815),(915,886401642377635721902182555727),(917,3547439),(918,1666451723256750181),(921,274752016553861145),(926,9187523505329626611827),(927,3547447),(928,927827290380279867),(930,7600878292671192621082),(933,70730646931632084994351118),(934,8043618185727237677083),(938,487322567697236210098364656279447784841295),(940,3547457),(941,711649014735487006),(942,8634112154473641828406),(943,1035908187906162790),(944,96768433111086),(945,80273610948720),(948,76473708729631534216478835),(949,71031291772857637833588850),(953,139102919475354),(955,11879292957),(957,3514703),(959,9298194903193631940710),(963,13208413754460270772294),(964,1135033560404377661),(965,1179695),(967,1139513521807401075),(969,7505070978808051422927532427984912),(970,7505070978810781734718419558088734),(971,837732206746263575),(975,3514715),(976,851280397144834163),(977,1053922586415644778),(978,842273747041992818),(979,10551947485560401289245),(980,579422134970316159343226077299),(981,990912328974688403),(982,6936818044912748806259),(983,1103481976277581939),(985,6899902032168378056819),(986,2040035),(987,8080637785666051260531),(989,1139539913106481325),(991,3416427),(993,3481963),(1018,1859767),(1019,21475319837),(1025,4243215057748501389391),(1030,21475172369),(1041,21475860539),(1059,684627416971264024),(1094,1135036313882042570),(1118,927821796849270862),(1132,1035948325181448397),(1136,986391133402873998),(1143,130306826453197),(1241,196819561537571),(1243,1058466323049701515),(1252,3547184),(1253,3449209),(1256,1396163716932059167),(1260,1657386792259280913),(1264,936862535436583047),(1268,2621617),(1274,3481959),(1285,1441271737995706427),(1290,113812742217870),(1296,7637740263871517638790),(1297,7490080713748104462364),(1300,963850593868234838),(1304,3481935),(1305,3449143),(1313,10551947485560669921311),(1316,1139531116141191322),(1317,12322888959833724805134),(1318,3481903),(1327,1139544861848600780),(1347,3416445),(1348,3514655),(1350,932341340804694166),(1354,842269348257251467),(1356,500184299868763656465291255862),(1359,3416411),(1373,1035930179346415677),(1377,13208413754460270542886),(1382,8633787858466026315806),(1384,842269899086766219),(1387,3481969),(1393,1040445877024571527),(1395,711652309847171095),(1399,3449203),(1400,70730204160225930347012234),(1401,8634058125027579117706),(1403,1067474622420189356),(1407,8634062630277010899082),(1409,846779546565034131),(1414,932356186829086879),(1425,102816753819802),(1430,517946946456313882),(1436,9298275992726473170974),(1437,3416435),(1438,70730241089747271422206090),(1439,10551929466763308425241),(1445,8486466158039661658246),(1446,104576695564619044209549341),(1449,13651153631026661179442),(1451,2621629),(1465,129207784136843),(1468,129207784038539),(1471,1693419987928932440),(1474,9150404784419448447030),(1476,1058448728581857422),(1490,986406529451647123),(1496,139100838338653),(1500,103915594293390),(1501,1139531663749259406),(1502,96218677321870),(1505,8633913992245169840270),(1507,657603620183785518),(1517,9298086821201158496334),(1520,11678122033),(1522,9664077871),(1527,3449191),(1565,130305953980587),(1568,139104597270716),(1579,21475860509),(1581,986391685037965471),(1583,13356005721448725102666),(1606,3514711),(1612,8043744286519219970071),(1620,6936818045462168944774),(1624,29058629680),(1626,792729753094414482),(1630,1139544860908806301),(1632,103366643761299),(1637,29059686448),(1658,1040445877025063113),(1660,981871590655615111),(1662,13208413748962376736809),(1666,1058448728716075162),(1667,1135007165749575709),(1669,1288077325875011598),(1677,1040445326933483655),(1686,9150422813659485626426),(1699,102816485294234),(1703,1058449279075868826),(1706,8486322025257252274310),(1708,896312544523829383),(1710,120960977551507),(1711,936862535235526815),(1716,932341891634348177),(1727,1135011021960085660),(1731,98416425255046),(1733,819734300642910255),(1735,130307833036971),(1743,138554371711148),(1752,1396179110363324454),(1797,1139544861848338604),(1798,71032730812578761746538634),(1807,792729753027223687),(1809,13577348635934797389872),(1818,113813010899089),(1819,842273747645841542),(1822,136355079921832),(1823,74959009283906837427200087),(1829,8634058125027780444298),(1832,6936818041062713122950),(1836,13208386729564038815782),(1840,13873068562593491091514),(1841,9298194954321929101383),(1842,4746653365566915461945481910894726),(1846,9298276032309361516649),(1849,6752296548333794738314),(1850,103366643605651),(1851,936862533691826311),(1860,8043492070650799120522),(1863,139104060399804),(1875,1693419988130340967),(1885,120410617364555),(1886,8080516174183870578843),(1887,8486430102296889712670),(1889,1396179110363324438),(1890,1139513522210095258),(1891,175930249445405),(1897,8633913996085943459883),(1899,711654509138894875),(1902,963870386016215063),(1915,792729753027199111),(1919,1058470171944280203),(1928,1135035762783133774),(1933,9298140900131283918875),(1935,1058470170803527819),(1942,71031291808897980798419078),(1947,9150548933144977547322),(1968,981871590654828571),(1970,1360149213027319846),(1974,12483747926),(1982,9150427321111833264248),(1983,203417369329699),(1989,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568015 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d634980b51221 0x122414a81c50445 0x116c34883b50196 0x198c41484790132) (w 0x2d447f846b01da 0x6c204cc0ad0d26 0xd9c34880cb1486 0x2641a6800f08ee)) (q (w 0x198c4b940998d26 0x32c0e28206815b 0x247c056882f0d22 0x2661cb86930132) (w 0x93a056c0fb10dd 0x37438d40b58a26 0xd8c00740e984a2 0xaf41608b3b0882))) (q (q (w 0x269416e81a106f2 0x3ce4c488db122a 0x862103c5031359 0x8d61b283630582) (w 0xb0403f80850335 0x1fe0d08293057a 0x156c30f8229125d 0x81a042c5470aba)) (q (w 0x3ce49680f30d52 0x66e0e38d2d0001 0xc440c282df0329 0x66c11583c30526) (w 0x41c042819d1052 0x22d448d892911fe 0x10dc05640858a42 0x616083847c815b)))) (q (q (q (w 0x32c04280ad815a 0x1a4c2d780f30d22 0x2161cb80990bc6 0x3ce11981ad19e9) (w 0x2f8422e806f073d 0x11e41e881431a36 0x3cc07080590a86 0x21604c8085081e)) (q (w 0x234a070c2350729 0x2a2079c1cd1eca 0x156c49689290336 0x2b434880cb0132) (w 0x26634986910196 0x24ba056c6930816 0x24b4493892907b6 0x66e020861f01f6))) (q (q (w 0x1a44065824d0491 0x11f404280990336 0x1a4406580ad020e 0x12c063808a810b) (w 0x21604283968097 0x9ba045c2bf04bd 0xd8429f409986ce 0x66e15080ec815b)) (q (w 0x5640a8896b0da1 0x42e08580ec82a3 0x3820cec58d0739 0x243416e81a108d6) (w 0x1d3c4c9897b1196 0x3860c98a330006 0xcfc2f487050239 0x1b643e787ed084e))))) (q (q (q (q (w 0x64c577836306ca 0x91413a85e8840f 0x89c110809c846b 0x163400781a1040e) (w 0x1fdc117883c813b 0xc3a7892d0cc6 0x1c40d34207934a 0x3d407881dd01ba)) (q (w 0x78436882c5043a 0x7760e2883e81bb 0x1dca0f0c19f1d85 0x7a4027421d8902) (w 0x189c07a80f1026a 0x12cc21a8547109a 0x1b040e381c50bfe 0x20a436c86bf1882))) (q (q (w 0xb0432a865b0cb2 0x6847308663057a 0x1fc43e9836103da 0x24841c48a890006) (w 0x81c49485c7116a 0x13e0078085124a 0x3c633181c51069 0x3db207ac99310fe)) (q (w 0x2104437848d09fe 0x2f9406e41358c5e 0x234c4c0885f0b9e 0x1954753869f038a) (w 0x3d409a856f0d82 0xc3f8874f03c2 0x64c51983891512 0xd941b1836706c2)))) (q (q (q (w 0xfc431740dd8342 0x3761b380dd0386 0x13400b82e101d1 0xe940e7828f04d6) (w 0x2a2404c83050a46 0x1361a686e30712 0x21410380dd001d 0x198c0ee404f809e)) (q (w 0x13c00789a70c3e 0x166c3018626809f 0x3760e1822a8133 0x195c49281811251) (w 0x13c04285670a06 0x3a615480ec809f 0x70c00084871e6d 0x1b02000c56f125a))) (q (q (w 0x88a07ac3610812 0x60278f1b0002 0x40c0a881fd0635 0x11f413983630682) (w 0x56446181a1072a 0x64c51980030e9e 0x4d424e874c826b 0x214000815912de)) (q (w 0x10246204001809e 0x1fc4494800f06c2 0x24b449789250006 0x198c41e4135810a) (w 0x51444389a5038a 0x5660c2886e82a3 0x10da0c0c04f0939 0x32c0c08159030a)))))) (q (q (q (q (q (w 0x4d40a287730356 0x56602780010286 0x32c32f81c310c9 0x15742a0805f0902) (w 0xe2464681591112 0x409a814502a2 0xf0a000c143009e 0x17e000804f0f2e)) (q (w 0x4d636c87ed0961 0x209a038c0710449 0x13c2434151838e 0x22c4038815082b3) (w 0xb442b081011212 0x69c00b84870196 0xe241e1874f1512 0x13c0cc81810006))) (q (q (w 0xc52000c05f0002 0x91c076405f80ee 0x108402980ce80e3 0x14e0828a4b04c6) (w 0xdd406380730ded 0x64c00783111466 0x564065810700e7 0x22d4490804f0002)) (q (w 0x60447f8085124a 0x56435280ca809f 0x140c0c088ff009e 0x41406140018002) (w 0x200c1dc815305f2 0x1e7c646877b1512 0xb041cc404f8712 0x33e28189a0818f)))) (q (q (q (w 0x120452f88ef0d79 0x41631d863f0caa 0x110c46f41518b1a 0x54e0e781d3119e) (w 0x25520acc823134d 0x35646aa41818dba 0xfcc223419988ba 0xce4343892c8357)) (q (w 0x2dfa0f0c927124a 0x25444a689550302 0x247c17c891a8303 0x240a0f4c67b124a) (w 0x10543db41fd8596 0x37a005c00b02ea 0x37e4a6895517b6 0x18fc2408ebb0239))) (q (q (w 0x3b20bac19315de 0x95c07642078416 0x89612e80ec8417 0x3b2109c21301d9) (w 0x85c07640a5814a 0x83610680ec842f 0x3b2050c0a101d9 0x26c076422784b6)) (q (w 0x25604a80ec8137 0x3b2117c29f01d9 0xa7407640a7814e 0x83e10780ec8487) (w 0x3b2122c2c901d9 0x2f0c0764247858e 0x9365dd80ec8493 0x3b2127cb0d01d9))))) (q (q (q (q (w 0x1b7c07642519772 0x95e5de80ec84a7 0x3b212dcd5501d9 0x35a4076425d95e2) (w 0x98e38f80ec84c3 0x3b2135ccb501d9 0x3834076422d845a 0x9c671a80ec84df)) (q (w 0x3b202dc05b01d9 0x2a3407642739ca2 0x9e673980ec84eb 0x3b214aca9901d9) (w 0x2ec076429d9abe 0xa7e73b80ec8177 0x3b2118c23101d9 0x3bdc07642a18a2e))) (q (q (w 0x90612080ec8547 0x3b2153cebd01d9 0x3bfc07642a99952 0xace79680ec8557) (w 0x3b215dca9501d9 0x34076414b8296 0xafe6a780ec801b 0x3b2162cd0501d9)) (q (w 0xa2c35c424b8496 0x9e01380ec858f 0x3b2032c06501d9 0x8fc07642c98676) (w 0xb2e5c480ec847f 0x3b216ac4d301d9 0x156407642d78832 0xb6e56880ec85b3)))) (q (q (q (w 0x3b2170c56901d9 0x4f407642e39c3e 0xbbe39180ec827b 0x3b2179c76b01d9) (w 0xe4c07641ff83fe 0xa2614480ec85ef 0x3b217dc6f301d9 0x10c07642fd8f1e)) (q (w 0xa5e14582968087 0x3b20bec17d01d9 0x53c076415f82be 0xbfe30480ec829f) (w 0x3b2180ca2101d9 0xa2c0ef43038af2 0x27e04f80ec83bf 0x3b2004c00901d9))) (q (q (w 0x664076428b88ca 0x66605380e881db 0x7dc182c2ad01d1 0x1cfc6d883078342) (w 0xd8c09a4309869a 0x3c3f882c1057a 0x219a09ac0030342 0x3c1978367038a)) (q (w 0xc2e00088930583 0x24a416181bf1051 0x2072186c30b0342 0x6e444182c3037e) (w 0xc3418581a10fee 0x20a2185c0030e9e 0x2494494891b0242 0x1d3c3fb85d08243))))))) (q (q (q (q (q (q (w 0x6fc41e430d8006 0x81402543238586 0x198c2b08d0b13a2 0x11dc44989251252) (w 0x12e0e6834d0e7e 0xb744e882610c29 0xab42a581f70096 0x10f41a6873f0342)) (q (w 0x986343830a8097 0xc7c07e81bb1099 0xb0c074882903ee 0xd3439f81a1055a) (w 0x16942cf863a8377 0xcee272830a8663 0xec02580a70375 0xcfe18b830b0d0e))) (q (q (w 0x12c15681f70331 0xd3439f81a11b62 0x12c19f89288097 0xc2c18b86870076) (w 0x8dc0a1821c8097 0x11dc083856103d2 0x249448d83b9069a 0xb0c04a88288333)) (q (w 0x224c0ddc1a10376 0xec02589290332 0x2b9a0f4c31704c2 0x614761832f038e) (w 0x20720c2c34d0e7e 0x3f404a881b036e 0x3b0c3fb83090586 0x1cfc001874f0342)))) (q (q (q (w 0xc2210ec185069a 0x6140a780670142 0x98401d81e9043a 0x7a618584e5062e) (w 0x7b4235818f1b61 0x63e1a6873f062e 0x7a618584e503d2 0x103c01c888d00b1)) (q (w 0xb0c04a883e8073 0x22aa02cc1a10612 0x2a2024c8a50092 0x41c2718095838a) (w 0xe448f86870076 0xe24544868b062e 0xe60f4830b1252 0xe448d802f0455))) (q (q (w 0xbe0f489291126 0x68444482c303b9 0xbc28189a701f6 0x6ec01d402f83d2) (w 0xc5c017830b0d0e 0x1644d340399252 0x7a401780390a06 0x1d3c2358158805f)) (q (w 0xbc0f481ed0006 0x1ccc1ca402f8676 0xc3a788ab10ca 0x8840e682188073) (w 0x6846d8836506c6 0xcc41a6873f001e 0x16616e819315de 0xc2a0acc17104e9))))) (q (q (q (q (w 0xbe01781718d0a 0x288a0eec3a90665 0x2aec1b3853902a2 0x58c01a8b2d049e) (w 0x56413a83010286 0x3fc0fb832101de 0xd3439f8521008e 0xb74017819315de)) (q (w 0xf520a8c0a7087a 0x50c13a803309e2 0xbbc11e836f030e 0xbc18b80a702a2) (w 0xaf41b180d482a3 0x3c0e68205018a 0x1cfc6d88ec30342 0x2bbc16e8331069a))) (q (q (w 0xc3a780c70326 0x264a06ac057018b 0xde43df88d3013a 0x64c57782dd0662) (w 0x61e1528500813b 0x4360a181630219 0x9d407f80ef01f1 0x3e601780a7008e)) (q (w 0x2924240845514bd 0x7820b1c55b0ee6 0x15841e1803b0632 0x2fbc1a68477062e) (w 0x9020f0c02f0326 0x924106824d059a 0x224c0df80a7011a 0x24a40b1814303c2)))) (q (q (q (w 0x64c5778641020a 0x1402046c55b005e 0xc5c44980010332 0x6660df80a882c7) (w 0x236494808d02c6 0x154007837104d9 0x23449781a318be 0x19044938929018e)) (q (w 0xc3a78921124a 0x15601783790f7e 0x228c00081850a01 0x2360a8802f062e) (w 0x2340a8c58d00b1 0x10a40e0819e811b 0x3ec0d0807f1102 0xcc40a888a3129e))) (q (q (w 0x74c0c98aef05ba 0x25c4c94163805e 0x5443fb8880812f 0x23404b81630372) (w 0xc3a7855b020a 0xb74017819315de 0x140c01c408d80aa 0x4160008b388073)) (q (w 0x15404680dd0071 0xe408680f88073 0x15416e834d0e7e 0x163407040dd811a) (w 0xdc41a40f9862e 0x35406f40379332 0x163431f83790f7e 0x37e16e819315de)))))) (q (q (q (q (q (w 0xde43df80d512ad 0x64c577858d0c7e 0x33c01b850305ba 0x23406e8039037e) (w 0x2342178055005e 0x254111403980aa 0xc5c000818703c2 0x249c492819315de)) (q (w 0x15648f8929005e 0x154046c1991125 0x1fa02ac9290072 0xa6c3ca810703f2) (w 0xcc45f783170076 0x1fe0c98aef05ba 0xe6426281c50851 0x25601780030e9e))) (q (q (w 0x8141ec8057077d 0xce43c3848d018a 0x1c1c38a87e9084e 0xde43df8bef0da2) (w 0xc3a780c70662 0x64c577858d0c7e 0x3161b2836305ba 0x73c4618f8b1175)) (q (w 0xa94140829a81bb 0x37400780c50992 0x2bbc5f7831701c2 0xbc1bc87bf0326) (w 0x35414d40c585ba 0x2bbc2c6863f0d0e 0xb741bc87bf0326 0x254062805901ab)))) (q (q (q (w 0xe402a804b0d52 0x8140494095805e 0xe5418d80571d86 0x27404b823519fa) (w 0x264c4cd81a112a2 0xc3a786a9012a 0x64c5f7834d0e7e 0xb7401783790f7e)) (q (w 0x41202bc04b00aa 0x3e403f863b0d0e 0x33c16e819315de 0xbc02b80390096) (w 0x37c070407f80aa 0x6fc01b4093862e 0x33c03f809301aa 0xbc02b80390096))) (q (q (w 0x1d3c02b841700aa 0x11a43c940378006 0x266a01cc2590aee 0x63c01b404b88d6) (w 0x224c0dd85cc806f 0x24a401b8317010a 0x154342803680ab 0x15e2d7805880ab)) (q (w 0x15202cc9d91035 0x49202ac03700ae 0x15401b8685010a 0x15e0e780f2806f) (w 0x20203fc1ed00a9 0x12c1b5846b06ce 0xb7401b802f00aa 0x12e272803780fe))))) (q (q (q (q (w 0x24a402580010119 0x1fe2e3813480ab 0x208c4c68e6d0269 0x105c0a980370226) (w 0x15401780030e9e 0x21ec434807e805f 0xc340dc83c91576 0xc3a7800f0fee)) (q (w 0x15400082c1072e 0xde02580370d52 0x163c1db870f0041 0x31c432803b0da2) (w 0x26340db89ad0d22 0xd9430f841711be 0x1cfc646836906c6 0xd341c4800f0e9e))) (q (q (w 0x86c01785af0006 0x15401b8001062e 0x409240218096 0x2f940e28882805f) (w 0x3c1b3839908d6 0x8402a80030e9e 0xde27280008043 0x9a025c4990a81)) (q (w 0x15fa02ac49d0042 0x2bbc1c4879f068a 0x12241bc87bf0326 0x9e40ac8bc680ff) (w 0x772040c0a7008e 0x1340734085875a 0x13601088ff06ce 0x10dc43780fb11fd)))) (q (q (q (w 0xe14351408d8042 0x226c2bf8ed70386 0x32c5a583f3081e 0x171c44980090d2a) (w 0x1e7c45088a51152 0x400187f10712 0x4641974093811a 0x1a240008093012b)) (q (w 0x24e046849d011a 0x282a04ec0a91251 0x32c5a583f30afe 0xe243ac879f0d2a) (w 0x6e40048081069a 0x6fc04e82750286 0x23404980a705ae 0x16d2049c08d093a))) (q (q (w 0xfcc1da85e70c46 0x209c1388119142a 0xf845f787bf0586 0x24342c6819306f2) (w 0x243c01b843710de 0x8404988ff1222 0x42a01bc021091e 0xed404a80ff008e)) (q (w 0x2fbc72c85b503ee 0x22940c985c70b1a 0x445488a31142 0x25601b86890126) (w 0x16a204ec695006d 0x10cc03182750656 0x20404e8b4b0542 0xdc04a80a700e2)))))))) (q (q (q (q (q (q (q (w 0x399457940638126 0xdc031849c80e3 0xbe017803782e2 0xbe0178087006d) (w 0x10dc437836708f5 0x178c02684e480c7 0x8421b886f005e 0x134769815c809b)) (q (w 0x224421b886f028a 0x1a2401b802111fe 0x11c012404d805e 0x23fc0318910804b) (w 0x6fc6c540638042 0x23fc437836701ce 0x1340dc80370042 0x3572017c02f0d12))) (q (q (w 0x82c1f985f715ee 0xab4225876101c6 0x138437081a103ee 0xaac3ad86950196) (w 0x228444b868b0012 0x2341c589f50002 0x1c9c7b64037805e 0x22a444b80371146)) (q (w 0x27d400088a51142 0xde017808d0716 0x32c0c481c70709 0x207c04680370d2a) (w 0x225c45485c713b2 0xbc45080030fa6 0x24b201bc001114a 0x2142026c02f0242)))) (q (q (q (w 0x162040c9550916 0x119a02cc5c70916 0x16404040938646 0x10202cc55b037a) (w 0x206001874f0fee 0x6f402c848b10b5 0x6e404980810ab6 0x13400187d30196)) (q (w 0xbc01b808d0d2a 0x20a2026c037037e 0x24b448d8925016e 0x2f40084059805e) (w 0x740fb80c304a6 0xee417c88031586 0x684161882b105e 0x1e7c6468a310012))) (q (q (w 0x27d42e389b30712 0xef404840118716 0x26413b846d0802 0x39c316807f0f0e) (w 0x20342c683391c46 0x20ac4a789470586 0x2b5c1bc802f0042 0x26cc1a687590f86)) (q (w 0x761c589f50b8e 0x4400e872707d1 0x27d456b802f0b8e 0xb0c2e940118716) (w 0x460df8011107a 0x16400886631069 0x1cb41c58ad7037e 0x64c57782610196))))) (q (q (q (q (w 0x4601b808d009a 0x2cc00580090ec5 0x3a405087628017 0x7dc30880b300b6) (w 0x1924005899b071a 0xdc04686950196 0x2e0088993005e 0x32c40184ff0669)) (q (w 0x269400589730d2a 0xdc00889511326 0x232005c02f011a 0x3b72005c00b0d12) (w 0x5140648745038e 0x240c243886f0196 0x23fc4588891086e 0x1274290802f0042))) (q (q (w 0x127448640118016 0x4600580210022 0x209c24381c70251 0x1d34437836704fa) (w 0x244421b8903120e 0xbc01088ff1122 0x1272008c0110016 0x2c02a80110016)) (q (w 0x3d2008c0630017 0x64c2ad847b1396 0x228444988a50092 0x600580011152) (w 0x600086890021 0x7b40178be50169 0x1d0423d40118016 0x7147b0802b0112)))) (q (q (q (w 0x401781ed0022 0x16cc1c140018016 0x144c40f827f052e 0x11ec1b38867038a) (w 0x228444b88a5056e 0x293451881ed0002 0x2c017838b15ae 0x1e2c0054001837e)) (q (w 0x207a000c1710002 0x2e44b8513092e 0xe9a008c33d0001 0x2940ed401d8a72) (w 0x103c07686c50316 0x1274000822503fe 0x4207818b0d16 0x400e87b28043))) (q (q (w 0x330406d85b8803b 0x1a3a00ec001003a 0xb5422e84cf0a72 0x75c33c83cf014a) (w 0xd4c0bc8e0b0ed2 0xae00082270276 0xbe4cb81a31359 0x267c4d084630a9d)) (q (w 0x269201bc0030fe2 0x1bc09c4049805e 0x245c2b08d0b0286 0xec22381a307e6) (w 0x98c3768afe809b 0x1560008d4706be 0x1bc2f583f30271 0x24344cc8d0b0c02)))))) (q (q (q (q (q (w 0x1f0c1a68477009a 0x1eda026c03b0716 0x403d89930356 0x16e0d188aa80b3) (w 0x1a1c02c804d1142 0x18e000823d02da 0x203dc58d1331 0xb9c000407f85ca)) (q (w 0x22617480008103 0x2046c3810001 0x19cc0004091844a 0x2560bd80008127) (w 0x204cc1790001 0x5dc000409d82da 0x2ce0b980008153 0x205ac3550001))) (q (q (w 0x58400040b786a2 0x3160b780008187 0x2064c1650001 0xd7400040cb86b2) (w 0x3561ad8000819f 0x206ec3870001 0xbb400040df86be 0x38e09d800081c3)) (q (w 0x2076c2270001 0xd3c00040f385d6 0x3e61a9800081eb 0x207dcb230001) (w 0x238400040ff8f76 0x42e0ad8000820b 0x2086ccc10001 0x2c0c000411384c6)))) (q (q (q (w 0x4a613780008243 0x209ac5e50001 0x9cc000413b8292 0x5260f88000828b) (w 0x20a8c9b70001 0x441364153852a 0x56e762800082b3 0x6520aec2a70001)) (q (w 0xaa400041618022 0x596159800082c7 0x20b6c2bb0001 0x59c000416f9efa) (w 0x5c678f800082cf 0x20b9c7a50001 0x1eb4000417784ca 0x5ee15f800082f3))) (q (q (w 0x20c2c2c50001 0x92c000418787da 0x62e16380008313 0x2032c0650001) (w 0x534000418f8592 0x65673a8000829b 0x20ccc6b10001 0x1eac00041ab899e)) (q (w 0x6ee1658000836f 0x20e0c4d70001 0x316c00041cf8f66 0x5a60b4800083a7) (w 0x20ebc2db0001 0x4f400041db83de 0x77665e8000827b 0x20f0c2f30001))))) (q (q (q (q (w 0xbdc00041e983fe 0x7be144800083db 0x201ec03d0001 0x18400041f185fa) (w 0x7e66a3800080c3 0x2021c0430001 0x57c000417d82fa 0x6be0d7800082bf)) (q (w 0x209fc13f0001 0x38dc0004045808a 0x8165d2800083ff 0x2105c3030001) (w 0x44047400182d6 0x460088072811f 0x209a006c2570019 0x32039c9110a92))) (q (q (w 0x8360fc816b8276 0x1584685814300de 0x24c25081688433 0x41c008416982fa) (w 0x26044c989a70ac2 0xd3423b891111a6 0x86e12282e28023 0x342c190806f0335)) (q (w 0x66e39f8477020e 0xcb201ec6950079 0x1a5444c421d8262 0x245c5c286388443) (w 0x161c4cb42238eba 0x2b6056815c844b 0x352113c3610195 0xd343ac822b96ae)))) (q (q (q (w 0x8de0408768846b 0x103417d424181ea 0x1ebc7054249814a 0xce418d890c8497) (w 0x24340d18916849b 0x764052816a849f 0x5ae08581f901be 0x244424385610031)) (q (w 0x3e2c4814019914a 0x2542129c90d120e 0x9664c989731f16 0x32a130cb730251) (w 0x25ca131c10d0496 0x1ca132c9470502 0x4a2136c293020e 0x23a094c2610226))) (q (q (w 0x3c4412f408f8d8e 0x4a6345812884bf 0x6661a687590331 0x40c2258155034d) (w 0x164418e831b0e26 0x352081c73f08ee 0x16340474155859e 0x1f0c4cc89a10c0a)) (q (w 0xd3423b81e30716 0x78e09f867c811f 0x53c0f080a10001 0x46c05081b484df) (w 0x97401980708237 0x29c0f482750002 0x4a41374033827e 0xa4c455425d8066))))))) (q (q (q (q (q (q (w 0x3bc0ca83610452 0x116c279806f0086 0x151c0d68233078a 0x8140db8773042a) (w 0x6560be867d093e 0x6540fc862502f1 0x19f41e7812282f3 0x15020cac0a50ee6)) (q (w 0xf3c22d8123035a 0x111c3bf805883f3 0x1f0c0fc80370bd6 0x8f41f981950716) (w 0x1c05281cf0272 0x5f202cc02102f2 0x367a0bcc091167a 0x62424f81b70ee6))) (q (q (w 0x5e402a81cf031e 0x164345867d0226 0x156c041854282f3 0x5d45a9807a8107) (w 0xe541b080d5059e 0x1d3c11e80370092 0x120424980830006 0x1ea457f819315de)) (q (w 0x16408981cf0122 0x1aa02cc179000e 0x12a03dc11113c2 0x29403d404b8aae) (w 0x165c243816911b2 0x12c023802102d6 0x54432582aa808f 0x7b432881ae8097)))) (q (q (q (w 0xb43b0828303de 0x5ec1d9804b03c2 0xb60488001030a 0xc42025c0ed02d1) (w 0x9b4197408385a2 0x12c32780de82a3 0x5a602c802d0b2e 0x151402ec05d0419)) (q (w 0x42c06f81d902d2 0x16401685970096 0x150c29285888097 0x2bfc32782348217) (w 0x11c016804b000a 0x4dc33e400580b2 0x9a40f686bb0b12 0x40bd85fd031e))) (q (q (w 0x12e34580910252 0x8d202cc0f50ed1 0x38c025817d0482 0x8d43d0824a826f) (w 0x140258137000e 0x16c451413781c6 0x68c4b8405b9142 0x88a0b4c96f12f2)) (q (w 0x1c4244806f1a16 0x2bbc1c48a890076 0x3c43c4416b8326 0x3c61c589f50672) (w 0x3c20bac3050341 0x1d3c0248395060e 0x3c611e80370006 0x40c27a85c70339))))) (q (q (q (q (w 0x9340d081cd0906 0x87c01b8049049e 0xb3c0408d8703f6 0x16c0b4816b046a) (w 0x38c11e817d002a 0xd3439f813701da 0x64c577838b13ea 0x922024c0050096)) (q (w 0x12c02481038c22 0x1dfa024c0ed000a 0x5a44b9416b9f16 0x22c0b5825882d3) (w 0x8f412f8169006e 0xde025838b0f86 0x228c44b8f8b1135 0x12401b404b9142))) (q (q (w 0xde0308005026e 0x10c14981831121 0x92403882d100de 0x10e0768091090e) (w 0x542024c1530411 0x1c40e3836100de 0x14124804302be 0x121c01d809101da)) (q (w 0x332c3614043806e 0x116403d80770862 0xab41218e4b00e2 0x3b4002834d0086) (w 0x121c04881910a12 0x18940af4043806e 0x226044815a826f 0x342c64c843703f9)))) (q (q (q (w 0x86c01d806f0526 0xe2454484870546 0x1404881370086 0x38c01b808903f6) (w 0x71c24386708113 0x2284454832f112e 0x4dc3088088826f 0x542021c0370086)) (q (w 0xec038806f0232 0xdc0af8361090e 0x226002809101da 0x10dc4378ec7122d) (w 0x3b4081808882a3 0x3a2044c091000a 0x342c1d8806f03ee 0x241c024891682a7))) (q (q (w 0x56e01b84868093 0xd341c48a8902a5 0xec00880490076 0x10c11e803702b6) (w 0x2440028089083a 0x2ac323401181da 0x228c45588971136 0xdc3088010806f)) (q (w 0x8f400280430112 0x51c0d840058122 0xa4c0d38d0b1932 0x461c48a890076) (w 0x21bc48b8b4d1205 0x10e4838437121e 0x6aa002c00500c1 0x156c361802b0872)))))) (q (q (q (q (q (w 0x2442015c0f90122 0x13ca024c90f049e 0xec28883cf0246 0xf0c0778561033e) (w 0x2292044c3891512 0x124044805b80b6 0x2640be80a50056 0x24411e80050286)) (q (w 0x392c274805e8057 0x17e076809115e6 0x464091c1a7065d 0x19e433e805f00de) (w 0x38c0a18e0b0ed2 0xe24544800501f2 0x19a02fc02b0122 0xec57983cf01e2))) (q (q (w 0x50c0d3856100de 0x1241c48a8901da 0x17c02d823d0122 0x24411e80050056) (w 0x18e419b82248057 0x23bc2ed848109ea 0x382c36186550356 0x17e0c98aef0ab6)) (q (w 0x20e441b81a31069 0x67c011c1c70046 0x2a240d383c3099a 0x12412f805b0712) (w 0x8f40a1805f00cf 0xac00280f901c6 0x364194405f8122 0x3c6129890e81b3)))) (q (q (q (w 0xc4c06c81eb0051 0x382c0988769038e 0x133401140298a22 0xec0d3802904be) (w 0xe243cf8a890402 0xf0c078819f01de 0xe2c3e1804b0286 0x38c07c802b00be)) (q (w 0x8e002823d0122 0x243c48b83db1221 0x7141664029922a 0x82c12b81bb19f2) (w 0x2bcc01a85a88057 0x98a02fc1e904b6 0x8c0b340d98c4a 0x772011c0030e9e))) (q (q (w 0x32c0bf80d70ade 0x363c361410d821a 0x1c2098c55b11b2 0x1584037843719f2) (w 0xec0f48143034e 0x4c400c860d028f 0x50c2438e0b0caa 0xe2454480f901c6)) (q (w 0x54200cc0030fe2 0xb6419782ad0ac2 0x14a42c481fb08f2 0x155c24c856b0982) (w 0x5f401d80a500f6 0x50c04c848711b2 0xe2454480e30b2e 0x6405a834d0eb2))))) (q (q (q (q (w 0x4c600280230332 0xe245448487028d 0xfcc138832e82a7 0x228c45580ab0bd6) (w 0x1f0c00c813102a6 0x1411e80230716 0xa2c0e440198332 0x1ac15a812707c6)) (q (w 0x1ae28481910ab6 0xd34044875902a1 0x29401a8a15065e 0x1554065809305c2) (w 0x57446c82ad00d6 0x50c04e8099090e 0x640f48023000a 0x2a2409140358332))) (q (q (w 0x17c1c4806f0232 0x6640028143006a 0x71c16840198032 0xd601d87450786) (w 0x1ae06580d71881 0x219a049c023090d 0x542055c8ab18ae 0xd341e18759020e)) (q (w 0xd4011813681af 0x24c00281430032 0x662b98210800b 0x225a011c3bb1331) (w 0x7b2049c8a1034a 0x6142fe818f003a 0x156c18a41238122 0x8e42ef4085810a)))) (q (q (q (w 0x19fc25e86a70282 0xea42ab85410062 0x236408f817d00f6 0x1ee07182550d0e) (w 0x22044d084290571 0x1bc03d8015009a 0x2a2411e80491a16 0x47c042803b0712)) (q (w 0x1a2c091868711b2 0x1ca03dc1c70386 0x1ec067821906c2 0x1a1c01d83891512) (w 0x3ac3754073838e 0x2140e181c700e6 0x48c34388d9023e 0x2682039c0050d16))) (q (q (w 0x13405d88810eee 0x1b4119809f07ce 0x11e40e28a150b12 0x1a1c46c811f010a) (w 0x4ec09c868b0246 0xfda026c20d047a 0x83402681c900c6 0xe2454481a900de)) (q (w 0x47c042834d0eb2 0xb44345812311b2 0x136002868700e6 0x13402d823d02cd) (w 0x1a1c46c811f010a 0x1a2c091834d0eb2 0x13740ab404d800a 0x12412f86870076))))))))) (q (q (q (q (q (q (q (w 0x14740e3810b0ab6 0x12041c48c8d1512 0x15411e811315fe 0xea031c68b0246) (w 0x1b627a850f0c9a 0xee40b0818d1321 0x84405e80151cc6 0x6a4343803b0f52)) (q (w 0x1484031819f0786 0x2cec7bf8a89150e 0x97c024854706f2 0x42c02a823d0ab6) (w 0x323457f848100da 0x1a2c09181130712 0x156c02d8005009a 0x120411e806d0216))) (q (q (w 0x32340268aff00aa 0x1a2c00281230712 0x294044404d8226 0x8f40be805b0092) (w 0x21402680990286 0x8434388d9023e 0x3ac6584055800a 0x15413582ad01ae)) (q (w 0x23641a6811f010a 0x1401086870076 0x13404c809d0286 0xb3411686a680ab) (w 0x1adc05c847f07d6 0x47c142806b0b12 0x63c0f6826b0a72 0x26404885fd04f6)))) (q (q (q (w 0x30ec09685da80c7 0x3a3c033406b8356 0x50c11e80f900d6 0x1a2c026805500c6) (w 0x2b41314067800a 0x13402a806303e2 0x18e03380050d16 0x2ac0a186870069)) (q (w 0x1541a6875900c6 0x136026809d000a 0x15622786bb0b11 0x432031c00102f6) (w 0x185c031802b00aa 0x4a40f68413023e 0x2442fe827b031e 0xc52015c68b000a))) (q (q (w 0x4cc09584f5075a 0x2bcc72583b500ee 0x55202ac6870076 0x1bac3ca806386c2) (w 0x15403781190022 0x2cec00286870076 0xac1c48c8d06f2 0x62033c1e9009a)) (q (w 0x1224008810700de 0x32340b4805b0092 0x6601d81e90712 0xb3c03780110f29) (w 0x6411e80df041a 0x1403386870076 0x13401583791676 0x3540cb8e0a8023))))) (q (q (q (q (w 0x14343803b0c4a 0x1260f8804d0056 0x97c17c80231321 0x14fc0cd402382d2) (w 0x37c06782cf06c2 0x41c011823d069a 0xe246468a9f0086 0x4402486870076)) (q (w 0x1340158379000a 0x4402486870126 0x46026802b000a 0x7d42aa8bb10795) (w 0x226c30a8acd0912 0x46401d81471142 0x140f480550d0e 0x32345448379153e))) (q (q (w 0x50c026802b0712 0xd437f40238022 0x8c024c6870076 0xac1bc8a9f000a) (w 0x8e0088143009a 0x46420081590dd5 0x17c2bf80c705a6 0x228c44d88a50f2a)) (q (w 0x640a3823d1122 0x2a7c343803b0e5a 0xe2454483791676 0x1240a1834d0eb2) (w 0x2a7c00881430046 0x134002802b06f2 0x66167822a8023 0x16002801109c9)))) (q (q (q (w 0x463d187551179 0x1592011c1e30009 0x1bbc015c61301fa 0xc3f8803b0c26) (w 0x5b405088468093 0x13607780fd020a 0xc741678b5703a5 0xd343ac873f009a)) (q (w 0xec0de8027021e 0x8c0168047027e 0x32a011c0050152 0x3fc12881ed0dce) (w 0x5340dd857b059a 0x29c048813d026a 0xc040818027837e 0x140f48033018a))) (q (q (w 0x1bbc48840238046 0xb400c831c805b 0x1cfc3f881bd0092 0x4fc1a680030eb2) (w 0x1200cc005037e 0x2c43af4047837a 0x3a2024c8471c7e 0xc7c0fb804d93d2)) (q (w 0x1cfc3ac803b0056 0xc3f8802d069a 0x60402480a1037e 0xc3f88047005a) (w 0x2cc011813f0076 0xe0028019018a 0x5ec0dc801d1afd 0x139412e8189030a)))))) (q (q (q (q (q (w 0x143da85fd0b3a 0x98200cc0910006 0x1ed400c80a9004e 0x660018005029e) (w 0x5141c780fb0e79 0x8cc14e829f07ca 0x4ec0c38773035a 0xcc13a84e50062)) (q (w 0xc00281b9014e 0x1ea406d8234803b 0x139409f811315fe 0x1400c801d0006) (w 0x3c03186da8047 0x5f407880a1036a 0xe2c3e181cf047a 0x1400c801d0046))) (q (q (w 0xae31281c0804f 0x8d416780390535 0x9c00a802b00de 0x2bbc1c4877b037e) (w 0x7400c80230326 0x1394002813f0076 0x4bc00740158006 0x4fc08182a0801f)) (q (w 0x6400280a90166 0x2fc4a7401d802a 0x20ba011c94d128e 0x1a2013c9730cc6) (w 0xff442e84fd09f2 0x15fc385863d0846 0x8c01384890afa 0xc3c0e882df037e)))) (q (q (q (w 0x5f470580130caa 0x3234062823d01f2 0x1e7c390838b0f86 0x2bbc39681430712) (w 0x740de80a90326 0x4fc01d80150032 0x7c406c81f1000a 0xfec08a40138032)) (q (w 0x21e2011c57d0afe 0x3c011897918ae 0xd343ac83890f3e 0x30c0a1803b0026) (w 0x6400a80a9003a 0xc2728005027e 0x81c116832c8007 0x3740468e8902ee))) (q (q (w 0xa1c0f680910196 0x8fc0ff81650196 0x8424e868b031e 0x1604880030012) (w 0x5cc0ff868b16f1 0xc0048001030a 0xab41cf40018122 0x2540ae875b0746)) (q (w 0x24400180090132 0x3e0008143000a 0xc00787f504c1 0x58a000c001000a) (w 0xc01e80058c4a 0x4e34a8002801f 0xa00ac6890005 0x1ea424e4005800a))))) (q (q (q (q (w 0xc0768005000e 0x16000800f0026 0x3cc3db805d0f51 0x4c002817301be) (w 0x160018001001e 0x8d403f805901c1 0x1e07180010006 0x1d2a00cc4af1059)) (q (w 0x75200ec07908d2 0x86c00c40218426 0x8d4167814903fe 0x97c0c98aef003a) (w 0x1c009849d0126 0x3c11e80e301da 0x1400180650002 0x39c1568760800f))) (q (q (w 0x37c1b08149040e 0xc00381db019e 0x91412381488047 0x1d8410981fe804f) (w 0x7400c802703ae 0x24c06f82cf0536 0x64c57780230d2a 0x3c002800702e6)) (q (w 0x1a2400180650002 0x10e424e40058006 0xc747861d0d2a 0x1407c80e30002) (w 0x1c4117821c800f 0xf40be869501a2 0x3b407180010006 0x1c00280f9016a)))) (q (q (q (w 0x251445f871c801f 0x183c0f381cb07ae 0xe243cf854700ee 0x264427a83ee8033) (w 0x187404585db133e 0x5c1e1401d8bfe 0x5e1c48a89034e 0x1cb400e86c30032)) (q (w 0x3c025869504ca 0x64c4fa87c315de 0x19411e81430716 0x470586550006) (w 0x1c00280f901c6 0x132003c003093a 0x5f410981a700de 0x16c00281430132))) (q (q (w 0xe24544823d000e 0x4001834d0eb2 0x66017899e801f 0xc01e837f00e1) (w 0x3b400281430002 0x1041bb80f6803b 0x5f4109804c8047 0x1bc04780230192)) (q (w 0x7412f81a7002e 0x3c0b480190026 0xe241a68a890eb2 0x1411e814300b6) (w 0x1c000800300ca 0x32a003c003093a 0x3e0028007015a 0x4e03f80b70ed1))))))) (q (q (q (q (q (q (w 0x400281db001e 0x6cc19640178006 0x7cc103800d045a 0x32c04680dd002e) (w 0x141c48a890026 0xc0ed8001000e 0x1baa006c003093a 0x13540378119034e)) (q (w 0xe2454480e7055a 0x1c0028143044e 0x5e34a80928027 0xab400b80e5034d) (w 0x89c1c48a8901ce 0x4c00380050286 0xc000800d001e 0x69c03785a8801f))) (q (q (w 0x422009c3891512 0xc9c00940179672 0x5c00280070286 0x4006800f059e) (w 0x54001849d0006 0x5f431281208003 0x1600080030236 0xc942d4400781be)) (q (w 0x1c0ff816d0136 0x4001811b000a 0x5f40508174800b 0x1405980c50042) (w 0x982003c0030002 0x2cc05480090602 0xf41504009818a 0x3605980a9027e)))) (q (q (q (w 0x2cc0b780111451 0x2842d4400f818a 0xe2c4fa800d001e 0x19409f868b0012) (w 0x3140108007093a 0x400180050166 0x25e2000c0030d12 0xe541bb89170f4e)) (q (w 0x1782001c0410156 0x116c2e183eb0462 0x1610b83d1014a 0x172a003c2ad0295) (w 0x29457181eb1c7a 0x5f417a821707a2 0x162004c0910002 0x8d400480810122))) (q (q (w 0x17642e5400d81c6 0x8cc2a0400f878e 0x10dc0e180828023 0xec00780110006) (w 0x1d641c48a890d22 0x3406d8091069a 0x38c04081fb041e 0x411a82cf0012)) (q (w 0x3d4071824a8007 0x3d407182370122 0x274402140098122 0x1a4401d87a9006e) (w 0xd3439f83890f3e 0x24407680030012 0x411a82cf047a 0x10c4e885cc801b))))) (q (q (q (q (w 0x3406d8aff006e 0xd343cf873f0012 0xb3c00080030712 0x24411a80ed047a) (w 0x1bea001c001072e 0x2d5c06740098146 0xe1a687590006 0x2bc08380090ac1)) (q (w 0x19e4088803f09ea 0x26348803b1c16 0xcbc44d81c705e1 0x38c0a180091122) (w 0x5f404c869101f2 0xc0488593000a 0x11bc45440098002 0x22ac2a8857c801b))) (q (q (w 0x341c014400f9136 0x3e020800f0d4a 0x5f406480990012 0x1a4401d800d000a) (w 0x50c04885930002 0x1da400740098006 0x5f404c80c90012 0x4348803b000a)) (q (w 0xc07c80e30286 0x682002c0910b26 0x1a4401a832f000e 0x50c000809902fa) (w 0x2003c003000a 0x80437f40098d22 0x1e7c00380090076 0x50c00283891512)))) (q (q (q (w 0x41cb80910006 0x1a4c1a6875902ce 0xe00086850002 0x407182ff03c9) (w 0x1600180c50166 0x4fc02280e300c1 0x4fc0008045000a 0x600083970006)) (q (w 0x49403e800388d6 0x45c2db40058002 0x8ec08e8203084a 0x1e1c58a4d0532) (w 0x2004c01b0719 0x1a4c002400d824a 0x4634a8004801f 0x14a009c6890009))) (q (q (w 0x69c02786490202 0x26944b189930526 0x11ac4c0861b12a2 0x2a243bd872b00ae) (w 0x178c0008389069a 0x46009800f0022 0x3afc42181c70015 0x1a542e3889904ce)) (q (w 0x3c45086891152 0x400288a5056e 0x2cfc4b1400b8022 0x40e3885f0d2a) (w 0x25441c4878b1512 0x4600080050006 0x2fbc34480d30441 0x3c450858d0326)))))) (q (q (q (w 0x1400580111146 0x18ec32d80cc8017 0x37c1c682cf003e 0xac4003823d051a) (w 0x50c0608051055e 0xd3414981a71392 0x64c57783891512 0xa4400440078b1a)) (q (w 0x104c0b84009851e 0xc03a87628023 0x4601e868b0022 0x1da200ac0030049) (w 0x5e0ed818b00fe 0x266c4d28009000d 0xd841cd847b1326 0x15c3ac86a9002e))) (q (q (w 0x269a003c34d0e56 0x258c4b98097096a 0x1cb40038003134a 0x64c57780150d2a) (w 0x4c00780110002 0x2c01e80050016 0x4043800d000a 0x121a003c49d0007)) (q (w 0x184c0ef40098006 0xc1cb800108d6 0x600380090076 0xe001849d0009) (w 0x181bd0001 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h55 h59 h61 h64 h80 h95 h96 h97 h112 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,Z935,Z1872,Z2755⟩,⟨⟨Z316,Z3956,Z316,Z316⟩,(R u82 Z1109 82),Z2064,Z3017⟩,⟨⟨Z525,Z4036,Z525,Z525⟩,(R u82 Z1316 82),Z2239,Z3467⟩,⟨⟨Z669,(R Z4145 u120 120),Z669,Z669⟩,Z1533,(R u112 Z2472 112),Z3697⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3898,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),(R u34 Z1906 34),Z2871⟩,⟨⟨Z343,Z3975,Z343,Z343⟩,(R Z1176 u95 95),Z2109,(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨Z559,Z4057,Z559,Z559⟩,(R (R Z1367 u31 31) u59 59),Z2276,Z3536⟩,⟨⟨Z742,Z4161,Z742,Z742⟩,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3741⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3918,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1026,Z1976,(R u123 Z2940 123)⟩,⟨⟨(R u1 Z417 1),Z3996,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1200 32),(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z615,Z4099,Z615,Z615⟩,Z1453,(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨(R u80 Z814 80),Z1769,(R u123 Z2640 123),Z3805⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3937,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1069,Z2014,Z2977⟩,⟨⟨Z460,Z4016,Z460,Z460⟩,Z1254,(R Z2195 u59 59),Z3337⟩,⟨⟨Z647,Z4119,Z647,Z647⟩,Z1500,Z2362,Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R Z2699 u120 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,Z1881,Z2767⟩,⟨⟨Z320,Z3960,Z320,Z320⟩,(R u82 Z1121 82),Z2076,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z539,Z4042,Z539,Z539⟩,(R u82 Z1325 82),(R u112 Z2250 112),Z3493⟩,⟨⟨Z680,Z4149,Z680,Z680⟩,(R Z1547 u96 96),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3902,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z995 u28 28),(R u34 Z1917 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z347,Z3979,Z347,Z347⟩,(R (R Z1180 u95 95) u119 119),(R Z2116 u97 97),Z3177⟩,⟨⟨Z563,(R Z4061 u120 120),Z563,Z563⟩,(R u123 Z1383 123),Z2294,Z3542⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4165,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3765⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3922,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1038,(R Z1983 u55 55),Z2948⟩,⟨⟨(R u1 Z424 1),Z4004,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1214,Z2170,Z3317⟩,⟨⟨Z624,Z4106,Z624,Z624⟩,(R (R Z1470 u31 31) u61 61),Z2335,Z3596⟩,⟨(R (R u80 Z824 80) u96 96),Z1779,Z2653,Z3810⟩⟩,⟨⟨⟨Z262,Z3941,Z262,Z262⟩,Z1074,Z2021,Z2991⟩,⟨⟨Z486,Z4022,Z486,Z486⟩,Z1268,(R u123 Z2204 123),Z3395⟩,⟨⟨Z652,Z4123,Z652,Z652⟩,(R u32 Z1504 32),(R u112 Z2368 112),Z3642⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3882,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z953,Z1893,Z2778⟩,⟨⟨Z332,Z3964,Z332,Z332⟩,Z1135,Z2089,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z544,(R Z4046 u120 120),Z544,Z544⟩,(R u82 Z1332 82),(R u112 Z2256 112),Z3500⟩,⟨⟨(R u80 Z700 80),Z4153,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2512,Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),(R u98 Z1937 98),Z2920⟩,⟨⟨(R Z374 u16 16),Z3983,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u32 Z1187 32),(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z574,Z4079,Z574,Z574⟩,Z1428,(R Z2301 u61 61),Z3560⟩,⟨(R u80 Z755 80),(R u98 Z1742 98),Z2598,Z3786⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3928,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1046,Z1991,Z2958⟩,⟨⟨(R u65 Z443 65),Z4008,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,Z2177,Z3323⟩,⟨⟨Z630,(R Z4110 u120 120),Z630,Z630⟩,Z1479,Z2339,Z3615⟩,⟨(R u18 (R u1 Z838 1) 18),Z1791,Z2657,Z3823⟩⟩,⟨⟨⟨Z302,Z3945,Z302,Z302⟩,(R u18 Z1083 18),(R u112 Z2039 112),Z2998⟩,⟨⟨Z513,Z4027,Z513,Z513⟩,Z1282,(R u123 Z2216 123),Z3439⟩,⟨⟨Z657,Z4128,Z657,Z657⟩,(R u32 Z1513 32),Z2380,Z3670⟩,⟨(R u82 Z912 82),Z1850,Z2733,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,Z965,(R Z1901 u97 97),Z2799⟩,⟨⟨Z336,Z3970,Z336,Z336⟩,(R (R Z1155 u31 31) u55 55),Z2096,Z3071⟩,⟨⟨Z551,Z4051,Z551,Z551⟩,Z1355,(R u112 Z2266 112),Z3521⟩,⟨⟨Z724,Z4157,Z724,Z724⟩,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R Z2538 u97 97),Z3733⟩⟩,⟨⟨⟨Z146,(R Z3914 u120 120),Z146,Z146⟩,(R u82 Z1012 82),(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u80 Z399 80),Z3991,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1192,(R u98 Z2148 98),Z3222⟩,⟨⟨(R u80 Z596 80),Z4091,(R u80 Z596 80),(R u80 Z596 80)⟩,(R Z1443 u96 96),Z2311,Z3575⟩,⟨(R u112 (R u80 Z807 80) 112),Z1763,(R (R Z2619 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3933,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1058,(R (R Z2008 u111 111) u119 119),Z2968⟩,⟨⟨(R u65 Z450 65),Z4012,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1245,Z2185,Z3328⟩,⟨⟨Z634,Z4114,Z634,Z634⟩,(R (R Z1495 u95 95) u125 125),(R u112 Z2357 112),Z3619⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),Z2683,Z3829⟩⟩,⟨⟨⟨Z309,Z3951,Z309,Z309⟩,(R u18 Z1095 18),(R u112 Z2046 112),Z3010⟩,⟨⟨Z519,Z4031,Z519,Z519⟩,Z1288,Z2227,Z3462⟩,⟨⟨Z663,Z4132,Z663,Z663⟩,Z1519,(R u63 Z2399 63),Z3684⟩,⟨Z922,Z1860,(R (R Z2748 u119 119) u125 125),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3874,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z936,Z1874,Z2756⟩,⟨⟨Z317,(R Z3957 u120 120),Z317,Z317⟩,(R u82 Z1113 82),Z2065,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z529,Z4038,Z529,Z529⟩,(R u82 Z1319 82),Z2243,Z3488⟩,⟨⟨Z670,(R Z4146 u120 120),Z670,Z670⟩,Z1534,(R u112 (R u80 Z2474 80) 112),Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3899,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z974 18),(R u34 Z1910 34),Z2872⟩,⟨⟨Z344,Z3976,Z344,Z344⟩,(R (R Z1177 u95 95) u119 119),(R Z2112 u97 97),(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨⟨Z560,Z4058,Z560,Z560⟩,(R u123 Z1371 123),Z2277,Z3538⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R Z4162 u120 120),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3752⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3919,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1027,(R Z1979 u55 55),(R u123 Z2941 123)⟩,⟨⟨(R u1 Z420 1),Z3997,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1202 32),(R u98 Z2160 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,Z1455,(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨(R u112 (R u80 Z816 80) 112),Z1770,(R Z2643 u119 119),Z3806⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1070,Z2015,Z2978⟩,⟨⟨Z469,Z4017,Z469,Z469⟩,Z1260,(R Z2196 u59 59),Z3339⟩,⟨⟨Z648,(R Z4120 u120 120),Z648,Z648⟩,(R u32 Z1501 32),Z2363,Z3637⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),Z2700,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,Z948,Z1882,Z2768⟩,⟨⟨Z323,Z3961,Z323,Z323⟩,Z1129,Z2077,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z541,Z4043,Z541,Z541⟩,(R u82 Z1328 82),Z2253,Z3495⟩,⟨⟨(R Z692 u16 16),Z4150,(R Z692 u16 16),(R Z692 u16 16)⟩,(R Z1549 u96 96),Z2488,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3906,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R u34 Z1922 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z349,Z3980,Z349,Z349⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3194⟩,⟨⟨Z564,Z4062,Z564,Z564⟩,(R u123 Z1387 123),(R Z2297 u61 61),Z3543⟩,⟨⟨(R Z750 u31 31),Z4166,(R Z750 u31 31),(R Z750 u31 31)⟩,(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3773⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3923,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1039,(R Z1984 u55 55),(R u123 Z2952 123)⟩,⟨⟨(R u1 Z426 1),Z4005,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1232 u96 96) u120 120),Z2171,Z3318⟩,⟨⟨Z626,Z4107,Z626,Z626⟩,(R (R Z1471 u31 31) u61 61),Z2336,Z3602⟩,⟨Z830,Z1781,Z2654,Z3813⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3942,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1077 18),Z2027,Z2992⟩,⟨⟨Z489,Z4023,Z489,Z489⟩,Z1273,Z2205,Z3399⟩,⟨⟨Z653,Z4125,Z653,Z653⟩,Z1507,(R u112 Z2369 112),Z3644⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3848⟩⟩⟩,⟨⟨⟨⟨Z88,Z3883,Z88,Z88⟩,Z960,Z1894,Z2779⟩,⟨⟨Z333,Z3965,Z333,Z333⟩,(R (R Z1151 u31 31) u55 55),Z2091,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z546,Z4047,Z546,Z546⟩,(R u82 Z1334 82),Z2258,Z3505⟩,⟨⟨(R u80 Z701 80),(R Z4154 u120 120),(R u80 Z701 80),(R u80 Z701 80)⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2513,Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),(R u98 Z1938 98),Z2921⟩,⟨⟨(R Z375 u16 16),Z3984,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1189,(R u34 Z2131 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4081,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z1436,(R Z2302 u61 61),Z3564⟩,⟨Z761,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2604,Z3787⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3929,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,Z1997,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z446 65),(R Z4009 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1239,Z2179,Z3324⟩,⟨⟨Z631,Z4111,Z631,Z631⟩,Z1481,Z2348,Z3616⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u97 97),Z2664,Z3826⟩⟩,⟨⟨⟨Z303,Z3947,Z303,Z303⟩,(R u18 Z1087 18),Z2041,Z3001⟩,⟨⟨Z515,Z4028,Z515,Z515⟩,Z1283,(R Z2218 u111 111),Z3445⟩,⟨⟨Z658,(R Z4129 u120 120),Z658,Z658⟩,(R u32 Z1514 32),(R u63 Z2394 63),Z3680⟩,⟨(R u82 Z914 82),Z1852,Z2736,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3895,(R u1 Z101 1),(R u1 Z101 1)⟩,Z967,(R Z1903 u97 97),(R Z2800 u120 120)⟩,⟨⟨Z340,Z3971,Z340,Z340⟩,Z1156,Z2097,Z3085⟩,⟨⟨Z555,Z4053,Z555,Z555⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u112 Z2267 112),Z3524⟩,⟨⟨Z735,(R Z4158 u120 120),Z735,Z735⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2539 u97 97),Z3735⟩⟩,⟨⟨⟨Z147,Z3915,Z147,Z147⟩,Z1021,(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z402,Z3993,Z402,Z402⟩,(R u32 Z1196 32),(R u98 Z2151 98),Z3223⟩,⟨⟨(R u80 Z597 80),Z4093,(R u80 Z597 80),(R u80 Z597 80)⟩,(R Z1445 u96 96),Z2320,Z3577⟩,⟨(R u80 Z808 80),Z1764,(R (R Z2620 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1063,(R (R Z2009 u111 111) u119 119),Z2969⟩,⟨⟨(R u65 Z452 65),Z4013,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1247,(R Z2191 u59 59),Z3331⟩,⟨⟨Z643,Z4116,Z643,Z643⟩,(R (R Z1496 u95 95) u125 125),(R u112 Z2358 112),Z3620⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R Z2694 u120 120),Z3830⟩⟩,⟨⟨⟨Z310,Z3953,Z310,Z310⟩,Z1100,(R u112 Z2052 112),Z3013⟩,⟨⟨Z520,Z4032,Z520,Z520⟩,(R u18 Z1293 18),Z2231,Z3463⟩,⟨⟨Z664,Z4141,Z664,Z664⟩,Z1520,(R u63 Z2401 63),Z3686⟩,⟨Z924,Z1866,(R (R Z2750 u119 119) u125 125),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,Z1877,Z2757⟩,⟨⟨Z318,Z3958,Z318,Z318⟩,(R u82 Z1115 82),Z2070,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z530,Z4039,Z530,Z530⟩,(R u82 Z1322 82),(R Z2245 u48 48),Z3489⟩,⟨⟨Z671,Z4147,Z671,Z671⟩,Z1535,(R u112 (R u80 Z2476 80) 112),Z3706⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3900,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z982 18),(R u34 Z1911 34),Z2875⟩,⟨⟨Z345,(R Z3977 u120 120),Z345,Z345⟩,(R Z1178 u119 119),(R Z2114 u97 97),(R u123 Z3100 123)⟩,⟨⟨Z561,Z4059,Z561,Z561⟩,Z1381,Z2287,Z3539⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z4163 u120 120),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3756⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3920,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1032,(R Z1981 u55 55),(R u123 Z2942 123)⟩,⟨⟨(R u1 Z421 1),Z3998,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1205,(R u98 Z2161 98),(R Z3228 u125 125)⟩,⟨⟨Z621,Z4103,Z621,Z621⟩,Z1464,(R (R Z2328 u111 111) u125 125),Z3593⟩,⟨(R u112 (R u80 Z818 80) 112),Z1777,Z2647,Z3808⟩⟩,⟨⟨⟨Z249,Z3939,Z249,Z249⟩,Z1071,Z2017,Z2981⟩,⟨⟨Z471,Z4018,Z471,Z471⟩,Z1262,Z2198,Z3341⟩,⟨⟨Z650,Z4121,Z650,Z650⟩,(R u32 Z1502 32),Z2365,Z3639⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z2707,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,Z949,Z1886,Z2769⟩,⟨⟨Z329,Z3962,Z329,Z329⟩,Z1130,Z2083,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z542,Z4044,Z542,Z542⟩,(R u82 Z1329 82),(R u112 Z2254 112),Z3496⟩,⟨⟨(R Z694 u16 16),Z4151,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1550 u96 96),Z2499,Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3907,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),(R u98 Z1932 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z353,Z3981,Z353,Z353⟩,Z1182,(R u34 Z2119 34),Z3195⟩,⟨⟨Z565,Z4063,Z565,Z565⟩,(R Z1388 u95 95),(R Z2299 u61 61),Z3546⟩,⟨⟨(R u80 Z751 80),Z4167,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3774⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3924,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1043,Z1985,(R u123 Z2953 123)⟩,⟨⟨(R u65 Z437 65),Z4006,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1234 u96 96) u120 120),Z2172,Z3319⟩,⟨⟨Z627,Z4108,Z627,Z627⟩,(R (R Z1473 u31 31) u61 61),Z2337,Z3613⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,Z2655,Z3816⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3943,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),Z2030,Z2994⟩,⟨⟨Z498,Z4024,Z498,Z498⟩,Z1274,Z2211,Z3434⟩,⟨⟨Z654,Z4126,Z654,Z654⟩,Z1510,(R u112 Z2370 112),Z3651⟩,⟨(R u82 Z909 82),(R u98 Z1838 98),(R (R Z2726 u55 55) u61 61),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,Z961,Z1898,Z2787⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,(R (R Z1153 u31 31) u55 55),Z2093,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z547,Z4048,Z547,Z547⟩,Z1337,(R u112 Z2261 112),Z3510⟩,⟨⟨(R u80 Z713 80),Z4155,(R u80 Z713 80),(R u80 Z713 80)⟩,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2525,Z3729⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3912,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),(R u98 Z1942 98),Z2922⟩,⟨⟨(R Z379 u16 16),Z3985,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u32 Z1190 32),(R u34 Z2134 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4083,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z1440,Z2307,Z3572⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,(R (R Z2615 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3930,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1052,(R (R Z2005 u111 111) u119 119),Z2965⟩,⟨⟨(R u65 Z447 65),(R Z4010 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1241,Z2181,Z3325⟩,⟨⟨Z632,Z4112,Z632,Z632⟩,Z1490,Z2349,Z3617⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1796 u97 97),Z2665,Z3827⟩⟩,⟨⟨⟨Z305,Z3949,Z305,Z305⟩,(R u18 Z1089 18),(R u112 Z2042 112),Z3003⟩,⟨⟨Z517,Z4029,Z517,Z517⟩,Z1285,Z2223,Z3452⟩,⟨⟨Z659,Z4130,Z659,Z659⟩,(R u32 Z1515 32),(R u63 Z2396 63),Z3682⟩,⟨(R u82 (R Z916 u66 66) 82),Z1854,Z2745,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3896,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,(R Z1904 u97 97),(R Z2802 u120 120)⟩,⟨⟨Z341,Z3973,Z341,Z341⟩,Z1158,Z2102,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z556,Z4054,Z556,Z556⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u112 Z2268 112),Z3525⟩,⟨⟨Z737,Z4159,Z737,Z737⟩,(R u34 (R u1 Z1663 1) 34),Z2541,Z3738⟩⟩,⟨⟨⟨Z158,Z3916,Z158,Z158⟩,Z1023,Z1958,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z406,Z3994,Z406,Z406⟩,(R u32 Z1197 32),(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u80 Z602 80),(R Z4095 u120 120),(R u80 Z602 80),(R u80 Z602 80)⟩,Z1447,(R (R Z2323 u111 111) u125 125),Z3578⟩,⟨(R u112 (R u80 Z810 80) 112),Z1766,(R u123 Z2634 123),Z3801⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1064,(R (R Z2010 u111 111) u119 119),Z2971⟩,⟨⟨Z455,Z4014,Z455,Z455⟩,Z1248,(R Z2193 u59 59),Z3333⟩,⟨⟨Z645,Z4117,Z645,Z645⟩,(R (R Z1497 u95 95) u125 125),(R u112 Z2359 112),Z3632⟩,⟨(R u18 Z890 18),(R u34 Z1810 34),(R Z2695 u120 120),Z3832⟩⟩,⟨⟨⟨Z314,Z3954,Z314,Z314⟩,(R u82 Z1103 82),(R u112 Z2055 112),Z3015⟩,⟨⟨Z522,Z4033,Z522,Z522⟩,(R u18 Z1305 18),Z2232,Z3464⟩,⟨⟨Z665,Z4142,Z665,Z665⟩,Z1525,(R u63 Z2402 63),Z3688⟩,⟨Z926,Z1867,(R (R Z2752 u119 119) u125 125),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,Z1880,Z2762⟩,⟨⟨Z319,Z3959,Z319,Z319⟩,(R u82 Z1120 82),Z2074,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z531,Z4040,Z531,Z531⟩,(R u82 Z1323 82),(R Z2249 u48 48),Z3491⟩,⟨⟨Z678,Z4148,Z678,Z678⟩,Z1536,(R u112 (R u80 Z2479 80) 112),Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3901,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z346,Z3978,Z346,Z346⟩,(R (R Z1179 u95 95) u119 119),(R Z2115 u97 97),(R Z3123 u128 128)⟩,⟨⟨Z562,Z4060,Z562,Z562⟩,(R u123 Z1382 123),Z2289,Z3540⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z4164 u120 120),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3763⟩⟩,⟨⟨⟨Z194,Z3921,Z194,Z194⟩,Z1037,(R Z1982 u55 55),Z2946⟩,⟨⟨(R u1 Z423 1),Z4002,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1211,Z2166,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z622,Z4104,Z622,Z622⟩,(R (R Z1469 u31 31) u61 61),Z2329,Z3595⟩,⟨(R u112 (R u80 Z821 80) 112),Z1778,Z2652,Z3809⟩⟩,⟨⟨⟨Z261,Z3940,Z261,Z261⟩,Z1072,Z2018,Z2990⟩,⟨⟨Z472,Z4020,Z472,Z472⟩,Z1267,(R u123 Z2199 123),Z3385⟩,⟨⟨Z651,Z4122,Z651,Z651⟩,(R u32 Z1503 32),(R u112 Z2367 112),Z3641⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,Z1892,Z2776⟩,⟨⟨Z330,Z3963,Z330,Z330⟩,Z1132,Z2086,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z543,Z4045,Z543,Z543⟩,(R u82 Z1331 82),(R u112 Z2255 112),Z3498⟩,⟨⟨(R Z695 u16 16),Z4152,(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1552 u96 96),Z2511,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3908,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),(R u98 Z1936 98),Z2912⟩,⟨⟨Z360,Z3982,Z360,Z360⟩,(R u32 Z1184 32),(R u34 Z2122 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z567,Z4064,Z567,Z567⟩,Z1423,(R Z2300 u61 61),Z3559⟩,⟨(R u80 Z752 80),(R u98 Z1740 98),Z2594,Z3784⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3926,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1044,Z1988,(R u123 Z2954 123)⟩,⟨⟨(R u65 Z440 65),Z4007,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,Z2175,Z3321⟩,⟨⟨Z628,Z4109,Z628,Z628⟩,Z1478,Z2338,Z3614⟩,⟨(R u18 (R u1 Z836 1) 18),Z1790,Z2656,Z3817⟩⟩,⟨⟨⟨Z300,Z3944,Z300,Z300⟩,(R u18 Z1082 18),(R Z2033 u48 48),Z2997⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,Z1280,(R u123 Z2212 123),Z3437⟩,⟨⟨Z656,Z4127,Z656,Z656⟩,(R u32 Z1512 32),(R u112 Z2371 112),Z3665⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2732,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,Z962,(R Z1900 u97 97),Z2788⟩,⟨⟨Z335,Z3969,Z335,Z335⟩,(R (R Z1154 u31 31) u55 55),Z2094,(R u123 Z3068 123)⟩,⟨⟨Z550,Z4049,Z550,Z550⟩,Z1341,(R u112 Z2262 112),Z3517⟩,⟨⟨Z722,Z4156,Z722,Z722⟩,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z2537 u97 97),Z3732⟩⟩,⟨⟨⟨Z139,Z3913,Z139,Z139⟩,(R u82 Z1009 82),(R u98 Z1943 98),Z2932⟩,⟨⟨(R u80 Z384 80),Z3986,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u32 Z1191 32),(R u98 Z2145 98),Z3221⟩,⟨⟨(R u80 Z592 80),Z4088,(R u80 Z592 80),(R u80 Z592 80)⟩,(R Z1441 u96 96),Z2309,Z3574⟩,⟨(R u80 Z804 80),Z1751,(R (R Z2616 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3932,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1053,(R Z2006 u111 111),Z2966⟩,⟨⟨(R u65 Z449 65),Z4011,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1242,Z2183,Z3327⟩,⟨⟨Z633,Z4113,Z633,Z633⟩,(R Z1494 u95 95),(R u112 Z2356 112),Z3618⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,Z2673,Z3828⟩⟩,⟨⟨⟨Z308,Z3950,Z308,Z308⟩,(R u18 Z1094 18),Z2044,Z3004⟩,⟨⟨Z518,(R Z4030 u120 120),Z518,Z518⟩,Z1286,Z2226,Z3460⟩,⟨⟨Z660,Z4131,Z660,Z660⟩,(R u32 Z1516 32),(R u63 Z2398 63),Z3683⟩,⟨Z917,Z1855,(R (R Z2747 u119 119) u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3897,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,Z1905,(R Z2805 u120 120)⟩,⟨⟨Z342,Z3974,Z342,Z342⟩,Z1167,Z2103,(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2273,Z3528⟩,⟨⟨Z739,Z4160,Z739,Z739⟩,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3739⟩⟩,⟨⟨⟨Z159,Z3917,Z159,Z159⟩,Z1025,Z1971,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z3995,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1199 32),(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u80 Z603 80),Z4097,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1452,(R Z2324 u111 111),Z3579⟩,⟨(R u112 (R u80 Z812 80) 112),Z1768,(R u123 Z2635 123),Z3803⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3936 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1065,Z2011,Z2972⟩,⟨⟨Z459,Z4015,Z459,Z459⟩,Z1251,(R Z2194 u59 59),Z3335⟩,⟨⟨Z646,Z4118,Z646,Z646⟩,(R (R Z1499 u95 95) u125 125),Z2361,Z3633⟩,⟨(R u18 Z894 18),(R u34 Z1815 34),(R Z2696 u120 120),Z3833⟩⟩,⟨⟨⟨Z315,Z3955,Z315,Z315⟩,(R u82 Z1107 82),(R Z2060 u120 120),Z3016⟩,⟨⟨Z524,Z4034,Z524,Z524⟩,(R Z1311 u28 28),Z2233,Z3465⟩,⟨⟨Z666,Z4144,Z666,Z666⟩,Z1532,(R Z2404 u48 48),Z3691⟩,⟨Z934,Z1868,Z2753,Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
